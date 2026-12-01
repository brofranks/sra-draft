//! Context-owned native indexes over ordered scalar positions.
//!
//! An index can share storage across roots with the same physical layout.
//! Each position remains independent even when several positions use the
//! same algebra. Logical declarations and rows live above this layer.

use std::fmt;
use std::sync::Arc;

use super::{AlgebraId, Context, Predicate};
use crate::backend::{Algebra, BoolOp, Function, Refine};
use crate::index_store::{Ground, Id, Node, Store};
use crate::util::count::Count;
use crate::util::dag::Idx;

// Amortize the fixed cost of collecting transient results.
const NODE_CAPACITY: usize = 65_536;
const EDGE_CAPACITY: usize = 262_144;

/// The physical storage shared by native roots over one ordered layout.
///
/// A context interns one index for each exact sequence of algebra IDs. An
/// index retains the context and gives its roots access to the bound algebras.
///
/// Index operations can enter scalar stores directly or during maintenance.
/// Dropping an index that is the final owner of its context can also enter
/// scalar stores to release partitions. Use and drop indexes outside
/// scalar-store guards.
///
/// Membership and Boolean operations can call a custom algebra while
/// holding index admission. Index maintenance can call its
/// [`dec_refs`](crate::backend::Algebra::dec_refs) method with exclusive
/// access. An algebra running under either guard must not reenter that
/// index, including by cloning or dropping a root. Nested calls to other
/// indexes must follow a consistent lock order across threads.
#[derive(Clone)]
pub struct Index {
    // The context retains the registry until this handle releases its store.
    store: Arc<Store>,
    cx: Context,
}

impl Index {
    /// The index over the specified algebras, in physical level order.
    ///
    /// # Panics
    ///
    /// Panics if an algebra belongs to another context or the layout has
    /// more levels than the native index can name.
    pub fn new(cx: &Context, algebras: &[AlgebraId]) -> Self {
        Self::with_capacity(cx, algebras, NODE_CAPACITY, EDGE_CAPACITY)
    }

    /// The index over the specified algebras with an initial arena capacity.
    ///
    /// The first request to register the layout sets its initial capacities.
    /// Subsequent requests for the layout use the same index.
    ///
    /// # Panics
    ///
    /// Panics if an algebra is foreign, fewer than two nodes are reserved,
    /// or the layout or a capacity exceeds the native index range. For a new
    /// index, panics if the arena or unique-table sizes exceed the target's
    /// addressable capacity.
    pub fn with_capacity(cx: &Context, algebras: &[AlgebraId], nodes: usize, edges: usize) -> Self {
        assert!(
            algebras.iter().all(|id| id.context == cx.sorts().id()),
            "algebra belongs to another context"
        );
        assert!(algebras.len() <= u32::MAX as usize, "too many index levels");
        assert!(
            (2..=u32::MAX as usize).contains(&nodes),
            "index node capacity must fit its terminals and node IDs"
        );
        assert!(edges <= u32::MAX as usize, "index edge capacity overflow");
        let registry = &cx.data.indexes;
        let lock = || registry.lock().expect("index registry must be usable");
        let find = |indexes: &[Arc<Store>]| {
            indexes
                .iter()
                .find(|store| {
                    store
                        .layout()
                        .iter()
                        .map(|&(index, _, keyed)| (index, keyed))
                        .eq(algebras
                            .iter()
                            .map(|id| (id.namespace().index, id.is_keyed())))
                })
                .cloned()
        };
        let existing = find(&lock());
        let store = existing.unwrap_or_else(|| {
            let layout = algebras
                .iter()
                .map(|id| {
                    let alg = &cx.data.algebras[id.namespace().index].1;
                    assert!(
                        !id.is_keyed() || alg.sort().words() == 1,
                        "keyed fields require single-word values"
                    );
                    (id.namespace().index, Arc::clone(alg), id.is_keyed())
                })
                .collect();
            // Arena construction can panic on the target's capacity limits.
            let candidate = Arc::new(Store::new(layout, nodes, edges));
            let mut indexes = lock();
            if let Some(store) = find(&indexes) {
                return store;
            }
            indexes.push(Arc::clone(&candidate));
            candidate
        });
        Self {
            store,
            cx: cx.clone(),
        }
    }

    /// The context that owns this index.
    #[inline(always)]
    pub fn context(&self) -> &Context {
        &self.cx
    }

    /// The number of scalar positions in the physical layout.
    #[inline(always)]
    pub fn arity(&self) -> usize {
        self.store.layout().len()
    }

    /// The algebra interpreting the level.
    ///
    /// # Panics
    ///
    /// Panics if the level is outside the layout.
    #[inline(always)]
    pub fn algebra(&self, level: usize) -> AlgebraId {
        let column = &self.store.layout()[level];
        let id = AlgebraId {
            context: self.cx.sorts().id(),
            index: column.0,
        };
        if column.2 { id.keyed() } else { id }
    }

    /// The empty tuple set over this layout.
    pub fn empty(&self) -> IndexRoot {
        self.adopt(Id::FALSE)
    }

    /// The complete tuple universe over this layout.
    pub fn full(&self) -> IndexRoot {
        self.adopt(Id::TRUE)
    }

    fn adopt(&self, id: Id) -> IndexRoot {
        IndexRoot {
            index: self.clone(),
            id,
        }
    }

    fn id(&self, root: &IndexRoot) -> Id {
        assert!(
            self == &root.index,
            "index roots must share a physical layout"
        );
        root.id
    }

    /// Builds a level from scalar predicates and their continuations.
    ///
    /// Values outside the explicit cases follow `default`. Overlapping
    /// explicit cases must select the same native root, including cases
    /// that select `default`. A level with one reachable continuation
    /// collapses to that child.
    ///
    /// # Panics
    ///
    /// Panics if the level is outside the layout, an operand belongs to
    /// another index or algebra, overlapping cases select different roots,
    /// or a retained child starts at or before this level.
    pub fn cases(
        &self,
        level: usize,
        default: &IndexRoot,
        cases: &[(&Predicate, &IndexRoot)],
    ) -> IndexRoot {
        let algebra = self.algebra(level);
        let default = self.id(default);
        let cases = cases.iter().map(|&(p, child)| {
            assert!(
                p.algebra() == algebra.namespace(),
                "case must use the level's algebra"
            );
            (p.function(), self.id(child))
        });
        let id = self.store.cases(level, default, cases);
        self.adopt(id)
    }

    /// Builds a level from distinct keys in increasing numeric order.
    ///
    /// Keys use the packed encoding of
    /// [`Algebra::set`](crate::backend::Algebra::set). Each value has a
    /// nonempty continuation. Values outside the keys follow the empty
    /// continuation.
    ///
    /// # Panics
    ///
    /// Panics if the level is outside the layout, keys are malformed or
    /// disagree with the child count, a child is empty or belongs to another
    /// index, or a retained child starts at or before this level.
    pub fn values(&self, level: usize, keys: &[u64], children: &[IndexRoot]) -> IndexRoot {
        let id = self
            .store
            .values(level, keys, children.iter().map(|child| self.id(child)));
        self.adopt(id)
    }
}

impl PartialEq for Index {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.store, &other.store)
    }
}

impl Eq for Index {}

impl fmt::Debug for Index {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Index")
            .field("context", &self.cx)
            .field("arity", &self.arity())
            .finish_non_exhaustive()
    }
}

/// One owned reference to a native tuple set in its index.
///
/// Cloning retains the root and dropping releases it. The index traces its
/// continuations for as long as the root is retained.
///
/// Use, clone, and drop roots outside scalar-store guards. See [`Index`].
#[must_use = "native operations return a new index root"]
#[derive(Debug, Eq, PartialEq)]
pub struct IndexRoot {
    index: Index,
    id: Id,
}

impl IndexRoot {
    /// The physical index interpreting this root.
    #[inline(always)]
    pub fn index(&self) -> &Index {
        &self.index
    }

    /// Whether this root represents the empty tuple set.
    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.id == Id::FALSE
    }

    /// The root and its level, borrowed for traversal.
    pub fn residual(&self) -> Residual<'_> {
        Residual {
            index: &self.index,
            id: self.id,
            node: self.index.store.head(self.id),
        }
    }

    /// Copies the initial head and any point-selected child under one read.
    pub fn open_point(&self, key: Option<u64>) -> (Residual<'_>, Option<Option<Residual<'_>>>) {
        if let Some(k) = key
            && self.index.algebra(0).is_keyed()
        {
            let (node, hit) = self.index.store.open_point(self.id, k);
            let root = Residual {
                index: &self.index,
                id: self.id,
                node,
            };
            return (
                root.clone(),
                hit.map(|v| v.map(|(id, node)| Residual { id, node, ..root })),
            );
        }
        (self.residual(), None)
    }
    /// The predicate and continuation of a single attached case at `level`.
    ///
    /// Returns both handles owned when the first of two classes is empty.
    pub fn attachment(&self, level: usize) -> Option<(Predicate, Self)> {
        let (f, child) = self.index.store.attachment(self.id, level)?;
        let p = self.index.cx.predicate(self.index.algebra(level), f);
        self.index.store.inc_ref(child);
        Some((p, self.index.adopt(child)))
    }

    /// Whether one packed value per level forms a member of the root.
    ///
    /// # Panics
    ///
    /// Panics if the tuple has the wrong word count or a value is outside its
    /// level's sort, including at levels skipped by the root.
    pub fn contains(&self, words: &[u64]) -> bool {
        self.index.store.contains(self.id, words)
    }

    /// The exact number of tuples, including all choices at skipped levels.
    pub fn count(&self) -> Count {
        self.index.store.count(self.id)
    }

    /// The native Boolean combination of two tuple sets in the same index.
    ///
    /// # Panics
    ///
    /// Panics if the other root belongs to another index.
    pub fn apply(&self, op: BoolOp, other: &Self) -> Self {
        let id = self.index.store.apply(op, self.id, self.index.id(other));
        self.index.adopt(id)
    }

    /// The complement of this root over its complete tuple universe.
    pub fn not(&self) -> Self {
        let id = self.index.store.apply(BoolOp::AndNot, Id::TRUE, self.id);
        self.index.adopt(id)
    }
}

impl Clone for IndexRoot {
    fn clone(&self) -> Self {
        self.index.store.inc_ref(self.id);
        self.index.adopt(self.id)
    }
}

impl Drop for IndexRoot {
    fn drop(&mut self) {
        self.index.store.dec_ref(self.id);
    }
}

/// A residual tuple set borrowed from a retained source root.
///
/// Descendants stay live across calls into scalar backends and continuations.
#[derive(Clone)]
pub struct Residual<'a> {
    index: &'a Index,
    id: Id,
    node: Node,
}

/// Groups exact hits by canonical child in first-member order.
#[derive(Default)]
pub struct SetScan {
    members: Vec<u64>,
    groups: Vec<((Id, Node), smallvec::SmallVec<[u64; 2]>)>,
    seen: ahash::AHashMap<Id, usize>,
    pos: usize,
}

impl SetScan {
    /// The sorted keys of the last live group delivered.
    pub fn keys(&self) -> &[u64] {
        &self.groups[self.pos - 1].1
    }
}

pub struct Scan<'a> {
    view: Option<Arc<Ground>>,
    pub len: usize,
    pos: usize,
    first: Option<(u64, Residual<'a>)>,
}
impl<'a> Scan<'a> {
    pub fn next(&mut self, root: &Residual<'a>) -> Option<(u64, Residual<'a>)> {
        if self.pos == self.len {
            return None;
        }
        let pos = self.pos;
        self.pos += 1;
        Some(self.first.take().unwrap_or_else(|| {
            if let Some(view)=&self.view && let Some((k,(id,node)))=view.direct(pos){
                (k,Residual{id,node,index: root.index})
            } else {root.point(pos)}
        }))
    }
}

impl<'a> Residual<'a> {
    /// The finite last-level support copied or retained with the child.
    pub fn leaf(&self) -> Option<&[u64]> {
        self.node.leaf.keys()
    }

    /// The memo key in this source index during the lifetime of its root.
    #[inline(always)]
    pub fn key(&self) -> usize {
        self.id.index()
    }

    /// The first constrained level, with terminals at `u32::MAX` after every level.
    #[inline(always)]
    pub fn level(&self) -> usize {
        self.node.level as usize
    }

    /// Starts refining the children satisfying this level's scalar
    /// restriction `p` into `scratch`.
    ///
    /// The caller keeps `p` referenced in `algebra` until it finishes or
    /// abandons the refinement, and builds each yielded child's cell with
    /// [`Algebra::cell`](crate::backend::Algebra::cell).
    ///
    /// # Panics
    ///
    /// Panics on a terminal or when the algebra differs from this level's.
    pub fn refine(&self, algebra: AlgebraId, p: Function, scratch: &mut Refine) {
        assert_eq!(
            self.index.algebra(self.level()).namespace(),
            algebra.namespace(),
            "query variable uses incompatible algebras"
        );
        self.index
            .cx
            .resolve(algebra)
            .refine(self.node.partition, p, scratch);
    }

    /// The next nonempty child of the refinement in `scratch`, or `None` once
    /// it is exhausted.
    ///
    /// The index read guard is released before returning, so the caller may
    /// build the child's cell and explore it before asking for the next one.
    pub fn next(&self, algebra: &dyn Algebra, scratch: &mut Refine) -> Option<Self> {
        self.advance(algebra, scratch, false)
            .map(|(child, _)| child)
    }

    /// One selected child and a cell reference retained during selection.
    pub fn advance(
        &self,
        algebra: &dyn Algebra,
        scratch: &mut Refine,
        retain: bool,
    ) -> Option<(Self, Option<Function>)> {
        scratch.point = None;
        let (i, token) = algebra.advance(scratch, &mut |i| i != self.node.hole, retain)?;
        Some((self.child(i), token))
    }

    /// The selected child containing the one-word point.
    pub fn seek(&self, algebra: AlgebraId, value: u64) -> Option<Self> {
        let field = self.index.algebra(self.level());
        if field.is_keyed() {
            if let Some(hit) = self.with_ground(|g| g.lookup(value)).flatten() {
                return hit.map(|(id, node)| Self { id, node, index: self.index });
            }
        } else {
            assert_eq!(
                field.namespace(),
                algebra.namespace(),
                "query variable uses incompatible algebras"
            );
        }
        let i = self
            .index
            .cx
            .resolve(field)
            .evaluate(self.node.partition, &[value]);
        (i != self.node.hole).then(|| self.child(i))
    }

    #[inline(always)]
    fn with_ground<T>(&self, f: impl FnOnce(&Ground) -> T) -> Option<T> {
        self.index.store.with_ground(self.id, |g|f(g))
    }

    pub fn foreign(&self, algebra: AlgebraId) -> bool {
        self.index.algebra(self.level()).namespace() != algebra.namespace()
    }

    /// The accepting class of a shared Boolean leaf in this scalar namespace.
    #[inline(always)]
    pub fn group(&self, algebra: AlgebraId) -> Option<(Function, Self)> {
        (self.node.grouped && self.node.hole == 0 && !self.foreign(algebra)).then(|| {
            (self.node.partition, Self {
                id: Id::TRUE,
                node: Node::TERMINAL,
                index: self.index
            })
        })
    }

    /// An explicit-key iteration, if this finite node admits it.
    pub fn points(&self, foreign: bool, full: bool) -> Option<Scan<'a>> {
        if !foreign && (self.node.grouped || !full) || !self.index.algebra(self.level()).is_keyed(){
            return None;
        }
        let scan=self.index.store.with_ground(self.id, |g|{
            (foreign || g.scan()).then(||Scan{
                len:g.len(),pos:0,
                view:(g.len()>1).then(|| Arc::clone(g)),
                first:g.direct(0).map(|(k,(id,node))|(k,Self{id,node,index: self.index})),
            })
        }).flatten();
        assert!(!foreign || scan.is_some(),"cross-algebra restrictions require an explicit finite keyed node");
        scan
    }

    /// Groups a bounded Boolean support into the children it reaches.
    pub fn refine_set(&self, algebra: AlgebraId, p: Function, dead: bool, scan: &mut SetScan) -> bool {
        if p.is_constant() || self.foreign(algebra) || !self.index.algebra(self.level()).is_keyed() {
            return false;
        }
        let Some(view) = self.index.store.ground_view(self.id) else { return false };
        let classes = match &*view {
            Ground::Keys(_, _, classes, _) => classes.len(),
            Ground::Leaf(_) => 2,
        };
        let accepting = classes - usize::from(self.node.hole != u32::MAX);
        // A one-child sweep needs no grouping. Otherwise budget two member
        // lookups per class (including the hole), bounded by the key count.
        if accepting <= 1 || !self.index.cx.resolve(algebra)
            .bounded_members(p, view.len().min(classes.saturating_mul(2)), &mut scan.members) {
            return false;
        }
        scan.groups.clear();
        scan.seen.clear();
        scan.pos = 0;
        for &k in &scan.members {
            let Some(hit) = view.lookup(k) else { return false };
            let Some(child) = hit else { continue };
            let n = scan.groups.len();
            let index = *scan.seen.entry(child.0).or_insert(n);
            if index == n {
                scan.groups.push((child, smallvec::SmallVec::new()));
            }
            if !dead {
                scan.groups[index].1.push(k);
            }
        }
        true
    }

    /// Delivers one child copied from the keyed table.
    ///
    /// # Safety
    ///
    /// The last successful preparation of `scan` must have used this exact
    /// residual, with its source retained continuously since preparation.
    /// Its copied IDs and headers borrow that source's traced descendants.
    pub unsafe fn next_set<'b>(&self, scan: &'b mut SetScan) -> Option<(Self, &'b [u64], bool)> {
        let ((id, node), keys) = scan.groups.get(scan.pos)?;
        scan.pos += 1;
        Some((Self { id: *id, node: node.clone(), index: self.index }, keys, keys.len() == scan.members.len()))
    }

    /// Retains canonical class headers for a partition sweep.
    pub fn classes(&self)->Option<Arc<Ground>> {
        (!self.node.grouped && self.index.algebra(self.level()).is_keyed()
            && self.level()+1 < self.index.arity()).then(||self.index.store.ground_view(self.id)).flatten()
    }

    pub fn next_cached(&self, a:&dyn Algebra, scratch:&mut Refine, view:Option<&Ground>)->Option<Self>{
        if let Some(Ground::Keys(_,_,classes,_))=view {
            scratch.point=None;
            let (i,_)=a.advance(scratch,&mut |i|i!=self.node.hole,false)?;
            let (id,node)=classes[i as usize].clone();
            Some(Self{id,node,index: self.index})
        }else{self.next(a,scratch)}
    }

    pub fn singleton(&self, n: usize, algebra: AlgebraId) -> Option<Function> {
        (n == 1 && self.node.hole == 0 && !self.foreign(algebra)).then_some(self.node.partition)
    }

    pub fn point(&self, pos: usize) -> (u64, Self) {
        let (key, (id, node)) = self.index.store.ground_point(self.id, pos);
        (key, Self { id, node, index: self.index })
    }

    fn child(&self, i: u32) -> Self {
        let (id, node) = self.index.store.child(self.id, i);
        Self {
            index: self.index,
            id,
            node,
        }
    }
}

/// A balanced union of roots in one native index.
///
/// Occupied slot `i` holds the union of `2^i` branches, so `k` branches
/// of similar size cost `O(log k)` rounds of pairwise unions.
#[derive(Default)]
pub struct BalancedUnion(Vec<Option<IndexRoot>>);

impl BalancedUnion {
    /// Whether no partial union remains.
    pub fn is_empty(&self) -> bool { self.0.iter().all(Option::is_none) }

    /// Adds a branch to the union.
    ///
    /// # Panics
    ///
    /// Panics if roots combined by this union belong to different indexes.
    #[inline(always)]
    pub fn push(&mut self, mut root: IndexRoot) {
        for slot in &mut self.0 {
            match slot.take() {
                Some(left) => root = left.apply(BoolOp::Or, &root),
                None => {
                    *slot = Some(root);
                    return;
                }
            }
        }
        self.0.push(Some(root));
    }

    /// Drains the pending branches from largest group to smallest.
    pub fn drain(&mut self) -> impl Iterator<Item = IndexRoot> + '_ {
        self.0.drain(..).rev().flatten()
    }
}
