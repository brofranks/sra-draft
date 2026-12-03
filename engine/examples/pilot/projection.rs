//! Exact environment counts and fingerprints for the projection pilot.

use std::collections::HashMap;

use hybrid_search::bdd::{self, Bdd, Node, TRUE};
use hybrid_search::retained::{Goals, Method};
use hybrid_search::spec::Spec;

// Counts use little-endian decimal limbs, including an empty vector for zero.
const BASE: u64 = 1_000_000_000;

fn scale(mut digits: Vec<u32>, mut bits: usize) -> Vec<u32> {
    while bits > 0 && !digits.is_empty() {
        let step = bits.min(29);
        let mut carry = 0;
        for d in &mut digits {
            let value = (u64::from(*d) << step) + carry;
            *d = (value % BASE) as u32;
            carry = value / BASE;
        }
        if carry > 0 {
            digits.push(carry as u32);
        }
        bits -= step;
    }
    digits
}

fn add(digits: &mut Vec<u32>, other: &[u32]) {
    digits.resize(digits.len().max(other.len()), 0);
    let mut carry = 0;
    for (i, d) in digits.iter_mut().enumerate() {
        let value = *d + other.get(i).copied().unwrap_or(0) + carry;
        *d = value % BASE as u32;
        carry = value / BASE as u32;
    }
    if carry > 0 {
        digits.push(carry);
    }
}

/// Counts assignments and fingerprints the low-first postorder of a reduced BDD.
///
/// The FNV-1a-128 stream consists of little-endian u32 words: the declared
/// environment width, then (logical bit, low ID, high ID) per decision, then
/// the root ID. False and true have IDs 0 and 1. Decisions start at 2 in
/// first-visit postorder. Both producers use the spec's environment order.
fn summary(bdd: &Bdd, root: Node, order: &[(u32, u32)]) -> (String, u128) {
    let mut hash = 0x6c62272e07bb014262b821756295c58du128;
    let mut word = |x: u32| {
        for byte in x.to_le_bytes() {
            hash = (hash ^ u128::from(byte)).wrapping_mul(0x1000000000000000000013b);
        }
    };
    word(order.len() as u32);
    let mut ids = HashMap::new();
    let mut counts = vec![(order.len(), Vec::new()), (order.len(), vec![1])];
    let mut stack = vec![(root, false)];
    while let Some((f, expanded)) = stack.pop() {
        if f <= TRUE || ids.contains_key(&f) {
            continue;
        }
        let (level, lo, hi) = bdd.decision(f).expect("a decision must have children");
        if !expanded {
            stack.extend([(f, true), (hi, false), (lo, false)]);
            continue;
        }
        let depth = order.binary_search_by_key(&level, |&(l, _)| l)
            .expect("a projection may depend only on environment bits");
        word(order[depth].1);
        let mut count = Vec::new();
        for child in [lo, hi] {
            let id = if child <= TRUE { child } else { ids[&child] };
            word(id);
            let (next, digits) = &counts[id as usize];
            add(&mut count, &scale(digits.clone(), *next - depth - 1));
        }
        ids.insert(f, counts.len() as u32);
        counts.push((depth, count));
    }
    let id = if root <= TRUE { root } else { ids[&root] };
    word(id);
    let (depth, digits) = &counts[id as usize];
    let count = scale(digits.clone(), *depth);
    let mut limbs = count.iter().rev();
    let mut decimal = limbs.next().unwrap_or(&0).to_string();
    for d in limbs {
        use std::fmt::Write;
        write!(decimal, "{d:09}").unwrap();
    }
    (decimal, hash)
}

/// Prints the full admitted answer for each query on the original spec.
pub fn run(path: &str, budget: Option<u32>, method: Method) {
    let (spec, queries) = Spec::parse(&std::fs::read_to_string(path).unwrap());
    let stack = bdd::stack(spec.order.len().max(spec.origin.len()));
    std::thread::Builder::new().stack_size(stack).spawn(move || {
        let mut order: Vec<_> = (0..spec.bits).map(|i| (spec.order[i as usize], i)).collect();
        order.sort_unstable();
        let mut goals = Goals::new(&spec, budget);
        for (i, q) in queries.iter().enumerate() {
            let root = if method == Method::Retained {
                goals.whole(q)
            } else {
                let (answer, _, counters) = goals.project(q, method, false);
                counters.report(&q.name);
                answer
            };
            // A later question may compact the store and renumber this root.
            let (count, hash) = summary(&goals.bdd, root, &order);
            println!("projection={i} query={} count={count} hash={hash:032x}", q.name);
        }
    }).unwrap().join().unwrap();
}
