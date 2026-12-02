//! Writes a fault-tolerance spec with one named query per router and property, for the
//! all-queries engines of `pilot`: in the explicit format of `scenario::Spec::parse` when at most
//! 64 links can fail, else in the symbolic format of `spec::Spec::parse`.
//!
//! Usage: `gen <topology> <bits> <sp|vf> <out>`, where topology is `fat:<k>` (a `k`-ary fat
//! tree), `zoo:<path>` (a Topology Zoo link list, lines `node port node port`), or
//! `rand:<n>:<extra>:<seed>` (a random spanning tree with `extra` chords), or
//! `caida:<path>:<asn>:<size>` (the `size` ASes nearest AS `asn` in a CAIDA relationship
//! file, lines `a|b|-1` for a provider `a` of `b` and `a|b|0` for peers, AS `asn` first).
//! Routers route to router 0 by hop count, with lengths capped at three above the farthest
//! failure-free distance;
//! the `bits` links nearest the destination fail when their bit is clear (`bits` above the link
//! count makes every link failable). Under `vf` (fat trees only), routes carry a
//! down tag added when sent from a core to an aggregation switch or from an aggregation to an
//! edge switch, and a switch drops tagged routes arriving from below, so every path is
//! valley-free (Timepiece's ValleyFreedom policy). Under `gr` (CAIDA graphs only), routers
//! follow Gao-Rexford: they prefer customer over peer over provider routes, then shorter
//! ones, and export only customer routes except to their customers. Queries per router `v`:
//! `reach:v` (no route) and `len:v` (a route longer than the failure-free distance, or under
//! `gr` a route worse than the failure-free one).

use hybrid_search::scenario::{self, Cube, Edge, Gr, Query, Rng, Spec};
use hybrid_search::spec;
use std::collections::HashMap;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let bits: usize = args[2].parse().unwrap();
    let (vf, gr) = (args[3] == "vf", args[3] == "gr");
    let topo: Vec<&str> = args[1].split(':').collect();
    // Per directed session of a CAIDA graph, the class of the route the receiver learns: 0
    // from a customer, 1 from a peer, 2 from a provider.
    let mut rel: HashMap<(usize, usize), usize> = HashMap::new();
    let (n, mut links, level): (usize, Vec<(usize, usize)>, Box<dyn Fn(usize) -> usize>) = match topo[0] {
        "fat" => {
            let k: usize = topo[1].parse().unwrap();
            let (n, links) = scenario::fat_tree(k);
            (n, links, Box::new(move |v| if v < k * k / 2 { 0 } else if v < k * k { 1 } else { 2 }))
        }
        "zoo" => {
            // Each link is listed once per direction; nodes are numbered in order of appearance.
            let mut names: Vec<String> = Vec::new();
            let mut id = |s: &str| names.iter().position(|x| x == s).unwrap_or_else(|| {
                names.push(s.to_string());
                names.len() - 1
            });
            let mut links: Vec<(usize, usize)> = std::fs::read_to_string(topo[1])
                .unwrap()
                .lines()
                .map(|l| {
                    let w: Vec<&str> = l.split_whitespace().collect();
                    let (a, b) = (id(w[0]), id(w[2]));
                    (a.min(b), a.max(b))
                })
                .filter(|(a, b)| a != b)
                .collect();
            links.sort_unstable();
            links.dedup();
            (names.len(), links, Box::new(|_| 0))
        }
        "rand" => {
            let (n, extra, seed): (usize, usize, u64) = (topo[1].parse().unwrap(), topo[2].parse().unwrap(), topo[3].parse().unwrap());
            (n, scenario::random_graph(n, extra, &mut Rng(seed | 1)), Box::new(|_| 0))
        }
        "caida" => {
            let (asn, size): (u32, usize) = (topo[2].parse().unwrap(), topo[3].parse().unwrap());
            let text = std::fs::read_to_string(topo[1]).unwrap();
            let mut adj: HashMap<u32, Vec<(u32, usize)>> = HashMap::new();
            for l in text.lines().filter(|l| !l.starts_with('#')) {
                let w: Vec<&str> = l.split('|').collect();
                let (a, b): (u32, u32) = (w[0].parse().unwrap(), w[1].parse().unwrap());
                let peer = w[2] == "0";
                adj.entry(a).or_default().push((b, if peer { 1 } else { 0 }));
                adj.entry(b).or_default().push((a, if peer { 1 } else { 2 }));
            }
            // The ball: ASes in breadth-first order from `asn`, numbered in that order.
            let mut id: HashMap<u32, usize> = HashMap::from([(asn, 0)]);
            let mut order = vec![asn];
            let mut i = 0;
            while i < order.len() && order.len() < size {
                for &(b, _) in &adj[&order[i]] {
                    if order.len() < size && !id.contains_key(&b) {
                        id.insert(b, order.len());
                        order.push(b);
                    }
                }
                i += 1;
            }
            let mut links = Vec::new();
            for (&a, &u) in &id {
                for &(b, class) in &adj[&a] {
                    let Some(&v) = id.get(&b) else { continue };
                    rel.insert((v, u), class);
                    if u < v {
                        links.push((u, v));
                    }
                }
            }
            links.sort_unstable();
            (order.len(), links, Box::new(|_| 0))
        }
        t => panic!("unknown topology {t}"),
    };
    assert!(!vf || topo[0] == "fat", "vf needs the levels of a fat tree");
    assert!(!gr || topo[0] == "caida", "gr needs the relationships of a CAIDA graph");
    // Links ordered by breadth-first distance from router 0, so a prefix of them is the
    // neighborhood of the destination.
    let mut hops = vec![usize::MAX; n];
    hops[0] = 0;
    let mut queue = std::collections::VecDeque::from([0]);
    while let Some(v) = queue.pop_front() {
        for &(a, b) in &links {
            let w = if a == v { b } else if b == v { a } else { continue };
            if hops[w] == usize::MAX {
                hops[w] = hops[v] + 1;
                queue.push_back(w);
            }
        }
    }
    links.sort_by_key(|&(a, b)| hops[a].min(hops[b]));
    let bits = bits.min(links.len());
    // The topology beside the spec, for `baselines/graph.py`, which answers the queries on it
    // without the rank tables.
    let mut graph = format!("routers {n}\npolicy {}\nlevel", args[3]);
    for v in 0..n {
        graph += &format!(" {}", level(v));
    }
    for (i, &(a, b)) in links.iter().enumerate() {
        graph += &format!("\nlink {a} {b} {}", u8::from(i < bits));
    }
    std::fs::write(std::path::Path::new(&args[4]).with_extension("links"), graph + "\n").unwrap();
    // Rank `2 * len + tag`, capped at length `max`, so top is `2 * (max + 1)`. Under `gr`,
    // the ranks of `Gr`.
    let max = hops.iter().filter(|&&h| h != usize::MAX).max().unwrap() + 3;
    let ranks = Gr { len_max: max };
    let top = if gr { ranks.top() } else { 2 * (max + 1) };
    let table = |src: usize, dst: usize, down: bool, up: bool| -> Vec<usize> {
        if gr {
            return ranks.import(rel[&(src, dst)], false);
        }
        (0..=top)
            .map(|r| {
                let (len, tag) = (r / 2, r % 2 == 1);
                if r == top || len + 1 > max || (vf && up && tag) {
                    top
                } else {
                    2 * (len + 1) + usize::from(tag || (vf && down))
                }
            })
            .collect()
    };
    let mut origin = vec![top; n];
    origin[0] = 0;
    // Each link's two directions, failable when its index is below `bits`.
    let mut edges = Vec::new();
    for (i, &(a, b)) in links.iter().enumerate() {
        for (src, dst) in [(a, b), (b, a)] {
            let down = level(src) > level(dst);
            edges.push((src, dst, (i < bits).then_some(i as u32), table(src, dst, down, !down)));
        }
    }
    // Failure-free distances, from a synchronous simulation of the network without guards.
    let free = Spec { bits: 0, top, origin: origin.clone(), edges: edges.iter().map(|(src, dst, _, t)| Edge { src: *src, dst: *dst, cases: vec![(Cube::default(), t.clone())] }).collect() };
    let dist = scenario::sync_oracle(&free, 0, n * (top + 1)).unwrap();
    let queries: Vec<spec::Query> = (0..n)
        .flat_map(|v| {
            let longer = if gr { (dist[v] + 1..top).collect() } else { (dist[v] / 2 + 1..=max).flat_map(|l| [2 * l, 2 * l + 1]).collect() };
            [
                spec::Query::one(format!("reach:{v}"), spec::Atom { v, bad: vec![top], attr: Vec::new() }),
                spec::Query::one(format!("len:{v}"), spec::Atom { v, bad: longer, attr: Vec::new() }),
            ]
        })
        .collect();
    let out = if bits <= 64 {
        let guard = |i: Option<u32>| i.map_or(Cube::default(), Cube::set);
        let spec = Spec { bits: bits as u32, top, origin, edges: edges.into_iter().map(|(src, dst, i, t)| Edge { src, dst, cases: vec![(guard(i), t)] }).collect() };
        let mut out = spec.text(&Query::default());
        for q in &queries {
            let a = q.atom().unwrap();
            let bad: Vec<String> = a.bad.iter().map(usize::to_string).collect();
            out += &format!("query {} {} {}\n", q.name, a.v, bad.join(" "));
        }
        out
    } else {
        let edges = edges
            .into_iter()
            .map(|(src, dst, i, table)| spec::Edge { src, dst, cases: vec![spec::Case::new(vec![spec::Term { env: i.map(|i| (i, true)).into_iter().collect(), ..spec::Term::default() }], &table, &vec![Vec::new(); table.len()], top)] })
            .collect();
        let spec = spec::Spec { bits: bits as u32, attrs: 0, top, inject: vec![Vec::new(); n], origin, fail: (0..bits as u32).collect(), groups: 1, group: vec![0; top + 1], order: (0..bits as u32).collect(), assume: Vec::new(), preds: Vec::new(), sels: Vec::new(), edges };
        spec.text(&queries)
    };
    std::fs::write(&args[4], out).unwrap();
    println!("topology={} routers={n} links={} bits={bits} top={top}", args[1], links.len());
}
