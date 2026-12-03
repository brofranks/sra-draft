//! Writes a fat-tree fault-tolerance spec with one named query per router and property, for the
//! all-queries engines of `pilot`: in the explicit format of `scenario::Spec::parse` when at most
//! 64 links can fail, else in the symbolic format of `sym::Spec::parse`.
//!
//! Usage: `gen <k> <bits> <sp|vf> <out>`. Routers route to edge switch 0 by hop count; the
//! `bits` links nearest the destination fail when their bit is clear (`bits` above the link
//! count makes every link failable). Under `vf`, routes carry a
//! down tag added when sent from a core to an aggregation switch or from an aggregation to an
//! edge switch, and a switch drops tagged routes arriving from below, so every path is
//! valley-free (Timepiece's ValleyFreedom policy). Queries per router `v`: `reach:v` (no route)
//! and `len:v` (a route longer than the failure-free distance).

use hybrid_search::scenario::{self, Cube, Edge, Query, Spec};
use hybrid_search::sym;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (k, bits): (usize, usize) = (args[1].parse().unwrap(), args[2].parse().unwrap());
    let vf = args[3] == "vf";
    let (n, links) = scenario::fat_tree(k);
    let bits = bits.min(links.len());
    // Rank `2 * len + tag`, capped at length `max`, so top is `2 * (max + 1)`.
    let max = 7;
    let top = 2 * (max + 1);
    let level = |v: usize| if v < k * k / 2 { 0 } else if v < k * k { 1 } else { 2 };
    let table = |down: bool, up: bool| -> Vec<usize> {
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
            edges.push((src, dst, (i < bits).then_some(i as u32), table(down, !down)));
        }
    }
    // Failure-free distances, from a synchronous simulation of the network without guards.
    let free = Spec { bits: 0, top, origin: origin.clone(), edges: edges.iter().map(|(src, dst, _, t)| Edge { src: *src, dst: *dst, cases: vec![(Cube::default(), t.clone())] }).collect() };
    let dist = scenario::sync_oracle(&free, 0, n * (top + 1)).unwrap();
    let queries: Vec<sym::Query> = (0..n)
        .flat_map(|v| {
            let longer = (dist[v] / 2 + 1..=max).flat_map(|l| [2 * l, 2 * l + 1]).collect();
            [
                sym::Query { name: format!("reach:{v}"), v, bad: vec![top], attr: Vec::new() },
                sym::Query { name: format!("len:{v}"), v, bad: longer, attr: Vec::new() },
            ]
        })
        .collect();
    let out = if bits <= 64 {
        let guard = |i: Option<u32>| i.map_or(Cube::default(), Cube::set);
        let spec = Spec { bits: bits as u32, top, origin, edges: edges.into_iter().map(|(src, dst, i, t)| Edge { src, dst, cases: vec![(guard(i), t)] }).collect() };
        let mut out = spec.text(&Query::default());
        for q in &queries {
            let bad: Vec<String> = q.bad.iter().map(usize::to_string).collect();
            out += &format!("query {} {} {}\n", q.name, q.v, bad.join(" "));
        }
        out
    } else {
        let edges = edges
            .into_iter()
            .map(|(src, dst, i, table)| sym::Edge { src, dst, cases: vec![sym::Case { env: i.map(|i| (i, true)).into_iter().collect(), attr: Vec::new(), write: vec![Vec::new(); table.len()], table }] })
            .collect();
        let spec = sym::Spec { bits: bits as u32, attrs: 0, top, inject: vec![Vec::new(); n], origin, fail: (0..bits as u32).collect(), order: (0..bits as u32).collect(), edges };
        spec.text(&queries)
    };
    std::fs::write(&args[4], out).unwrap();
    println!("k={k} routers={n} links={} bits={bits} top={top}", links.len());
}
