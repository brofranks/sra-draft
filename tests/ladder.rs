//! Ground lookup and leaf scans against the binary input, including misses.
use sra::context::Context;
use sra::rel::Rel;
use sra::row::Row;
use std::collections::BTreeMap;

#[test]
fn ground_layouts_preserve_extreme_keys_and_repeated_children() {
    let keys = (0..80)
        .map(|i| i * 5)
        .chain([1 << 31, u32::MAX - 1, u32::MAX]);
    let input: BTreeMap<u32, Vec<u32>> = keys
        .enumerate()
        .map(|(i, k)| {
            (
                k,
                if i % 4 == 0 {
                    vec![0, 3, 4, 8, u32::MAX]
                } else {
                    vec![i as u32]
                },
            )
        })
        .collect();
    let probes: Vec<u32> = input
        .keys()
        .copied()
        .chain([1, 4, 11, 399, 1 << 30, u32::MAX - 2])
        .collect();
    let n = input.values().map(Vec::len).sum();
    for (keyed, leaves) in [(true, false), (false, true), (true, true)] {
        let mut cx = Context::default();
        let sort = cx.sorts().bv(32);
        let col = cx.bind("sparse", sort.scalar());
        let row = Row::new(&cx, sort, [col].into(), 0);
        let mut rel = Rel::new(&cx, &row, &row);
        rel.insert_rows(
            input
                .iter()
                .flat_map(|(&k, zs)| zs.iter().map(move |&z| (k, z))),
        );
        let root = rel.root().residual();
        let (id, h) = root.physical();
        let table = root.algebra().as_packed().unwrap();
        root.view(false)
            .prepare(id, &table.view(false), n, keyed, leaves);
        table.view(false).prepare_hash(h.partition, h.hole, n);
        for held in [false, true] {
            let idx = root.view(held);
            let p = table.view(held);
            for &k in &probes {
                let class = p.seek::<false, false>(h.partition, k, h.hole);
                assert_eq!(p.seek::<false, true>(h.partition, k, h.hole), class);
                assert_eq!(p.seek::<true, false>(h.partition, k, h.hole), class);
                let mut got = Vec::new();
                if keyed && leaves {
                    idx.leaf::<true>(id, k, |z| got.push(z));
                } else {
                    let child = if keyed {
                        idx.keyed(id, k)
                    } else {
                        (class != h.hole).then(|| idx.child(id, class))
                    };
                    if let Some((cid, head)) = child {
                        if leaves {
                            idx.leaf::<false>(cid, k, |z| got.push(z));
                        } else {
                            let mut runs = Vec::new();
                            p.runs(head.partition, head.hole, &mut runs);
                            for (lo, hi, _) in runs {
                                got.extend((lo..hi).map(|z| z as u32));
                            }
                        }
                    }
                }
                assert_eq!(
                    got.as_slice(),
                    input.get(&k).map(Vec::as_slice).unwrap_or(&[])
                );
            }
        }
    }
}
