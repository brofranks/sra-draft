//! Small-domain agreement between the table engine, the brute-force oracle, and the synchronous
//! oracle on generated scenarios.

use hybrid_search::scenario::{self, Env, Gr, Query, Rng, Spec};

fn agree(spec: &Spec, query: &Query) -> bool {
    let brute = scenario::brute_oracle(spec, query);
    if spec.increasing() {
        assert_eq!(scenario::increasing_oracle(spec, query).is_some(), brute.is_some());
    }
    let (network, factors) = spec.to_table(query);
    let result = network.solve(&factors);
    assert_eq!(result.witness.is_some(), brute.is_some());
    if let Some(w) = &result.witness {
        assert!(network.check(&factors, w));
        assert!(spec.stable(w.environment as u64, &w.routes) && query.holds(&w.routes));
    }
    for env in [Env::Enumerated, Env::Bits] {
        let (found, _) = spec.problem(query, env).solve();
        assert_eq!(found.is_some(), brute.is_some(), "{env:?}");
        if let Some(a) = found {
            let (x, routes) = spec.decode(env, &a);
            assert!(query.admits(spec.bits, x) && spec.stable(x, &routes) && query.holds(&routes));
        }
    }
    // The query-free root domains contain every admitted stable state, so a query whose bad
    // ranks they exclude is unsatisfiable (the classification of `pilot`'s `bits-all`).
    let free = Query { rels: Vec::new(), budget: query.budget };
    let root = spec.problem(&free, Env::Bits).root();
    for env in query.envs(spec.bits) {
        let r = spec.top + 1;
        for code in 0..r.pow(spec.origin.len() as u32) {
            let state: Vec<_> = (0..spec.origin.len()).map(|v| code / r.pow(v as u32) % r).collect();
            if spec.stable(env, &state) {
                let root = root.as_ref().expect("root propagation refuted a stable state");
                assert!(state.iter().enumerate().all(|(v, &x)| root[spec.bits as usize + v][x]));
            }
        }
    }
    brute.is_some()
}

#[test]
fn hop_count_under_failures() {
    let mut sat = 0;
    for seed in 1..20 {
        let mut rng = Rng(seed);
        let links = scenario::random_graph(5, 2, &mut rng);
        let spec = scenario::hop_count(5, &links, links.len(), 5);
        for budget in 0..3 {
            let query = Query { rels: vec![(vec![4], vec![vec![5]])], budget: Some(budget) };
            sat += agree(&spec, &query) as usize;
        }
    }
    assert!(sat > 0 && sat < 57);
}

#[test]
fn gao_rexford_no_transit() {
    let gr = Gr { len_max: 3 };
    let mut leaks = 0;
    for seed in 1..12 {
        for leak in [false, true] {
            let (spec, query, _) = scenario::gao_rexford(3, 2, &gr, leak, &mut Rng(seed));
            assert_eq!(spec.increasing(), !leak);
            let sat = agree(&spec, &query);
            assert!(leak || !sat, "a policy-conforming AS never transits");
            leaks += sat as usize;
        }
    }
    assert!(leaks > 0);
}

#[test]
fn ring_gadgets() {
    // DISAGREE: node 0 takes its preferred route in the stable state where node 1 does not.
    assert!(agree(&scenario::ring_gadget(2), &Query { rels: vec![(vec![0], vec![vec![0]])], budget: None }));
    // BAD GADGET needs some import disabled; with all three on there is no stable state.
    let all_on = Query { rels: vec![], budget: Some(0) };
    assert!(!agree(&scenario::ring_gadget(3), &all_on));
    assert!(agree(&scenario::ring_gadget(3), &Query { rels: vec![], budget: Some(1) }));
}
