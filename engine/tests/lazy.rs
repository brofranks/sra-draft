//! Whole and first-answer searches over the same admitted environments.

use hybrid_search::bdd::FALSE;
use hybrid_search::retained::{Goals, Method};
use hybrid_search::spec::Spec;

/// A failed choice can coexist with a satisfying sibling in the same environment.
#[test]
fn absence_needs_the_whole_frontier() {
    let (spec, queries) = Spec::parse(include_str!("../../specs/suite/relay.spec"));
    let mut g = Goals::new(&spec, None);
    for q in &queries {
        let all = g.whole(q);
        let members: Vec<_> =
            (0..1u32 << spec.bits).map(|mask| g.bdd.eval(all, |l| mask >> l & 1 == 1)).collect();
        for method in [Method::Lazy, Method::Cubes] {
            let (region, witness, _) = g.project(q, method, true);
            assert_eq!(region != FALSE, members.contains(&true), "{}", q.name);
            assert_eq!(witness.is_some(), region != FALSE, "{}", q.name);
            if let Some((env, state)) = witness {
                let mask = env.iter().enumerate().fold(0, |m, (i, &up)| m | (usize::from(up) << i));
                assert!(members[mask], "{}", q.name);
                if q.no {
                    assert!(state.is_empty());
                } else {
                    assert!(spec.stable(&env, &state) && q.holds(&state, spec.top));
                }
            }
            let (region, _, _) = g.project(q, method, false);
            for (mask, &want) in members.iter().enumerate() {
                assert_eq!(g.bdd.eval(region, |l| mask >> l & 1 == 1), want, "{}", q.name);
            }
        }
    }
}
