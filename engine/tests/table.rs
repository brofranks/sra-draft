//! Independent finite ground truth for joint stable assignments and queries.

use hybrid_search::table::{Edge, Factor, Network, Witness};

// Enumerate full assignments and evaluate the original selection equations.
// No search, factor compilation, propagation, or witness-checker code is reused.
fn reference(net: &Network, query: &[Factor]) -> Vec<Witness> {
    let mut result = Vec::new();
    for environment in 0..net.origins[0].len() {
        for mut code in 0..net.routes.pow(net.origins.len() as u32) {
            let mut routes = Vec::new();
            for _ in &net.origins {
                routes.push(code % net.routes);
                code /= net.routes;
            }
            let mut stable = true;
            for (v, origin) in net.origins.iter().enumerate() {
                let mut candidates = vec![origin[environment]];
                for edge in &net.edges {
                    if edge.dst == v {
                        candidates.push(edge.transfer[environment][routes[edge.src]]);
                    }
                }
                candidates.sort_unstable();
                stable &= routes[v] == candidates[0];
            }
            let values: Vec<_> = std::iter::once(environment)
                .chain(routes.iter().copied())
                .collect();
            let admitted = query.iter().all(|factor| {
                let row: Vec<_> = factor.vars.iter().map(|&i| values[i]).collect();
                factor.rows.contains(&row)
            });
            if stable && admitted {
                result.push(Witness {
                    environment,
                    routes,
                });
            }
        }
    }
    result
}

fn compare(net: &Network, query: &[Factor]) -> Vec<Witness> {
    let expected = reference(net, query);
    let actual = net.solve(query);
    assert_eq!(
        actual.witness.is_some(),
        !expected.is_empty(),
        "{net:?}, {query:?}"
    );
    if let Some(witness) = actual.witness {
        assert!(expected.contains(&witness));
        assert!(net.check(query, &witness));
    }
    // Check both accepting and rejecting behavior independently for every tuple.
    for environment in 0..net.origins[0].len() {
        for mut code in 0..net.routes.pow(net.origins.len() as u32) {
            let mut routes = Vec::new();
            for _ in &net.origins {
                routes.push(code % net.routes);
                code /= net.routes;
            }
            let witness = Witness {
                environment,
                routes,
            };
            assert_eq!(net.check(query, &witness), expected.contains(&witness));
        }
    }
    expected
}

fn route_query(v: usize, values: &[usize]) -> Factor {
    Factor {
        vars: vec![v + 1],
        rows: values.iter().map(|&r| vec![r]).collect(),
    }
}

fn cycle() -> Network {
    Network {
        routes: 3,
        origins: vec![vec![2], vec![2]],
        edges: vec![
            Edge {
                src: 0,
                dst: 1,
                transfer: vec![vec![0, 1, 2]],
            },
            Edge {
                src: 1,
                dst: 0,
                transfer: vec![vec![0, 1, 2]],
            },
        ],
    }
}

#[test]
fn exhaustive_two_router_tables_match_ground_truth() {
    // 4 origin vectors * 4 transfers per edge = 64 networks. Each is checked
    // unrestricted and under all 16 subsets of the four complete route tuples.
    for origins in 0..4 {
        for a in 0..4 {
            for b in 0..4 {
                let net = Network {
                    routes: 2,
                    origins: vec![vec![origins & 1], vec![origins >> 1]],
                    edges: vec![
                        Edge {
                            src: 0,
                            dst: 1,
                            transfer: vec![vec![a & 1, a >> 1]],
                        },
                        Edge {
                            src: 1,
                            dst: 0,
                            transfer: vec![vec![b & 1, b >> 1]],
                        },
                    ],
                };
                compare(&net, &[]);
                for mask in 0..16 {
                    let query = Factor {
                        vars: vec![1, 2],
                        rows: (0..4)
                            .filter(|i| mask & (1 << i) != 0)
                            .map(|i| vec![i & 1, i >> 1])
                            .collect(),
                    };
                    compare(&net, &[query]);
                }
            }
        }
    }
}

#[test]
fn support_and_competitor_obligations_share_one_environment() {
    let net = Network {
        routes: 3,
        origins: vec![vec![0, 0], vec![0, 0], vec![2, 2]],
        edges: vec![
            Edge {
                src: 0,
                dst: 2,
                transfer: vec![vec![1, 1, 1], vec![2, 2, 2]],
            },
            Edge {
                src: 1,
                dst: 2,
                transfer: vec![vec![0, 0, 0], vec![2, 2, 2]],
            },
        ],
    };
    assert!(compare(&net, &[route_query(2, &[1])]).is_empty());
    assert_eq!(compare(&net, &[]).len(), 2);
    // The query itself can correlate environment and route variables.
    let query = Factor {
        vars: vec![0, 3],
        rows: vec![vec![0, 2], vec![1, 0]],
    };
    assert!(compare(&net, &[query]).is_empty());
}

#[test]
fn arc_consistency_does_not_accept_an_inconsistent_cycle() {
    let mut net = cycle();
    net.edges[1].transfer[0] = vec![1, 0, 2];
    let query = [route_query(0, &[0, 1])];
    assert!(compare(&net, &query).is_empty());
    assert!(net.solve(&query).stats.value_branches > 0);
}

#[test]
fn all_stable_assignments_include_self_supported_cycles() {
    let net = cycle();
    assert_eq!(compare(&net, &[]).len(), 3);
    for r in 0..3 {
        let expected = compare(&net, &[route_query(0, &[r])]);
        assert_eq!(
            expected,
            vec![Witness {
                environment: 0,
                routes: vec![r, r]
            }]
        );
    }
}

#[test]
fn self_loop_endpoints_are_the_same_variable() {
    let net = Network {
        routes: 3,
        origins: vec![vec![2]],
        edges: vec![Edge {
            src: 0,
            dst: 0,
            transfer: vec![vec![1, 0, 2]],
        }],
    };
    assert!(compare(&net, &[route_query(0, &[0, 1])]).is_empty());
    assert_eq!(
        compare(&net, &[]),
        vec![Witness {
            environment: 0,
            routes: vec![2]
        }]
    );
}

#[test]
fn disconnected_router_must_also_have_a_stable_value() {
    let net = Network {
        routes: 2,
        origins: vec![vec![0], vec![1]],
        edges: vec![Edge {
            src: 1,
            dst: 1,
            transfer: vec![vec![1, 0]],
        }],
    };
    assert!(compare(&net, &[route_query(0, &[0])]).is_empty());
}

#[test]
fn ties_parallel_edges_and_no_route_preserve_selected_values() {
    let net = Network {
        routes: 2,
        origins: vec![vec![0, 1], vec![0, 1]],
        edges: vec![
            Edge {
                src: 0,
                dst: 1,
                transfer: vec![vec![0, 1], vec![0, 1]],
            },
            Edge {
                src: 0,
                dst: 1,
                transfer: vec![vec![0, 1], vec![0, 1]],
            },
        ],
    };
    assert_eq!(
        compare(&net, &[]),
        vec![
            Witness {
                environment: 0,
                routes: vec![0, 0]
            },
            Witness {
                environment: 1,
                routes: vec![1, 1]
            },
        ]
    );
}

#[test]
fn empty_scope_distinguishes_truth_from_falsehood() {
    let net = cycle();
    assert_eq!(
        compare(
            &net,
            &[Factor {
                vars: vec![],
                rows: vec![vec![]]
            }]
        )
        .len(),
        3
    );
    assert!(
        compare(
            &net,
            &[Factor {
                vars: vec![],
                rows: vec![]
            }]
        )
        .is_empty()
    );
}

#[test]
fn malformed_queries_are_rejected_at_both_public_boundaries() {
    let net = cycle();
    let witness = Witness {
        environment: 0,
        routes: vec![0, 0],
    };
    for query in [
        Factor {
            vars: vec![1, 1],
            rows: vec![vec![0, 0]],
        },
        Factor {
            vars: vec![3],
            rows: vec![vec![0]],
        },
        Factor {
            vars: vec![1],
            rows: vec![vec![]],
        },
        Factor {
            vars: vec![1],
            rows: vec![vec![3]],
        },
        Factor {
            vars: vec![0],
            rows: vec![vec![1]],
        },
    ] {
        assert!(std::panic::catch_unwind(|| net.solve(std::slice::from_ref(&query))).is_err());
        assert!(
            std::panic::catch_unwind(|| net.check(std::slice::from_ref(&query), &witness)).is_err()
        );
    }
}

#[test]
fn invalid_witnesses_are_rejected_without_panicking() {
    let net = cycle();
    for witness in [
        Witness {
            environment: 1,
            routes: vec![0, 0],
        },
        Witness {
            environment: 0,
            routes: vec![],
        },
        Witness {
            environment: 0,
            routes: vec![0, 0, 0],
        },
        Witness {
            environment: 0,
            routes: vec![0, 3],
        },
        Witness {
            environment: 0,
            routes: vec![0, 1],
        },
    ] {
        assert!(!net.check(&[], &witness));
    }
}
