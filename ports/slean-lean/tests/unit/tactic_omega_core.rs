//! Unit tests of `slean_lean::tactic::elab::tactic::omega::core`.

use lean_obj::{Int, LArray, Obj, Value};
use lean_types::List;
use lean_types::lean::elab::tactic::omega::core::{Problem, ProblemApi};
use lean_types::prelude::*;
use slean_lean::tactic::elab::tactic::omega::core::{add_equality, add_inequality, fresh_problem};
use slean_rt::containers::hash_map::raw;

/// spec 002 FR34: an elimination fills a problem's constraints and equalities one by one, and each goes into the
/// table that is there. (Copied for each, the tables cost more than the elimination: 6 s where stock Lean needs 1.)
#[test]
fn constraints_go_into_the_problems_own_tables() {
    slean_lean::tactic::init_ports();
    let mut p = fresh_problem(LArray::new(), List::nil());
    let tables = |p: &Problem| {
        [p.constraints().as_obj(), p.equalities().as_obj()]
            .map(|m| (raw::num_buckets(m), raw::bucket_array(m).as_obj().addr()))
    };
    let mut kept = 0;
    let mut before = [(0, 0); 2];
    for i in 0..400i64 {
        let coeffs = List::from_vec(vec![Int::from_i64(1), Int::from_i64(i + 2)]);
        let proof = Some(Obj::boxed(0));
        p = if i % 2 == 0 {
            add_equality(p, Int::from_i64(-i), coeffs, proof)
        } else {
            add_inequality(p, Int::from_i64(-i), coeffs, proof)
        };
        for (now, was) in tables(&p).into_iter().zip(&mut before) {
            // (the first of each is the shared empty table; a table that grew is another)
            if now.0 == was.0 && i > 1 {
                assert_eq!(now.1, was.1, "constraint {i}: a table was copied");
                kept += 1;
            }
            *was = now;
        }
    }
    assert_eq!(raw::size(p.constraints().as_obj()), 400);
    assert_eq!(raw::size(p.equalities().as_obj()), 200);
    // 16 buckets become 1,024 and 512, so the tables grew 6 and 5 times.
    assert_eq!(kept, 2 * 398 - 11);
}
