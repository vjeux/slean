//! The flat checker against the reference model: hand-written cases for each point of Lean's
//! semantics, then randomized differential runs.

use super::model::{self, Action, Case, Clause};
use super::random::random_case;
use super::{Unsupported, check};
use crate::rng::Rng;

/// Both verdicts, asserted equal; the flat one is `Err` when the case does not encode.
fn verdict(case: &Case) -> Result<bool, Unsupported> {
    let expected = model::check(case);
    let p = case.encode()?;
    let got = check(&p).valid;
    assert_eq!(
        got, expected,
        "flat checker disagrees with the model on {case:#?}"
    );
    Ok(got)
}

fn valid(case: &Case) -> bool {
    verdict(case).expect("encodable")
}

fn x(a: u128) -> (u128, bool) {
    (a, true)
}

fn nx(a: u128) -> (u128, bool) {
    (a, false)
}

fn cnf(cs: &[&[(u128, bool)]]) -> Vec<Clause> {
    cs.iter().map(|c| c.to_vec()).collect()
}

fn rup(clause: &[i128], hints: &[u128]) -> Action {
    Action::AddRup {
        id: 0,
        clause: clause.to_vec(),
        hints: hints.to_vec(),
    }
}

fn empty(hints: &[u128]) -> Action {
    Action::AddEmpty {
        id: 0,
        hints: hints.to_vec(),
    }
}

fn del(ids: &[u128]) -> Action {
    Action::Del { ids: ids.to_vec() }
}

fn rat(clause: &[i128], pivot: (u128, bool), hints: &[u128], groups: &[(u128, &[u128])]) -> Action {
    Action::AddRat {
        id: 0,
        clause: clause.to_vec(),
        pivot,
        hints: hints.to_vec(),
        rat_hints: groups.iter().map(|(i, h)| (*i, h.to_vec())).collect(),
    }
}

fn case(cnf: Vec<Clause>, proof: Vec<Action>) -> Case {
    Case { cnf, proof }
}

#[test]
fn lrat_unit_conflict_refutes() {
    assert!(valid(&case(
        cnf(&[&[x(0)], &[nx(0)]]),
        vec![empty(&[1, 2])]
    )));
    // A hint list that never reaches a conflict.
    assert!(!valid(&case(cnf(&[&[x(0)], &[nx(0)]]), vec![empty(&[1])])));
    // An input empty clause is a conflict by itself.
    assert!(valid(&case(cnf(&[&[x(0)], &[]]), vec![empty(&[2])])));
}

#[test]
fn lrat_needs_an_empty_clause_step() {
    // Every step valid, but no empty clause: invalid.
    assert!(!valid(&case(
        cnf(&[&[x(0), x(1)], &[nx(1)]]),
        vec![rup(&[1], &[1, 2])]
    )));
    assert!(!valid(&case(cnf(&[&[x(0)]]), vec![])));
}

#[test]
fn lrat_steps_after_the_empty_clause_are_not_read() {
    assert!(valid(&case(
        cnf(&[&[x(0)], &[nx(0)]]),
        vec![empty(&[1, 2]), rup(&[5], &[77]), del(&[1])]
    )));
}

#[test]
fn lrat_step_ids_are_ignored_and_clauses_numbered_by_position() {
    // The added clause is clause 3 whatever the step says.
    let added = Action::AddRup {
        id: 999,
        clause: vec![1],
        hints: vec![1, 2],
    };
    let f = cnf(&[&[x(0), x(1)], &[nx(1)], &[nx(0)]]);
    assert!(valid(&case(f.clone(), vec![added.clone(), empty(&[4, 3])])));
    assert!(!valid(&case(f, vec![added, empty(&[999, 3])])));
}

/// spec 028 FR1: id 0 names clause 1 (`idx - 1` on natural numbers).
#[test]
fn lrat_id_zero_names_clause_one() {
    assert!(valid(&case(
        cnf(&[&[x(0)], &[nx(0)]]),
        vec![empty(&[0, 2])]
    )));
    // Deleting id 0 deletes clause 1.
    assert!(!valid(&case(
        cnf(&[&[x(0)], &[nx(0)]]),
        vec![del(&[0]), empty(&[1, 2])]
    )));
}

#[test]
fn lrat_deletions() {
    let f = cnf(&[&[x(0)], &[nx(0)]]);
    // A deleted hint fails the step.
    assert!(!valid(&case(f.clone(), vec![del(&[2]), empty(&[1, 2])])));
    // Ids naming no clause (yet), and repeated deletions, do nothing.
    assert!(valid(&case(
        f.clone(),
        vec![del(&[3, 9, 1 << 70]), empty(&[1, 2])]
    )));
    // A deletion before a clause exists does not delete it later.
    assert!(valid(&case(
        f.clone(),
        vec![del(&[3]), rup(&[-1], &[2]), empty(&[1, 3])]
    )));
    // Deleting a hint after its step is fine.
    assert!(valid(&case(
        cnf(&[&[x(0), x(1)], &[nx(1)], &[nx(0)]]),
        vec![rup(&[1], &[1, 2]), del(&[1, 2, 1]), empty(&[4, 3])]
    )));
}

#[test]
fn lrat_hints_beyond_the_clauses_fail() {
    let f = cnf(&[&[x(0)], &[nx(0)]]);
    for big in [
        3,
        4,
        u32::MAX as u128,
        u32::MAX as u128 + 1,
        1 << 64,
        1 << 100,
    ] {
        assert!(!valid(&case(f.clone(), vec![empty(&[1, big, 2])])));
    }
    // A step's own clause is not one of its hints.
    assert!(!valid(&case(f, vec![rup(&[1], &[3]), empty(&[3, 2])])));
}

#[test]
fn lrat_tautologies_pass_rup() {
    // A clause with a literal in both polarities passes whatever its hints.
    assert!(valid(&case(
        cnf(&[&[x(0)], &[nx(0)]]),
        vec![rup(&[2, 1, -2], &[42]), empty(&[1, 2])]
    )));
    // Zeros in a step's clause are dropped.
    assert!(valid(&case(
        cnf(&[&[x(0)], &[nx(0)]]),
        vec![rup(&[0, 1, 0], &[1]), empty(&[3, 2])]
    )));
}

/// spec 028 FR1: unit propagation reads a hint clause's literals in order.
#[test]
fn lrat_unit_propagation_reads_literals_in_order() {
    // RUP of ¬x0 assigns x0 true; then the hint clause [x0, ¬x0] makes x0 the unit (true) and
    // fails at ¬x0 (a false literal of the unit's atom), while [¬x0, x0] passes ¬x0 before any
    // unit and takes the true x0 as its unit.
    let proof = vec![rup(&[-1], &[1, 2]), empty(&[3, 4])];
    assert!(!valid(&case(
        cnf(&[&[x(0), nx(0)], &[nx(0)], &[x(0)]]),
        proof.clone()
    )));
    assert!(valid(&case(
        cnf(&[&[nx(0), x(0)], &[nx(0)], &[x(0)]]),
        proof
    )));
}

#[test]
fn lrat_unit_propagation_cases() {
    // A satisfied literal with everything else false counts as the unit.
    let f = cnf(&[&[x(0), x(1)], &[nx(1)], &[nx(0)]]);
    // RUP of ¬x0 (x0 true): hint 2 makes x1 false, hint 1 then has the true x0 as its unit and x1
    // false, and hint 3 conflicts. Without hint 3 the step fails.
    assert!(valid(&case(
        f.clone(),
        vec![rup(&[-1], &[2, 1, 3]), empty(&[2, 3, 1])]
    )));
    assert!(!valid(&case(
        f.clone(),
        vec![rup(&[-1], &[2, 1]), empty(&[2, 3, 1])]
    )));
    // Two units of the same atom do not conflict.
    assert!(!valid(&case(
        f.clone(),
        vec![rup(&[-1], &[2, 1, 3]), empty(&[3, 4])]
    )));
    // Two unassigned literals: not unit, the step fails.
    assert!(!valid(&case(f.clone(), vec![rup(&[], &[1, 2, 3])])));
    assert!(!valid(&case(f.clone(), vec![empty(&[1, 2, 3])])));
    // The same order with the unit first works.
    assert!(valid(&case(f, vec![empty(&[2, 1, 3])])));
    // A repeated unassigned literal is one unit.
    let f = cnf(&[&[x(0), x(0)], &[nx(0)]]);
    assert!(valid(&case(f, vec![empty(&[1, 2])])));
    // A true literal and an unassigned one: not unit.
    let f = cnf(&[&[x(0), x(1)], &[nx(1)], &[nx(0)]]);
    assert!(!valid(&case(f, vec![rup(&[-1], &[1, 3]), empty(&[3, 4])])));
}

#[test]
fn lrat_rat_steps() {
    // A blocked clause on a fresh atom passes without hints.
    let f = cnf(&[&[x(0)], &[nx(0)]]);
    assert!(valid(&case(
        f.clone(),
        vec![rat(&[3, 1], (3, true), &[], &[]), empty(&[1, 2])]
    )));
    // The pivot must be among the clause's literals (pivot ids are atom + 1).
    assert!(!valid(&case(
        f.clone(),
        vec![rat(&[3, 1], (2, true), &[], &[]), empty(&[1, 2])]
    )));
    assert!(!valid(&case(
        f.clone(),
        vec![rat(&[3, 1], (3, false), &[], &[]), empty(&[1, 2])]
    )));
    // Pivot 0 reads as atom 0, like pivot 1.
    assert!(valid(&case(
        cnf(&[&[x(1)], &[nx(1)]]),
        vec![rat(&[1], (0, true), &[], &[]), empty(&[1, 2])]
    )));
    // A pivot beyond the buffer's atoms is in no clause.
    assert!(!valid(&case(
        f.clone(),
        vec![rat(&[3], (1 << 40, true), &[], &[]), empty(&[1, 2])]
    )));
    // A RUP conflict passes before any RAT check; a RUP failure fails.
    assert!(valid(&case(
        f.clone(),
        vec![rat(&[3], (3, true), &[1, 2], &[]), empty(&[1, 2])]
    )));
    assert!(!valid(&case(
        f.clone(),
        vec![rat(&[3], (3, true), &[9], &[]), empty(&[1, 2])]
    )));
    // A tautology passes.
    assert!(valid(&case(
        f,
        vec![rat(&[3, -3], (3, true), &[9], &[]), empty(&[1, 2])]
    )));
}

/// spec 028 FR1: RAT exhaustiveness by raw ids, groups from the RUP-extended assignment.
#[test]
fn lrat_rat_groups() {
    // Clause 1 holds ¬x2 (pivot x2 negated), so it must be named by a group.
    let f = cnf(&[&[nx(2), x(0)], &[x(0)], &[nx(0)]]);
    // Not named: fails.
    assert!(!valid(&case(
        f.clone(),
        vec![rat(&[3], (3, true), &[], &[]), empty(&[2, 3])]
    )));
    // Named, and the resolvent [x0] with x0 true... the group's clause is satisfied? Here the RUP
    // assignment is x2 false; extending with clause 1 without ¬x2 falsifies x0, and hint 2 ([x0])
    // is then false: a conflict, so the group passes.
    assert!(valid(&case(
        f.clone(),
        vec![rat(&[3], (3, true), &[], &[(1, &[2])]), empty(&[2, 3])]
    )));
    // A group whose hints do not conflict fails.
    assert!(!valid(&case(
        f.clone(),
        vec![rat(&[3], (3, true), &[], &[(1, &[])]), empty(&[2, 3])]
    )));
    // Group id 0 reads clause 1 but does not name it for the exhaustiveness check.
    assert!(!valid(&case(
        f.clone(),
        vec![rat(&[3], (3, true), &[], &[(0, &[2])]), empty(&[2, 3])]
    )));
    // A group naming a missing clause fails, even when no clause needs it.
    assert!(!valid(&case(
        cnf(&[&[x(0)], &[nx(0)]]),
        vec![rat(&[3], (3, true), &[], &[(7, &[])]), empty(&[1, 2])]
    )));
    // A group whose clause is satisfied by the assignment passes without hints: the RUP clause
    // [x2, ¬x0] falsifies x0 (x0 false), so clause 1's literal ¬x0... is true.
    let g = cnf(&[&[nx(2), nx(0)], &[x(0)], &[nx(0)]]);
    assert!(valid(&case(
        g,
        vec![rat(&[3, 1], (3, true), &[], &[(1, &[])]), empty(&[2, 3])]
    )));
    // Deleted clauses need no group.
    assert!(valid(&case(
        f,
        vec![del(&[1]), rat(&[3], (3, true), &[], &[]), empty(&[2, 3])]
    )));
}

/// spec 028 FR1: numbers the buffer cannot hold are refused.
#[test]
fn lrat_numbers_beyond_the_buffer() {
    // An atom beyond 2^31 - 2 in a step's clause or the formula declines the flat encoding.
    let big = model::Case {
        cnf: cnf(&[&[x(0)], &[nx(0)]]),
        proof: vec![rup(&[1 << 31], &[1]), empty(&[1, 2])],
    };
    assert!(big.encode().is_err());
    let big = model::Case {
        cnf: cnf(&[&[x(1 << 31)], &[nx(0)]]),
        proof: vec![empty(&[1, 2])],
    };
    assert!(big.encode().is_err());
    // The largest atom is fine.
    let edge = model::Case {
        cnf: cnf(&[
            &[x(super::MAX_ATOM as u128)],
            &[nx(super::MAX_ATOM as u128)],
        ]),
        proof: vec![empty(&[1, 2])],
    };
    assert!(valid(&edge));
}

/// spec 028 FR1: randomized differential run against the model: valid refutations, near misses
/// and malformed proofs.
#[test]
fn lrat_random_cases_match_the_model() {
    let mut rng = Rng::new(0x05ee_d1a7);
    let (mut yes, mut no, mut declined) = (0, 0, 0);
    for _ in 0..30_000 {
        let case = random_case(&mut rng);
        match verdict(&case) {
            Ok(true) => yes += 1,
            Ok(false) => no += 1,
            Err(_) => declined += 1,
        }
    }
    // Both verdicts are well represented, and few cases fall back.
    eprintln!("random cases: valid {yes}, invalid {no}, declined {declined}");
    assert!(yes > 5_000 && no > 5_000, "valid {yes}, invalid {no}");
    assert!(declined < 3_000, "declined {declined}");
}
