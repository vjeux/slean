//! The flat checker against the reference model: hand-written cases for each point of Lean's
//! semantics, then randomized differential runs.

use super::model::{self, Action, Case, Clause};
use super::random::{over_others_atoms, random_case, tiny_steps};
use super::{Checker, check};
use slean_base::random::Random;

/// Both verdicts, asserted equal.
fn valid(case: &Case) -> bool {
    let expected = model::check(case);
    let p = case.encode().expect("a small problem");
    let got = check(p).expect("a small problem").valid;
    assert_eq!(
        got, expected,
        "flat checker disagrees with the model on {case:#?}"
    );
    // The same, a step at a time.
    let mut c = Checker::new(case.encode_formula().expect("a small problem"));
    let mut got = None;
    for step in &case.proof {
        step.encode(c.problem()).expect("a small problem");
        got = c.steps().expect("a small problem").map(|v| v.valid);
        if got.is_some() {
            break;
        }
    }
    assert_eq!(got.unwrap_or(false), expected, "step by step: {case:#?}");
    expected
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
    // What a group assigns is gone for the next: [¬p, a], [¬p, ¬a], [a] has a solution, so [p] can't be added. The first
    // group falsifies a (a conflict with [a]); the second clause's ¬a would then be true, and the group pass without hints.
    let solvable = cnf(&[&[nx(0), x(1)], &[nx(0), nx(1)], &[x(1)]]);
    for groups in [&[(1, &[3][..]), (2, &[])][..], &[(2, &[]), (1, &[3])]] {
        let step = rat(&[1], (1, true), &[], groups);
        assert!(!valid(&case(
            solvable.clone(),
            vec![step, empty(&[4, 1, 2])]
        )));
    }
    // Deleted clauses need no group.
    assert!(valid(&case(
        f,
        vec![del(&[1]), rat(&[3], (3, true), &[], &[]), empty(&[2, 3])]
    )));
}

/// spec 028 FR1: numbers the buffer cannot hold are refused.
#[test]
fn lrat_atoms_of_any_size() {
    // Around where the buffer gives atoms other numbers, where its literals and Lean's boxed numbers
    // end, and past 64 bits.
    let edges = [24, 31, 32, 62, 63, 64, 100].map(|bits| 1u128 << bits);
    for a in edges.into_iter().flat_map(|e| [e - 2, e - 1, e, e + 1]) {
        let lit = a as i128 + 1;
        for b in [a, a + 1, 0] {
            // refuted when the two clauses are of one atom
            let formula = model::Case {
                cnf: cnf(&[&[x(a)], &[nx(b)]]),
                proof: vec![empty(&[1, 2])],
            };
            assert_eq!(valid(&formula), a == b, "{a} {b}");
            // the atom in the formula, in a RUP step and as a RAT step's pivot
            let steps = model::Case {
                cnf: cnf(&[&[x(b), x(7)], &[x(b), nx(7)], &[nx(b)]]),
                proof: vec![rup(&[lit], &[1, 2]), empty(&[3, 4])],
            };
            assert_eq!(valid(&steps), a == b, "{a} {b}");
            // the same with the other sign: ¬a follows from [¬b, y], [¬b, ¬y] and not from [b, y], [b, ¬y]
            for sign in [true, false] {
                let steps = model::Case {
                    cnf: cnf(&[&[(b, sign), x(7)], &[(b, sign), nx(7)], &[x(b)]]),
                    proof: vec![rup(&[-lit], &[1, 2]), empty(&[3, 4])],
                };
                let refuted = a == b && !sign;
                assert_eq!(valid(&steps), refuted, "{a} {b} {sign}");
            }
            // (added, without a hint for the clause holding its negation: right when there is none)
            let pivot = model::Case {
                cnf: cnf(&[&[nx(b), x(7)], &[x(9)], &[nx(9)]]),
                proof: vec![rat(&[lit, 3], (a + 1, true), &[], &[]), empty(&[2, 3])],
            };
            assert_eq!(valid(&pivot), a != b, "{a} {b}");
        }
    }
}

/// How many of `n` cases are valid, each made by `make` of random numbers of its own (those of `seed`). (In parts, each of which asks for
/// threads anew: where another test has them all just then, a part has one.)
fn valid_of(n: usize, seed: u64, make: impl Fn(&mut Random) -> Case + Sync) -> usize {
    const PART: usize = 1000;
    let is_valid = |i: usize| valid(&make(&mut Random::of_case(seed, i as u64)));
    let part = |from: usize| {
        let all = slean_base::concurrency::par_map(PART, |i| is_valid(from + i));
        all.into_iter().filter(|valid| *valid).count()
    };
    (0..n).step_by(PART).map(part).sum()
}

/// spec 028 FR1: randomized differential run against the model: valid refutations, near misses
/// and malformed proofs.
#[test]
fn lrat_random_cases_match_the_model() {
    let yes = valid_of(30_000, 0x05ee_d1a7, random_case);
    let no = 30_000 - yes;
    // Both verdicts are well represented.
    assert!(yes > 5_000 && no > 5_000, "valid {yes}, invalid {no}");
}

/// spec 028 FR1: tiny problems, on two or three atoms, whose proofs try every decision the checker makes: RAT steps with
/// all, some or too many groups, hints that conflict, propagate, are satisfied, have two units or are deleted. The last
/// clause is empty, and the last step needs only that one: a proof is valid if each of its other steps passes.
#[test]
fn lrat_tiny_steps_match_the_model() {
    let mut rng = Random::new(0x71c1_7e57);
    let (mut yes, mut no) = (0, 0);
    for _ in 0..150_000 {
        match valid(&tiny_steps(&mut rng)) {
            true => yes += 1,
            false => no += 1,
        }
    }
    eprintln!("tiny steps: {yes} pass, {no} don't");
    assert!(yes > 10_000 && no > 10_000, "valid {yes}, invalid {no}");
}

// ----- The LRAT formats.

use super::format::{Recorder, each, to_binary, to_text};
use super::random::{printable, random_proof_bytes};
use super::{Nat, Proof, Reject, Text, parse};

fn parsed(input: &[u8]) -> Result<String, Reject> {
    let mut r = Recorder::default();
    parse(input, &mut r)?;
    Ok(r.0)
}

fn ok(s: &str) -> Result<String, Reject> {
    Ok(s.to_string())
}

/// spec 028 FR2: the text format, case by case.
#[test]
fn lrat_text_format_cases() {
    assert_eq!(parsed(b"5 1 -2 0 3 4 0\n"), ok("r 5 ; 1 -2 ; 3 4\n"));
    assert_eq!(parsed(b"7 0 1 2 0\n"), ok("e 7 ; 1 2\n"));
    // A deletion's step id is dropped.
    assert_eq!(parsed(b"1 d 3 4 0\n"), ok("d 3 4\n"));
    assert_eq!(parsed(b"9 d 0\n"), ok("d\n"));
    // A clause without hints is a RAT step on its first literal.
    assert_eq!(parsed(b"5 -3 2 0 0\n"), ok("t 5 ; -3 2 ; 3 0 ;\n"));
    assert_eq!(
        parsed(b"5 3 0 1 -2 4 5 -6 0\n"),
        ok("t 5 ; 3 ; 3 1 ; 1 ; 2 4 5 ; 6\n")
    );
    // No literals but RAT hints: an error.
    assert!(parsed(b"5 0 1 -2 4 0\n").is_err());
    // Comments, `\r\n`, leading zeros.
    assert_eq!(parsed(b"c x\r\n05 1 0 002 0\r\nc\n"), ok("r 5 ; 1 ; 2\n"));
    // Numbers beyond 64 bits.
    assert_eq!(
        parsed(b"5 18446744073709551617 0 0018446744073709551616 0\n"),
        ok("r 5 ; 18446744073709551617 ; 18446744073709551616\n")
    );
    assert_eq!(
        parsed(b"5 -9223372036854775808 0 1 0\n"),
        ok("r 5 ; -9223372036854775808 ; 1\n")
    );
    assert_eq!(
        parsed(b"5 -9223372036854775807 0 1 0\n"),
        ok("r 5 ; -9223372036854775807 ; 1\n")
    );
    for bad in [
        &b""[..],
        b"\n",
        b"0 1 0 1 0\n",
        b"00 1 0 1 0\n",
        b"5 1 0 1 0",
        b"5 1 0 1 0\nx",
        b"5 -0 0 1 0\n",
        b"5 1 0 1 0 \n",
        b"5 1 0 10\n",
        b"5 1  0 1 0\n",
        b"5 1 0 1 0\r",
        b"5 1 0 1 0\n\n",
        b"c no newline",
        // A RAT group cut short is not a group, and the step then fails at its '-'.
        b"5 3 0 1 -2 4x0\n",
        b"5 3 0 1 -0 0\n",
    ] {
        assert!(parsed(bad).is_err(), "{:?}", String::from_utf8_lossy(bad));
    }
}

/// spec 028 FR2: the binary format, case by case.
#[test]
fn lrat_binary_format_cases() {
    let rup = |id: u128, clause: &[i128], hints: &[u128]| Action::AddRup {
        id,
        clause: clause.to_vec(),
        hints: hints.to_vec(),
    };
    assert_eq!(
        parsed(&to_binary(&[rup(5, &[1, -2], &[3]), del(&[3, 1])])),
        ok("r 5 ; 1 -2 ; 3\nd 3 1\n")
    );
    // Byte 0x01 is the literal 0 (a negative zero).
    assert_eq!(parsed(b"a\x0a\x01\x00\x06\x00"), ok("r 5 ; 0 ; 3\n"));
    // The largest literal (32-bit varint) and one beyond it.
    assert_eq!(
        parsed(b"a\x0a\xfe\xff\xff\xff\x0f\x00\x06\x00"),
        ok("r 5 ; 2147483647 ; 3\n")
    );
    for bad in [
        &b"a\x0a\xfe\xff\xff\xff\x1f\x00\x06\x00"[..],
        b"a\x0a\x80\x00\x00\x06\x00",
        b"a\x0a\x02\x00\x06\x00x",
        b"a\x0a\x02\x00\x06",
        b"a\x00",
        b"d\x03\x00",
    ] {
        assert!(parsed(bad).is_err(), "{bad:?}");
    }
}

/// `a` as Lean's parser reports it once printed by `lratProofToString` or `lratProofToBinary`, which
/// record no action kind: `None` when the printed step does not parse back.
fn reparsed(a: &Action) -> Option<Action> {
    let (id, clause, hints, rat_hints) = match a.clone() {
        Action::AddEmpty { id, hints } => (id, Vec::new(), hints, Vec::new()),
        Action::AddRup { id, clause, hints } => (id, clause, hints, Vec::new()),
        Action::AddRat {
            id,
            clause,
            hints,
            rat_hints,
            ..
        } => (id, clause, hints, rat_hints),
        Action::Del { .. } => return Some(a.clone()),
    };
    let Some(pivot) = clause.first().map(|l| (l.unsigned_abs(), *l > 0)) else {
        let empty = rat_hints.is_empty();
        return empty.then_some(Action::AddEmpty { id, hints });
    };
    Some(if rat_hints.is_empty() && !hints.is_empty() {
        Action::AddRup { id, clause, hints }
    } else {
        Action::AddRat {
            id,
            clause,
            pivot,
            hints,
            rat_hints,
        }
    })
}

/// spec 028 FR2: printed proofs parse back to Lean's actions, in both formats.
#[test]
fn lrat_formats_round_trip() {
    let mut rng = Random::new(0x0f0e_a7a7);
    for _ in 0..5_000 {
        let proof = printable(&random_case(&mut rng));
        let text = parsed(to_text(&proof).as_bytes());
        let back: Option<Vec<Action>> = proof.iter().map(reparsed).collect();
        let Some(back) = back.filter(|p| !p.is_empty()) else {
            assert!(text.is_err());
            continue;
        };
        let mut expected = Recorder::default();
        each(&back, &mut expected);
        assert_eq!(text, Ok(expected.0.clone()), "{proof:?}");
        // Lean's binary reader takes numbers of up to 31 bits (a 32-bit varint with the sign).
        let small = proof.iter().all(|a| {
            format!("{a:?}")
                .split(|c: char| !c.is_ascii_digit())
                .filter(|d| !d.is_empty())
                .all(|d| d.parse::<u128>().is_ok_and(|v| v < 1 << 31))
        });
        if small {
            assert_eq!(parsed(&to_binary(&proof)), Ok(expected.0), "{proof:?}");
        }
    }
}

/// spec 028 FR2: random bytes near the formats never crash the parser, and an accepted input
/// fills a Problem the same way as the recorder sees it.
#[test]
fn lrat_random_bytes_parse_or_reject() {
    let mut rng = Random::new(0xb17e_5000);
    let (mut accepted, mut rejected) = (0, 0);
    for _ in 0..20_000 {
        let bytes = random_proof_bytes(&mut rng);
        match parsed(&bytes) {
            Ok(_) => accepted += 1,
            Err(_) => rejected += 1,
        }
        let mut p = super::Problem::new();
        let _ = parse(&bytes, &mut p);
    }
    eprintln!("random bytes: accepted {accepted}, rejected {rejected}");
    assert!(accepted > 2_000 && rejected > 2_000);
}

/// What `LratCert.ofFile` computes: the certificate's text, how many steps the proof has before and after trimming, and how
/// often Lean's code panics.
fn cert(input: &[u8], trim: bool) -> Result<(String, usize, usize, usize), Reject> {
    let proof = Proof::parse(input)?;
    let (mut text, mut panics) = (Text::default(), 0);
    let after = match trim {
        true => proof.trim(&mut text, &mut |_| panics += 1)?,
        false => proof.each(&mut text).map(|()| proof.len())?,
    };
    Ok((text.into_string(), proof.len(), after, panics))
}

/// spec 028 FR4: `LratCert.ofFile`'s text on solver-like proofs, as Lean v4.36.0 prints it
/// (`lratProofToString`, of `trim proof` when trimming): unused steps dropped, steps renumbered
/// from the first id, each clause deleted after its last use (duplicate hints deleted twice, RAT
/// group ids included), the input's deletions dropped by trimming and printed as `1 d` without.
#[test]
fn lrat_trim_cases() {
    let cases: [(&[u8], &str, &str); 2] = [
        (
            b"5 1 0 1 2 0\n6 2 0 3 0\n7 0 5 3 4 0\n",
            "5 1 0 1 2 0\n6 2 0 3 0\n7 0 5 3 4 0\n",
            "5 1 0 1 2 0\n1 d 1 2 0\n6 0 5 3 4 0\n",
        ),
        (
            b"5 -1 2 0 1 1 -3 4 0\n5 d 2 0\n6 0 5 4 0\n",
            "5 -1 2 0 1 1 -3 4 0\n1 d 2 0\n6 0 5 4 0\n",
            "5 -1 2 0 1 1 -3 4 0\n1 d 1 1 3 0\n6 0 5 4 0\n",
        ),
    ];
    for (input, plain, trimmed) in cases {
        assert_eq!(cert(input, false), Ok((plain.to_string(), 3, 3, 0)));
        let after = trimmed.lines().count();
        let expected = Ok((trimmed.to_string(), 3, after, 0));
        assert_eq!(cert(input, true), expected);
        // The binary format gives the same certificate.
        assert_eq!(cert(&to_binary(&dense_actions(input)), true), expected);
    }
}

/// spec 028 FR4: `trim` on proofs that no solver writes, whose ids Lean's tables have no room for: it panics (the last
/// number, how often) and goes on with a default. The answers are stock Lean 4.36.0's.
#[test]
fn lrat_trim_goes_on_after_a_panic_as_lean_does() {
    let cases = [
        // a hint of a later step, and of none
        (
            "5 1 0 6 0\n6 0 5 7 8 0\n",
            "5 1 0 0 0\n1 d 0 0\n6 0 5 0 0 0\n",
            8,
        ),
        (
            "5 1 0 1 0\n6 0 5 40 0\n",
            "5 1 0 1 0\n1 d 1 0\n6 0 5 0 0\n",
            4,
        ),
        (
            "5 1 0 1180591620717411303424 0\n6 0 5 1180591620717411303424 1180591620717411303425 0\n",
            "5 1 0 0 0\n6 0 5 0 0 0\n",
            13,
        ),
        (
            "3 1 2 0 1 9 -2 1 1 -90 3 0\n4 0 3 0\n",
            "3 1 2 0 1 0 -2 1 1 -0 3 0\n1 d 1 2 1 1 0\n4 0 3 0\n",
            12,
        ),
        // ids with gaps: those past the number of steps are dropped, the empty clause too
        (
            "5 1 0 1 0\n9 2 0 5 0\n11 0 9 0\n",
            "5 1 0 1 0\n1 d 1 0\n",
            8,
        ),
        (
            "5 1 0 1 0\n7 2 0 5 0\n8 0 7 5 0\n",
            "5 1 0 1 0\n1 d 1 0\n6 2 0 5 0\n",
            2,
        ),
        // one that is two steps' is the last one's; ids that go down
        (
            "5 1 0 1 0\n5 2 0 2 0\n6 0 5 0\n",
            "5 2 0 2 0\n1 d 2 0\n6 0 5 0\n",
            0,
        ),
        ("7 1 0 1 0\n6 2 0 2 0\n5 0 6 7 0\n", "", 0),
        // a step that is its own hint, and empty clauses that aren't the last step
        ("3 1 0 3 0\n4 0 4 3 0\n", "3 1 0 3 0\n4 0 4 3 0\n", 0),
        (
            "3 0 1 0\n4 1 0 3 0\n5 0 4 3 0\n",
            "3 0 1 0\n4 1 0 3 0\n5 0 4 3 0\n",
            0,
        ),
        (
            "3 1 0 1 0\n4 0 3 0\n5 1 0 4 3 0\n",
            "3 1 0 1 0\n1 d 1 0\n4 0 3 0\n",
            0,
        ),
        // literals of any size
        (
            "3 1180591620717411303424 -1180591620717411303424 0 1 0\n4 0 3 0\n",
            "3 1180591620717411303424 -1180591620717411303424 0 1 0\n1 d 1 0\n4 0 3 0\n",
            0,
        ),
    ];
    for (input, trimmed, panics) in cases {
        let (text, _, after, told) = cert(input.as_bytes(), true).expect(input);
        assert_eq!((&text[..], told), (trimmed, panics), "{input}");
        assert_eq!(after, trimmed.lines().count());
    }
    let error = |e: &str| Err(Reject::Lean(e.to_string()));
    assert_eq!(
        cert(b"5 1 0 1 2 0\n", true),
        error("LRAT proof doesn't contain the empty clause.")
    );
    assert_eq!(
        cert(b"5 d 1 0\n", true),
        error("LRAT proof doesn't contain a proper first proof step.")
    );
    assert_eq!(
        cert(b"5 1 0 1 2\n", true),
        error("offset 9: expected: '32'")
    );
}

/// The actions of a text proof, for re-encoding it in the binary format.
fn dense_actions(input: &[u8]) -> Vec<Action> {
    let mut out = Vec::new();
    for line in std::str::from_utf8(input).unwrap().lines() {
        let nums: Vec<i128> = line
            .split_whitespace()
            .filter(|w| *w != "d")
            .map(|w| w.parse().unwrap())
            .collect();
        let id = nums[0] as u128;
        if line.contains(" d ") {
            let ids = nums[1..nums.len() - 1].iter().map(|&x| x as u128).collect();
            out.push(Action::Del { ids });
            continue;
        }
        let zero = nums[1..].iter().position(|&x| x == 0).unwrap() + 1;
        let clause: Vec<i128> = nums[1..zero].to_vec();
        let rest = &nums[zero + 1..nums.len() - 1];
        let first_group = rest.iter().position(|&x| x < 0).unwrap_or(rest.len());
        let rup_hints = rest[..first_group].iter().map(|&x| x as u128).collect();
        let mut groups: Vec<(u128, Vec<u128>)> = Vec::new();
        for &x in &rest[first_group..] {
            if x < 0 {
                groups.push(((-x) as u128, Vec::new()));
            } else {
                groups.last_mut().unwrap().1.push(x as u128);
            }
        }
        out.push(if clause.is_empty() {
            Action::AddEmpty {
                id,
                hints: rup_hints,
            }
        } else if groups.is_empty() {
            Action::AddRup {
                id,
                clause,
                hints: rup_hints,
            }
        } else {
            Action::AddRat {
                id,
                pivot: (clause[0].unsigned_abs(), clause[0] > 0),
                clause,
                hints: rup_hints,
                rat_hints: groups,
            }
        });
    }
    out
}

/// spec 028 FR7: `CNF.dimacs`'s text, as Lean v4.36.0 writes it: atoms shifted by one, a space
/// after each literal, the header's variable count one past the largest atom (`1` for no
/// literal), empty clauses kept.
#[test]
fn dimacs_writer_cases() {
    use super::DimacsWriter;
    let mut w = DimacsWriter::new();
    assert!(w.clause([(0, true), (2, false)]));
    assert!(w.clause([]));
    assert!(w.clause([(9, false)]));
    assert_eq!(w.finish(), b"p cnf 10 3\n1 -3 0\n0\n-10 0\n");
    assert_eq!(DimacsWriter::new().finish(), b"p cnf 1 0\n");
    let mut w = DimacsWriter::new();
    assert!(w.clause([(0, false)]));
    assert_eq!(w.finish(), b"p cnf 1 1\n-1 0\n");
    // The four clauses over two atoms a refutation reads back.
    let mut w = DimacsWriter::new();
    for c in [
        [(0, true), (1, true)],
        [(0, true), (1, false)],
        [(0, false), (1, true)],
        [(0, false), (1, false)],
    ] {
        assert!(w.clause(c));
    }
    assert_eq!(
        w.finish(),
        b"p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n".to_vec()
    );
}

/// spec 028 FR7, spec 002 FR29: atoms of any size, as `CNF.dimacs` writes them on Lean's numbers
/// (no compiled `dimacs` for what 64 bits do not hold): the largest atom whose `atom + 1` fits 64
/// bits, `u64::MAX` (whose successor is 2^64), atoms past 64 bits by their limbs (a carry through
/// every limb included), and the header one past the largest of them, whichever kind it is.
#[test]
fn dimacs_writer_atoms_of_any_size() {
    use super::DimacsWriter;
    let mut w = DimacsWriter::new();
    assert!(w.clause([(u64::MAX - 1, false)]));
    assert_eq!(
        w.finish(),
        b"p cnf 18446744073709551615 1\n-18446744073709551615 0\n"
    );
    let mut w = DimacsWriter::new();
    assert!(w.clause([(1, true), (u64::MAX, true)]));
    assert_eq!(
        w.finish(),
        b"p cnf 18446744073709551616 1\n2 18446744073709551616 0\n"
    );
    let mut w = DimacsWriter::new();
    w.clause_atoms([(Nat::Big(&[u64::MAX, u64::MAX]), false)]);
    w.clause_atoms([(Nat::Big(&[0, 1]), true), (Nat::Small(3), false)]);
    assert_eq!(
        w.finish(),
        b"p cnf 340282366920938463463374607431768211456 2\n-340282366920938463463374607431768211456 0\n18446744073709551617 -4 0\n"
    );
    // 10^19 exactly, a digit chunk's boundary: (10^19 - 1) + 1.
    let mut w = DimacsWriter::new();
    w.clause_atoms([(Nat::Small(9_999_999_999_999_999_999), true)]);
    assert_eq!(
        w.finish(),
        b"p cnf 10000000000000000000 1\n10000000000000000000 0\n"
    );
    // 10^19 * 2^64 + 1 - 1, across limbs: its chunks padded to 19 digits.
    let mut w = DimacsWriter::new();
    w.clause_atoms([(Nat::Big(&[0, 10_000_000_000_000_000_000]), true)]);
    assert_eq!(
        w.finish(),
        b"p cnf 184467440737095516160000000000000000001 1\n184467440737095516160000000000000000001 0\n"
    );
}

/// spec 028 FR4: numbers read and printed, at every digit count and at the bounds.
#[test]
fn lrat_print_numbers() {
    let mut rng = Random::new(0x9e37_79b9);
    let mut values: Vec<u128> = vec![1, 65535, 1 << 62, 1 << 63, 1 << 64, u128::MAX];
    values.extend_from_within(1..5);
    values[6..].iter_mut().for_each(|v| *v -= 1);
    for d in 0..38 {
        let lo = 10u128.pow(d);
        values.extend([lo, lo * 10 - 1]);
        values.extend((0..200).map(|_| lo + u128::from(rng.bits()) % (lo * 9)));
    }
    for v in values {
        // As a step id, a literal and a hint. (Ids and hints are positive: the text format's `0` ends a list.)
        let step = format!("{v} {v} -{v} 0 {v} 0\n");
        let (text, ..) = cert(step.as_bytes(), false).expect("printable");
        assert_eq!(text, step);
    }
}

/// spec 028 FR1: a clause with the atoms of another and its own signs is what it is with its own literals,
/// also when that other one is deleted and records move.
#[test]
fn a_clause_with_anothers_atoms_keeps_its_signs() {
    let yes = valid_of(10_000, 0x51c5, |rng| {
        let case = random_case(rng);
        over_others_atoms(rng, &case)
    });
    assert!(yes > 1_000, "valid {yes}");
    // 33 atoms, whose signs take two words: clause 2 is clause 1 but for the last sign, and each of the
    // others refutes one of their first 32.
    let first: Vec<_> = (0..33).map(|a| (a, a % 4 == 0)).collect();
    let mut second = first.clone();
    second[32].1 = false;
    let mut cnf = vec![first.clone(), second];
    cnf.extend(first[..32].iter().map(|&(a, s)| vec![(a, !s)]));
    let others = |last: &[u128]| (3..=34).chain(last.iter().copied()).collect();
    // `x_32` by clause 1, which goes; many clauses that come and go; and the refutation by clause 2.
    let mut proof = vec![
        Action::AddRup {
            id: 0,
            clause: vec![33],
            hints: others(&[1]),
        },
        Action::Del { ids: vec![1] },
    ];
    for i in 0..20 {
        let clause = (0..40).map(|a| 100 + 40 * i + a).chain([33]).collect();
        let hints = vec![35];
        proof.push(Action::AddRup {
            id: 0,
            clause,
            hints,
        });
        let ids = vec![36 + i as u128];
        proof.push(Action::Del { ids });
    }
    let hints = others(&[35, 2]);
    proof.push(Action::AddEmpty { id: 0, hints });
    assert!(valid(&Case { cnf, proof }));
}

/// spec 028 FR1: the room of deleted clauses is used again, and the live ones keep their numbers: a
/// proof that adds and deletes clauses takes the room of those it has at once.
#[test]
fn deleted_clauses_leave_their_room() {
    let formula = cnf(&[&[x(0)], &[nx(0), x(1)], &[nx(1)]]);
    let mut c = Checker::new(
        model::Case {
            cnf: formula,
            proof: Vec::new(),
        }
        .encode_formula()
        .expect("a small problem"),
    );
    let mut step = |s: model::Action| {
        s.encode(c.problem()).expect("a small problem");
        let verdict = c.steps().expect("a small problem").map(|v| v.valid);
        (verdict, c.problem().clause_words())
    };
    // Clauses of 1,001 literals, each added by the first two and deleted two later.
    let wide = |i: i128| (0..1000).map(|a| 10 + 1000 * i + a).chain([2]).collect();
    for i in 0..1000 {
        let (verdict, _) = step(model::Action::AddRup {
            id: 0,
            clause: wide(i),
            hints: vec![1, 2],
        });
        assert_eq!(verdict, None);
        if i >= 2 {
            let ids = vec![4 + i as u128 - 2];
            assert_eq!(step(model::Action::Del { ids }).0, None);
        }
    }
    let (verdict, words) = step(model::Action::Del { ids: vec![7] });
    assert_eq!(verdict, None);
    assert!(words < 10_000, "{words}");
    // The input clauses are where they were, and so is the last added one.
    let hints = vec![1, 2, 3];
    let id = 0;
    assert_eq!(step(model::Action::AddEmpty { id, hints }).0, Some(true));
}
