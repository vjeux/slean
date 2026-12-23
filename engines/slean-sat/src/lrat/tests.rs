//! The flat checker against the reference model: hand-written cases for each point of Lean's
//! semantics, then randomized differential runs.

use super::model::{self, Action, Case, Clause};
use super::random::{over_others_atoms, random_case};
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
            // (added, without a hint for the clause holding its negation: right when there is none)
            let pivot = model::Case {
                cnf: cnf(&[&[nx(b), x(7)], &[x(9)], &[nx(9)]]),
                proof: vec![rat(&[lit, 3], (a + 1, true), &[], &[]), empty(&[2, 3])],
            };
            assert_eq!(valid(&pivot), a != b, "{a} {b}");
        }
    }
}

/// spec 028 FR1: randomized differential run against the model: valid refutations, near misses
/// and malformed proofs.
#[test]
fn lrat_random_cases_match_the_model() {
    let mut rng = Random::new(0x05ee_d1a7);
    let (mut yes, mut no) = (0, 0);
    for _ in 0..30_000 {
        match valid(&random_case(&mut rng)) {
            true => yes += 1,
            false => no += 1,
        }
    }
    // Both verdicts are well represented.
    assert!(yes > 5_000 && no > 5_000, "valid {yes}, invalid {no}");
}

// ----- The LRAT formats.

use super::format::{Recorder, to_binary, to_text};
use super::random::{printable, random_proof_bytes};
use super::{Atom, Int, Nat, Reject, Sink, parse};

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
        parsed(b"5 18446744073709551617 0 18446744073709551617 0\n"),
        ok("r 5 ; B ; B\n")
    );
    assert_eq!(
        parsed(b"5 -9223372036854775808 0 1 0\n"),
        ok("r 5 ; B ; 1\n")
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

/// What Lean's parser reports for `a` printed by `lratProofToString`/`lratProofToBinary`, which
/// record no action kind: `None` when the printed step does not parse back.
fn reparsed(a: &Action, r: &mut Recorder) -> Option<()> {
    let n = |x: u128| u64::try_from(x).map_or(Nat::Big, Nat::Small);
    let ns = |xs: &[u128]| xs.iter().map(|&x| n(x)).collect::<Vec<_>>();
    type Fields<'a> = (u128, &'a [i128], &'a [u128], &'a [(u128, Vec<u128>)]);
    let (id, clause, hints, groups): Fields = match a {
        Action::AddEmpty { id, hints } => (*id, &[], hints, &[]),
        Action::AddRup { id, clause, hints } => (*id, clause, hints, &[]),
        Action::AddRat {
            id,
            clause,
            hints,
            rat_hints,
            ..
        } => (*id, clause, hints, rat_hints),
        Action::Del { ids } => {
            r.del(&ns(ids)).unwrap();
            return Some(());
        }
    };
    let lits: Vec<Int> = clause.iter().map(|&l| model::int(l)).collect();
    // (the recorder writes a pivot past 64 bits as `B` whatever it is)
    let pivot = |l: i128| match lits.first() {
        Some(Int::Big { limbs, .. }) => (Atom::Big(limbs), l > 0),
        _ => (Atom::Small(l.unsigned_abs() as u64), l > 0),
    };
    let gs: Vec<(Nat, Vec<Nat>)> = groups.iter().map(|(g, hs)| (n(*g), ns(hs))).collect();
    match (clause.first(), groups.is_empty()) {
        (None, true) => r.add_empty(n(id), &ns(hints)).unwrap(),
        (None, false) => return None,
        (Some(&f), true) if hints.is_empty() => {
            r.add_rat(n(id), &lits, pivot(f), &[], &[]).unwrap()
        }
        (Some(_), true) => r.add_rup(n(id), &lits, &ns(hints)).unwrap(),
        (Some(&f), false) => r.add_rat(n(id), &lits, pivot(f), &ns(hints), &gs).unwrap(),
    }
    Some(())
}

/// spec 028 FR2: printed proofs parse back to Lean's actions, in both formats.
#[test]
fn lrat_formats_round_trip() {
    let mut rng = Random::new(0x0f0e_a7a7);
    for _ in 0..5_000 {
        let proof = printable(&random_case(&mut rng));
        let mut expected = Recorder::default();
        let ok = proof.iter().all(|a| reparsed(a, &mut expected).is_some());
        let text = parsed(to_text(&proof).as_bytes());
        if !ok || proof.is_empty() {
            assert!(text.is_err());
            continue;
        }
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

use super::cert_of_lrat;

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
        let p = cert_of_lrat(input, false).expect("printable");
        assert_eq!(p.text, plain);
        assert_eq!((p.before, p.after), (3, 3));
        let t = cert_of_lrat(input, true).expect("trimmable");
        assert_eq!(t.text, trimmed);
        assert_eq!(t.before, 3);
        assert_eq!(t.after, trimmed.lines().count());
        // The binary format gives the same certificate.
        let binary = to_binary(&dense_actions(input));
        assert_eq!(
            cert_of_lrat(&binary, true).expect("trimmable").text,
            trimmed
        );
    }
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

/// spec 028 FR4: what `cert_of_lrat` leaves to Lean's code when trimming: ids that are not
/// consecutive (Lean's `trim` panics on its tables and drops steps), a hint naming a later step,
/// no empty clause or no step (Lean's errors), numbers beyond 32 bits, and unparsable input.
#[test]
fn lrat_trim_refuses() {
    let refused: [&[u8]; 6] = [
        b"5 1 0 1 2 0\n7 0 5 3 4 0\n",
        b"5 1 0 6 0\n6 0 5 0\n",
        b"5 1 0 1 2 0\n",
        b"5 d 1 0\n",
        b"5 1 0 4294967296 0\n6 0 5 0\n",
        b"5 1 0 1 2\n",
    ];
    for input in refused {
        assert_eq!(
            cert_of_lrat(input, true),
            None,
            "{:?}",
            String::from_utf8_lossy(input)
        );
    }
    // Without trimming, only the parse and the 32-bit numbers matter.
    assert!(cert_of_lrat(refused[0], false).is_some());
    assert!(cert_of_lrat(refused[1], false).is_some());
    assert_eq!(cert_of_lrat(refused[4], false), None);
    assert_eq!(cert_of_lrat(refused[5], false), None);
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
    use super::{Atom, DimacsWriter};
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
    w.clause_atoms([(Atom::Big(&[u64::MAX, u64::MAX]), false)]);
    w.clause_atoms([(Atom::Big(&[0, 1]), true), (Atom::Small(3), false)]);
    assert_eq!(
        w.finish(),
        b"p cnf 340282366920938463463374607431768211456 2\n-340282366920938463463374607431768211456 0\n18446744073709551617 -4 0\n"
    );
    // 10^19 exactly, a digit chunk's boundary: (10^19 - 1) + 1.
    let mut w = DimacsWriter::new();
    w.clause_atoms([(Atom::Small(9_999_999_999_999_999_999), true)]);
    assert_eq!(
        w.finish(),
        b"p cnf 10000000000000000000 1\n10000000000000000000 0\n"
    );
    // 10^19 * 2^64 + 1 - 1, across limbs: its chunks padded to 19 digits.
    let mut w = DimacsWriter::new();
    w.clause_atoms([(Atom::Big(&[0, 10_000_000_000_000_000_000]), true)]);
    assert_eq!(
        w.finish(),
        b"p cnf 184467440737095516160000000000000000001 1\n184467440737095516160000000000000000001 0\n"
    );
}

/// spec 028 FR4: the certificate printer's numbers, at every digit count and at the bounds.
#[test]
fn lrat_print_numbers() {
    let mut rng = Random::new(0x9e37_79b9);
    let mut values: Vec<u32> = vec![
        0,
        1,
        9,
        10,
        99,
        100,
        101,
        999,
        1000,
        65535,
        u32::MAX - 1,
        u32::MAX,
    ];
    for d in 0..10 {
        let lo = 10u64.pow(d);
        let hi = (lo * 10).min(u32::MAX as u64 + 1);
        values.extend((0..200).map(|_| (lo + rng.below(hi - lo)) as u32));
    }
    for v in values {
        if v == 0 {
            // Ids and hints are positive (the text format's `0` ends a list).
            continue;
        }
        // As a step id and as a hint.
        let step = format!("{v} 1 0 0\n");
        assert_eq!(
            cert_of_lrat(step.as_bytes(), false)
                .expect("printable")
                .text,
            step
        );
        let hint = format!("1 1 0 {v} 0\n");
        assert_eq!(
            cert_of_lrat(hint.as_bytes(), false)
                .expect("printable")
                .text,
            hint
        );
    }
}

/// spec 028 FR1: a clause with the atoms of another and its own signs is what it is with its own literals,
/// also when that other one is deleted and records move.
#[test]
fn a_clause_with_anothers_atoms_keeps_its_signs() {
    let mut rng = Random::new(0x51c5);
    let mut yes = 0;
    for _ in 0..10_000 {
        let case = random_case(&mut rng);
        let case = over_others_atoms(&mut rng, &case);
        yes += valid(&case) as u32;
    }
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
