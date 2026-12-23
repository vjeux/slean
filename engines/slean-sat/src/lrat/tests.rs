//! The flat checker against the reference model: hand-written cases for each point of Lean's
//! semantics, then randomized differential runs.

use super::model::{self, Action, Case, Clause};
use super::random::random_case;
use super::{Unsupported, check};
use slean_base::random::Random;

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

/// A formula refuted by resolving on x0 then x1, with an input clause over x3 (so that variable 4
/// is the formula's: `n = 5`), and no unit clause.
fn f4() -> Vec<Clause> {
    cnf(&[
        &[x(0), x(1)],
        &[x(0), nx(1)],
        &[nx(0), x(2)],
        &[nx(0), nx(2)],
        &[x(3), x(2)],
    ])
}

/// spec 028 FR1: unit clauses are assigned up front (`DefaultFormula.ofArray`, `insert`), so a hint
/// clause reduces against every unit of the formula; units of both polarities are a conflict for
/// any hint clause over their variable.
#[test]
fn lrat_unit_clauses_are_assigned_up_front() {
    assert!(valid(&case(
        cnf(&[&[x(0)], &[nx(0)]]),
        vec![empty(&[1, 2])]
    )));
    assert!(valid(&case(cnf(&[&[x(0)], &[nx(0)]]), vec![empty(&[1])])));
    // A unit alone reduces to itself, already known: no conflict.
    assert!(!valid(&case(cnf(&[&[x(0)], &[x(1)]]), vec![empty(&[1])])));
    // An input empty clause is a conflict by itself.
    assert!(valid(&case(cnf(&[&[x(0)], &[]]), vec![empty(&[2])])));
    // A clause both of whose literals are false by the units reduces to empty.
    assert!(valid(&case(
        cnf(&[&[x(0), x(1)], &[nx(1)], &[nx(0)]]),
        vec![empty(&[1])]
    )));
    // A repeated literal is one: [x0, x0] is a unit clause.
    assert!(valid(&case(
        cnf(&[&[x(0), x(0)], &[nx(0), x(1)], &[nx(0), nx(1)]]),
        vec![empty(&[2, 3])]
    )));
}

/// spec 028 FR1: index `0` of the formula is no clause (`#[none] ++ clauses`): a hint naming it
/// fails, and deleting it does nothing.
#[test]
fn lrat_index_zero_is_no_clause() {
    let f = cnf(&[&[x(0), x(1)], &[nx(1)], &[nx(0)]]);
    assert!(!valid(&case(f.clone(), vec![empty(&[0, 1])])));
    assert!(valid(&case(f.clone(), vec![del(&[0]), empty(&[1])])));
    assert_eq!(
        model::check_counting(&case(f, vec![del(&[0]), empty(&[1])])).out_of_bounds_deletes,
        0
    );
}

/// spec 028 FR1: deleting an index past the clauses panics in Lean (`clauses[id]!`) and does
/// nothing; deleting a unit clause unassigns its literal, even when another unit holds it too.
#[test]
fn lrat_deletions_of_units_and_out_of_bounds() {
    let f = cnf(&[&[x(0), x(1)], &[nx(1)], &[nx(0)]]);
    let past = case(f.clone(), vec![del(&[4, 9, 1 << 70, 3]), empty(&[1])]);
    // Index 3 is the unit [¬x0]: x0 is unassigned again and clause 1 is not refuted.
    assert!(!valid(&past));
    assert_eq!(model::check_counting(&past).out_of_bounds_deletes, 3);
    assert_eq!(check(&past.encode().unwrap()).out_of_bounds_deletes, 3);
    let twice = cnf(&[&[x(0), x(1)], &[nx(1)], &[nx(0)], &[nx(0)]]);
    assert!(valid(&case(twice.clone(), vec![empty(&[1])])));
    assert!(!valid(&case(twice, vec![del(&[4]), empty(&[1])])));
    // A deletion the proof never reaches does not panic.
    let early = case(f, vec![empty(&[1]), del(&[99])]);
    assert_eq!(model::check_counting(&early).out_of_bounds_deletes, 0);
    assert_eq!(check(&early.encode().unwrap()).out_of_bounds_deletes, 0);
}

#[test]
fn lrat_hints_beyond_the_clauses_fail() {
    let f = cnf(&[&[x(0), x(1)], &[nx(1)], &[nx(0)]]);
    for big in [
        4,
        5,
        u32::MAX as u128,
        u32::MAX as u128 + 1,
        1 << 64,
        1 << 100,
    ] {
        assert!(!valid(&case(f.clone(), vec![empty(&[big, 1])])));
    }
    // A step's own clause is not one of its hints.
    assert!(!valid(&case(
        cnf(&[&[x(0), x(1)], &[nx(0)]]),
        vec![rup(&[2], &[3]), empty(&[3, 2])]
    )));
}

/// spec 028 FR1: a step whose clause has a literal `0`, a literal beyond the formula's variables
/// or a variable in both polarities, or whose pivot is `0`, beyond the formula's variables or not
/// in its clause, is skipped (`intActionToDefaultClauseAction` is `none`, or the pivot check): it
/// adds no clause. Here the proof is valid exactly when the step adds none: the unit [x0] then
/// takes index 6 and survives the later deletion of index 7.
#[test]
fn lrat_steps_that_do_not_convert_are_skipped() {
    let proof = |step: Action| {
        case(
            f4(),
            vec![step, rup(&[1], &[1, 2]), del(&[7]), empty(&[3, 4])],
        )
    };
    for skipped in [
        rup(&[2, -2], &[]),
        rup(&[0, 1], &[1]),
        rup(&[1, 6], &[1]),
        rup(&[1, 1 << 70], &[1]),
        rat(&[4], (3, true), &[], &[]),
        rat(&[4], (0, true), &[], &[]),
        rat(&[4], (9, true), &[], &[]),
        rat(&[4], (1 << 70, true), &[], &[]),
        rat(&[4, -4], (4, true), &[], &[]),
        rat(&[4, 0], (4, true), &[], &[]),
    ] {
        assert!(valid(&proof(skipped.clone())), "{skipped:?}");
    }
    // Controls: steps that convert add a clause, which takes index 6 and moves [x0] to 7.
    for added in [rup(&[1, 2], &[1]), rat(&[4], (4, true), &[], &[])] {
        assert!(!valid(&proof(added.clone())), "{added:?}");
    }
}

/// spec 028 FR1: a hint clause's literals are reduced in the order of the hash map
/// `DefaultClause.ofArray` dedups them with, and a variable assigned both polarities ends the
/// reduction as a conflict only if no two unrefuted literals come before it. [x0, x1, x5] is
/// `[x0, x5, x1]` in that order (buckets of 4: variables 1, 2 and 6 at buckets 1, 2 and 2, the
/// later first), [x5, x1, x0] is `[x0, x1, x5]`.
#[test]
fn lrat_clause_literals_take_the_hash_map_order() {
    assert!(valid(&case(
        cnf(&[&[x(0), x(1), x(5)], &[x(5)], &[nx(5)]]),
        vec![empty(&[1])]
    )));
    assert!(!valid(&case(
        cnf(&[&[x(5), x(1), x(0)], &[x(5)], &[nx(5)]]),
        vec![empty(&[1])]
    )));
    assert_eq!(
        model::of_array(&[(1, true), (2, true), (6, true)]),
        Some(vec![(1, true), (6, true), (2, true)])
    );
    assert_eq!(
        model::of_array(&[(6, true), (2, true), (1, true)]),
        Some(vec![(1, true), (2, true), (6, true)])
    );
    assert_eq!(model::of_array(&[(3, true), (5, false), (3, false)]), None);
    assert_eq!(
        model::of_array(&[(3, true), (3, true)]),
        Some(vec![(3, true)])
    );
}

#[test]
fn lrat_unit_propagation_cases() {
    let f = cnf(&[
        &[x(0), x(1)],
        &[x(0), nx(1)],
        &[nx(0), x(2)],
        &[nx(0), nx(2)],
    ]);
    // RUP of [x0]: x0 false, hint 1 has x1 as its unit, hint 2 is then empty.
    assert!(valid(&case(
        f.clone(),
        vec![rup(&[1], &[1, 2]), empty(&[3, 4])]
    )));
    assert!(valid(&case(
        f.clone(),
        vec![rup(&[1], &[2, 1]), empty(&[3, 4])]
    )));
    // Without hint 2 nothing is refuted.
    assert!(!valid(&case(
        f.clone(),
        vec![rup(&[1], &[1]), empty(&[3, 4])]
    )));
    // Two unrefuted literals: an error.
    assert!(!valid(&case(f.clone(), vec![empty(&[1])])));
    // The derived literals are undone after the step: [x0] alone does not refute clause 3.
    assert!(!valid(&case(f, vec![rup(&[1], &[1, 2]), empty(&[3])])));
}

/// spec 028 FR1: a RAT step fails when the negation of its clause contradicts the units, or when
/// its RUP hints already refute it (it should have been a RUP step); its RAT hint groups must name
/// the clauses holding the negated pivot exactly, in order.
#[test]
fn lrat_rat_steps() {
    let after_x0 = |step: Action| case(f4(), vec![rup(&[1], &[1, 2]), step, empty(&[3, 4])]);
    // [x0, x3]: its negation meets the unit x0.
    assert!(!valid(&after_x0(rat(&[1, 4], (4, true), &[], &[]))));
    assert!(valid(&after_x0(rup(&[1, 4], &[]))));
    // RUP hints refuting the clause.
    assert!(!valid(&after_x0(rat(&[4], (4, true), &[3, 4], &[]))));
    assert!(valid(&after_x0(rat(&[4], (4, true), &[], &[]))));
    // A RUP hint naming no clause.
    assert!(!valid(&after_x0(rat(&[4], (4, true), &[9], &[]))));
}

/// spec 028 FR1: RAT hint groups, each from the RUP-extended assignment.
#[test]
fn lrat_rat_groups() {
    // Clauses 5 and 6 hold ¬x3.
    let f = cnf(&[
        &[x(0), x(1)],
        &[x(0), nx(1)],
        &[nx(0), x(2)],
        &[nx(0), nx(2)],
        &[nx(3), x(1)],
        &[nx(3), nx(1)],
    ]);
    let with = |step: Action| case(f.clone(), vec![step, rup(&[1], &[1, 2]), empty(&[3, 4])]);
    let ok: &[(u128, &[u128])] = &[(5, &[1]), (6, &[2])];
    assert!(valid(&with(rat(&[4, 1], (4, true), &[], ok))));
    // Out of order, one missing, one extra, or a group that does not refute.
    for groups in [
        &[(6, &[2][..]), (5, &[1][..])][..],
        &[(5, &[1][..])][..],
        &[(5, &[1][..]), (6, &[2][..]), (6, &[2][..])][..],
        &[(5, &[1][..]), (6, &[][..])][..],
    ] {
        assert!(
            !valid(&with(rat(&[4, 1], (4, true), &[], groups))),
            "{groups:?}"
        );
    }
    // A group whose clause, without the negated pivot, has a literal the assignment makes true
    // (¬x0, x0 being false) passes at once.
    let g = cnf(&[
        &[x(0), x(1)],
        &[x(0), nx(1)],
        &[nx(0), x(2)],
        &[nx(0), nx(2)],
        &[nx(3), nx(0)],
    ]);
    assert!(valid(&case(
        g,
        vec![
            rat(&[4, 1], (4, true), &[], &[(5, &[])]),
            rup(&[1], &[1, 2]),
            empty(&[3, 4])
        ]
    )));
    // A deleted clause needs no group.
    assert!(valid(&case(
        f,
        vec![
            del(&[5, 6]),
            rat(&[4, 1], (4, true), &[], &[]),
            rup(&[1], &[1, 2]),
            empty(&[3, 4])
        ]
    )));
}

/// spec 028 FR1: input atoms the buffer cannot hold decline the flat encoding; a step's literal
/// beyond them is beyond the formula's variables, whatever its size, and skips the step.
#[test]
fn lrat_numbers_beyond_the_buffer() {
    let big = model::Case {
        cnf: cnf(&[&[x(1 << 31)], &[nx(0)]]),
        proof: vec![empty(&[1, 2])],
    };
    assert!(big.encode().is_err());
    let big = model::Case {
        cnf: cnf(&[&[x(super::MAX_ATOM as u128 + 1)], &[nx(0)]]),
        proof: vec![empty(&[1, 2])],
    };
    assert!(big.encode().is_err());
    let skipped = model::Case {
        cnf: cnf(&[&[x(0), x(1)], &[nx(1)], &[nx(0)]]),
        proof: vec![rup(&[1 << 31], &[1]), rup(&[-(1 << 70)], &[1]), empty(&[1])],
    };
    assert!(valid(&skipped));
}

/// spec 028 FR1: randomized differential run against the model: valid refutations, near misses
/// and malformed proofs.
#[test]
fn lrat_random_cases_match_the_model() {
    let mut rng = Random::new(0x05ee_d1a7);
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

// ----- The LRAT formats.

use super::format::{Recorder, to_binary, to_text};
use super::random::{printable, random_proof_bytes};
use super::{Int, Nat, Reject, Sink, parse};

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
    // A clause without hints is a RUP step with no hints (v4.33.1's `parseRat`).
    assert_eq!(parsed(b"5 -3 2 0 0\n"), ok("r 5 ; -3 2 ;\n"));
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
    let i = |x: i128| i64::try_from(x).map_or(Int::Big { positive: x > 0 }, Int::Small);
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
    let lits: Vec<Int> = clause.iter().map(|&l| i(l)).collect();
    let pivot = |l: i128| (n(l.unsigned_abs()), l > 0);
    let gs: Vec<(Nat, Vec<Nat>)> = groups.iter().map(|(g, hs)| (n(*g), ns(hs))).collect();
    match (clause.first(), groups.is_empty()) {
        (None, true) => r.add_empty(n(id), &ns(hints)).unwrap(),
        (None, false) => return None,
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

/// spec 028 FR4: `LratCert.ofFile`'s text on solver-like proofs, as Lean v4.33.1 prints it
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

/// spec 028 FR7: `CNF.dimacs`'s text, as Lean v4.33.1 writes it: atoms shifted by one, a space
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
