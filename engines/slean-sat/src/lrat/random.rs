//! Random checker inputs for differential testing: proofs that are valid by construction
//! (resolution refutations of small unsatisfiable formulas, with weakening steps, blocked-clause RAT
//! steps and deletions), then mutated into near-misses and malformed proofs (hints dropped,
//! reordered or pointing at deleted, missing or huge ids, flipped or duplicated literals, RAT steps
//! with arbitrary pivots and groups, steps after the empty clause, numbers beyond 64 bits, literals
//! beyond the formula's atoms, unit clauses of either polarity and their deletion).

use super::model::{Action, Case, Clause};
use slean_base::random::Random;

/// A clause literal in the proof's `Int` form: atom `a` with polarity `pol` is `±(a + 1)`.
fn int_lit(atom: u128, pol: bool) -> i128 {
    let v = atom as i128 + 1;
    if pol { v } else { -v }
}

/// A valid proof: the full clauses over `k` variables, refuted by resolving them pairwise down to
/// the empty clause; plus noise the proof does not need.
fn refutation(rng: &mut Random) -> Case {
    let k = 1 + rng.below(5) as u32;
    // Leaves: every sign vector over the k atoms, in random order. Atom numbers are shifted by an
    // offset so that low atoms are sometimes absent.
    let offset = if rng.chance(1, 4) {
        rng.below(4) as u128
    } else {
        0
    };
    let mut leaves: Vec<u32> = (0..1u32 << k).collect();
    rng.shuffle(&mut leaves);
    let mut case = Case::default();
    // The clause id of each cube (sign vector, length) once derived.
    let mut ids: std::collections::HashMap<(u32, u32), u128> = std::collections::HashMap::new();
    let lits_of = |bits: u32, len: u32| -> Clause {
        (0..len)
            .map(|i| (offset + i as u128, bits >> i & 1 == 1))
            .collect()
    };
    for &bits in &leaves {
        let mut c = lits_of(bits, k);
        rng.shuffle(&mut c);
        case.cnf.push(c);
        ids.insert((bits, k), case.cnf.len() as u128);
    }
    // Half the time, a clause over the atoms the weakening and blocked-clause steps add, so that
    // their literals are the formula's (Lean v4.33.1 skips a step with a literal beyond them).
    if rng.chance(1, 2) {
        case.cnf.push(vec![
            (offset + k as u128 + 7, true),
            (offset + k as u128 + 24, true),
        ]);
    }
    // Some irrelevant input clauses over other atoms.
    for _ in 0..rng.below(3) {
        let c: Clause = (0..1 + rng.below(3))
            .map(|_| (offset + k as u128 + rng.below(4) as u128, rng.chance(1, 2)))
            .collect();
        case.cnf.push(c);
    }
    let mut next_id = case.cnf.len() as u128 + 1;
    // Pushes a step that adds a clause and returns the clause's number.
    fn add(case: &mut Case, next_id: &mut u128, action: Action) -> u128 {
        case.proof.push(action);
        *next_id += 1;
        *next_id - 1
    }
    // Resolve on the last atom, level by level, down to the units of atom 0.
    for len in (1..=k).rev() {
        let mut order: Vec<u32> = (0..1u32 << (len - 1)).collect();
        rng.shuffle(&mut order);
        for bits in order {
            let a = ids[&(bits, len)];
            let b = ids[&(bits | 1 << (len - 1), len)];
            if len == 1 {
                continue;
            }
            let mut clause: Vec<i128> = lits_of(bits, len - 1)
                .into_iter()
                .map(|(x, p)| int_lit(x, p))
                .collect();
            rng.shuffle(&mut clause);
            let mut hints = vec![a, b];
            rng.shuffle(&mut hints);
            let id = next_id;
            let got = add(
                &mut case,
                &mut next_id,
                Action::AddRup {
                    id: if rng.chance(1, 8) {
                        rng.below(1000) as u128
                    } else {
                        id
                    },
                    clause,
                    hints,
                },
            );
            ids.insert((bits, len - 1), got);
            // The parents are no longer needed.
            if rng.chance(1, 3) {
                let mut del = vec![a, b];
                rng.shuffle(&mut del);
                case.proof.push(Action::Del { ids: del });
            }
            // A weakening of the new clause (valid, unused).
            if rng.chance(1, 6) {
                let mut clause: Vec<i128> = lits_of(bits, len - 1)
                    .into_iter()
                    .map(|(x, p)| int_lit(x, p))
                    .collect();
                clause.push(int_lit(offset + k as u128 + 7, rng.chance(1, 2)));
                rng.shuffle(&mut clause);
                add(
                    &mut case,
                    &mut next_id,
                    Action::AddRup {
                        id: 0,
                        clause,
                        hints: vec![got],
                    },
                );
            }
            // A blocked clause on a fresh atom (a RAT step without hints, valid).
            if rng.chance(1, 8) {
                let fresh = offset + k as u128 + 20 + rng.below(5) as u128;
                let mut clause = vec![int_lit(fresh, true)];
                if rng.chance(1, 2) {
                    clause.push(int_lit(offset, rng.chance(1, 2)));
                }
                add(
                    &mut case,
                    &mut next_id,
                    Action::AddRat {
                        id: 0,
                        clause,
                        pivot: (fresh + 1, true),
                        hints: vec![],
                        rat_hints: vec![],
                    },
                );
            }
        }
    }
    let mut hints = vec![ids[&(0, 1)], ids[&(1, 1)]];
    rng.shuffle(&mut hints);
    case.proof.push(Action::AddEmpty { id: next_id, hints });
    case
}

/// A random id: usually naming a clause near the current ones, sometimes `0`, out of range or
/// beyond 64 bits.
fn random_id(rng: &mut Random, n: u128) -> u128 {
    match rng.below(10) {
        0 => 0,
        1 => n + 1 + rng.below(3) as u128,
        2 => (1u128 << 64) + rng.below(3) as u128,
        3 => u32::MAX as u128 + rng.below(3) as u128,
        _ => 1 + rng.below(n.max(1) as u64) as u128,
    }
}

/// The hint list of `action`, if it has one.
fn hints_mut(action: &mut Action) -> Option<&mut Vec<u128>> {
    match action {
        Action::AddEmpty { hints, .. }
        | Action::AddRup { hints, .. }
        | Action::AddRat { hints, .. } => Some(hints),
        Action::Del { ids } => Some(ids),
    }
}

fn clause_mut(action: &mut Action) -> Option<&mut Vec<i128>> {
    match action {
        Action::AddRup { clause, .. } | Action::AddRat { clause, .. } => Some(clause),
        _ => None,
    }
}

/// One random change to `case`.
fn mutate(rng: &mut Random, case: &mut Case) {
    let n = (case.cnf.len() + case.proof.len()) as u128;
    let steps = case.proof.len();
    let pick_step = |rng: &mut Random| rng.below(steps.max(1) as u64) as usize;
    match rng.below(19) {
        0 if steps > 0 => {
            // Drop a hint.
            let s = pick_step(rng);
            if let Some(h) = hints_mut(&mut case.proof[s])
                && !h.is_empty()
            {
                let i = rng.below(h.len() as u64) as usize;
                h.remove(i);
            }
        }
        1 if steps > 0 => {
            // Add a hint.
            let s = pick_step(rng);
            let id = random_id(rng, n);
            if let Some(h) = hints_mut(&mut case.proof[s]) {
                let i = rng.below(h.len() as u64 + 1) as usize;
                h.insert(i, id);
            }
        }
        2 if steps > 0 => {
            // Reorder hints.
            let s = pick_step(rng);
            if let Some(h) = hints_mut(&mut case.proof[s]) {
                rng.shuffle(h);
            }
        }
        3 if steps > 0 => {
            // Replace a hint.
            let s = pick_step(rng);
            let id = random_id(rng, n);
            if let Some(h) = hints_mut(&mut case.proof[s])
                && !h.is_empty()
            {
                let i = rng.below(h.len() as u64) as usize;
                h[i] = id;
            }
        }
        4 if steps > 0 => {
            // Flip a literal.
            let s = pick_step(rng);
            if let Some(c) = clause_mut(&mut case.proof[s])
                && !c.is_empty()
            {
                let i = rng.below(c.len() as u64) as usize;
                c[i] = -c[i];
            }
        }
        5 if steps > 0 => {
            // Duplicate a literal, or add its complement, or a zero.
            let s = pick_step(rng);
            let kind = rng.below(3);
            if let Some(c) = clause_mut(&mut case.proof[s])
                && !c.is_empty()
            {
                let i = rng.below(c.len() as u64) as usize;
                let l = match kind {
                    0 => c[i],
                    1 => -c[i],
                    _ => 0,
                };
                let j = rng.below(c.len() as u64 + 1) as usize;
                c.insert(j, l);
            }
        }
        6 => {
            // Delete random clauses somewhere.
            let s = rng.below(steps as u64 + 1) as usize;
            let ids = (0..1 + rng.below(3)).map(|_| random_id(rng, n)).collect();
            case.proof.insert(s, Action::Del { ids });
        }
        7 => {
            // A RAT step with an arbitrary pivot and groups.
            let s = rng.below(steps as u64 + 1) as usize;
            let clause: Vec<i128> = (0..rng.below(4))
                .map(|_| int_lit(rng.below(6) as u128, rng.chance(1, 2)))
                .collect();
            let pivot = if !clause.is_empty() && rng.chance(3, 4) {
                let l = *rng.pick(&clause);
                (l.unsigned_abs(), l > 0)
            } else {
                (rng.below(7) as u128, rng.chance(1, 2))
            };
            let hints = (0..rng.below(3)).map(|_| random_id(rng, n)).collect();
            let rat_hints = (0..rng.below(4))
                .map(|_| {
                    let id = random_id(rng, n);
                    let hs = (0..rng.below(3)).map(|_| random_id(rng, n)).collect();
                    (id, hs)
                })
                .collect();
            case.proof.insert(
                s,
                Action::AddRat {
                    id: 0,
                    clause,
                    pivot,
                    hints,
                    rat_hints,
                },
            );
        }
        8 => {
            // An arbitrary RUP step.
            let s = rng.below(steps as u64 + 1) as usize;
            let clause = (0..rng.below(4))
                .map(|_| int_lit(rng.below(6) as u128, rng.chance(1, 2)))
                .collect();
            let hints = (0..rng.below(4)).map(|_| random_id(rng, n)).collect();
            case.proof.insert(
                s,
                Action::AddRup {
                    id: 0,
                    clause,
                    hints,
                },
            );
        }
        9 => {
            // An empty-clause step somewhere.
            let s = rng.below(steps as u64 + 1) as usize;
            let hints = (0..rng.below(4)).map(|_| random_id(rng, n)).collect();
            case.proof.insert(s, Action::AddEmpty { id: 0, hints });
        }
        10 if steps > 0 => {
            // Drop a step.
            let s = pick_step(rng);
            case.proof.remove(s);
        }
        11 if !case.cnf.is_empty() => {
            // Change an input clause: flip, drop or add a literal.
            let i = rng.below(case.cnf.len() as u64) as usize;
            let c = &mut case.cnf[i];
            match rng.below(3) {
                0 if !c.is_empty() => {
                    let j = rng.below(c.len() as u64) as usize;
                    c[j].1 = !c[j].1;
                }
                1 if !c.is_empty() => {
                    let j = rng.below(c.len() as u64) as usize;
                    c.remove(j);
                }
                _ => {
                    let j = rng.below(c.len() as u64 + 1) as usize;
                    c.insert(j, (rng.below(6) as u128, rng.chance(1, 2)));
                }
            }
        }
        12 if steps > 0 => {
            // A steps' clause with a literal of an atom beyond 2^31 or beyond 64 bits: the flat
            // encoding declines it.
            let s = pick_step(rng);
            let big = if rng.chance(1, 2) {
                (1i128 << 31) + rng.below(3) as i128
            } else {
                (1i128 << 70) + 1
            };
            if let Some(c) = clause_mut(&mut case.proof[s]) {
                c.push(if rng.chance(1, 2) { big } else { -big });
            }
        }
        13 if steps > 0 => {
            // A RAT pivot of 0, of the clause's first literal, or beyond 2^31.
            let s = pick_step(rng);
            let p = match rng.below(3) {
                0 => 0,
                1 => (1u128 << 31) + rng.below(3) as u128,
                _ => (1u128 << 65) + 3,
            };
            if let Action::AddRat { pivot, .. } = &mut case.proof[s] {
                pivot.0 = p;
            }
        }
        14 if steps > 0 => {
            // A RAT group naming id 0 or a big id.
            let s = pick_step(rng);
            let id = if rng.chance(1, 2) {
                0
            } else {
                (1u128 << 64) + 1
            };
            if let Action::AddRat { rat_hints, .. } = &mut case.proof[s] {
                rat_hints.push((id, vec![]));
            }
        }
        15 => {
            // A unit input clause, maybe the complement of another (a variable assigned both).
            let atom = rng.below(6) as u128;
            let at = rng.below(case.cnf.len() as u64 + 1) as usize;
            case.cnf.insert(at, vec![(atom, rng.chance(1, 2))]);
        }
        16 if steps > 0 => {
            // A literal beyond the formula's atoms, or a zero.
            let s = pick_step(rng);
            let l = if rng.chance(1, 4) {
                0
            } else {
                int_lit(30 + rng.below(4) as u128, rng.chance(1, 2))
            };
            if let Some(c) = clause_mut(&mut case.proof[s]) {
                let j = rng.below(c.len() as u64 + 1) as usize;
                c.insert(j, l);
            }
        }
        17 => {
            // Delete a unit clause, input or added, somewhere.
            let units: Vec<u128> = case
                .cnf
                .iter()
                .enumerate()
                .filter(|(_, c)| c.len() == 1)
                .map(|(i, _)| i as u128 + 1)
                .collect();
            if !units.is_empty() {
                let s = rng.below(steps as u64 + 1) as usize;
                let id = *rng.pick(&units);
                case.proof.insert(s, Action::Del { ids: vec![id] });
            }
        }
        _ => {
            // Steps after the empty clause.
            case.proof.push(Action::AddRup {
                id: 0,
                clause: vec![1],
                hints: vec![random_id(rng, n)],
            });
        }
    }
}

/// A random case: a valid refutation, mutated zero or more times.
pub fn random_case(rng: &mut Random) -> Case {
    let mut case = refutation(rng);
    let mutations = match rng.below(4) {
        0 => 0,
        1 => 1,
        2 => 2,
        _ => 1 + rng.below(5),
    };
    for _ in 0..mutations {
        mutate(rng, &mut case);
    }
    case
}

/// The proof of `case` with every number Lean's printers cannot print back as the same action
/// made printable: step and hint ids at least 1, clause literals not 0. The printed text then
/// parses back to these actions, up to the action kinds the formats do not record.
pub fn printable(case: &Case) -> Vec<Action> {
    let pos = |x: u128| x.max(1);
    let ids = |xs: &[u128]| xs.iter().map(|&x| pos(x)).collect::<Vec<_>>();
    let lits = |xs: &[i128]| xs.iter().copied().filter(|&l| l != 0).collect::<Vec<_>>();
    case.proof
        .iter()
        .map(|a| match a {
            Action::AddEmpty { id, hints } => Action::AddEmpty {
                id: pos(*id),
                hints: ids(hints),
            },
            Action::AddRup { id, clause, hints } => Action::AddRup {
                id: pos(*id),
                clause: lits(clause),
                hints: ids(hints),
            },
            Action::AddRat {
                id,
                clause,
                pivot,
                hints,
                rat_hints,
            } => Action::AddRat {
                id: pos(*id),
                clause: lits(clause),
                pivot: *pivot,
                hints: ids(hints),
                rat_hints: rat_hints.iter().map(|(r, hs)| (pos(*r), ids(hs))).collect(),
            },
            Action::Del { ids: xs } => Action::Del { ids: ids(xs) },
        })
        .collect()
}

/// Random bytes near Lean's LRAT formats: a random proof printed as text or binary, then edited
/// byte by byte (deleted, inserted or replaced bytes from the formats' alphabet, comment lines,
/// `\r\n` newlines, leading zeros, huge numbers, truncation).
pub fn random_proof_bytes(rng: &mut Random) -> Vec<u8> {
    let case = random_case(rng);
    let proof = printable(&case);
    let binary = rng.chance(1, 3);
    let mut bytes = if binary {
        // The binary printer only prints numbers of up to 63 bits.
        let fits = |x: u128| x < 1 << 62;
        let ok = proof.iter().all(|a| match a {
            Action::AddEmpty { id, hints } => fits(*id) && hints.iter().all(|&h| fits(h)),
            Action::AddRup { id, clause, hints } => {
                fits(*id)
                    && clause.iter().all(|&l| fits(l.unsigned_abs()))
                    && hints.iter().all(|&h| fits(h))
            }
            Action::AddRat {
                id,
                clause,
                hints,
                rat_hints,
                ..
            } => {
                fits(*id)
                    && clause.iter().all(|&l| fits(l.unsigned_abs()))
                    && hints.iter().all(|&h| fits(h))
                    && rat_hints
                        .iter()
                        .all(|(r, hs)| fits(*r) && hs.iter().all(|&h| fits(h)))
            }
            Action::Del { ids } => ids.iter().all(|&h| fits(h)),
        });
        if ok {
            super::format::to_binary(&proof)
        } else {
            super::format::to_text(&proof).into_bytes()
        }
    } else {
        super::format::to_text(&proof).into_bytes()
    };
    const ALPHABET: &[u8] = b"0123456789 -dca\n\r\x00\x01\x80\xff";
    let edits = match rng.below(3) {
        0 => 0,
        _ => 1 + rng.below(3),
    };
    for _ in 0..edits {
        let n = bytes.len() as u64;
        let at = rng.below(n + 1) as usize;
        match rng.below(9) {
            0 if at < bytes.len() => {
                bytes.remove(at);
            }
            1 => bytes.insert(at, *rng.pick(ALPHABET)),
            2 if at < bytes.len() => bytes[at] = *rng.pick(ALPHABET),
            3 => {
                // A comment line at a line start.
                let line_start = bytes[..at]
                    .iter()
                    .rposition(|&b| b == b'\n')
                    .map_or(0, |p| p + 1);
                let comment: &[u8] = if rng.chance(1, 2) {
                    b"c hello\n"
                } else {
                    b"c\r\n"
                };
                bytes.splice(line_start..line_start, comment.iter().copied());
            }
            4 => {
                // `\n` to `\r\n`.
                if let Some(p) = bytes[at..].iter().position(|&b| b == b'\n') {
                    bytes.insert(at + p, b'\r');
                }
            }
            5 => {
                // A leading zero before a number.
                if let Some(p) = bytes[at..].iter().position(|b| b.is_ascii_digit()) {
                    bytes.insert(at + p, b'0');
                }
            }
            6 => {
                // A huge number.
                let big: &[u8] = if rng.chance(1, 2) {
                    b"18446744073709551617"
                } else {
                    b"9223372036854775808"
                };
                if let Some(p) = bytes[at..].iter().position(|b| b.is_ascii_digit()) {
                    bytes.splice(at + p..at + p, big.iter().copied());
                }
            }
            7 => bytes.truncate(at),
            _ => {
                // A duplicated segment.
                let end = (at + 1 + rng.below(12) as usize).min(bytes.len());
                let seg: Vec<u8> = bytes[at.min(end)..end].to_vec();
                bytes.splice(end..end, seg);
            }
        }
    }
    bytes
}

/// The proof of `case`, printable (see [`printable`]) and with the step ids a solver writes: the
/// add steps numbered consecutively after the input clauses, so that every hint names the clause
/// at its position, as the checker reads it.
pub fn dense(case: &Case) -> Vec<Action> {
    let mut next = case.cnf.len() as u128 + 1;
    printable(case)
        .into_iter()
        .map(|mut a| {
            match &mut a {
                Action::AddEmpty { id, .. }
                | Action::AddRup { id, .. }
                | Action::AddRat { id, .. } => {
                    *id = next;
                    next += 1;
                }
                Action::Del { .. } => {}
            }
            a
        })
        .collect()
}

/// A proof that no solver writes, but whose numbers Lean's tables have room for: ids that have gaps, repeat or go down, hints
/// that name no step, or a number past 64 bits, and several empty clauses or none. (A hint of a step names a lower id: Lean's
/// `trim` never ends on a step past the end of its table that depends on itself, as it never notes that it was there.)
pub fn odd(rng: &mut Random) -> Vec<Action> {
    let mut id = 2 + rng.below(9u64);
    let mut proof = Vec::new();
    for _ in 0..1 + rng.below(9) {
        id = match rng.below(8) {
            0 => 2 + rng.below(12),
            1 => id + 2 + rng.below(3),
            _ => id + 1,
        };
        let mut hint = || match rng.below(24) {
            0 => u128::MAX - rng.below(2u128),
            1 => 1 << (60 + rng.below(6)),
            2 | 3 => 40 + rng.below(3u128),
            _ => 1 + u128::from(rng.below(id - 1)),
        };
        let hints: Vec<u128> = (0..id % 4).map(|_| hint()).collect();
        let groups: Vec<(u128, Vec<u128>)> = (0..id % 3)
            .map(|n| (hint(), vec![hint(); n as usize]))
            .collect();
        let clause: Vec<i128> = vec![1 + (id as i128 % 5), -(1 << (id % 70))];
        let id = u128::from(id);
        proof.push(match rng.below(6) {
            0 => Action::Del { ids: hints },
            1 | 2 => Action::AddEmpty { id, hints },
            3 => Action::AddRat {
                id,
                pivot: (clause[0].unsigned_abs(), true),
                clause,
                hints,
                rat_hints: groups,
            },
            _ => Action::AddRup { id, clause, hints },
        });
    }
    proof
}

/// A formula of a few clauses on two or three atoms and the empty clause; one to three steps, most of them RAT steps whose
/// groups name the clauses with the pivot's negation; and the empty clause again, by a hint of the first one. That's valid
/// if each step before it passes.
pub fn tiny_steps(rng: &mut Random) -> Case {
    let atoms = 2 + rng.below(2u128);
    let literal = |rng: &mut Random| (rng.below(atoms), rng.chance(1, 2));
    let clause = |rng: &mut Random| -> Clause {
        let n = 1 + rng.below(3);
        (0..n).map(|_| literal(rng)).collect()
    };
    let mut cnf: Vec<Clause> = (0..1 + rng.below(4)).map(|_| clause(rng)).collect();
    cnf.push(Vec::new());
    let last = cnf.len() as u128;
    let mut clauses = cnf.clone();
    let mut proof = Vec::new();
    for _ in 0..1 + rng.below(3) {
        let n = clauses.len() as u64;
        let hints = |rng: &mut Random, most: u64| -> Vec<u128> {
            // (not the empty clause, but now and then: it ends each propagation)
            let hint = |rng: &mut Random| match u128::from(rng.below(n + 2)) {
                h if h == last && rng.chance(7, 8) => 1,
                h => h,
            };
            (0..rng.below(most + 1)).map(|_| hint(rng)).collect()
        };
        if rng.chance(1, 8) {
            let ids = hints(rng, 2);
            proof.push(Action::Del {
                ids: ids.into_iter().filter(|&id| id != last).collect(),
            });
            continue;
        }
        let new = clause(rng);
        let ints: Vec<i128> = new.iter().map(|&(a, b)| int_lit(a, b)).collect();
        let (atom, sign) = new[0];
        if rng.chance(1, 4) {
            proof.push(Action::AddRup {
                id: 0,
                clause: ints,
                hints: hints(rng, 3),
            });
        } else {
            let (atom, sign) = match rng.below(12) {
                0 => literal(rng),
                _ => (atom, sign),
            };
            let mut groups: Vec<(u128, Vec<u128>)> = Vec::new();
            for (i, c) in clauses.iter().enumerate() {
                let needed = c.contains(&(atom, !sign));
                if (needed && rng.chance(15, 16)) || (!needed && rng.chance(1, 12)) {
                    groups.push((i as u128 + 1, hints(rng, 2)));
                }
            }
            if rng.chance(1, 8) {
                groups.reverse();
            }
            if rng.chance(1, 24) {
                groups.push((u128::from(rng.below(n + 3)), hints(rng, 2)));
            }
            proof.push(Action::AddRat {
                id: 0,
                clause: ints,
                pivot: (atom + 1, sign),
                hints: hints(rng, 1),
                rat_hints: groups,
            });
        }
        clauses.push(new);
    }
    proof.push(Action::AddEmpty {
        id: 0,
        hints: vec![last],
    });
    Case { cnf, proof }
}
