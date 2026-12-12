//! Random checker inputs for differential testing: proofs that are valid by construction
//! (resolution refutations of small unsatisfiable formulas, with weakening steps, blocked-clause RAT
//! steps and deletions), then mutated into near-misses and malformed proofs (hints dropped,
//! reordered or pointing at deleted, missing or huge ids, flipped or duplicated literals, RAT steps
//! with arbitrary pivots and groups, steps after the empty clause, numbers beyond 64 bits).

use super::model::{Action, Case, Clause};
use crate::rng::Rng;

/// A clause literal in the proof's `Int` form: atom `a` with polarity `pol` is `±(a + 1)`.
fn int_lit(atom: u128, pol: bool) -> i128 {
    let v = atom as i128 + 1;
    if pol { v } else { -v }
}

/// A valid proof: the full clauses over `k` variables, refuted by resolving them pairwise down to
/// the empty clause; plus noise the proof does not need.
fn refutation(rng: &mut Rng) -> Case {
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
fn random_id(rng: &mut Rng, n: u128) -> u128 {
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
fn mutate(rng: &mut Rng, case: &mut Case) {
    let n = (case.cnf.len() + case.proof.len()) as u128;
    let steps = case.proof.len();
    let pick_step = |rng: &mut Rng| rng.below(steps.max(1) as u64) as usize;
    match rng.below(16) {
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
pub fn random_case(rng: &mut Rng) -> Case {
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
