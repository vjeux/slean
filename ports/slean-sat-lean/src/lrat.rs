//! `bv_decide`'s proof checking by slean-sat's flat checker (spec 002 DEC-14, spec 028 FR3):
//! - `Std.Tactic.BVDecide.LRAT.Internal.check` (src/Std/Tactic/BVDecide/LRAT/Internal/Checker.lean),
//!   the checker behind `LRAT.check`: the formula copied into the flat buffer, and the proof a step at
//!   a time;
//! - `Std.Tactic.BVDecide.Reflect.verifyCert` (src/Std/Tactic/BVDecide/Reflect.lean), which
//!   `verifyBVExpr` calls when `bv_decide`'s proof term is evaluated: the certificate parsed straight
//!   into the buffer (slean-sat's parser, which accepts what `LRAT.parseLRATProof` accepts), with no
//!   `Array IntAction` in between.
//!
//! (Both files Copyright (c) 2024-2026 Lean FRO, LLC, Apache 2.0.) A certificate slean-sat's
//! parser rejects is one Lean's parser rejects (spec 028 FR2): `verifyCert` is false.
//!
//! These functions are what `native_decide` evaluates, and a theorem can say that one of them is false as
//! well as that it is true: both must be Lean's answer, or there must be none. For an input the
//! buffers cannot hold (spec 028 FR1's `Unsupported`) the process ends ([`give_up`], DIFFERENCES.md, spec
//! 028 FR3). To hold no more than Lean does, they keep literals and hints that several clauses or
//! groups share once, and no deleted clause, and read a proof only as far as Lean's checker does.

use lean_obj::{Int as LInt, LArray, LByteArray, LString, Nat as LNat, Obj, Value};
use lean_types::lean_std::sat::cnf::basic::{CNF, CNFApi};
use lean_types::lean_std::tactic::bv_decide::lrat::actions::{Action, ActionView};
use lean_types::prelude::*;
use lean_types::{Boxed, Prod};
use slean_sat::aig::FxHashMap;
use slean_sat::lrat::{Atom, Checker, Held, Int, Nat, Problem, Reject, Signs, Unsupported};

/// `Std.Tactic.BVDecide.LRAT.IntAction`.
pub type IntAction = Action<LArray<LInt>, LNat>;

#[inline]
fn nat(n: &LNat) -> Nat {
    n.to_small().map_or(Nat::Big, |v| Nat::Small(v as u64))
}

#[inline]
fn atom(n: &LNat) -> Atom<'_> {
    match n.to_small() {
        Some(v) => Atom::Small(v as u64),
        None => Atom::Big(n.limbs().expect("a big number")),
    }
}

#[inline]
fn int(i: &LInt) -> Int {
    match i.to_small() {
        Some(v) => Int::Small(v),
        None => {
            let (negative, limbs) = i.parts().expect("a big number");
            Int::Big {
                positive: !negative,
                limbs: limbs.into(),
            }
        }
    }
}

/// Ends the process, for an input whose answer is not known because it takes too much memory (`what`):
/// as running out of it does.
pub(crate) fn give_up(what: &'static str) -> ! {
    slean_rt::alloc::too_big(what)
}

/// What the buffers held, or no answer ([`give_up`]).
pub(crate) fn known<T>(r: Result<T, Unsupported>) -> T {
    r.unwrap_or_else(|Unsupported(what)| give_up(what))
}

/// Parses the certificate `bytes` into `p`: whether Lean's parser accepts it.
pub(crate) fn parsed(bytes: &[u8], p: &mut Problem) -> bool {
    match slean_sat::lrat::parse(bytes, p) {
        Ok(()) => true,
        Err(Reject::Syntax(_)) => false,
        Err(Reject::Unsupported(u)) => known(Err(u)),
    }
}

/// The formula's clauses into `p`.
fn encode_formula(cnf: &CNF<LNat>, p: &mut Problem) -> Result<(), Unsupported> {
    // What may be here again, by the objects of a clause's two arrays (whose addresses are no other's while
    // `cnf` lives): the clauses, those that hold their atoms, and signs.
    let mut met: FxHashMap<(usize, usize), Held> = FxHashMap::default();
    let mut met_atoms: FxHashMap<usize, Held> = FxHashMap::default();
    let mut met_signs: FxHashMap<usize, Signs> = FxHashMap::default();
    for c in cnf.clauses().iter() {
        let view = c.view();
        let again = !c.as_obj().is_exclusive();
        let shared = |o: &Obj| (again || !o.is_exclusive()).then(|| o.addr());
        let atoms = shared(view.atoms.as_obj());
        let signs = shared(view.polarities.as_obj());
        if let Some(held) = atoms.zip(signs).and_then(|c| met.get(&c)) {
            p.push_same_clause(*held)?;
            continue;
        }
        let pols = <LByteArray as Value>::cast_ref(view.polarities.as_obj()).as_slice();
        // `CNF.Clause` proves that it has one polarity per atom (`size_polarities`).
        assert_eq!(pols.len(), view.atoms.len(), "one polarity per atom");
        let held = match atoms.and_then(|a| met_atoms.get(&a)) {
            Some(&of) => {
                let known = signs.and_then(|s| met_signs.get(&s)).copied();
                let signs = match known {
                    Some(known) => known,
                    None => {
                        let new = p.push_signs(pols.iter().map(|&b| b == 1))?;
                        signs.map(|s| met_signs.insert(s, new));
                        new
                    }
                };
                p.push_signed_clause(of, signs)?
            }
            None => {
                let lits = view.atoms.iter().zip(pols);
                let held = p.push_formula_clause(lits.map(|(a, &b)| (atom(a), b == 1)))?;
                atoms.map(|a| met_atoms.insert(a, held));
                held
            }
        };
        if let Some(c) = atoms.zip(signs) {
            met.insert(c, held);
        }
    }
    Ok(())
}

/// A proof's step into `p`.
fn encode_step(a: &IntAction, p: &mut Problem) -> Result<(), Unsupported> {
    match a.view() {
        ActionView::AddEmpty { rup_hints, .. } => p.push_add_empty(rup_hints.iter().map(nat)),
        ActionView::AddRup { c, rup_hints, .. } => {
            p.push_add_rup(c.iter().map(int), rup_hints.iter().map(nat))
        }
        ActionView::AddRat {
            c,
            pivot,
            rup_hints,
            rat_hints,
            ..
        } => {
            let pivot = <Prod<LNat, Boxed<bool>> as Value>::cast_ref(pivot);
            p.push_add_rat(
                c.iter().map(int),
                (atom(pivot.fst()), pivot.snd().get()),
                rup_hints.iter().map(nat),
                rat_hints.iter().map(|g| {
                    let hints = g.snd();
                    let shared = !g.as_obj().is_exclusive() || !hints.as_obj().is_exclusive();
                    let key = shared.then(|| hints.as_obj().addr());
                    (nat(g.fst()), key, hints.iter().map(nat))
                }),
            )
        }
        ActionView::Del { ids } => p.push_del(ids.iter().map(nat)),
        ActionView::_Phantom(..) => unreachable!(),
    }
}

/// Checks `p`, charging heartbeats (spec 001 FR5): one per proof step, fewer than Lean's checker
/// allocates (clause objects and hash maps for every step), so a runaway proof still counts.
pub(crate) fn check_charged(p: Problem) -> bool {
    lean_obj::charge(p.steps() as u64);
    known(slean_sat::lrat::check(p)).valid
}

/// `Internal.check proof cnf`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.LRAT.Internal.check", boxed)]
pub fn check(proof: &LArray<IntAction>, cnf: CNF<LNat>) -> bool {
    let mut p = Problem::with_capacity(4 * cnf.clauses().len(), 0);
    known(encode_formula(&cnf, &mut p));
    let mut checker = Checker::new(p);
    for step in proof.iter() {
        // (a heartbeat a step, as `check_charged`)
        lean_obj::charge(1);
        known(encode_step(step, checker.problem()));
        if let Some(verdict) = known(checker.steps()) {
            return verdict.valid;
        }
    }
    false
}

/// `verifyCert` certificate parameter: owned `LString` in >= v4.36, borrowed `&LString` in
/// <= v4.35 (spec 036 FR4).
type CertArg<'a> = LString;

/// `Reflect.verifyCert cnf cert`: `match LRAT.parseLRATProof cert.toUTF8 with | .ok p =>
/// LRAT.check p cnf | .error _ => false`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.Reflect.verifyCert", boxed)]
pub fn verify_cert(cnf: CNF<LNat>, cert: CertArg<'_>) -> bool {
    let cert_ref: &LString = &cert;
    let bytes = cert_ref.as_str().as_bytes();
    // The text certificate takes about 3 bytes per word.
    let mut p = Problem::with_capacity(4 * cnf.clauses().len(), bytes.len() / 3);
    if !parsed(bytes, &mut p) {
        return false;
    }
    known(encode_formula(&cnf, &mut p));
    check_charged(p)
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_types::lean_std::sat::cnf::basic::{Clause, ClauseApi};

    fn cnf(clauses: &[&[(u64, bool)]]) -> CNF<LNat> {
        let clause = |lits: &[(u64, bool)]| {
            let pols: Vec<u8> = lits.iter().map(|&(_, p)| u8::from(p)).collect();
            Clause::mk(
                LArray::from_vec(lits.iter().map(|&(a, _)| LNat::from_u64(a)).collect()),
                lean_types::ByteArray::from_obj(LByteArray::from_slice(&pols).into_obj()),
            )
        };
        CNF::mk(LArray::from_vec(
            clauses.iter().map(|c| clause(c)).collect(),
        ))
    }

    fn empty(hints: &[u64]) -> IntAction {
        let hints = hints.iter().map(|&h| LNat::from_u64(h)).collect();
        IntAction::add_empty(LNat::from_u64(0), LArray::from_vec(hints))
    }

    /// spec 028 FR3: a refutation is one whatever its atoms are, and a certificate Lean's parser rejects
    /// proves nothing.
    #[test]
    fn an_atom_of_any_size_has_a_verdict() {
        for a in [0, 1 << 24, 1 << 31, u64::MAX] {
            let x = cnf(&[&[(a, true)], &[(a, false)]]);
            assert!(verify_cert(x.clone(), LString::new("3 0 1 2 0\n")), "{a}");
            assert!(!verify_cert(x.clone(), LString::new("not a proof")));
            assert!(!check(&LArray::from_vec(Vec::new()), x.clone()));
            assert!(check(&LArray::from_vec(vec![empty(&[1, 2])]), x), "{a}");
            let y = cnf(&[&[(a, true)], &[(a - a % 2 + (a + 1) % 2, false)]]);
            assert!(!check(&LArray::from_vec(vec![empty(&[1, 2])]), y), "{a}");
        }
    }

    /// spec 028 FR3: a clause that is many of the formula's takes the room of one, as in Lean, and so do
    /// many over the same two arrays; each of them has its number: 2^17 times 2^13 literals would be 4 GiB.
    #[test]
    fn a_clause_that_is_many_is_held_once() {
        fn once(c: &Clause<LNat>) -> Clause<LNat> {
            c.clone()
        }
        fn over_its_arrays(c: &Clause<LNat>) -> Clause<LNat> {
            let view = c.view();
            Clause::mk(view.atoms.clone(), view.polarities.clone())
        }
        many_are_held_once(once);
        many_are_held_once(over_its_arrays);
    }

    fn many_are_held_once(again: fn(&Clause<LNat>) -> Clause<LNat>) {
        let two = cnf(&[&[(0, true)], &[(0, false)]]);
        let lits: Vec<(u64, bool)> = (0..1 << 13).map(|a| (a + 7, true)).collect();
        let wide = cnf(&[&lits])
            .clauses()
            .iter()
            .next()
            .expect("a clause")
            .clone();
        let mut clauses: Vec<_> = two.clauses().iter().cloned().collect();
        clauses.extend((0..1 << 17).map(|_| again(&wide)));
        clauses.push(clauses[0].clone());
        let last = clauses.len() as u64;
        let formula = CNF::mk(LArray::from_vec(clauses));
        let mut p = Problem::new();
        encode_formula(&formula, &mut p).expect("small");
        assert_eq!(p.formula_clauses() as u64, last);
        assert!(p.clause_words() < 1 << 14);
        for (hints, valid) in [(&[1, 2], true), (&[last, 2], true), (&[last - 1, 2], false)] {
            assert_eq!(
                check(&LArray::from_vec(vec![empty(hints)]), formula.clone()),
                valid
            );
        }
    }

    /// spec 028 FR3: atoms and signs are held once each, as in Lean, however many clauses they make: 2^6 lists of
    /// atoms and 2^10 of signs, 2^12 literals long, are 2^16 clauses of 1 GiB.
    #[test]
    fn atoms_and_signs_that_are_many_clauses_are_held_once() {
        let two = cnf(&[&[(0, true)], &[(0, false)]]);
        let list = |k: u64, sign: u64| -> Vec<(u64, bool)> {
            let sign = |i| (i ^ sign) % 7 < 3;
            (0..1 << 12).map(|i| (1 + k + 64 * i, sign(i))).collect()
        };
        let view = |c: &Clause<LNat>| (c.view().atoms.clone(), c.view().polarities.clone());
        let clause =
            |lits: &[(u64, bool)]| view(cnf(&[lits]).clauses().iter().next().expect("one"));
        let atoms: Vec<_> = (0..1 << 6).map(|k| clause(&list(k, 0)).0).collect();
        let signs: Vec<_> = (0..1 << 10).map(|s| clause(&list(0, s)).1).collect();
        let mut clauses: Vec<_> = two.clauses().iter().cloned().collect();
        for a in &atoms {
            clauses.extend(signs.iter().map(|s| Clause::mk(a.clone(), s.clone())));
        }
        let last = clauses.len() as u64;
        let formula = CNF::mk(LArray::from_vec(clauses));
        let mut p = Problem::new();
        encode_formula(&formula, &mut p).expect("small");
        assert_eq!(p.formula_clauses() as u64, last);
        assert!(p.clause_words() < 1 << 20, "{}", p.clause_words());
        for (hints, valid) in [(&[1, 2], true), (&[last, 2], false)] {
            assert_eq!(
                check(&LArray::from_vec(vec![empty(hints)]), formula.clone()),
                valid
            );
        }
    }

    /// spec 028 FR3: hints that are many of a RAT step's groups' take the room of one: 2^17 times 2^13
    /// would be 4 GiB.
    #[test]
    fn hints_that_are_many_groups_are_held_once() {
        let nat = LNat::from_u64;
        let formula = cnf(&[&[(10, false), (11, false)], &[(5, true)], &[(5, false)]]);
        let hints = LArray::from_vec((1..=1 << 13).map(nat).collect());
        let own_pair = || Prod::new(nat(1), hints.clone());
        let pair = own_pair();
        for (pairs, valid) in [
            ((0..1 << 17).map(|_| pair.clone()).collect::<Vec<_>>(), true),
            ((0..1 << 17).map(|_| own_pair()).collect(), true),
            (vec![Prod::new(nat(2), hints.clone())], false),
        ] {
            let step = IntAction::add_rat(
                nat(4),
                LArray::from_vec(vec![LInt::from_i64(11), LInt::from_i64(12)]),
                Prod::new(nat(11), Boxed::new(true)).into_obj(),
                LArray::from_vec(Vec::new()),
                LArray::from_vec(pairs),
            );
            let mut p = Problem::new();
            encode_step(&step, &mut p).expect("small");
            assert!(p.proof_words() < 1 << 19, "{}", p.proof_words());
            let proof = LArray::from_vec(vec![step, empty(&[2, 3])]);
            assert_eq!(check(&proof, formula.clone()), valid);
        }
    }

    /// spec 028 FR3: a proof is read as far as Lean's checker reads it: a step after the first that fails, or
    /// that adds the empty clause, takes no room.
    #[test]
    fn a_proof_is_read_to_its_verdict() {
        let two = cnf(&[&[(0, true)], &[(0, false)]]);
        // A step of 2^20 hints, 2^14 times: 64 GiB.
        let long = empty(&vec![9; 1 << 20]);
        for (first, valid) in [(empty(&[1, 2]), true), (empty(&[1]), false)] {
            let mut steps = vec![first];
            steps.extend(std::iter::repeat_n(long.clone(), 1 << 14));
            assert_eq!(check(&LArray::from_vec(steps), two.clone()), valid);
        }
    }
}
