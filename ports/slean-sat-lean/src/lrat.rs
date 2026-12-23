//! `bv_decide`'s proof checking by slean-sat's flat checker (spec 002 DEC-14, spec 028 FR3):
//! - `Std.Tactic.BVDecide.LRAT.check` (src/Std/Tactic/BVDecide/LRAT/Checker.lean:
//!   `compactLratChecker (CNF.convertLRAT cnf) lratProof = .success`): the proof and the formula
//!   copied once into the flat buffer and checked there;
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
//! buffer cannot hold (spec 028 FR1's `Unsupported`: an input atom beyond 2^31 − 3, for which Lean
//! v4.34.1's checker makes an assignment for each number below it, 16 GiB; 2^32 clauses, words or RAT hint
//! groups) the process ends ([`give_up`], DIFFERENCES.md, spec 028 FR3).

use lean_obj::{Int as LInt, LArray, LString, Nat as LNat, Obj, Value};
use lean_types::lean_std::sat::cnf::basic::{CNF, CNFApi};
use lean_types::lean_std::tactic::bv_decide::lrat::actions::{Action, ActionView};
use lean_types::prelude::*;
use lean_types::{Boxed, List, Prod};
use slean_sat::lrat::{Int, Nat, Problem, Reject, Unsupported};

/// `Std.Tactic.BVDecide.LRAT.IntAction`.
pub type IntAction = Action<LArray<LInt>, LNat>;

/// `n` for slean-sat.
#[inline]
pub fn nat(n: &LNat) -> Nat<'_> {
    match n.to_small() {
        Some(v) => Nat::Small(v as u64),
        None => Nat::Big(n.limbs().expect("a big number")),
    }
}

/// `i` for slean-sat.
#[inline]
pub fn int(i: &LInt) -> Int<'_> {
    match i.to_small() {
        Some(v) => Int::Small(v),
        None => {
            let (negative, limbs) = i.parts().expect("a big number");
            Int::Big {
                positive: !negative,
                limbs,
            }
        }
    }
}

/// Ends the process, for an input whose answer is not known because it takes too much memory (`what`):
/// as running out of it does.
pub fn give_up(what: &'static str) -> ! {
    slean_rt::alloc::too_big(what)
}

/// What the buffers held, or no answer ([`give_up`]).
pub(crate) fn known<T>(r: Result<T, Unsupported>) -> T {
    r.unwrap_or_else(|Unsupported(what)| give_up(what))
}

/// Parses the certificate `bytes` into `p`: whether Lean's parser accepts it.
pub(crate) fn parsed(bytes: &[u8], p: &mut Problem) -> bool {
    match slean_sat::lrat::parse(bytes, p) {
        Ok(_) => true,
        Err(Reject::Lean(_)) => false,
        Err(Reject::Unsupported(u)) => known(Err(u)),
    }
}

/// The formula's clauses into `p` (before any proof step): a `CNF.Clause` is the list of its
/// `(atom, polarity)` literals (src/Std/Sat/CNF/Basic.lean).
fn encode_formula(cnf: &CNF<LNat>, p: &mut Problem) -> Result<(), Unsupported> {
    for c in cnf.clauses().iter() {
        let lits = <List<Prod<LNat, Boxed<bool>>> as Value>::cast_ref(c);
        p.push_formula_clause(lits.iter().map(|l| (nat(l.fst()), l.snd().get())))?;
    }
    Ok(())
}

/// The proof's steps into `p`.
fn encode_proof(proof: &LArray<IntAction>, p: &mut Problem) -> Result<(), Unsupported> {
    for a in proof.iter() {
        match a.view() {
            ActionView::AddEmpty { rup_hints, .. } => {
                p.push_add_empty(rup_hints.iter().map(nat))?
            }
            ActionView::AddRup { c, rup_hints, .. } => {
                p.push_add_rup(c.iter().map(int), rup_hints.iter().map(nat))?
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
                    (nat(pivot.fst()), pivot.snd().get()),
                    rup_hints.iter().map(nat),
                    rat_hints
                        .iter()
                        .map(|g| (nat(g.fst()), g.snd().iter().map(nat))),
                )?
            }
            ActionView::Del { ids } => p.push_del(ids.iter().map(nat))?,
            ActionView::_Phantom(..) => unreachable!(),
        }
    }
    Ok(())
}

/// The formula and the proof in slean-sat's flat buffer.
pub fn encode(proof: &LArray<IntAction>, cnf: &CNF<LNat>) -> Result<Problem, Unsupported> {
    // About two words per literal or hint: a first guess that saves most regrowth.
    let mut p = Problem::with_capacity(4 * (cnf.clauses().len() + 4 * proof.len()));
    encode_formula(cnf, &mut p)?;
    encode_proof(proof, &mut p)?;
    Ok(p)
}

/// Checks `p`, charging heartbeats (spec 001 FR5): one per proof step, fewer than Lean's checker
/// allocates (clause objects for every step), so a runaway proof still counts. Each deletion the
/// checker read of an index past the formula's clauses panics as Lean's `deleteOne` does there
/// (`clauses[id]!`, `lean_array_get_panic`), deleting nothing.
pub(crate) fn check_charged(p: &Problem) -> bool {
    lean_obj::charge(p.steps() as u64);
    let v = slean_sat::lrat::check(p);
    for _ in 0..v.out_of_bounds_deletes {
        lean_obj::lean_h::panic_fn_borrowed(
            &Obj::boxed(0),
            LString::new("Error: index out of bounds"),
        );
    }
    v.valid
}

/// `LRAT.check proof cnf`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.LRAT.check", boxed)]
pub fn check(proof: &LArray<IntAction>, cnf: CNF<LNat>) -> bool {
    check_charged(&known(encode(proof, &cnf)))
}

/// `Reflect.verifyCert cnf cert`: `match LRAT.parseLRATProof cert.toUTF8 with | .ok p =>
/// LRAT.check p cnf | .error _ => false`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.Reflect.verifyCert", boxed)]
pub fn verify_cert(cnf: CNF<LNat>, cert: &LString) -> bool {
    let bytes = cert.as_str().as_bytes();
    // The text certificate takes about 3 bytes per word.
    let mut p = Problem::with_capacity(4 * cnf.clauses().len() + bytes.len() / 3);
    // Lean parses the certificate first: one its parser rejects is false whatever the formula is.
    let formula = encode_formula(&cnf, &mut p);
    if formula.is_err() {
        p = Problem::new();
    }
    if !parsed(bytes, &mut p) {
        return false;
    }
    known(formula);
    check_charged(&p)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cnf(clauses: &[&[(u64, bool)]]) -> CNF<LNat> {
        let clause = |lits: &[(u64, bool)]| {
            List::from_vec(
                lits.iter()
                    .map(|&(a, b)| Prod::new(LNat::from_u64(a), Boxed::new(b)))
                    .collect(),
            )
            .into_obj()
        };
        CNF::mk(LArray::from_vec(
            clauses.iter().map(|c| clause(c)).collect(),
        ))
    }

    /// spec 028 FR3: a refutation is accepted, and a certificate Lean's parser rejects proves nothing,
    /// whatever the formula is; a formula the buffer cannot hold has no verdict.
    #[test]
    fn what_the_parser_rejects_is_false_whatever_the_formula() {
        let x = cnf(&[&[(0, true)], &[(0, false)]]);
        assert!(verify_cert(x.clone(), &LString::new("3 0 1 2 0\n")));
        assert!(!verify_cert(x, &LString::new("not a proof")));
        let big = cnf(&[&[(1 << 31, true)], &[(1 << 31, false)]]);
        assert!(!verify_cert(big.clone(), &LString::new("not a proof")));
        assert!(encode(&LArray::from_vec(Vec::new()), &big).is_err());
    }
}
