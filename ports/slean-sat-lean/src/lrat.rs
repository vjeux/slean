//! `bv_decide`'s proof checking by slean-sat's flat checker (spec 002 DEC-14, spec 028 FR3):
//! - `Std.Tactic.BVDecide.LRAT.Internal.check` (src/Std/Tactic/BVDecide/LRAT/Internal/Checker.lean),
//!   the checker behind `LRAT.check`: the proof and the formula copied once into the flat buffer
//!   and checked there;
//! - `Std.Tactic.BVDecide.Reflect.verifyCert` (src/Std/Tactic/BVDecide/Reflect.lean), which
//!   `verifyBVExpr` calls when `bv_decide`'s proof term is evaluated: the certificate parsed straight
//!   into the buffer (slean-sat's parser, which accepts what `LRAT.parseLRATProof` accepts), with no
//!   `Array IntAction` in between.
//!
//! (Both files Copyright (c) 2024-2026 Lean FRO, LLC, Apache 2.0.) A certificate slean-sat's
//! parser rejects is one Lean's parser rejects (spec 028 FR2): `verifyCert` is false. An input the
//! buffer cannot hold (spec 028 FR1's `Unsupported`: an atom beyond 2^31 − 2, 2^32 clauses, words
//! or RAT hint groups) is rejected too, where Lean's checker would allocate an assignment per atom
//! (DIFFERENCES.md, spec 028 FR3); no compiled checker runs.

use lean_obj::{Int as LInt, LArray, LByteArray, LString, Nat as LNat, Value};
use lean_types::lean_std::internal::sat::cnf::basic::{CNF, CNFApi};
use lean_types::lean_std::tactic::bv_decide::lrat::actions::{Action, ActionView};
use lean_types::prelude::*;
use lean_types::{Boxed, Prod};
use slean_sat::lrat::{Int, Nat, Problem, Unsupported};

/// `Std.Tactic.BVDecide.LRAT.IntAction`.
pub type IntAction = Action<LArray<LInt>, LNat>;

#[inline]
fn nat(n: &LNat) -> Nat {
    n.to_small().map_or(Nat::Big, |v| Nat::Small(v as u64))
}

#[inline]
fn int(i: &LInt) -> Int {
    match i.to_small() {
        Some(v) => Int::Small(v),
        None => Int::Big {
            positive: i.parts().is_some_and(|(neg, _)| !neg),
        },
    }
}

/// The formula's clauses into `p` (before any proof step).
fn encode_formula(cnf: &CNF<LNat>, p: &mut Problem) -> Result<(), Unsupported> {
    for c in cnf.clauses().iter() {
        let view = c.view();
        let pols = <LByteArray as Value>::cast_ref(view.polarities.as_obj()).as_slice();
        // `CNF.Clause` keeps one polarity per atom (`size_polarities`).
        if pols.len() != view.atoms.len() {
            return Err(Unsupported(
                "a clause whose polarities do not match its atoms",
            ));
        }
        p.push_formula_clause(view.atoms.iter().zip(pols).map(|(a, &b)| (nat(a), b == 1)))?;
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
/// allocates (clause objects and hash maps for every step), so a runaway proof still counts.
pub(crate) fn check_charged(p: &Problem) -> bool {
    lean_obj::charge(p.steps() as u64);
    slean_sat::lrat::check(p).valid
}

/// `Internal.check proof cnf`; false for an input the buffer cannot hold (spec 028 FR3).
#[lean_obj::lean_export("Std.Tactic.BVDecide.LRAT.Internal.check", boxed)]
pub fn check(proof: &LArray<IntAction>, cnf: CNF<LNat>) -> bool {
    match encode(proof, &cnf) {
        Ok(p) => check_charged(&p),
        Err(_) => false,
    }
}

/// `Reflect.verifyCert cnf cert`: `match LRAT.parseLRATProof cert.toUTF8 with | .ok p =>
/// `verifyCert` certificate parameter: owned `LString` in >= v4.36, borrowed `&LString` in
/// <= v4.35 (spec 036 FR4).
type CertArg<'a> = LString;

/// LRAT.check p cnf | .error _ => false`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.Reflect.verifyCert", boxed)]
pub fn verify_cert(cnf: CNF<LNat>, cert: CertArg<'_>) -> bool {
    let cert_ref: &LString = &cert;
    let bytes = cert_ref.as_str().as_bytes();
    // The text certificate takes about 3 bytes per word.
    let mut p = Problem::with_capacity(4 * cnf.clauses().len() + bytes.len() / 3);
    // A formula the buffer cannot hold, or a certificate Lean's parser rejects (`.error _ =>
    // false`, which slean-sat's parser reproduces: spec 028 FR2), is false (spec 028 FR3).
    encode_formula(&cnf, &mut p).is_ok()
        && slean_sat::lrat::parse(bytes, &mut p).is_ok()
        && check_charged(&p)
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_types::lean_std::internal::sat::cnf::basic::{Clause, ClauseApi};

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

    /// spec 028 FR3: an input the flat encoding refuses (an atom beyond 2^31 − 2) is rejected, and
    /// so is a certificate the parser rejects; no compiled checker runs. A refutation the buffer
    /// holds is still accepted.
    #[test]
    fn refused_inputs_are_rejected() {
        let x = cnf(&[&[(0, true)], &[(0, false)]]);
        assert!(verify_cert(x.clone(), LString::new("3 0 1 2 0\n")));
        assert!(!verify_cert(x, LString::new("not a proof")));
        let big = cnf(&[&[(1 << 31, true)], &[(1 << 31, false)]]);
        assert!(!check(&LArray::from_vec(Vec::new()), big.clone()));
        assert!(!verify_cert(big, LString::new("3 0 1 2 0\n")));
    }
}
