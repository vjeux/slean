//! The `Sym.Arith` class instances of grind's ring solver monads, as implementations of
//! slean-sym's [`ArithM`]: Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/RingM.lean`,
//! `SemiringM.lean`, `NonCommRingM.lean`, `NonCommSemiringM.lean` and `PP.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0). `ProofM`'s are `RingM`'s, lifted.
//!
//! Each monad is wrapped in a local type (the trait and the monad types are both foreign here).
//! `MonadRing`/`MonadSemiring` come from `MonadCommRing`/`MonadCommSemiring` where Lean derives
//! them (`MonadRing.lean`'s and `MonadSemiring.lean`'s generic instances).

use crate::arith::comm_ring::{non_comm, ring_m, semiring_m};
use crate::handles::Res;
use lean_containers::PersistentArrayExt;
use lean_obj::Nat;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::arith::types::{
    CommRing, CommRingApi as _, CommSemiring, CommSemiringApi as _, Ring, Semiring,
};
use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{
    CommRingStateApi as _, RingStateApi as _,
};
use lean_types::monad::{GoalM, MetaM, NonCommRingM, NonCommSemiringM, RingM, SemiringM};
use lean_types::prelude::*;
use slean_sym::arith::monad::{ArithM, no_instance};

/// `canonExpr e` in the solver monads: `shareCommon (← canon e)`.
fn goal_canon_expr(g: &mut GoalM<'_>, e: Expr) -> Res<Expr> {
    let e = lean_calls::lean::meta::sym::canon::sym_canon(crate::handles::sym(g), e)?;
    lean_calls::lean::meta::sym::sym_m::share_common(crate::handles::sym(g), e)
}

/// `synthInstance? e` in the solver monads: `Grind.synthInstance? e` (`Sym.synthInstance?`).
fn goal_synth_instance_q(g: &mut GoalM<'_>, ty: Expr) -> Res<Option<Expr>> {
    let r =
        lean_calls::lean::meta::sym::synth_instance::synth_instance_q(crate::handles::sym(g), ty)?;
    Ok(r.get().cloned())
}

/// `vars[x]!` (Lean's out-of-bounds panic, then `default`).
fn vars_get_bang(vars: &PersistentArray<Expr>, x: &Nat) -> Expr {
    match x.to_small().and_then(|i| vars.get(i)) {
        Some(v) => v.clone(),
        None => lean_calls::init::prelude::panic(
            lean_calls::lean::expr::INST_INHABITED_EXPR.get(),
            lean_obj::LString::new("PANIC at outOfBounds Init.GetElem:18:2: index out of bounds"),
        ),
    }
}

/// `RingM`'s instances: `MonadCanon`, `MonadCommRing` (and `MonadRing` from it), `MonadGetVar`.
pub struct RingArith<'b, 'a>(pub &'b mut RingM<'a>);

impl<'b, 'a> ArithM<'a> for RingArith<'b, 'a> {
    fn meta(&mut self) -> &mut MetaM<'a> {
        crate::handles::meta(self.0.inner_mut())
    }
    fn canon_expr(&mut self, e: Expr) -> Res<Expr> {
        goal_canon_expr(self.0.inner_mut(), e)
    }
    fn synth_instance_q(&mut self, ty: Expr) -> Res<Option<Expr>> {
        goal_synth_instance_q(self.0.inner_mut(), ty)
    }
    fn get_ring(&mut self) -> Res<Ring> {
        Ok(ring_m::get_comm_ring(self.0)?.to_ring().clone())
    }
    fn modify_ring(&mut self, f: impl FnOnce(Ring) -> Ring) -> Res<()> {
        ring_m::modify_comm_ring(self.0, |s| {
            let r = f(s.to_ring().clone());
            s.with_to_ring(r)
        });
        Ok(())
    }
    fn get_comm_ring(&mut self) -> Res<CommRing> {
        ring_m::get_comm_ring(self.0)
    }
    fn modify_comm_ring(&mut self, f: impl FnOnce(CommRing) -> CommRing) -> Res<()> {
        ring_m::modify_comm_ring(self.0, f);
        Ok(())
    }
    fn get_semiring(&mut self) -> Res<Semiring> {
        no_instance(self.meta(), "MonadSemiring RingM")
    }
    fn modify_semiring(&mut self, _: impl FnOnce(Semiring) -> Semiring) -> Res<()> {
        no_instance(self.meta(), "MonadSemiring RingM")
    }
    fn get_comm_semiring(&mut self) -> Res<CommSemiring> {
        no_instance(self.meta(), "MonadCommSemiring RingM")
    }
    fn modify_comm_semiring(&mut self, _: impl FnOnce(CommSemiring) -> CommSemiring) -> Res<()> {
        no_instance(self.meta(), "MonadCommSemiring RingM")
    }
    fn get_var(&mut self, x: &Nat) -> Res<Expr> {
        let s = ring_m::get_comm_ring_state(self.0)?;
        Ok(vars_get_bang(
            <PersistentArray<Expr> as lean_obj::Value>::cast_ref(s.to_ring_state().vars()),
            x,
        ))
    }
}

/// `SemiringM`'s instances: `MonadCanon`, `MonadCommSemiring` (and `MonadSemiring` from it),
/// `MonadCommRing` (the semiring's ring envelope, and `MonadRing` from it).
pub struct SemiringArith<'b, 'a>(pub &'b mut SemiringM<'a>);

impl<'b, 'a> ArithM<'a> for SemiringArith<'b, 'a> {
    fn meta(&mut self) -> &mut MetaM<'a> {
        crate::handles::meta(self.0.inner_mut())
    }
    fn canon_expr(&mut self, e: Expr) -> Res<Expr> {
        goal_canon_expr(self.0.inner_mut(), e)
    }
    fn synth_instance_q(&mut self, ty: Expr) -> Res<Option<Expr>> {
        goal_synth_instance_q(self.0.inner_mut(), ty)
    }
    fn get_ring(&mut self) -> Res<Ring> {
        Ok(semiring_m::get_comm_ring(self.0)?.to_ring().clone())
    }
    fn modify_ring(&mut self, f: impl FnOnce(Ring) -> Ring) -> Res<()> {
        semiring_m::modify_comm_ring(self.0, |s| {
            let r = f(s.to_ring().clone());
            s.with_to_ring(r)
        })
    }
    fn get_comm_ring(&mut self) -> Res<CommRing> {
        semiring_m::get_comm_ring(self.0)
    }
    fn modify_comm_ring(&mut self, f: impl FnOnce(CommRing) -> CommRing) -> Res<()> {
        semiring_m::modify_comm_ring(self.0, f)
    }
    fn get_semiring(&mut self) -> Res<Semiring> {
        Ok(semiring_m::get_comm_semiring(self.0)?.to_semiring().clone())
    }
    fn modify_semiring(&mut self, f: impl FnOnce(Semiring) -> Semiring) -> Res<()> {
        semiring_m::modify_comm_semiring(self.0, |s| {
            let r = f(s.to_semiring().clone());
            s.with_to_semiring(r)
        })
    }
    fn get_comm_semiring(&mut self) -> Res<CommSemiring> {
        semiring_m::get_comm_semiring(self.0)
    }
    fn modify_comm_semiring(&mut self, f: impl FnOnce(CommSemiring) -> CommSemiring) -> Res<()> {
        semiring_m::modify_comm_semiring(self.0, f)
    }
    fn get_var(&mut self, _: &Nat) -> Res<Expr> {
        no_instance(self.meta(), "MonadGetVar SemiringM")
    }
}

/// `NonCommRingM`'s instances: `MonadCanon`, `MonadRing`, `MonadGetVar`.
pub struct NcRingArith<'b, 'a>(pub &'b mut NonCommRingM<'a>);

impl<'b, 'a> ArithM<'a> for NcRingArith<'b, 'a> {
    fn meta(&mut self) -> &mut MetaM<'a> {
        crate::handles::meta(self.0.inner_mut())
    }
    fn canon_expr(&mut self, e: Expr) -> Res<Expr> {
        goal_canon_expr(self.0.inner_mut(), e)
    }
    fn synth_instance_q(&mut self, ty: Expr) -> Res<Option<Expr>> {
        goal_synth_instance_q(self.0.inner_mut(), ty)
    }
    fn get_ring(&mut self) -> Res<Ring> {
        non_comm::nc_get_ring(self.0)
    }
    fn modify_ring(&mut self, f: impl FnOnce(Ring) -> Ring) -> Res<()> {
        non_comm::nc_modify_ring(self.0, f);
        Ok(())
    }
    fn get_comm_ring(&mut self) -> Res<CommRing> {
        no_instance(self.meta(), "MonadCommRing NonCommRingM")
    }
    fn modify_comm_ring(&mut self, _: impl FnOnce(CommRing) -> CommRing) -> Res<()> {
        no_instance(self.meta(), "MonadCommRing NonCommRingM")
    }
    fn get_semiring(&mut self) -> Res<Semiring> {
        no_instance(self.meta(), "MonadSemiring NonCommRingM")
    }
    fn modify_semiring(&mut self, _: impl FnOnce(Semiring) -> Semiring) -> Res<()> {
        no_instance(self.meta(), "MonadSemiring NonCommRingM")
    }
    fn get_comm_semiring(&mut self) -> Res<CommSemiring> {
        no_instance(self.meta(), "MonadCommSemiring NonCommRingM")
    }
    fn modify_comm_semiring(&mut self, _: impl FnOnce(CommSemiring) -> CommSemiring) -> Res<()> {
        no_instance(self.meta(), "MonadCommSemiring NonCommRingM")
    }
    fn get_var(&mut self, x: &Nat) -> Res<Expr> {
        let s = non_comm::nc_get_ring_state(self.0)?;
        Ok(vars_get_bang(
            <PersistentArray<Expr> as lean_obj::Value>::cast_ref(s.vars()),
            x,
        ))
    }
}

/// `NonCommSemiringM`'s instances: `MonadCanon`, `MonadSemiring`.
pub struct NcSemiringArith<'b, 'a>(pub &'b mut NonCommSemiringM<'a>);

impl<'b, 'a> ArithM<'a> for NcSemiringArith<'b, 'a> {
    fn meta(&mut self) -> &mut MetaM<'a> {
        crate::handles::meta(self.0.inner_mut())
    }
    fn canon_expr(&mut self, e: Expr) -> Res<Expr> {
        goal_canon_expr(self.0.inner_mut(), e)
    }
    fn synth_instance_q(&mut self, ty: Expr) -> Res<Option<Expr>> {
        goal_synth_instance_q(self.0.inner_mut(), ty)
    }
    fn get_ring(&mut self) -> Res<Ring> {
        no_instance(self.meta(), "MonadRing NonCommSemiringM")
    }
    fn modify_ring(&mut self, _: impl FnOnce(Ring) -> Ring) -> Res<()> {
        no_instance(self.meta(), "MonadRing NonCommSemiringM")
    }
    fn get_comm_ring(&mut self) -> Res<CommRing> {
        no_instance(self.meta(), "MonadCommRing NonCommSemiringM")
    }
    fn modify_comm_ring(&mut self, _: impl FnOnce(CommRing) -> CommRing) -> Res<()> {
        no_instance(self.meta(), "MonadCommRing NonCommSemiringM")
    }
    fn get_semiring(&mut self) -> Res<Semiring> {
        non_comm::nc_get_semiring(self.0)
    }
    fn modify_semiring(&mut self, f: impl FnOnce(Semiring) -> Semiring) -> Res<()> {
        non_comm::nc_modify_semiring(self.0, f);
        Ok(())
    }
    fn get_comm_semiring(&mut self) -> Res<CommSemiring> {
        no_instance(self.meta(), "MonadCommSemiring NonCommSemiringM")
    }
    fn modify_comm_semiring(&mut self, _: impl FnOnce(CommSemiring) -> CommSemiring) -> Res<()> {
        no_instance(self.meta(), "MonadCommSemiring NonCommSemiringM")
    }
    fn get_var(&mut self, _: &Nat) -> Res<Expr> {
        no_instance(self.meta(), "MonadGetVar NonCommSemiringM")
    }
}
