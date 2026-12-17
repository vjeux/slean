//! The `Sym.Arith` class instances of grind's ring solver monads, as implementations of
//! slean-sym's [`ArithM`]: Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/RingM.lean`,
//! `src/Lean/Meta/Tactic/Grind/Arith/CommRing/SemiringM.lean`, `src/Lean/Meta/Tactic/Grind/Arith/CommRing/NonCommRingM.lean`, `src/Lean/Meta/Tactic/Grind/Arith/CommRing/NonCommSemiringM.lean` and `src/Lean/Meta/Tactic/Grind/Arith/CommRing/PP.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0). `ProofM`'s are `RingM`'s, lifted.
//!
//! Each monad is wrapped in a local type (the trait and the monad types are both foreign here).
//! `MonadRing`/`MonadSemiring` come from `MonadCommRing`/`MonadCommSemiring` where Lean derives
//! them (`MonadRing.lean`'s and `MonadSemiring.lean`'s generic instances).

use crate::grind::arith::comm_ring::types::{
    CompatCommRingStateApi as _, CompatRingStateApi as _, comm_ring_state_to_ring,
    comm_ring_state_vars, comm_ring_state_with_to_ring,
};
use crate::grind::arith::comm_ring::{non_comm, ring_m, semiring_m};
use crate::grind::handles::Res;
use crate::sym::arith::monad::{ArithM, no_instance};
use lean_obj::Nat;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::arith::types::{
    CommRing, CommRingApi as _, CommSemiring, CommSemiringApi as _, Ring, Semiring,
};
use lean_types::monad::{GoalM, MetaM, NonCommRingM, NonCommSemiringM, RingM, SemiringM};
use lean_types::prelude::*;
use slean_rt::containers::{PersistentArrayExt, PersistentHashMapExt};

/// `mkVar e` at a solver monad: `e` must already be internalized (its `ENode`s exist).
macro_rules! solver_mk_var {
    ($self:ident, $e:ident, $what:literal, $core:ident) => {{
        if !crate::grind::goal_types::already_internalized($self.0.inner_mut(), $e)? {
            return not_internalized($self.0.inner_mut(), $what, $e);
        }
        $core($self.0, $e)
    }};
}

/// `canonExpr e` in the solver monads: `shareCommon (← canon e)`.
pub(crate) fn goal_canon_expr(g: &mut GoalM<'_>, e: Expr) -> Res<Expr> {
    let e = crate::sym::canon::sym_canon(crate::grind::handles::sym(g), e)?;
    crate::sym::sym_m::share_common(crate::grind::handles::sym(g), e)
}

/// `synthInstance? e` in the solver monads: `Grind.synthInstance? e` (`Sym.synthInstance?`).
pub(crate) fn goal_synth_instance_q(g: &mut GoalM<'_>, ty: Expr) -> Res<Option<Expr>> {
    let r = crate::sym::synth_instance::synth_instance_q(crate::grind::handles::sym(g), ty)?;
    Ok(r.get().cloned())
}

/// `vars[x]!` (Lean's out-of-bounds panic, then `default`).
pub(crate) fn vars_get_bang(vars: &PersistentArray<Expr>, x: &Nat) -> Expr {
    match x.to_small().and_then(|i| vars.get(i)) {
        Some(v) => v.clone(),
        None => ::lean_obj::retype(slean_init::core_data::init::prelude::panic(
            ::lean_obj::retype_ref(crate::lean_globals::lean::expr::INST_INHABITED_EXPR.get()),
            lean_obj::LString::new("PANIC at outOfBounds Init.GetElem:18:2: index out of bounds"),
        )),
    }
}

/// `RingM`'s instances: `MonadCanon`, `MonadCommRing` (and `MonadRing` from it), `MonadGetVar`.
pub struct RingArith<'b, 'a>(pub &'b mut RingM<'a>);

impl<'b, 'a> ArithM<'a> for RingArith<'b, 'a> {
    fn meta(&mut self) -> &mut MetaM<'a> {
        crate::grind::handles::meta(self.0.inner_mut())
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
            <PersistentArray<Expr> as lean_obj::Value>::cast_ref(comm_ring_state_vars(&s)),
            x,
        ))
    }
    fn mk_var(&mut self, e: &Expr) -> Res<Nat> {
        solver_mk_var!(self, e, "ring", ring_mk_var_core)
    }
    fn report_issue_if_verbose(&mut self, msg: lean_types::lean::message::MessageData) -> Res<()> {
        goal_report_issue_if_verbose(self.0.inner_mut(), msg)
    }
}

/// `SemiringM`'s instances: `MonadCanon`, `MonadCommSemiring` (and `MonadSemiring` from it),
/// `MonadCommRing` (the semiring's ring envelope, and `MonadRing` from it).
pub struct SemiringArith<'b, 'a>(pub &'b mut SemiringM<'a>);

impl<'b, 'a> ArithM<'a> for SemiringArith<'b, 'a> {
    fn meta(&mut self) -> &mut MetaM<'a> {
        crate::grind::handles::meta(self.0.inner_mut())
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
    fn mk_var(&mut self, e: &Expr) -> Res<Nat> {
        solver_mk_var!(self, e, "semiring", semiring_mk_s_var_core)
    }
    fn report_issue_if_verbose(&mut self, msg: lean_types::lean::message::MessageData) -> Res<()> {
        goal_report_issue_if_verbose(self.0.inner_mut(), msg)
    }
}

/// `NonCommRingM`'s instances: `MonadCanon`, `MonadRing`, `MonadGetVar`.
pub struct NcRingArith<'b, 'a>(pub &'b mut NonCommRingM<'a>);

impl<'b, 'a> ArithM<'a> for NcRingArith<'b, 'a> {
    fn meta(&mut self) -> &mut MetaM<'a> {
        crate::grind::handles::meta(self.0.inner_mut())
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
    fn mk_var(&mut self, e: &Expr) -> Res<Nat> {
        solver_mk_var!(self, e, "ring", nc_ring_mk_var_core)
    }
    fn report_issue_if_verbose(&mut self, msg: lean_types::lean::message::MessageData) -> Res<()> {
        goal_report_issue_if_verbose(self.0.inner_mut(), msg)
    }
}

/// `NonCommSemiringM`'s instances: `MonadCanon`, `MonadSemiring`.
pub struct NcSemiringArith<'b, 'a>(pub &'b mut NonCommSemiringM<'a>);

impl<'b, 'a> ArithM<'a> for NcSemiringArith<'b, 'a> {
    fn meta(&mut self) -> &mut MetaM<'a> {
        crate::grind::handles::meta(self.0.inner_mut())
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
    fn mk_var(&mut self, e: &Expr) -> Res<Nat> {
        solver_mk_var!(self, e, "semiring", nc_semiring_mk_s_var_core)
    }
    fn report_issue_if_verbose(&mut self, msg: lean_types::lean::message::MessageData) -> Res<()> {
        goal_report_issue_if_verbose(self.0.inner_mut(), msg)
    }
}

// ---------------------------------------------------------------------------------------------
// `MonadMkVar`: `mkVar e := do unless (← alreadyInternalized e) do throwError …; mkVarCore e`
// (`mkSVarCore` for the semirings), the generic `mkVarCore`/`mkSVarCore` written per monad.
// ---------------------------------------------------------------------------------------------

use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};

/// The "not internalized" error of a ring (`what` = "ring") or semiring term.
fn not_internalized<T>(g: &mut GoalM<'_>, what: &str, e: &Expr) -> Res<T> {
    crate::grind::handles::throw_error(
        g,
        crate::m!(
            format!("`grind` internal error, {what} term has not been internalized"),
            crate::core::rt::message::indent_expr(e)
        ),
    )
}

/// `varMap.find? { expr := e }`.
fn find_var(var_map: &lean_obj::Obj, e: &Expr) -> Option<Nat> {
    <PersistentHashMap<ExprPtr, Nat> as lean_obj::Value>::cast_ref(var_map)
        .find(&ExprPtr::mk(e.clone()))
        .cloned()
}

/// `{ s with vars := s.vars.push e, varMap := s.varMap.insert { expr := e } var }`'s two fields.
fn push_var(vars: &lean_obj::Obj, var_map: &lean_obj::Obj, e: &Expr, var: &Nat) -> (Obj, Obj) {
    let vars = PersistentArray::<Expr>::from_obj(vars.clone()).push(e.clone());
    let var_map = PersistentHashMap::<ExprPtr, Nat>::from_obj(var_map.clone())
        .insert(ExprPtr::mk(e.clone()), var.clone());
    (vars.into_obj(), var_map.into_obj())
}

use lean_obj::Obj;

/// `ringExt.markTerm e`.
fn mark_ring_term(g: &mut GoalM<'_>, e: &Expr) -> Res<()> {
    crate::grind::solver_ext::entry_mark_term(
        g,
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(
            crate::lean_globals::lean::meta::tactic::grind::arith::comm_ring::types::RING_EXT
                .get()
                .clone(),
        )),
        e.clone(),
    )?;
    Ok(())
}

/// `mkVarCore e` at `RingM` (`MonadRingState` from `MonadCommRingState`; `setTermRingId`).
fn ring_mk_var_core(m: &mut RingM<'_>, e: &Expr) -> Res<Nat> {
    let s = comm_ring_state_to_ring(&ring_m::get_comm_ring_state(m)?).clone();
    if let Some(var) = find_var(s.var_map(), e) {
        return Ok(var);
    }
    let var = Nat::from_u64(PersistentArrayExt::size(
        <PersistentArray<Expr> as lean_obj::Value>::cast_ref(s.vars()),
    ) as u64);
    super::types::modify_comm_ring_state(m, |cs| {
        let rs = comm_ring_state_to_ring(&cs).clone();
        let (vars, var_map) = push_var(rs.vars(), rs.var_map(), e, &var);
        comm_ring_state_with_to_ring(cs, rs.with_vars(vars).with_var_map(var_map))
    });
    ring_m::set_term_ring_id(m, e.clone())?;
    mark_ring_term(m.inner_mut(), e)?;
    Ok(var)
}

/// `mkVarCore e` at `NonCommRingM`.
fn nc_ring_mk_var_core(m: &mut NonCommRingM<'_>, e: &Expr) -> Res<Nat> {
    let s = non_comm::nc_get_ring_state(m)?;
    if let Some(var) = find_var(s.var_map(), e) {
        return Ok(var);
    }
    let var = Nat::from_u64(PersistentArrayExt::size(
        <PersistentArray<Expr> as lean_obj::Value>::cast_ref(s.vars()),
    ) as u64);
    super::types::modify_nc_ring_state(m, |rs| {
        let (vars, var_map) = push_var(rs.vars(), rs.var_map(), e, &var);
        rs.with_vars(vars).with_var_map(var_map)
    });
    non_comm::set_term_non_comm_ring_id(m, e.clone())?;
    mark_ring_term(m.inner_mut(), e)?;
    Ok(var)
}

/// `mkSVarCore e` at `SemiringM`.
fn semiring_mk_s_var_core(m: &mut SemiringM<'_>, e: &Expr) -> Res<Nat> {
    use super::types::{
        comm_semiring_state_var_map, comm_semiring_state_vars,
        comm_semiring_state_with_vars_and_map,
    };
    let s = semiring_m::get_semiring_state(m)?;
    if let Some(var) = find_var(comm_semiring_state_var_map(&s), e) {
        return Ok(var);
    }
    let var = Nat::from_u64(PersistentArrayExt::size(
        <PersistentArray<Expr> as lean_obj::Value>::cast_ref(comm_semiring_state_vars(&s)),
    ) as u64);
    super::types::modify_semiring_state(m, |ss| {
        let (vars, var_map) = push_var(
            comm_semiring_state_vars(&ss),
            comm_semiring_state_var_map(&ss),
            e,
            &var,
        );
        comm_semiring_state_with_vars_and_map(ss, vars, var_map)
    });
    semiring_m::set_term_semiring_id(m, e.clone())?;
    mark_ring_term(m.inner_mut(), e)?;
    Ok(var)
}

/// `mkSVarCore e` at `NonCommSemiringM`.
fn nc_semiring_mk_s_var_core(m: &mut NonCommSemiringM<'_>, e: &Expr) -> Res<Nat> {
    let s = non_comm::nc_get_semiring_state(m)?;
    if let Some(var) = find_var(s.var_map(), e) {
        return Ok(var);
    }
    let var = Nat::from_u64(PersistentArrayExt::size(
        <PersistentArray<Expr> as lean_obj::Value>::cast_ref(s.vars()),
    ) as u64);
    super::types::modify_nc_semiring_state(m, |ss| {
        let (vars, var_map) = push_var(ss.vars(), ss.var_map(), e, &var);
        ss.with_vars(vars).with_var_map(var_map)
    });
    non_comm::set_term_non_comm_semiring_id(m, e.clone())?;
    mark_ring_term(m.inner_mut(), e)?;
    Ok(var)
}

/// `reportIssue! msg` in a solver monad (through its `SymM` layer).
pub(crate) fn goal_report_issue_if_verbose(
    g: &mut GoalM<'_>,
    msg: lean_types::lean::message::MessageData,
) -> Res<()> {
    crate::sym::sym_m::report_issue_if_verbose(crate::grind::handles::sym(g), msg)
}
