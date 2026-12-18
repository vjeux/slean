//! The instances of grind's ring solver monads (Lean v4.35.0's
//! `src/Lean/Meta/Tactic/Grind/Arith/CommRing/RingM.lean`, `SemiringM.lean`, `NonCommRingM.lean`
//! and `NonCommSemiringM.lean`, Copyright Amazon.com, Inc. or its affiliates, Apache 2.0) as
//! implementations of [`RingOps`]: the classes `Sym.Arith.MonadCanon`
//! (`src/Lean/Meta/Sym/Arith/MonadCanon.lean`), `MonadRing`/`MonadCommRing`
//! (`CommRing/MonadRing.lean`), `MonadSemiring`/`MonadCommSemiring` (`CommRing/MonadSemiring.lean`)
//! and `MonadSetTermId` (`CommRing/RingM.lean`) as one Rust trait, with the `GoalM` layer of the
//! monads that lift it. `MonadRing` comes from `MonadCommRing` and `MonadSemiring` from
//! `MonadCommSemiring` where Lean derives them (`MonadRing.lean`'s and `MonadSemiring.lean`'s
//! generic instances).
//!
//! A monad that has no instance of one of the classes answers its methods with an internal error:
//! the Lean functions taking that class are never instantiated at it.

use crate::grind::arith::comm_ring::{non_comm, ring_m, semiring_m};
use crate::grind::handles::Res;
use lean_obj::Nat;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{
    CommRing, CommRingApi as _, CommSemiring, CommSemiringApi as _, Ring, RingApi as _, Semiring,
    SemiringApi as _,
};
use lean_types::monad::{GoalM, MetaM, NonCommRingM, NonCommSemiringM, RingM, SemiringM};
use lean_types::prelude::*;
use slean_rt::containers::{PersistentArrayExt, PersistentHashMapExt};

/// The operations of `MonadCanon`, `MonadRing`, `MonadCommRing`, `MonadSemiring`,
/// `MonadCommSemiring` and `MonadSetTermId`, the `MetaM` layer the functions check instances
/// and raise errors in, and the `GoalM` layer (`MonadLiftT GoalM`) where the monad has one.
pub trait RingOps<'a> {
    /// The `MetaM` layer.
    fn meta(&mut self) -> &mut MetaM<'a>;
    /// The `GoalM` layer (`MonadLiftT GoalM m`), if the monad lifts it.
    fn goal(&mut self) -> Option<&mut GoalM<'a>>;
    /// `canonExpr e` (`MonadCanon`).
    fn canon_expr(&mut self, e: Expr) -> Res<Expr>;
    /// `MonadCanon.synthInstance? type`.
    fn synth_instance_q(&mut self, ty: Expr) -> Res<Option<Expr>>;
    /// `getRing` (`MonadRing`).
    fn get_ring(&mut self) -> Res<Ring>;
    /// `modifyRing f` (`MonadRing`).
    fn modify_ring(&mut self, f: impl FnOnce(Ring) -> Ring) -> Res<()>;
    /// `getCommRing` (`MonadCommRing`).
    fn get_comm_ring(&mut self) -> Res<CommRing>;
    /// `modifyCommRing f` (`MonadCommRing`).
    fn modify_comm_ring(&mut self, f: impl FnOnce(CommRing) -> CommRing) -> Res<()>;
    /// `getSemiring` (`MonadSemiring`).
    fn get_semiring(&mut self) -> Res<Semiring>;
    /// `modifySemiring f` (`MonadSemiring`).
    fn modify_semiring(&mut self, f: impl FnOnce(Semiring) -> Semiring) -> Res<()>;
    /// `getCommSemiring` (`MonadCommSemiring`).
    fn get_comm_semiring(&mut self) -> Res<CommSemiring>;
    /// `modifyCommSemiring f` (`MonadCommSemiring`).
    fn modify_comm_semiring(&mut self, f: impl FnOnce(CommSemiring) -> CommSemiring) -> Res<()>;
    /// `MonadSetTermId.setTermId e`.
    fn set_term_id(&mut self, e: Expr) -> Res<()>;
}

/// An internal error for a class the monad has no instance of.
pub fn no_instance<T>(m: &mut MetaM<'_>, class: &str) -> Res<T> {
    crate::meta::imports::throw_error_meta(
        m,
        crate::m!(format!(
            "internal error: `grind` ring function called without a `{class}` instance"
        )),
    )
}

/// The `GoalM` layer of a monad that lifts it (`MonadLiftT GoalM m`).
pub fn goal_of<'s, 'a, M: RingOps<'a>>(m: &'s mut M) -> Res<&'s mut GoalM<'a>> {
    if m.goal().is_none() {
        return no_instance(m.meta(), "MonadLiftT GoalM");
    }
    Ok(m.goal().expect("checked above"))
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

/// `RingM`'s instances: `MonadCanon`, `MonadCommRing` (and `MonadRing` from it),
/// `MonadSetTermId` (`setTermRingId`).
pub struct RingArith<'b, 'a>(pub &'b mut RingM<'a>);

impl<'b, 'a> RingOps<'a> for RingArith<'b, 'a> {
    fn meta(&mut self) -> &mut MetaM<'a> {
        crate::grind::handles::meta(self.0.inner_mut())
    }
    fn goal(&mut self) -> Option<&mut GoalM<'a>> {
        Some(self.0.inner_mut())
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
    fn set_term_id(&mut self, e: Expr) -> Res<()> {
        ring_m::set_term_ring_id(self.0, e)
    }
}

/// `SemiringM`'s instances: `MonadCanon`, `MonadCommSemiring` (and `MonadSemiring` from it),
/// `MonadCommRing` (the semiring's ring envelope, and `MonadRing` from it), `MonadSetTermId`
/// (`setTermSemiringId`).
pub struct SemiringArith<'b, 'a>(pub &'b mut SemiringM<'a>);

impl<'b, 'a> RingOps<'a> for SemiringArith<'b, 'a> {
    fn meta(&mut self) -> &mut MetaM<'a> {
        crate::grind::handles::meta(self.0.inner_mut())
    }
    fn goal(&mut self) -> Option<&mut GoalM<'a>> {
        Some(self.0.inner_mut())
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
    fn set_term_id(&mut self, e: Expr) -> Res<()> {
        semiring_m::set_term_semiring_id(self.0, e)
    }
}

/// `NonCommRingM`'s instances: `MonadCanon`, `MonadRing`, `MonadSetTermId`
/// (`setTermNonCommRingId`).
pub struct NcRingArith<'b, 'a>(pub &'b mut NonCommRingM<'a>);

impl<'b, 'a> RingOps<'a> for NcRingArith<'b, 'a> {
    fn meta(&mut self) -> &mut MetaM<'a> {
        crate::grind::handles::meta(self.0.inner_mut())
    }
    fn goal(&mut self) -> Option<&mut GoalM<'a>> {
        Some(self.0.inner_mut())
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
    fn set_term_id(&mut self, e: Expr) -> Res<()> {
        non_comm::set_term_non_comm_ring_id(self.0, e)
    }
}

/// `NonCommSemiringM`'s instances: `MonadCanon`, `MonadSemiring`, `MonadSetTermId`
/// (`setTermNonCommSemiringId`).
pub struct NcSemiringArith<'b, 'a>(pub &'b mut NonCommSemiringM<'a>);

impl<'b, 'a> RingOps<'a> for NcSemiringArith<'b, 'a> {
    fn meta(&mut self) -> &mut MetaM<'a> {
        crate::grind::handles::meta(self.0.inner_mut())
    }
    fn goal(&mut self) -> Option<&mut GoalM<'a>> {
        Some(self.0.inner_mut())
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
    fn set_term_id(&mut self, e: Expr) -> Res<()> {
        non_comm::set_term_non_comm_semiring_id(self.0, e)
    }
}

// ---------------------------------------------------------------------------------------------
// `mkVarCore`/`mkSVarCore` (RingM.lean, SemiringM.lean): generic over `MonadRing`/`MonadSemiring`
// and `MonadSetTermId`.
// ---------------------------------------------------------------------------------------------

use lean_obj::Obj;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};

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

/// `ringExt.markTerm e`.
pub(crate) fn mark_ring_term(g: &mut GoalM<'_>, e: &Expr) -> Res<()> {
    crate::grind::solver_ext::entry_mark_term(
        g,
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(
            crate::lean_globals::lean::meta::tactic::grind::arith::comm_ring::types::RING_EXT
                .get()
                .clone(),
        )),
        e.clone(),
    )
}

/// `mkVarCore e` (RingM.lean): `e`'s variable in the current ring, made on first use (its
/// ring id recorded, the term marked for the ring solver).
pub fn mk_var_core<'a, M: RingOps<'a>>(m: &mut M, e: &Expr) -> Res<Nat> {
    let s = m.get_ring()?;
    if let Some(var) = find_var(s.var_map(), e) {
        return Ok(var);
    }
    let var = Nat::from_u64(PersistentArrayExt::size(
        <PersistentArray<Expr> as lean_obj::Value>::cast_ref(s.vars()),
    ) as u64);
    m.modify_ring(|rs| {
        let (vars, var_map) = push_var(rs.vars(), rs.var_map(), e, &var);
        rs.with_vars(vars).with_var_map(var_map)
    })?;
    m.set_term_id(e.clone())?;
    mark_ring_term(goal_of(m)?, e)?;
    Ok(var)
}

/// `mkSVarCore e` (SemiringM.lean): [`mk_var_core`] for semirings.
pub fn mk_s_var_core<'a, M: RingOps<'a>>(m: &mut M, e: &Expr) -> Res<Nat> {
    let s = m.get_semiring()?;
    if let Some(var) = find_var(s.var_map(), e) {
        return Ok(var);
    }
    let var = Nat::from_u64(PersistentArrayExt::size(
        <PersistentArray<Expr> as lean_obj::Value>::cast_ref(s.vars()),
    ) as u64);
    m.modify_semiring(|ss| {
        let (vars, var_map) = push_var(ss.vars(), ss.var_map(), e, &var);
        ss.with_vars(vars).with_var_map(var_map)
    })?;
    m.set_term_id(e.clone())?;
    mark_ring_term(goal_of(m)?, e)?;
    Ok(var)
}
