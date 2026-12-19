//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/Action.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the ring solver as a `grind` action.
//!
//! `Action.ring` passes `CommRing.check` as its closure and the `(grind| ring)` quotation
//! (`ring._lam_0`) as a Rust closure. Safe code over lean-types handles; entries from export!.

use crate::grind::handles::Res;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::{Syntax, SyntaxApi, TSyntax};
use lean_types::lean::meta::tactic::grind::types::{ActionResult, Goal};
use lean_types::monad::GrindM;

lean_obj::import! {
    /// `Arith.CommRing.check` as a closure.
    pap fn check_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_check___boxed" / 11;
}

crate::name! {
    K_RING = "Lean.Parser.Tactic.Grind.ring",
}

/// `Action.ring._lam_0`: the quotation `(grind| ring)` at the current reference.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Action.ring._lam_0",
    via = "Lean.Meta.Grind.GrindM",
    boxed
)]
pub fn ring_lam_0(g: &mut GrindM<'_>) -> Res<TSyntax> {
    use lean_types::lean::core_m::ContextApi;
    let r = g.inner().inner().inner().inner().ctx().r#ref().clone();
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&r, false);
    let atom = Syntax::atom(info.clone(), lean_obj::LString::new("ring"));
    let stx = Syntax::node(info, K_RING.get().clone(), LArray::from_vec(vec![atom]));
    Ok(TSyntax::from_obj(stx.into_obj()))
}

/// `Action.ring`: `solverAction Arith.CommRing.check (grind| ring)`.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.ring", boxed)]
pub fn ring(g: &mut GrindM<'_>, goal: Goal, kna: Obj, kp: Obj) -> Res<ActionResult> {
    let quote = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::GrindFamily>(
        vec![],
        0,
        |g, _, _| ring_lam_0(g).map(Value::into_obj).map_err(Value::into_obj),
    );
    crate::grind::action::entry_solver_action(
        g,
        check_pap().into_obj(),
        quote.into_obj(),
        goal,
        kna,
        kp,
    )
}
