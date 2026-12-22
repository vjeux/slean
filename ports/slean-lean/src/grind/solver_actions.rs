//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/Action.lean`,
//! `src/Lean/Meta/Tactic/Grind/Arith/Linear/Action.lean` and `src/Lean/Meta/Tactic/Grind/AC/Action.lean` (Copyright Amazon.com, Inc. or its affiliates,
//! Apache 2.0): the solvers' actions (`lia`, `linarith`, `ac`), each its solver's check under
//! `terminalAction`/`solverAction` with the tactic naming it, built as Lean builds them (paps
//! over the check and the tactic's lambda).

use crate::grind::action::{solver_action, terminal_action};
use crate::grind::handles::Res;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::prelude::{Name, Syntax, SyntaxApi, TSyntax};
use lean_types::lean::meta::tactic::grind::types::{ActionResult, Goal};
use lean_types::monad::GrindM;

crate::name! {
    K_LIA = "Lean.Parser.Tactic.Grind.lia",
    K_LINARITH = "Lean.Parser.Tactic.Grind.linarith",
    K_AC = "Lean.Parser.Tactic.Grind.ac",
}

lean_obj::import! {
    pap fn cutsat_check() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_Cutsat_check___boxed" / 11;
    pap fn linear_check() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_Linear_check___boxed" / 11;
    pap fn ac_check() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_AC_check___boxed" / 11;
    pap fn lia_lam_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Action_lia___lam__0___boxed" / 10;
    pap fn linarith_lam_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Action_linarith___lam__0___boxed" / 10;
    pap fn ac_lam_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Action_ac___lam__0___boxed" / 10;
}

/// `` `(grind| $atom) ``: the tactic node of `kind`, its atom at the current reference.
fn tactic(m: &mut GrindM<'_>, kind: &Name, atom: &str) -> TSyntax {
    let core = m.inner_mut().inner_mut().inner_mut().inner_mut();
    let r = crate::core::rt::core_m::CoreOps::ref_(core);
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&r, false);
    let a = Syntax::atom(info.clone(), LString::new(atom));
    TSyntax::from_obj(Syntax::node(info, kind.clone(), LArray::from_vec(vec![a])).into_obj())
}

/// `Action.lia`'s `_lam_0`: `` `(grind| lia) ``.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Action.lia._lam_0",
    via = "Lean.Meta.Grind.GrindM",
    boxed
)]
pub fn entry_lia_lam_0(m: &mut GrindM<'_>) -> Res<TSyntax> {
    Ok(tactic(m, K_LIA.get(), "lia"))
}

/// `Action.linarith`'s `_lam_0`: `` `(grind| linarith) ``.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Action.linarith._lam_0",
    via = "Lean.Meta.Grind.GrindM",
    boxed
)]
pub fn entry_linarith_lam_0(m: &mut GrindM<'_>) -> Res<TSyntax> {
    Ok(tactic(m, K_LINARITH.get(), "linarith"))
}

/// `Action.ac`'s `_lam_0`: `` `(grind| ac) ``.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Action.ac._lam_0",
    via = "Lean.Meta.Grind.GrindM",
    boxed
)]
pub fn entry_ac_lam_0(m: &mut GrindM<'_>) -> Res<TSyntax> {
    Ok(tactic(m, K_AC.get(), "ac"))
}

/// `Action.lia`: `terminalAction Arith.Cutsat.check `(grind| lia)`.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.lia", boxed)]
pub fn lia(m: &mut GrindM<'_>, goal: Goal, kna: Obj, kp: Obj) -> Res<ActionResult> {
    let check = cutsat_check().into_obj();
    let mk = lia_lam_0().into_obj();
    terminal_action(m, &check, &mk, goal, &kna, &kp)
}

/// `Action.linarith`: `terminalAction Arith.Linear.check `(grind| linarith)`.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.linarith", boxed)]
pub fn linarith(m: &mut GrindM<'_>, goal: Goal, kna: Obj, kp: Obj) -> Res<ActionResult> {
    let check = linear_check().into_obj();
    let mk = linarith_lam_0().into_obj();
    terminal_action(m, &check, &mk, goal, &kna, &kp)
}

/// `Action.ac`: `solverAction AC.check `(grind| ac)`.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.ac", boxed)]
pub fn ac(m: &mut GrindM<'_>, goal: Goal, kna: Obj, kp: Obj) -> Res<ActionResult> {
    let check = ac_check().into_obj();
    let mk = ac_lam_0().into_obj();
    solver_action(m, &check, &mk, goal, &kna, &kp)
}
