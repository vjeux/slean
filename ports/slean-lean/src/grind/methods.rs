//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Main.lean`, `mkMethods`' closures: the
//! `propagateUp` and `propagateDown` methods grind calls for every new term (the forall,
//! reflexive-comparison, projection and constructor-index propagators, then the builtin
//! propagators registered for the term's head), ported as the compiler-made lambdas they are
//! (`mkMethods._redArg._lam_1` / `_lam_2`, the captured `BuiltinPropagators` first).
//!
//! Safe code over the `GoalM` handle and lean-types views; entries from export!.

use crate::grind::handles::Res;
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::tactic::grind::propagator_attr::{
    BuiltinPropagators, BuiltinPropagatorsApi,
};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use slean_rt::containers::HashMapExt;

/// `e.getAppFn`'s constant name.
fn head_const(e: &Expr) -> Option<Name> {
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    match f.view() {
        ExprView::Const { decl_name, .. } => Some(decl_name.clone()),
        _ => None,
    }
}

/// `props.forM fun prop => prop e` for the propagators `map` registers for `decl_name`.
fn run_builtin(
    g: &mut GoalM<'_>,
    map: &HashMap<Name, List<Obj>>,
    decl_name: &Name,
    e: &Expr,
) -> Res<()> {
    let Some(props) = map.get(decl_name).cloned() else {
        return Ok(());
    };
    for prop in props.iter() {
        Closure::cast_ref(prop)
            .call(g, vec![e.clone().into_obj()])
            .map_err(lean_types::lean::exception::Exception::from_obj)?;
    }
    Ok(())
}

/// `mkMethods`' `propagateUp := fun e => do …`.
pub fn propagate_up(g: &mut GoalM<'_>, builtin: &BuiltinPropagators, e: Expr) -> Res<()> {
    crate::grind::forall_prop::propagate_forall_prop_up(g, e.clone())?;
    crate::grind::refl_cmp::propagate_refl_cmp(g, e.clone())?;
    let Some(decl_name) = head_const(&e) else {
        return Ok(());
    };
    crate::grind::proj::propagate_proj_eq(g, e.clone())?;
    crate::grind::ctor_idx::propagate_ctor_idx_up(g, e.clone())?;
    run_builtin(g, builtin.up(), &decl_name, &e)
}

/// `mkMethods`' `propagateDown := fun e => do …`.
pub fn propagate_down(g: &mut GoalM<'_>, builtin: &BuiltinPropagators, e: Expr) -> Res<()> {
    crate::grind::forall_prop::propagate_forall_prop_down(g, e.clone())?;
    crate::grind::refl_cmp::propagate_lawful_eq_cmp(g, e.clone())?;
    let Some(decl_name) = head_const(&e) else {
        return Ok(());
    };
    run_builtin(g, builtin.down(), &decl_name, &e)
}

/// `mkMethods._redArg._lam_1`'s C entry signature (the captured propagators, then `e`).
#[lean_obj::lean_export(
    "Lean.Meta.Grind.mkMethods._redArg._lam_1",
    via = "Lean.Meta.Grind.GoalM",
    boxed
)]
pub fn entry_lam_propagate_up(g: &mut GoalM<'_>, val: &Obj, e: Obj) -> Res<Obj> {
    propagate_up(g, BuiltinPropagators::cast_ref(val), Expr::from_obj(e))?;
    Ok(Obj::boxed(0))
}

/// `mkMethods._redArg._lam_2`'s C entry signature (the captured propagators, then `e`).
#[lean_obj::lean_export(
    "Lean.Meta.Grind.mkMethods._redArg._lam_2",
    via = "Lean.Meta.Grind.GoalM",
    boxed
)]
pub fn entry_lam_propagate_down(g: &mut GoalM<'_>, val: &Obj, e: Obj) -> Res<Obj> {
    propagate_down(g, BuiltinPropagators::cast_ref(val), Expr::from_obj(e))?;
    Ok(Obj::boxed(0))
}
