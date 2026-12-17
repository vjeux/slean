//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/AC/Internalize.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): applications of an associative operator
//! reified as `AC.Expr` trees over the operator's variables.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; entries from
//! export!.

use super::util::{
    add_term_op_id, get_op_id_q, get_struct, is_op_q, mk_var, modify_struct_with, run,
};
use crate::grind::handles::{Res, config, trace};
use crate::m;
use crate::name;
use lean_containers::{PersistentArrayExt, PersistentHashMapExt};
use lean_obj::{Nat, Value};
use lean_types::init::grind::ac::{Expr as AcExpr, ExprView as AcExprView};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::ac::types::Struct;
use lean_types::monad::{ACM, GoalM};
use lean_types::prelude::*;
use lean_types::{Option as LOption, Prod};

name! {
    CLS = "grind.ac.internalize",
}

/// `op` of `op a b`.
fn op_of(e: &Expr) -> Option<&Expr> {
    match e.view() {
        ExprView::App { r#fn: f1, .. } => match f1.view() {
            ExprView::App { r#fn: f2, .. } => Some(f2),
            _ => None,
        },
        _ => None,
    }
}

/// `isParentSameOpApp parent? op` (private).
fn is_parent_same_op_app(parent: &LOption<Expr>, op: &Expr) -> bool {
    let Some(e) = parent.get() else {
        return false;
    };
    op_of(e).is_some_and(|f| f.ptr_eq(op))
}

/// `isParentSameOpApp`'s C entry signature.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.Internalize.0.Lean.Meta.Grind.AC.isParentSameOpApp", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn entry_is_parent_same_op_app(
    _g: &mut GoalM<'_>,
    parent: LOption<Expr>,
    op: &Expr,
) -> Res<bool> {
    Ok(is_parent_same_op_app(&parent, op))
}

/// `reify e`: `e` as a tree of the current operator over its variables.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.reify", boxed)]
pub fn reify(m: &mut ACM<'_>, e: Expr) -> Res<AcExpr> {
    if let Some((a, b)) = is_op_q(m, &e)? {
        let ra = reify(m, a)?;
        let rb = reify(m, b)?;
        return Ok(AcExpr::op(ra, rb));
    }
    Ok(AcExpr::var(mk_var(m, e)?))
}

/// `AC.Expr.denoteExpr e` over the structure's variables and operator.
fn denote(s: &Struct, e: &AcExpr) -> Res<Expr> {
    let vars = PersistentArray::<Expr>::cast_ref(s.vars());
    match e.view() {
        AcExprView::Var { x } => match x.to_small().and_then(|i| vars.get(i)) {
            Some(v) => Ok(v.clone()),
            None => crate::grind::handles::panic_m(
                "PANIC at outOfBounds Init.GetElem:18:2: index out of bounds",
            ),
        },
        AcExprView::Op { lhs, rhs } => {
            let l = denote(s, lhs)?;
            let r = denote(s, rhs)?;
            Ok(Expr::app(Expr::app(s.op().clone(), l), r))
        }
        AcExprView::_Phantom(..) => crate::grind::handles::panic_m("unreachable"),
    }
}

/// `internalize e parent?`: the AC solver's internalization hook.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.internalize", boxed)]
pub fn internalize(g: &mut GoalM<'_>, e: Expr, parent: LOption<Expr>) -> Res<()> {
    if !config(g).ac() {
        return Ok(());
    }
    let Some(op) = op_of(&e).cloned() else {
        return Ok(());
    };
    let Some(id) = get_op_id_q(g, op.clone())?.get().cloned() else {
        return Ok(());
    };
    if is_parent_same_op_app(&parent, &op) {
        return Ok(());
    }
    run(g, id.clone(), |m| {
        let s = get_struct(m)?;
        if PersistentHashMap::<ExprPtr, AcExpr>::cast_ref(s.denote())
            .contains(&ExprPtr::mk(e.clone()))
        {
            return Ok(());
        }
        let e2 = reify(m, e.clone())?;
        let (e3, e4) = (e.clone(), e2.clone());
        modify_struct_with(m, move |s| {
            let d = PersistentHashMap::<ExprPtr, AcExpr>::cast_ref(s.denote())
                .clone()
                .insert(ExprPtr::mk(e3.clone()), e4.clone());
            let de = PersistentArray::<Prod<Expr, AcExpr>>::cast_ref(s.denote_entries())
                .clone()
                .push(Prod::new(e3, e4));
            s.with_denote(d.into_obj())
                .with_denote_entries(de.into_obj())
                .with_recheck(true)
        });
        let (id2, e5) = (id.clone(), e2.clone());
        let st = get_struct(m)?;
        trace(m.inner_mut(), CLS.get(), |_| {
            let d = denote(&st, &e5)?;
            Ok(m!(
                "[",
                crate::core::rt::message::of_text(&id2.to_string()),
                "] ",
                d
            ))
        })?;
        add_term_op_id(m, e.clone())?;
        crate::grind::solver_ext::entry_mark_term(
            m.inner_mut(),
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(
                crate::lean_globals::lean::meta::tactic::grind::ac::types::AC_EXT
                    .get()
                    .clone(),
            )),
            e.clone(),
        )?;
        Ok(())
    })
}

#[allow(dead_code)]
fn _n(_: Nat) {}
