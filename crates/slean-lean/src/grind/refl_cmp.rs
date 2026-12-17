//! Ports of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/ReflCmp.lean` and `src/Lean/Meta/Tactic/Grind/LawfulEqCmp.lean`
//! (Copyright Lean FRO, LLC, Apache 2.0): the `Std.ReflCmp` and `Std.LawfulEqCmp` theorems of a
//! comparison operator (cached in the grind state), and the equalities they propagate.
//!
//! Safe code over lean-types handles and lean-containers, calling compiled Lean through
//! lean-calls; entries from export!.

use crate::grind::handles::{Res, sym};
use crate::grind::meta_calls::get_level;
use crate::grind::meta_calls::{infer_type, is_def_eq, whnf};
use crate::name;
use lean_containers::PersistentHashMapExt;
use lean_obj::Value;
use lean_types::expr_data::ExprDataApi;
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::monad::{GoalM, GrindM, MetaM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

name! {
    REFL_CMP = "Std.ReflCmp",
    REFL_CMP_THM = "Std.ReflCmp.cmp_eq_of_eq",
    LAWFUL_EQ_CMP = "Std.LawfulEqCmp",
    LAWFUL_EQ_CMP_THM = "Std.LawfulEqCmp.eq_of_compare",
    ORDERING = "Ordering",
}

type ThmMap = PersistentHashMap<ExprPtr, LOption<Expr>>;

/// The `go?` of `getReflCmpThm?`/`getLawfulEqCmpThm?`: `thm α op inst` when `op : α → α →
/// Ordering` has an instance of `class`.
fn cmp_thm(m: &mut MetaM<'_>, op: &Expr, class: &Name, thm: &Name) -> Res<Option<Expr>> {
    let env = crate::core::rt::core_m::CoreOps::env(m.inner_mut());
    if !crate::env::environment::contains(env, class.clone(), true) {
        return Ok(None);
    }
    let op_ty = infer_type(m, op.clone())?;
    let op_type = whnf(m, op_ty)?;
    let ExprView::ForallE {
        binder_type: alpha,
        body: b,
        ..
    } = op_type.view()
    else {
        return Ok(None);
    };
    if b.loose_bvar_range() > 0 {
        return Ok(None);
    }
    let b = whnf(m, b.clone())?;
    let ExprView::ForallE {
        binder_type: alpha2,
        body: b2,
        ..
    } = b.view()
    else {
        return Ok(None);
    };
    if !matches!(b2.view(), ExprView::Const { decl_name, .. } if decl_name == ORDERING.get()) {
        return Ok(None);
    }
    if !is_def_eq(m, alpha.clone(), alpha2.clone())? {
        return Ok(None);
    }
    let u = get_level(m, alpha.clone())?;
    let Some(u) = crate::meta::dec_level::exports::dec_level_q(m, u)?
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    let us = List::from_vec(vec![u]);
    let inst_type = Expr::app(
        Expr::app(Expr::r#const(class.clone(), us.clone()), alpha.clone()),
        op.clone(),
    );
    let Some(inst) = crate::sym::synth_instance::synth_instance_meta_q(m, inst_type)?
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    let r = [alpha.clone(), op.clone(), inst]
        .into_iter()
        .fold(Expr::r#const(thm.clone(), us), Expr::app);
    Ok(Some(r))
}

/// The cache lookup and update of `getReflCmpThm?`/`getLawfulEqCmpThm?`.
fn cached(g: &mut GrindM<'_>, op: Expr, refl: bool) -> Res<LOption<Expr>> {
    let key = ExprPtr::mk(op.clone());
    let st = g.inner_mut().get_state();
    let map = if refl {
        ThmMap::cast_ref(st.refl_cmp_map())
    } else {
        ThmMap::cast_ref(st.lawful_eq_cmp_map())
    };
    if let Some(thm) = map.find(&key).cloned() {
        return Ok(thm);
    }
    drop(st);
    let (class, thm) = if refl {
        (REFL_CMP.get(), REFL_CMP_THM.get())
    } else {
        (LAWFUL_EQ_CMP.get(), LAWFUL_EQ_CMP_THM.get())
    };
    let m: &mut MetaM<'_> = g.inner_mut().inner_mut().inner_mut();
    let r = LOption::from_option(cmp_thm(m, &op, class, thm)?);
    let r2 = r.clone();
    g.inner_mut().state().update(move |s| {
        if refl {
            let map = ThmMap::from_obj(s.refl_cmp_map().clone()).insert(key, r2);
            s.with_refl_cmp_map(map.into_obj())
        } else {
            let map = ThmMap::from_obj(s.lawful_eq_cmp_map().clone()).insert(key, r2);
            s.with_lawful_eq_cmp_map(map.into_obj())
        }
    });
    Ok(r)
}

/// `getReflCmpThm? op`.
#[lean_obj::lean_export("Lean.Meta.Grind.getReflCmpThm?", boxed, red_arg(x0, x3 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn get_refl_cmp_thm_q(g: &mut GrindM<'_>, op: Expr) -> Res<LOption<Expr>> {
    cached(g, op, true)
}

/// `getLawfulEqCmpThm? op`.
#[lean_obj::lean_export("Lean.Meta.Grind.getLawfulEqCmpThm?", boxed, red_arg(x0, x3 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn get_lawful_eq_cmp_thm_q(g: &mut GrindM<'_>, op: Expr) -> Res<LOption<Expr>> {
    cached(g, op, false)
}

/// `e.appFn!.appArg!` and `e.appArg!`.
fn bin_args(e: &Expr) -> (Expr, Expr) {
    let ExprView::App { r#fn, arg: b } = e.view() else {
        unreachable!("getBinOp found an application");
    };
    let ExprView::App { arg: a, .. } = r#fn.view() else {
        unreachable!("getBinOp found a binary application");
    };
    (a.clone(), b.clone())
}

fn apps(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}

/// `propagateReflCmp e`: `op a b = .eq` once `a = b`.
#[lean_obj::lean_export("Lean.Meta.Grind.propagateReflCmp", boxed)]
pub fn propagate_refl_cmp(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let Some(op) = crate::grind::util::get_bin_op(&e).get().cloned() else {
        return Ok(());
    };
    let Some(thm) = get_refl_cmp_thm_q(g.inner_mut(), op)?.get().cloned() else {
        return Ok(());
    };
    let (a, b) = bin_args(&e);
    if !crate::grind::goal_types::is_eqv(g, &a, &b)? {
        return Ok(());
    }
    let oeq = crate::sym::sym_m::get_ordering_eq_expr(sym(g))?;
    let h = crate::grind::proof::mk_eq_proof(g, a.clone(), b.clone())?;
    crate::grind::goal_types::push_eq(g, e, oeq, apps(thm, [a, b, h]))?;
    Ok(())
}

/// `propagateLawfulEqCmp e`: `a = b` once `op a b = .eq`.
#[lean_obj::lean_export("Lean.Meta.Grind.propagateLawfulEqCmp", boxed)]
pub fn propagate_lawful_eq_cmp(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let Some(op) = crate::grind::util::get_bin_op(&e).get().cloned() else {
        return Ok(());
    };
    let Some(thm) = get_lawful_eq_cmp_thm_q(g.inner_mut(), op)?.get().cloned() else {
        return Ok(());
    };
    let oeq = crate::sym::sym_m::get_ordering_eq_expr(sym(g))?;
    if !crate::grind::goal_types::is_eqv(g, &e, &oeq)? {
        return Ok(());
    }
    let (a, b) = bin_args(&e);
    let h = crate::grind::proof::mk_eq_proof(g, e, oeq)?;
    crate::grind::goal_types::push_eq(g, a.clone(), b.clone(), apps(thm, [a, b, h]))?;
    Ok(())
}
