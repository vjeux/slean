//! Port of `andFlatteningPass` from Lean v4.37.0's
//! `src/Lean/Meta/Tactic/BVDecide/Normalize/AndFlatten.lean` (Copyright (c) 2024 Lean FRO, LLC,
//! Apache 2.0): hypotheses `(x && y) = true` split into `x = true` and `y = true`.

use crate::sym::bv_decide::normalize::basic::{flat_map_hyps, target_mvar_id, with_mvar_context};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::PreProcessStateApi;
use lean_types::lean::meta::tactic::bv_decide::normalize::hyp::{
    Hyp, HypApi, HypSource, HypSourceApi,
};
use lean_types::monad::PreProcessM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

crate::name! {
    EQ = "Eq",
    BOOL = "Bool",
    BOOL_AND = "Bool.and",
    BOOL_TRUE = "Bool.true",
    AND_LEFT = "Std.Tactic.BVDecide.Normalize.Bool.and_left",
    AND_RIGHT = "Std.Tactic.BVDecide.Normalize.Bool.and_right",
}

/// `FlattenM`'s cache: the hypothesis types already looked at (by identity).
#[derive(Default)]
struct Cache {
    seen: std::collections::HashSet<usize>,
    keep: Vec<Expr>,
}

impl Cache {
    /// `FlattenM.isCached e`: whether `e` was looked at (by identity, as `Sym.ExprPtr`).
    fn is_cached(&self, e: &Expr) -> bool {
        self.seen.contains(&e.obj().addr())
    }

    /// `FlattenM.cache e`: `e` marked as looked at (kept alive so its address stays its own).
    fn cache(&mut self, e: &Expr) {
        if self.seen.insert(e.obj().addr()) {
            self.keep.push(e.clone());
        }
    }
}

fn cst(n: &lean_types::init::prelude::Name, ls: Vec<Level>) -> Expr {
    let ls = ls
        .into_iter()
        .rev()
        .fold(lean_types::List::nil(), |l, u| lean_types::List::cons(u, l));
    Expr::r#const(n.clone(), ls)
}

fn app(f: Expr, args: &[&Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, (*a).clone()))
}

fn let_expr(e: &Expr, n: &lean_types::init::prelude::Name, arity: usize) -> Option<Vec<Expr>> {
    let (h, xs) = crate::sym::expr_match::safe::spine(e);
    crate::sym::expr_match::safe::app_of(&h, &xs, n, arity).map(|a| a.to_vec())
}

/// `andFlatteningPass.trySplit hyp`.
fn try_split(m: &mut PreProcessM<'_>, cache: &mut Cache, hyp: &Hyp) -> Res<Option<(Hyp, Hyp)>> {
    let typ = hyp.r#type().clone();
    if cache.is_cached(&typ) {
        return Ok(None);
    }
    cache.cache(&typ);
    let Some(eq) = let_expr(&typ, EQ.get(), 3) else {
        return Ok(None);
    };
    let Some(and) = let_expr(&eq[1], BOOL_AND.get(), 2) else {
        return Ok(None);
    };
    if let_expr(&eq[2], BOOL_TRUE.get(), 0).is_none() {
        return Ok(None);
    }
    let (lhs, rhs) = (and[0].clone(), and[1].clone());
    let l1 = Level::succ(Level::zero());
    let mk_eq_true = |m: &mut PreProcessM<'_>, x: &Expr| -> Res<Expr> {
        let e = app(
            cst(EQ.get(), vec![l1.clone()]),
            &[&cst(BOOL.get(), vec![]), x, &cst(BOOL_TRUE.get(), vec![])],
        );
        crate::sym::sym_m::share(m.inner_mut().inner_mut().inner_mut(), e)
    };
    let left_ty = mk_eq_true(m, &lhs)?;
    let left = Hyp::mk(
        hyp.name().clone(),
        left_ty,
        app(cst(AND_LEFT.get(), vec![]), &[&lhs, &rhs, hyp.value()]),
        HypSource::and_flattened(hyp.source().clone()),
    );
    let right_ty = mk_eq_true(m, &rhs)?;
    let right = Hyp::mk(
        hyp.name().clone(),
        right_ty,
        app(cst(AND_RIGHT.get(), vec![]), &[&lhs, &rhs, hyp.value()]),
        HypSource::and_flattened(hyp.source().clone()),
    );
    Ok(Some((left, right)))
}

/// `andFlatteningPass.processHyp hyp`: the hypothesis' conjuncts, or the hypothesis itself.
fn process_hyp(m: &mut PreProcessM<'_>, cache: &mut Cache, hyp: &Hyp) -> Res<Vec<Hyp>> {
    let mut out = Vec::new();
    match try_split(m, cache, hyp)? {
        Some((l, r)) => {
            // `splitAnds [lhs, rhs]`.
            let mut worklist: std::collections::VecDeque<Hyp> = [l, r].into_iter().collect();
            while let Some(h) = worklist.pop_front() {
                match try_split(m, cache, &h)? {
                    Some((l, r)) => {
                        worklist.push_front(r);
                        worklist.push_front(l);
                    }
                    None => out.push(h),
                }
            }
        }
        None => out.push(hyp.clone()),
    }
    Ok(out)
}

/// `andFlatteningPass.run'`: conjunctions in hypotheses split; never closes the goal.
pub fn and_flattening_run(m: &mut PreProcessM<'_>) -> Res<bool> {
    let g = m.with_state(|s| target_mvar_id(s.target()));
    let mut cache = Cache::default();
    with_mvar_context(m, &g, |m| {
        flat_map_hyps(m, |m, hyp| process_hyp(m, &mut cache, hyp))
    })?;
    Ok(false)
}

/// `andFlatteningPass.run'` (`andFlatteningPass._lam_0`).
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.andFlatteningPass._lam_0",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_and_flattening_run(m: &mut PreProcessM<'_>) -> Res<lean_obj::Obj> {
    Ok(lean_obj::Obj::boxed(and_flattening_run(m)? as usize))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        pap fn p_l_lean_meta_tactic_bvdecide_normalize_andflatteningpass_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Tactic_BVDecide_Normalize_andFlatteningPass___lam__0___boxed" / 12;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.andFlatteningPass", module = "Lean.Meta.Tactic.BVDecide.Normalize.AndFlatten")] pub c_l_lean_meta_tactic_bvdecide_normalize_andflatteningpass "Lean.Meta.Tactic.BVDecide.Normalize.andFlatteningPass" = {
        let v1146_x_1 = obj(p_l_lean_meta_tactic_bvdecide_normalize_andflatteningpass_lam_0_boxed_0());
        let v1145_x_1 = s("andFlattening");
        let v1146_x_2 = f_l_lean_name_mkstr1(v1145_x_1.clone());
        ctor(0, [v1146_x_2.clone(), v1146_x_1.clone()], 0).finish()
    } }
}
