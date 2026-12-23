//! Port of `embeddedConstraintProc` from Lean v4.37.0's
//! `src/Lean/Meta/Tactic/BVDecide/Normalize/EmbeddedConstraint.lean` (Copyright (c) 2024 Lean
//! FRO, LLC, Apache 2.0): occurrences of a hypothesis `x = true` (or `!x = true`) replaced by
//! `true` (`false`). `embeddedConstraintPass` stays compiled.

use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::sym::simp::simp_m::{Result as R, ResultApi};
use lean_types::lean::meta::tactic::bv_decide::normalize::embedded_constraint::{
    HypInfo, HypInfoApi,
};
use lean_types::monad::{SimpM, SymM};
use lean_types::prelude::*;
use slean_rt::containers::phash_map::PersistentHashMapExt;

type Res<T> = Result<T, Exception>;

crate::name! {
    EQ_FALSE_OF_NOT_EQ_TRUE = "Std.Tactic.BVDecide.Normalize.Bool.eq_false_of_not_eq_true",
    BOOL_TRUE = "Bool.true",
    BOOL_FALSE = "Bool.false",
}

fn sym<'b, 'a>(d: &'b mut SimpM<'a>) -> &'b mut SymM<'a> {
    d.inner_mut().inner_mut()
}

/// `embeddedConstraintProc minDepth hypMap e`.
pub fn embedded_constraint_proc(
    d: &mut SimpM<'_>,
    min_depth: u32,
    hyp_map: &PersistentHashMap<ExprPtr, HypInfo>,
    e: &Expr,
) -> Res<R> {
    if crate::data::vocab::expr::approx_depth(e) < min_depth {
        return Ok(R::rfl(true, false));
    }
    let Some(info) = hyp_map.find(&ExprPtr::mk(e.clone())) else {
        return Ok(R::rfl(false, false));
    };
    let (proof, negated) = (info.proof().clone(), info.negated());
    let cst =
        |n: &lean_types::init::prelude::Name| Expr::r#const(n.clone(), lean_types::List::nil());
    if negated {
        let proof = Expr::app(
            Expr::app(cst(EQ_FALSE_OF_NOT_EQ_TRUE.get()), e.clone()),
            proof,
        );
        let f = crate::sym::sym_m::share(sym(d), cst(BOOL_FALSE.get()))?;
        Ok(R::step(f, proof, true, false))
    } else {
        let t = crate::sym::sym_m::share(sym(d), cst(BOOL_TRUE.get()))?;
        Ok(R::step(t, proof, true, false))
    }
}

/// `embeddedConstraintProc minDepth hypMap e`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.EmbeddedConstraint.0.Lean.Meta.Tactic.BVDecide.Normalize.embeddedConstraintProc", boxed, red_arg(x0, x1 borrowed, x2, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn entry_embedded_constraint_proc(
    d: &mut SimpM<'_>,
    min_depth: u32,
    hyp_map: &PersistentHashMap<ExprPtr, HypInfo>,
    e: Expr,
) -> Res<R> {
    embedded_constraint_proc(d, min_depth, hyp_map, &e)
}

crate::name! {
    EQ = "Eq",
    BOOL_NOT = "Bool.not",
    META_TACTIC_BV = "Meta.Tactic.bv",
}

/// `embeddedConstraintPass`'s body under the goal's context (`embeddedConstraintPass._lam_0`):
/// hypotheses `x = true` and `!x = true` substituted into the others.
pub fn embedded_constraint_body(m: &mut lean_types::monad::PreProcessM<'_>) -> Res<bool> {
    use crate::core::rt::message::{MessageData, of_str};
    use crate::sym::bv_decide::normalize::basic::{hyp_apply_simp_result, map_hyps, run_simp};
    use lean_obj::closure::Closure;
    use lean_obj::{Nat, Value};
    use lean_types::lean::meta::sym::simp::simp_m::{
        Config, ConfigApi, Methods, MethodsApi, State, StateApi,
    };
    use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
        PreProcessContextApi, PreProcessStateApi,
    };
    use lean_types::lean::meta::tactic::bv_decide::normalize::hyp::{Hyp, HypApi};
    use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi;
    use lean_types::monad::SimpFamily;
    let hyps: Vec<Hyp> = m.with_state(|s| s.hypotheses().iter().cloned().collect());
    let mut map: PersistentHashMap<ExprPtr, HypInfo> = PersistentHashMap::empty();
    let mut idx_map: std::collections::HashMap<usize, ExprPtr> = std::collections::HashMap::new();
    let mut seen: std::collections::HashSet<usize> = std::collections::HashSet::new();
    let mut min_depth: u64 = 1 << 32;
    for (idx, hyp) in hyps.iter().enumerate() {
        let ty = hyp.r#type();
        let (h, xs) = crate::sym::expr_match::safe::spine(ty);
        let Some(eq) =
            crate::sym::expr_match::safe::app_of(&h, &xs, EQ.get(), 3).map(|a| a.to_vec())
        else {
            continue;
        };
        let (lhs, rhs) = (eq[1].clone(), eq[2].clone());
        let (rh, rxs) = crate::sym::expr_match::safe::spine(&rhs);
        if crate::sym::expr_match::safe::app_of(&rh, &rxs, BOOL_TRUE.get(), 0).is_none() {
            continue;
        }
        let (lh, lxs) = crate::sym::expr_match::safe::spine(&lhs);
        let (lhs, negated) =
            match crate::sym::expr_match::safe::app_of(&lh, &lxs, BOOL_NOT.get(), 1) {
                Some(a) => (a[0].clone(), true),
                None => (lhs.clone(), false),
            };
        if seen.insert(lhs.obj().addr()) {
            idx_map.insert(idx, ExprPtr::mk(lhs.clone()));
            min_depth = min_depth.min(crate::data::vocab::expr::approx_depth(&lhs) as u64);
            map = map.insert(
                ExprPtr::mk(lhs.clone()),
                HypInfo::mk(hyp.value().clone(), negated),
            );
        }
    }
    crate::core::rt::trace::trace(m, META_TACTIC_BV.get(), || {
        MessageData::compose(
            of_str("Chose min depth at: "),
            of_str(&min_depth.to_string()),
        )
    })?;
    if map.is_empty() {
        return Ok(false);
    }
    let cfg = m.ctx().config().clone();
    let config = Config::mk(cfg.max_steps().clone(), Nat::small(2));
    let min_depth = min_depth as u32;
    let mut idx = 0usize;
    map_hyps(m, |m, hyp| {
        let i = idx;
        idx += 1;
        let relevant = match idx_map.get(&i) {
            Some(ptr) => map.clone().erase(ptr),
            None => map.clone(),
        };
        let pre = Closure::from_monadic_fn_with::<SimpFamily>(
            vec![relevant.into_obj()],
            1,
            move |d, caps, mut args| {
                let e = Expr::from_obj(args.pop().expect("one argument"));
                let relevant = PersistentHashMap::<ExprPtr, HypInfo>::cast_ref(&caps[0]);
                embedded_constraint_proc(d, min_depth, relevant, &e)
                    .map(Value::into_obj)
                    .map_err(Value::into_obj)
            },
        );
        let post = Closure::from_monadic_fn::<SimpFamily>(1, |_d, _args| {
            Ok(R::rfl(false, false).into_obj())
        });
        let methods = Methods::mk(pre.into_obj(), post.into_obj());
        let empty = || {
            use slean_rt::containers::phash_map::PersistentHashMapExt;
            <PersistentHashMap<ExprPtr, Expr> as PersistentHashMapExt<ExprPtr, Expr>>::empty()
                .into_obj()
        };
        let state = State::mk(Nat::small(0), empty(), empty(), empty());
        let (res, _) = run_simp(m, &methods, &config, state, hyp.r#type().clone())?;
        hyp_apply_simp_result(m.inner_mut().inner_mut().inner_mut(), hyp, &res)
    })
}

/// `embeddedConstraintPass._lam_0`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.embeddedConstraintPass._lam_0",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_embedded_constraint_body(
    m: &mut lean_types::monad::PreProcessM<'_>,
) -> Res<lean_obj::Obj> {
    Ok(lean_obj::Obj::boxed(embedded_constraint_body(m)? as usize))
}

/// `embeddedConstraintPass._lam_1 f` (src/Lean/Meta/Tactic/BVDecide/Normalize/EmbeddedConstraint.lean):
/// `f` (the pass body's closure) in the target goal's context.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.embeddedConstraintPass._lam_1",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_embedded_constraint_run(
    m: &mut lean_types::monad::PreProcessM<'_>,
    f: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    let g = m.with_state(|s| {
        use lean_types::lean::meta::tactic::bv_decide::normalize::basic::PreProcessStateApi as _;
        super::basic::target_mvar_id(s.target())
    });
    super::basic::with_mvar_context(m, &g, |m| {
        <lean_obj::closure::Closure as lean_obj::Value>::from_obj(f.clone())
            .into_call(m, vec![])
            .map_err(Exception::from_obj)
    })
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        pap fn p_l_lean_meta_tactic_bvdecide_normalize_embeddedconstraintpass_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___boxed" / 12;
        pap fn p_l_lean_meta_tactic_bvdecide_normalize_embeddedconstraintpass_lam_1_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__1___boxed" / 13;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.embeddedConstraintPass", module = "Lean.Meta.Tactic.BVDecide.Normalize.EmbeddedConstraint")] pub c_l_lean_meta_tactic_bvdecide_normalize_embeddedconstraintpass "Lean.Meta.Tactic.BVDecide.Normalize.embeddedConstraintPass" = {
        let v1152_x_1 = obj(p_l_lean_meta_tactic_bvdecide_normalize_embeddedconstraintpass_lam_0_boxed_0());
        let v1155_x_1 = obj(p_l_lean_meta_tactic_bvdecide_normalize_embeddedconstraintpass_lam_1_boxed_1(v1152_x_1.clone()));
        let v1154_x_1 = s("embeddedConstraintSubstitution");
        let v1155_x_2 = f_l_lean_name_mkstr1(v1154_x_1.clone());
        ctor(0, [v1155_x_2.clone(), v1155_x_1.clone()], 0).finish()
    } }
}
