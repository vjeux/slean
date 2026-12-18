//! Port of `intToBitVecPass`'s body from Lean v4.35.0's
//! `src/Lean/Meta/Tactic/BVDecide/Normalize/IntToBitVec.lean` (Copyright (c) 2024 Lean FRO, LLC,
//! Apache 2.0): the hypotheses simplified with the `Int`-to-`BitVec` lemmas. The compiled pass
//! passes the default simproc closure (`fun _ => return .rfl`) to its body
//! (`intToBitVecPass._lam_1`), which builds `{}` from it.

use crate::sym::bv_decide::normalize::basic::{map_simp_hyps, target_mvar_id, with_mvar_context};
use lean_obj::{Nat, Obj};
use lean_types::lean::exception::Exception;
use lean_types::lean::meta::sym::simp::simp_m::{Config, ConfigApi, Methods, MethodsApi};
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
    PreProcessContextApi, PreProcessStateApi,
};
use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi;
use lean_types::monad::PreProcessM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

/// `intToBitVecPass.run'` with `rfl` the default simproc closure.
pub fn int_to_bit_vec_run(m: &mut PreProcessM<'_>, rfl: Obj) -> Res<bool> {
    let cfg = m.ctx().config().clone();
    let g = m.with_state(|s| target_mvar_id(s.target()));
    let config = Config::mk(cfg.max_steps().clone(), Nat::small(2));
    let methods = add_int_to_bit_vec_lemmas(m, &g, Methods::mk(rfl.clone(), rfl))?;
    with_mvar_context(m, &g, |m| map_simp_hyps(m, &methods, &config))
}

/// `intToBitVecPass._lam_1 f`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.intToBitVecPass._lam_1",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_int_to_bit_vec_run(m: &mut PreProcessM<'_>, rfl: Obj) -> Res<Obj> {
    Ok(Obj::boxed(int_to_bit_vec_run(m, rfl)? as usize))
}

crate::name! {
    EQ = "Eq",
    EQ_SYMM = "Eq.symm",
    NUM_BITS = "System.Platform.numBits",
}

/// `let_expr Eq α lhs rhs := e`: the type and sides of an equality (annotations cleaned up at
/// each application, as `let_expr` does).
fn match_eq(e: &lean_types::lean::expr::Expr) -> Option<(Expr, Expr, Expr)> {
    use lean_types::lean::expr::ExprView;
    let clean = |e: Expr| crate::data::vocab::expr2::cleanup_annotations(e);
    let e = clean(e.clone());
    let ExprView::App { r#fn: f1, arg: rhs } = e.view() else {
        return None;
    };
    let f1 = clean(f1.clone());
    let ExprView::App { r#fn: f2, arg: lhs } = f1.view() else {
        return None;
    };
    let f2 = clean(f2.clone());
    let ExprView::App { r#fn: f3, arg: ty } = f2.view() else {
        return None;
    };
    if !crate::data::vocab::expr::is_const_of(&clean(f3.clone()), EQ.get()) {
        return None;
    }
    Some((ty.clone(), lhs.clone(), rhs.clone()))
}

type Expr = lean_types::lean::expr::Expr;

/// `addIntToBitVecLemmas.findNumBitsEq goal`: `numBits = n` (and its proof) from the first
/// hypothesis that equates `System.Platform.numBits` with something, if that is a numeral.
fn find_num_bits_eq(
    m: &mut PreProcessM<'_>,
    goal: &lean_types::lean::expr::MVarId,
) -> Res<Option<(Nat, Expr)>> {
    use lean_types::lean::meta::tactic::bv_decide::normalize::basic::HypApi;
    with_mvar_context(m, goal, |m| {
        let hyps = m.with_state(|s| s.hypotheses().clone());
        for hyp in hyps.iter() {
            let Some((ty, lhs, rhs)) = match_eq(hyp.r#type()) else {
                continue;
            };
            let num_bits = NUM_BITS.get();
            if crate::data::vocab::expr::is_const_of(&lhs, num_bits) {
                let v = crate::meta::lit_values::exports::get_nat_value_q(
                    crate::core::rt::trace::MetaStack::meta_m_mut(m),
                    &rhs,
                )?;
                let Some(val) = v.get().cloned() else {
                    return Ok(None);
                };
                return Ok(Some((val, hyp.value().clone())));
            } else if crate::data::vocab::expr::is_const_of(&rhs, num_bits) {
                let v = crate::meta::lit_values::exports::get_nat_value_q(
                    crate::core::rt::trace::MetaStack::meta_m_mut(m),
                    &lhs,
                )?;
                let Some(val) = v.get().cloned() else {
                    return Ok(None);
                };
                let symm = Expr::r#const(
                    EQ_SYMM.get().clone(),
                    lean_types::List::cons(
                        lean_types::lean::level::Level::succ(lean_types::lean::level::Level::zero()),
                        lean_types::List::nil(),
                    ),
                );
                let proof = crate::data::vocab::expr::mk_app_n(
                    symm,
                    &lean_obj::LArray::from_vec(vec![ty, lhs, rhs, hyp.value().clone()]),
                );
                return Ok(Some((val, proof)));
            }
        }
        Ok(None)
    })
}

/// `addIntToBitVecLemmas`' discharger: `numBits = n` by the hypothesis' proof, when `n` is its
/// width.
fn num_bits_discharger(
    d: &mut lean_types::monad::SimpM<'_>,
    num_bits_eq: &Obj,
    prop: Expr,
) -> Res<Obj> {
    use lean_types::lean::meta::sym::simp::discharger::{DischargeResult, DischargeResultApi};
    let failed = || Ok(DischargeResult::failed(false).into_obj());
    let eq = lean_types::Option::<lean_types::Prod<Nat, Expr>>::from_obj(num_bits_eq.clone());
    let Some(p) = eq.get() else {
        return failed();
    };
    let prop =
        crate::sym::instantiate_mvars_s::instantiate_mvars_s(d.inner_mut().inner_mut(), prop)?;
    let Some((_, lhs, rhs)) = match_eq(&prop) else {
        return failed();
    };
    if !crate::data::vocab::expr::is_const_of(&lhs, NUM_BITS.get()) {
        return failed();
    }
    let Some(val) = crate::sym::lit_values::get_nat_value(&rhs) else {
        return failed();
    };
    if *p.fst() != val {
        return failed();
    }
    Ok(DischargeResult::solved(p.snd().clone(), false).into_obj())
}

/// `addIntToBitVecLemmas goal methods`: the `int_toBitVec` lemmas (with the `numBits` hypothesis
/// as discharger) then `toBitVecOfNatProc`, after the methods' `pre`.
pub fn add_int_to_bit_vec_lemmas(
    m: &mut PreProcessM<'_>,
    goal: &lean_types::lean::expr::MVarId,
    methods: Methods,
) -> Res<Methods> {
    use lean_obj::Value as _;
    use lean_obj::closure::Closure;
    use lean_types::monad::SimpFamily;
    let thms = crate::sym::simp::theorems::sym_simp_extension_get_theorems(
        crate::core::rt::trace::MetaStack::meta_m_mut(m).inner_mut(),
        crate::lean_globals::lean::meta::tactic::bv_decide::attr::SYM_INT_TO_BIT_VEC_EXT.get(),
    )?;
    let num_bits_eq: lean_types::Option<lean_types::Prod<Nat, Expr>> =
        match find_num_bits_eq(m, goal)? {
            Some((w, p)) => lean_types::Option::some(lean_types::Prod::new(w, p)),
            None => lean_types::Option::none(),
        };
    let discharge = Closure::from_monadic_fn_with::<SimpFamily>(
        vec![num_bits_eq.into_obj()],
        1,
        |d, caps, mut args| {
            let prop = Expr::from_obj(args.pop().expect("one argument"));
            num_bits_discharger(d, &caps[0], prop).map_err(|e| e.into_obj())
        },
    );
    let rewrite = Closure::from_monadic_fn_with::<SimpFamily>(
        vec![thms.into_obj(), discharge.into_obj()],
        1,
        |d, caps, mut args| {
            let e = Expr::from_obj(args.pop().expect("one argument"));
            crate::sym::simp::rewrite::entry_theorems_rewrite(
                d,
                lean_types::lean::meta::sym::simp::theorems::Theorems::cast_ref(&caps[0]),
                caps[1].clone(),
                e,
            )
            .map(|r| r.into_obj())
            .map_err(|e| e.into_obj())
        },
    );
    let of_nat = Closure::from_monadic_fn::<SimpFamily>(1, |d, mut args| {
        let e = Expr::from_obj(args.pop().expect("one argument"));
        super::procs::to_bit_vec_of_nat_proc(d, &e)
            .map(|r| r.into_obj())
            .map_err(|e| e.into_obj())
    });
    // `methods.pre >> (intToBvThms.rewrite (d := discharge) >> toBitVecOfNatProc)`
    let pre = super::basic::simproc_and_then(
        methods.pre().clone(),
        super::basic::simproc_and_then(rewrite.into_obj(), of_nat.into_obj()),
    );
    Ok(methods.with_pre(pre))
}

/// `addIntToBitVecLemmas goal methods`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.addIntToBitVecLemmas", boxed)]
pub fn entry_add_int_to_bit_vec_lemmas(
    m: &mut PreProcessM<'_>,
    goal: lean_types::lean::expr::MVarId,
    methods: Methods,
) -> Res<Methods> {
    add_int_to_bit_vec_lemmas(m, &goal, methods)
}

/// `M.addSizeTerm e` (Lean defines it and uses it nowhere): `e` recorded among the `USize`/`ISize`
/// terms of the size state.
pub fn add_size_term(
    s: lean_types::lean::meta::tactic::bv_decide::normalize::int_to_bit_vec::SizeState,
    e: lean_types::lean::expr::Expr,
) -> lean_types::lean::meta::tactic::bv_decide::normalize::int_to_bit_vec::SizeState {
    use lean_types::lean::meta::tactic::bv_decide::normalize::int_to_bit_vec::SizeStateApi;
    use slean_rt::containers::HashSetExt;
    let terms = s.relevant_terms().clone().insert(e);
    s.with_relevant_terms(terms)
}

/// `M.addSizeHyp f` (unused in Lean as well): `f` recorded among the hypotheses that mention them.
pub fn add_size_hyp(
    s: lean_types::lean::meta::tactic::bv_decide::normalize::int_to_bit_vec::SizeState,
    f: lean_types::lean::expr::FVarId,
) -> lean_types::lean::meta::tactic::bv_decide::normalize::int_to_bit_vec::SizeState {
    use lean_types::lean::meta::tactic::bv_decide::normalize::int_to_bit_vec::SizeStateApi;
    use slean_rt::containers::HashSetExt;
    let hyps = s.relevant_hyps().clone().insert(f);
    s.with_relevant_hyps(hyps)
}

/// `intToBitVecPass._lam_0`: `Sym.Simp.Methods`' default `pre`/`post`, `fun _ => return .rfl`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.intToBitVecPass._lam_0",
    via = "Lean.Meta.Sym.Simp.SimpM",
    boxed
)]
pub fn int_to_bit_vec_pass_lam_0(_m: &mut lean_types::monad::SimpM<'_>, _e: &Obj) -> Res<Obj> {
    use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultApi as _};
    Ok(SResult::rfl(false, false).into_obj())
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        pap fn p_l_lean_meta_tactic_bvdecide_normalize_inttobitvecpass_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Tactic_BVDecide_Normalize_intToBitVecPass___lam__0___boxed" / 11;
        pap fn p_l_lean_meta_tactic_bvdecide_normalize_inttobitvecpass_lam_1_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Tactic_BVDecide_Normalize_intToBitVecPass___lam__1___boxed" / 13;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.intToBitVecPass", module = "Lean.Meta.Tactic.BVDecide.Normalize.IntToBitVec")] pub c_l_lean_meta_tactic_bvdecide_normalize_inttobitvecpass "Lean.Meta.Tactic.BVDecide.Normalize.intToBitVecPass" = {
        let v1161_x_1 = obj(p_l_lean_meta_tactic_bvdecide_normalize_inttobitvecpass_lam_0_boxed_0());
        let v1164_x_1 = obj(p_l_lean_meta_tactic_bvdecide_normalize_inttobitvecpass_lam_1_boxed_1(v1161_x_1.clone()));
        let v1163_x_1 = s("intToBitVec");
        let v1164_x_2 = f_l_lean_name_mkstr1(v1163_x_1.clone());
        ctor(0, [v1164_x_2.clone(), v1164_x_1.clone()], 0).finish()
    } }
}
