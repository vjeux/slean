//! `Lean.Meta.Tactic.Cbv.Main` (`Lean/Meta/Tactic/Cbv/Main.lean`): the `cbv` evaluator, a pair of
//! `Sym.Simp` simprocs (`cbvPre`/`cbvPost`) that follow call-by-value evaluation as closely as
//! possible, and its entry points `cbvEntry`, `cbvGoal`, `cbvHyp` and `cbvDecideGoal`.
//!
//! The options `cbv.warning` and `cbv.maxSteps` are registered by the compiled initializer.

use crate::core::rt::message::indent_expr;
use crate::core::rt::trace::{default_trace_result, trace, with_trace_node};
use crate::core::rt::views::ExprExt;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::sym::simp::simp_m::{Res, meta, simp, sym};
use crate::sym::sym_m::share;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::ConstantInfo;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, FVarId, LiteralView, MVarId};
use lean_types::lean::level::Level;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::sym::simp::eval_ground::{EvalStepConfig, EvalStepConfigApi};
use lean_types::lean::meta::sym::simp::simp_m::{
    Config as SimpConfig, ConfigApi as SimpConfigApi, Methods, MethodsApi, Result as SResult,
    ResultView,
};
use lean_types::lean::meta::sym::sym_m::{ConfigApi as SymConfigApi, ContextApi as SymContextApi};
use lean_types::lean::meta::tactic::cbv::cbv_simproc::{CbvSimprocs, CbvSimprocsApi};
use lean_types::monad::{MetaM, SimpFamily, SimpM, SymFamily, SymM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

use super::cbv_eval_ext::get_cbv_eval_lemmas;
use super::cbv_simproc::{cbv_simproc_dispatch, get_cbv_simprocs};
use super::control_flow::{
    or_else, reduce_rec_matcher, simproc_try_catch, theorems_rewrite_discharge_none, try_matcher,
    with_cbv_opaque_guard,
};
use super::opaque::is_cbv_opaque;
use super::util::{guard_simproc, is_builtin_value, is_proof_term, mark_as_done_if_failed};
use crate::sym::simp::theorems_lookup::{get_eqn_theorems, get_unfold_theorem};

crate::name! {
    TRACE_CBV = "Meta.Tactic.cbv",
    TRACE_REWRITE = "Meta.Tactic.cbv.rewrite",
    TRACE_UNFOLD = "Meta.Tactic.cbv.unfold",
    TRACE_REDUCE = "Debug.Meta.Tactic.cbv.reduce",
    CONGR_ARG = "congrArg",
    NAME_X = "x",
}

fn rfl() -> SResult {
    SResult::rfl(false, false)
}

/// `cbv.maxSteps.get (← getOptions)`.
fn max_steps(m: &MetaM<'_>) -> usize {
    use lean_types::lean::data::options::OptionApi;
    let opt = crate::lean_globals::lean::meta::tactic::cbv::main::MAX_STEPS.get();
    let default = opt.def_value().to_small().unwrap_or(usize::MAX);
    crate::core::rt::options::get_nat(m.options(), opt.name(), default)
}

/// `{ maxSteps := n }` for `Sym.Simp.Config` (`maxDischargeDepth := 2`).
fn simp_config(max_steps: usize) -> SimpConfig {
    SimpConfig::mk(Nat::small(max_steps), Nat::small(2))
}

/// `Sym.SymM.run x`, `x` a Rust function in `SymM`.
fn sym_m_run<T: Value>(
    m: &mut MetaM<'_>,
    x: impl Fn(&mut SymM<'_>) -> Res<T> + 'static,
) -> MetaResult<T> {
    let c = Closure::from_monadic_fn_local::<SymFamily>(0, move |s, _| {
        x(s).map(Value::into_obj).map_err(Value::into_obj)
    });
    crate::sym::sym_m::entry_sym_m_run(m, c.into_obj()).map(lean_obj::Value::from_obj)
}

/// `SimpM.run' x methods config`, `x` a Rust function in `SimpM`.
fn simp_m_run_prime<T: Value>(
    s: &mut SymM<'_>,
    methods: Methods,
    config: SimpConfig,
    x: impl Fn(&mut SimpM<'_>) -> Res<T> + 'static,
) -> Res<T> {
    let c = Closure::from_monadic_fn_local::<SimpFamily>(0, move |d, _| {
        x(d).map(Value::into_obj).map_err(Value::into_obj)
    });
    crate::sym::simp::simp_m::entry_simp_m_run_prime(s, c.into_obj(), methods, config)
        .map(lean_obj::Value::from_obj)
}

/// `Sym.withoutShareCommonChecks x`: `x` with the `shareCommon` invariant checks off.
fn without_share_common_checks<R>(s: &mut SymM<'_>, x: impl FnOnce(&mut SymM<'_>) -> R) -> R {
    let ctx = s.ctx().clone();
    let cfg = ctx
        .config()
        .clone()
        .with_enforce_fold_projs(false)
        .with_enforce_unfold_reducible(false);
    let ctx = ctx.with_config(cfg);
    s.with_ctx(&ctx, |s| x(s))
}

/// The message of a `.step e' ..` result: `pre{indentExpr e}\n==>{indentExpr e'}`.
fn step_msg(pre: &str, e: &Expr, e2: &Expr) -> MessageData {
    m!(pre, indent_expr(e), "\n==>", indent_expr(e2))
}

/// `tryEquations e`: the equation theorems of the head function.
pub fn try_equations(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    if !matches!(e.view(), ExprView::App { .. }) {
        return Ok(rfl());
    }
    let Some(app_fn) = e.get_app_fn().const_name().cloned() else {
        return Ok(rfl());
    };
    let thms = get_eqn_theorems(meta(d), &app_fn)?;
    let result = simproc_try_catch(d, e, |d, e| theorems_rewrite_discharge_none(d, &thms, e))?;
    if let ResultView::Step { e_prime, .. } = result.view() {
        trace(d, TRACE_REWRITE.get(), || {
            m!(
                "equation `",
                &app_fn,
                "`:",
                indent_expr(e),
                "\n==>",
                indent_expr(e_prime)
            )
        })?;
    }
    Ok(result)
}

/// `tryUnfold e`: the unfold equation of the head function.
pub fn try_unfold(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    if !matches!(e.view(), ExprView::App { .. }) {
        return Ok(rfl());
    }
    let Some(app_fn) = e.get_app_fn().const_name().cloned() else {
        return Ok(rfl());
    };
    let Some(thm) = get_unfold_theorem(meta(d), &app_fn)? else {
        return Ok(rfl());
    };
    let result = simproc_try_catch(d, e, |d, e| {
        crate::sym::simp::rewrite::entry_theorem_rewrite(
            d,
            thm.clone(),
            e.clone(),
            super::control_flow::discharge_none_pap().into_obj(),
        )
    })?;
    if let ResultView::Step { e_prime, .. } = result.view() {
        trace(d, TRACE_UNFOLD.get(), || {
            m!(
                "unfold `",
                &app_fn,
                "`:",
                indent_expr(e),
                "\n==>",
                indent_expr(e_prime)
            )
        })?;
    }
    Ok(result)
}

/// `betaReduce e`.
pub fn beta_reduce(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    let new = crate::tactic::calls::head_beta(e.clone());
    let new = share(sym(d), new)?;
    trace(d, TRACE_REDUCE.get(), || step_msg("beta:", e, &new))?;
    let h = crate::sym::infer_type::mk_eq_refl(sym(d), new.clone())?;
    Ok(SResult::step(new, h, false, false))
}

/// `tryCbvTheorems e`: the `@[cbv_eval]` rules of the head function.
pub fn try_cbv_theorems(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    let Some(fn_name) = e.get_app_fn().const_name().cloned() else {
        return Ok(rfl());
    };
    let Some(eval_lemmas) = get_cbv_eval_lemmas(crate::sym::simp::simp_m::core(d), &fn_name)?
    else {
        return Ok(rfl());
    };
    let result = simproc_try_catch(d, e, |d, e| {
        theorems_rewrite_discharge_none(d, &eval_lemmas, e)
    })?;
    if let ResultView::Step { e_prime, .. } = result.view() {
        trace(d, TRACE_REWRITE.get(), || {
            m!(
                "@[cbv_eval] `",
                &fn_name,
                "`:",
                indent_expr(e),
                "\n==>",
                indent_expr(e_prime)
            )
        })?;
    }
    Ok(result)
}

/// `handleConstApp`: equation theorems, then unfold equations.
pub fn handle_const_app(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    or_else(d, e, try_equations, try_unfold)
}

/// `isPartialAppQuick e` (v4.38): decides `isPartialApp` from the declared type alone when possible.
fn is_partial_app_quick(s: &mut SymM<'_>, e: &Expr) -> Option<bool> {
    let ExprView::Const { decl_name, .. } = e.get_app_fn().view() else {
        return None;
    };
    let env = s.inner().inner().with_state(|st| {
        use lean_types::lean::core_m::StateApi as _;
        st.env().clone()
    });
    let info = crate::env::environment::find_q(env.clone(), decl_name.clone(), false)
        .get()
        .cloned()?;
    let mut ty = crate::data::vocab::declaration::to_constant_val(&info)
        .r#type()
        .clone();
    let num_args = e.get_app_num_args();
    for _ in 0..num_args {
        match ty.view() {
            ExprView::ForallE { body, .. } => ty = body.clone(),
            _ => return None,
        }
    }
    if matches!(ty.view(), ExprView::ForallE { .. }) {
        return Some(true);
    }
    match ty.get_app_fn().view() {
        ExprView::Sort { .. } => Some(false),
        ExprView::Const { decl_name: n, .. } => {
            if matches!(
                crate::env::environment::find_q(env, n.clone(), false)
                    .get()
                    .map(|c| c.view()),
                Some(lean_types::lean::declaration::ConstantInfoView::InductInfo { .. })
            ) {
                Some(false)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// `isPartialApp e`: whether `e`'s type is a function type (after `whnfD`).
pub fn is_partial_app(s: &mut SymM<'_>, e: &Expr) -> Res<bool> {
    if let Some(b) = is_partial_app_quick(s, e) {
        return Ok(b);
    }
    let ty = crate::sym::infer_type::infer_type(s, e.clone())?;
    // Fast path: a syntactically functional type cannot whnf to a non-function.
    if matches!(ty.view(), ExprView::ForallE { .. }) {
        return Ok(true);
    }
    let ty = s.inner_mut().whnf_d(ty)?;
    Ok(matches!(ty.view(), ExprView::ForallE { .. }))
}

/// `getConstInfo c` in `MetaM` (its `throwUnknownConstant`, with the message context).
fn get_const_info(m: &mut MetaM<'_>, c: &Name) -> MetaResult<ConstantInfo> {
    crate::core::rt::monad_env::get_const_info(m, c.clone())
}

/// `handleApp e`: the post-pass on applications. A `@[cbv_opaque]` or partially applied head only
/// tries `@[cbv_eval]` rules (the result marked done); otherwise rules, equation and unfold
/// theorems, then kernel reduction. A lambda head is beta-reduced.
pub fn handle_app(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    if !matches!(e.view(), ExprView::App { .. }) {
        return Ok(rfl());
    }
    match e.get_app_fn().view() {
        ExprView::Const { decl_name, .. } => {
            let c = decl_name.clone();
            if is_cbv_opaque(crate::sym::simp::simp_m::core(d), &c)? {
                return Ok(mark_as_done_if_failed(try_cbv_theorems(d, e)?));
            }
            if is_partial_app(sym(d), e)? {
                return Ok(mark_as_done_if_failed(try_cbv_theorems(d, e)?));
            }
            let info = get_const_info(meta(d), &c)?;
            or_else(d, e, try_cbv_theorems, |d, e| {
                or_else(
                    d,
                    e,
                    |d, e| {
                        guard_simproc(
                            d,
                            |_| crate::data::vocab::declaration::has_value(&info, false),
                            handle_const_app,
                            e,
                        )
                    },
                    reduce_rec_matcher,
                )
            })
        }
        ExprView::Lam { .. } => beta_reduce(d, e),
        _ => Ok(rfl()),
    }
}

/// `handleOpaqueConst e`: a `@[cbv_opaque]` constant only tries its `@[cbv_eval]` rules.
pub fn handle_opaque_const(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    let ExprView::Const { decl_name, .. } = e.view() else {
        return Ok(rfl());
    };
    let c = decl_name.clone();
    if is_cbv_opaque(crate::sym::simp::simp_m::core(d), &c)? {
        return Ok(mark_as_done_if_failed(try_cbv_theorems(d, e)?));
    }
    Ok(rfl())
}

/// `foldLit e`: a raw natural literal as `OfNat.ofNat`.
pub fn fold_lit(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    let ExprView::Lit { a0 } = e.view() else {
        return Ok(rfl());
    };
    let LiteralView::NatVal { val } = a0.view() else {
        return Ok(rfl());
    };
    let new = share(sym(d), crate::data::vocab::expr::mk_nat_lit(val.clone()))?;
    trace(d, TRACE_REDUCE.get(), || m!("foldLit: ", e, " ==> ", &new))?;
    let h = crate::sym::infer_type::mk_eq_refl(sym(d), e.clone())?;
    Ok(SResult::step(new, h, false, false))
}

/// `zetaReduce e`: a dependent `let` substituted.
pub fn zeta_reduce(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    let ExprView::LetE { value, body, .. } = e.view() else {
        return Ok(rfl());
    };
    let new =
        crate::meta::whnf::exports::expand_let(body, LArray::from_vec(vec![value.clone()]), true);
    let new = share(sym(d), new)?;
    trace(d, TRACE_REDUCE.get(), || step_msg("zeta:", e, &new))?;
    let h = crate::sym::infer_type::mk_eq_refl(sym(d), new.clone())?;
    Ok(SResult::step(new, h, false, false))
}

/// `peelProjSpine e acc`: for `base.proj₁.….projₙ`, the projections outermost first and `base`.
pub fn peel_proj_spine(e: &Expr, acc: Vec<Expr>) -> (Vec<Expr>, Expr) {
    let mut acc = acc;
    let mut e = e.clone();
    loop {
        let next = match e.view() {
            ExprView::Proj { r#struct, .. } => r#struct.clone(),
            _ => return (acc, e),
        };
        acc.push(e);
        e = next;
    }
}

/// `e.isArrow`.
fn is_arrow(e: &Expr) -> bool {
    match e.view() {
        ExprView::ForallE { body, .. } => body.loose_bvar_range() == 0,
        _ => false,
    }
}

/// `mkApp6 (mkConst ``congrArg [u, v]) α β a a' f h`.
fn mk_congr_arg(u: Level, v: Level, args: [Expr; 6]) -> Expr {
    let c = Expr::r#const(
        CONGR_ARG.get().clone(),
        List::cons(u, List::cons(v, List::nil())),
    );
    args.into_iter().fold(c, Expr::app)
}

/// `trySpineCongrArg e cd`: a last resort for nested dependent projections whose composite is
/// non-dependent: `congrArg` with the composite projection function.
pub fn try_spine_congr_arg(d: &mut SimpM<'_>, e: &Expr, cd: bool) -> Res<SResult> {
    let (projs, base) = peel_proj_spine(e, Vec::new());
    // A single projection over an unchanged struct was already handled by `handleProj`.
    if projs.len() < 2 {
        return Ok(SResult::rfl(true, cd));
    }
    let res = simp(d, base.clone())?;
    let (base2, proof, cd2) = match res.view() {
        ResultView::Step {
            e_prime,
            proof,
            context_dependent,
            ..
        } => (e_prime.clone(), proof.clone(), context_dependent),
        ResultView::Rfl {
            context_dependent, ..
        } => return Ok(SResult::rfl(true, cd || context_dependent)),
        ResultView::_Phantom(..) => unreachable!(),
    };
    let cd = cd || cd2;
    let mut body = Expr::bvar(Nat::small(0));
    for p in projs.iter().rev() {
        let ExprView::Proj { type_name, idx, .. } = p.view() else {
            unreachable!()
        };
        body = Expr::proj(type_name.clone(), idx.clone(), body);
    }
    let base_ty = crate::sym::infer_type::infer_type(sym(d), base2.clone())?;
    let congr_fun = Expr::lam(NAME_X.get().clone(), base_ty, body, BinderInfo::Default);
    let congr_fun_ty = crate::sym::infer_type::infer_type(sym(d), congr_fun.clone())?;
    if !is_arrow(&congr_fun_ty) {
        return Ok(SResult::rfl(true, cd));
    }
    let ExprView::ForallE {
        binder_type: alpha,
        body: beta,
        ..
    } = congr_fun_ty.view()
    else {
        unreachable!()
    };
    let (alpha, beta) = (alpha.clone(), beta.clone());
    let u = crate::sym::infer_type::get_level(sym(d), alpha.clone())?;
    let v = crate::sym::infer_type::get_level(sym(d), beta.clone())?;
    let new_proof = mk_congr_arg(u, v, [alpha, beta, base, base2.clone(), congr_fun, proof]);
    let mut new_e = base2;
    for p in projs.iter().rev() {
        new_e = crate::sym::alpha_share_builder::update_proj_s(sym(d), p, new_e)?;
    }
    if crate::sym::expr_ptr::is_same_expr(&new_e, e) {
        return Ok(SResult::rfl(true, cd));
    }
    // `.step newE newProof cd`: the positional `cd` is the `done` flag.
    Ok(SResult::step(new_e, new_proof, cd, false))
}

/// The trace node message of `handleProj`.
fn proj_msg(ty: &Name, idx: &Nat, e: &Expr, r: &Result<SResult, Exception>) -> MessageData {
    let idx = idx.to_small().unwrap_or(0);
    match r {
        Ok(res) => match res.view() {
            ResultView::Step { e_prime, .. } => m!(
                "proj `",
                ty,
                "`.",
                idx,
                ":",
                indent_expr(e),
                "\n==>",
                indent_expr(e_prime)
            ),
            ResultView::Rfl { done: true, .. } => {
                m!("proj `", ty, "`.", idx, ": stuck", indent_expr(e))
            }
            _ => m!("proj `", ty, "`.", idx, ": no change"),
        },
        Err(err) => m!(
            "proj `",
            ty,
            "`.",
            idx,
            ": ",
            crate::tactic::calls::exception_to_message_data(err)
        ),
    }
}

/// `withCbvOpaqueGuard <| withDefault <| reduceProj? e`.
fn reduce_proj_guarded(d: &mut SimpM<'_>, e: Expr) -> Res<Option<Expr>> {
    with_cbv_opaque_guard(meta(d), |m| {
        m.with_transparency(crate::meta::basic::TransparencyMode::Default, |m| {
            crate::meta::whnf::reduce_proj_q(m, &e)
        })
    })
}

/// `handleProj e`: the struct simplified, then the projection reduced: through `congrArg` when the
/// projection's type is non-dependent, else by reduction, else (definitionally equal structs) by
/// `HCongr`; a stuck tower of projections through [`try_spine_congr_arg`].
pub fn handle_proj(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    let ExprView::Proj {
        type_name,
        idx,
        r#struct,
    } = e.view()
    else {
        return Ok(rfl());
    };
    let (type_name, idx, strct) = (type_name.clone(), idx.clone(), r#struct.clone());
    let (tn, ix, e1) = (type_name.clone(), idx.clone(), e.clone());
    with_trace_node(
        d,
        TRACE_REDUCE.get(),
        default_trace_result,
        |_, r| Ok(proj_msg(&tn, &ix, &e1, r)),
        |d| {
            let res = simp(d, strct.clone())?;
            match res.view() {
                ResultView::Rfl {
                    context_dependent: cd,
                    ..
                } => {
                    let p = Expr::proj(type_name.clone(), idx.clone(), strct.clone());
                    let Some(reduced) = reduce_proj_guarded(d, p)? else {
                        return try_spine_congr_arg(d, e, cd);
                    };
                    let reduced = share(sym(d), reduced)?;
                    let h = crate::sym::infer_type::mk_eq_refl(sym(d), reduced.clone())?;
                    Ok(SResult::step(reduced, h, cd, false))
                }
                ResultView::Step {
                    e_prime,
                    proof,
                    context_dependent: cd,
                    ..
                } => {
                    let (e2, proof) = (e_prime.clone(), proof.clone());
                    let ty = crate::sym::infer_type::infer_type(sym(d), e2.clone())?;
                    let congr_fun = Expr::lam(
                        NAME_X.get().clone(),
                        ty,
                        Expr::proj(type_name.clone(), idx.clone(), Expr::bvar(Nat::small(0))),
                        BinderInfo::Default,
                    );
                    let congr_fun_ty =
                        crate::sym::infer_type::infer_type(sym(d), congr_fun.clone())?;
                    // A non-dependent projection function proves `e.i = e'.i` from `e = e'`.
                    if is_arrow(&congr_fun_ty) {
                        let ExprView::ForallE {
                            binder_type: alpha,
                            body: beta,
                            ..
                        } = congr_fun_ty.view()
                        else {
                            unreachable!()
                        };
                        let (alpha, beta) = (alpha.clone(), beta.clone());
                        let u = crate::sym::infer_type::get_level(sym(d), alpha.clone())?;
                        let v = crate::sym::infer_type::get_level(sym(d), beta.clone())?;
                        let new_proof = mk_congr_arg(
                            u,
                            v,
                            [alpha, beta, strct.clone(), e2.clone(), congr_fun, proof],
                        );
                        let new_e = crate::sym::alpha_share_builder::update_proj_s(sym(d), e, e2)?;
                        return Ok(SResult::step(new_e, new_proof, cd, false));
                    }
                    // A dependent projection: reduction first.
                    match reduce_proj_guarded(d, e.clone())? {
                        Some(reduced) => {
                            let reduced = share(sym(d), reduced)?;
                            let h = crate::sym::infer_type::mk_eq_refl(sym(d), reduced.clone())?;
                            Ok(SResult::step(reduced, h, cd, false))
                        }
                        None => {
                            // The last resort: heterogeneous congruence, turned into an equality.
                            if !crate::sym::sym_m::is_def_eq_i(sym(d), strct.clone(), e2.clone())? {
                                return Ok(SResult::rfl(true, cd));
                            }
                            let hcongr = crate::meta::congr_theorems::exports::mk_hcongr(
                                meta(d),
                                congr_fun,
                            )?;
                            use lean_types::lean::meta::congr_theorems::CongrTheoremApi;
                            let new_proof = Expr::app(
                                Expr::app(
                                    Expr::app(hcongr.proof().clone(), strct.clone()),
                                    e2.clone(),
                                ),
                                proof,
                            );
                            // `struct` and `e'` are defeq: the check is skipped.
                            let new_proof =
                                crate::meta::app_builder::mk_eq_of_heq(meta(d), new_proof, false)?;
                            let new_e =
                                crate::sym::alpha_share_builder::update_proj_s(sym(d), e, e2)?;
                            Ok(SResult::step(new_e, new_proof, cd, false))
                        }
                    }
                }
                ResultView::_Phantom(..) => unreachable!(),
            }
        },
        false,
        "",
    )
}

/// `simplifyAppFn e`: for a head that is neither a constant nor a lambda (`p.1 x`), the head
/// simplified and the proof lifted through `congrArg`.
pub fn simplify_app_fn(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    if !matches!(e.view(), ExprView::App { .. }) {
        return Ok(rfl());
    }
    let f = e.get_app_fn().clone();
    if matches!(f.view(), ExprView::Lam { .. } | ExprView::Const { .. }) {
        return Ok(rfl());
    }
    let res = simp(d, f.clone())?;
    let ResultView::Step {
        e_prime,
        proof,
        context_dependent: cd,
        ..
    } = res.view()
    else {
        return Ok(res);
    };
    let (e2, proof) = (e_prime.clone(), proof.clone());
    let args = e.get_app_args();
    let new_type = crate::sym::infer_type::infer_type(sym(d), e2.clone())?;
    let body = args.iter().fold(Expr::bvar(Nat::small(0)), |acc, a| {
        Expr::app(acc, a.clone())
    });
    let congr_fun = Expr::lam(
        NAME_X.get().clone(),
        new_type.clone(),
        body,
        BinderInfo::Default,
    );
    let new_value = crate::sym::alpha_share_builder::mk_app_n_s(
        sym(d),
        e2.clone(),
        &LArray::from_vec(args.clone()),
    )?;
    let result_type = crate::sym::infer_type::infer_type(sym(d), e.clone())?;
    let u = crate::sym::infer_type::get_level(sym(d), new_type.clone())?;
    let v = crate::sym::infer_type::get_level(sym(d), result_type.clone())?;
    let new_proof = mk_congr_arg(u, v, [new_type, result_type, f, e2, congr_fun, proof]);
    trace(d, TRACE_REDUCE.get(), || {
        step_msg("simplifyAppFn:", e, &new_value)
    })?;
    // `.step newValue newProof cd`: the positional `cd` is the `done` flag.
    Ok(SResult::step(new_value, new_proof, cd, false))
}

/// `handleConst e`: a definition constant unfolded to its (reducibles-unfolded) body.
pub fn handle_const(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    let ExprView::Const { decl_name, us } = e.view() else {
        return Ok(rfl());
    };
    let (n, lvls) = (decl_name.clone(), us.clone());
    let info = get_const_info(meta(d), &n)?;
    if !crate::data::vocab::declaration::is_definition(&info) {
        return Ok(rfl());
    }
    if is_partial_app(sym(d), e)? {
        return Ok(rfl());
    }
    let lps = crate::data::vocab::declaration::level_params(&info);
    if !(crate::data::vocab::declaration::has_value(&info, false)
        && lps.iter().count() == lvls.iter().count())
    {
        return Ok(rfl());
    }
    let f_body = crate::env::core_m_ops::instantiate_value_level_params(
        crate::sym::simp::simp_m::core(d),
        &info,
        lvls,
        false,
    )?;
    let f_body = crate::sym::sym_m::entry_unfold_reducible(meta(d), f_body)?;
    let e_new = share(sym(d), f_body)?;
    trace(d, TRACE_UNFOLD.get(), || {
        m!(
            "const `",
            &n,
            "`:",
            indent_expr(e),
            "\n==>",
            indent_expr(&e_new)
        )
    })?;
    let h = crate::sym::infer_type::mk_eq_refl(sym(d), e_new.clone())?;
    Ok(SResult::step(e_new, h, false, false))
}

/// `cbvPreStep e`: the pre-pass's structural dispatch.
pub fn cbv_pre_step(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    match e.view() {
        ExprView::Lit { .. } => fold_lit(d, e),
        ExprView::Proj { .. } => handle_proj(d, e),
        ExprView::Const { .. } => {
            super::control_flow::and_then(d, e, handle_opaque_const, |d, e| {
                or_else(d, e, try_cbv_theorems, handle_const)
            })
        }
        ExprView::App { .. } => or_else(d, e, try_matcher, simplify_app_fn),
        ExprView::LetE { nondep, .. } => {
            if nondep {
                let r = crate::sym::simp::have::to_beta_app(sym(d), e)?;
                Ok(SResult::step(r.e, r.h, false, false))
            } else {
                zeta_reduce(d, e)
            }
        }
        ExprView::ForallE { .. }
        | ExprView::Lam { .. }
        | ExprView::Fvar { .. }
        | ExprView::Mvar { .. }
        | ExprView::Bvar { .. }
        | ExprView::Sort { .. } => Ok(SResult::rfl(true, false)),
        _ => Ok(rfl()),
    }
}

fn erased(
    s: &CbvSimprocs,
) -> &lean_types::lean::data::persistent_hash_set::PersistentHashSet<Name> {
    lean_types::lean::data::persistent_hash_set::PersistentHashSet::<Name>::cast_ref(s.erased())
}

/// `cbvPre simprocs e`: builtin values and proofs skipped, the `pre` simprocs, then
/// [`cbv_pre_step`].
pub fn cbv_pre(d: &mut SimpM<'_>, simprocs: &CbvSimprocs, e: &Expr) -> Res<SResult> {
    or_else(d, e, is_builtin_value, |d, e| {
        or_else(d, e, is_proof_term, |d, e| {
            or_else(
                d,
                e,
                |d, e| cbv_simproc_dispatch(d, simprocs.pre(), erased(simprocs), e),
                cbv_pre_step,
            )
        })
    })
}

/// `evalGround` with the default `EvalStepConfig` (`maxExponent := 255`, `maxShiftLeft := 65536`,
/// `bitVecOfNat := true`).
fn eval_ground(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    let cfg = EvalStepConfig::mk(Nat::small(255), Nat::small(65536), true);
    crate::sym::simp::eval_ground::entry_eval_ground(d, &cfg, e)
}

/// `cbvPost simprocs e`: ground evaluation, the `eval` simprocs, [`handle_app`], then the `post`
/// simprocs.
pub fn cbv_post(d: &mut SimpM<'_>, simprocs: &CbvSimprocs, e: &Expr) -> Res<SResult> {
    or_else(d, e, eval_ground, |d, e| {
        or_else(
            d,
            e,
            |d, e| cbv_simproc_dispatch(d, simprocs.eval(), erased(simprocs), e),
            |d, e| {
                or_else(d, e, handle_app, |d, e| {
                    cbv_simproc_dispatch(d, simprocs.post(), erased(simprocs), e)
                })
            },
        )
    })
}

/// `mkCbvMethods simprocs`: `{ pre := cbvPre simprocs, post := cbvPost simprocs }`.
pub fn mk_cbv_methods(simprocs: &CbvSimprocs) -> Methods {
    let pre = Closure::from_monadic_fn_with::<SimpFamily>(
        vec![simprocs.clone().into_obj()],
        1,
        |d, caps, mut args| {
            let e = Expr::from_obj(args.pop().expect("one argument"));
            cbv_pre(d, CbvSimprocs::cast_ref(&caps[0]), &e)
                .map(Value::into_obj)
                .map_err(Value::into_obj)
        },
    );
    let post = Closure::from_monadic_fn_with::<SimpFamily>(
        vec![simprocs.clone().into_obj()],
        1,
        |d, caps, mut args| {
            let e = Expr::from_obj(args.pop().expect("one argument"));
            cbv_post(d, CbvSimprocs::cast_ref(&caps[0]), &e)
                .map(Value::into_obj)
                .map_err(Value::into_obj)
        },
    );
    Methods::mk(pre.into_obj(), post.into_obj())
}

/// `cbvCore e config`: the evaluator, with the `shareCommon` invariant checks off (`cbv` processes
/// kernel projections natively and builds fresh terms with reducible constants; it may run inside
/// an enclosing `SymM` session, so the checks are disabled here rather than by `SymM.run`'s
/// configuration).
pub fn cbv_core(s: &mut SymM<'_>, e: &Expr, config: SimpConfig) -> Res<SResult> {
    without_share_common_checks(s, |s| {
        let simprocs = get_cbv_simprocs(s.inner_mut().inner_mut())?;
        let methods = mk_cbv_methods(&simprocs);
        let e = e.clone();
        simp_m_run_prime(s, methods, config, move |d| simp(d, e.clone()))
    })
}

/// The trace node message of the entry points: `pre:{indentExpr e}\n==>{indentExpr e'}`, or
/// `pre: no change` (`no_change` decides what follows), or the exception.
fn entry_msg(
    step: impl FnOnce(&Expr) -> MessageData,
    no_change: MessageData,
    prefix: MessageData,
    r: &Result<SResult, Exception>,
) -> MessageData {
    match r {
        Ok(res) => match res.view() {
            ResultView::Step { e_prime, .. } => step(e_prime),
            _ => no_change,
        },
        Err(err) => m!(prefix, crate::tactic::calls::exception_to_message_data(err)),
    }
}

/// `cbvEntry e`: one expression reduced (`conv => cbv`).
pub fn cbv_entry(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<SResult> {
    let e0 = e.clone();
    with_trace_node(
        m,
        TRACE_CBV.get(),
        default_trace_result,
        |_, r| {
            Ok(entry_msg(
                |e2| m!("cbv:", indent_expr(&e0), "\n==>", indent_expr(e2)),
                m!("cbv: no change", indent_expr(&e0)),
                m!("cbv: "),
                r,
            ))
        },
        |m| {
            let simprocs = get_cbv_simprocs(m.inner_mut())?;
            let config = simp_config(max_steps(m));
            let methods = mk_cbv_methods(&simprocs);
            let e = crate::sym::sym_m::entry_unfold_reducible(m, e.clone())?;
            sym_m_run(m, move |s| {
                without_share_common_checks(s, |s| {
                    let e = crate::sym::sym_m::share_common(s, e.clone())?;
                    simp_m_run_prime(s, methods.clone(), config.clone(), move |d| {
                        simp(d, e.clone())
                    })
                })
            })
        },
        false,
        "",
    )
}

/// `mvarId.withContext x` in `SymM`.
fn with_mvar_context_sym<R>(
    s: &mut SymM<'_>,
    mvar_id: &MVarId,
    x: impl FnOnce(&mut SymM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let decl = s.inner_mut().get_mvar_decl(mvar_id)?;
    let ctx = s
        .inner()
        .ctx()
        .clone()
        .with_lctx(decl.lctx().clone())
        .with_local_instances(decl.local_instances().clone());
    crate::sym::sym_m::with_meta_ctx_sym(s, &ctx, x)
}

/// `cbvGoalCore mvarId`: the target of a preprocessed goal reduced, within the caller's `SymM`
/// context; the goal closed when it becomes `True` or by `refl`.
pub fn cbv_goal_core(s: &mut SymM<'_>, mvar_id: &MVarId) -> Res<Option<MVarId>> {
    without_share_common_checks(s, |s| {
        let config = simp_config(max_steps(s.inner()));
        with_mvar_context_sym(s, mvar_id, |s| {
            let mut mvar_id_new = mvar_id.clone();
            let target = crate::tactic::meta::tactic::util::get_type(s.inner_mut(), &mvar_id_new)?;
            let t0 = target.clone();
            let result = with_trace_node(
                s,
                TRACE_CBV.get(),
                default_trace_result,
                |_, r| {
                    Ok(entry_msg(
                        |t2| m!("target:", indent_expr(&t0), "\n==>", indent_expr(t2)),
                        m!("target: no change"),
                        m!("target: "),
                        r,
                    ))
                },
                |s| cbv_core(s, &target, config.clone()),
                false,
                "",
            )?;
            if let ResultView::Step { e_prime, proof, .. } = result.view() {
                let (t2, proof) = (e_prime.clone(), proof.clone());
                if crate::data::vocab::expr2::is_true(t2.clone()) {
                    let pf = crate::meta::app_builder::mk_of_eq_true(s.inner_mut(), proof)?;
                    crate::tactic::calls::assign(s.inner_mut(), &mvar_id_new, pf);
                    return Ok(None);
                }
                mvar_id_new = crate::tactic::meta::tactic::replace::replace_target_eq(
                    s.inner_mut(),
                    &mvar_id_new,
                    t2,
                    proof,
                )?;
            }
            // Try refl to close equation goals.
            let saved = s.inner_mut().save_state()?;
            let g = mvar_id_new.clone();
            lean_obj::except::try_catch(
                s,
                |s| {
                    crate::tactic::meta::tactic::refl::refl(s.inner_mut(), &g, true)?;
                    Ok(None)
                },
                |s, _| {
                    s.inner_mut().restore(&saved)?;
                    Ok(Some(mvar_id_new.clone()))
                },
            )
        })
    })
}

/// `cbvHyp mvarId fvarId`: the type of a hypothesis reduced in its own `SymM` session (as
/// `conv at h => cbv`); the local context changes only after the session.
pub fn cbv_hyp(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
) -> MetaResult<Option<MVarId>> {
    use crate::meta::basic::LocalDeclExt;
    m.with_mvar_context(mvar_id, |m| {
        let local_decl = m.get_fvar_decl(fvar_id)?;
        let ty = m.instantiate_mvars(local_decl.type_().clone());
        let config = simp_config(max_steps(m));
        let user_name = crate::data::vocab::local_context::user_name(&local_decl);
        let (ty0, un) = (ty.clone(), user_name.clone());
        let result = with_trace_node(
            m,
            TRACE_CBV.get(),
            default_trace_result,
            |_, r| {
                Ok(entry_msg(
                    |t2| {
                        m!(
                            "hypothesis `",
                            &un,
                            "`:",
                            indent_expr(&ty0),
                            "\n==>",
                            indent_expr(t2)
                        )
                    },
                    m!("hypothesis `", &un, "`: no change"),
                    m!("hypothesis `", &un, "`: "),
                    r,
                ))
            },
            |m| {
                let ty = crate::sym::sym_m::entry_unfold_reducible(m, ty.clone())?;
                sym_m_run(m, move |s| {
                    without_share_common_checks(s, |s| {
                        let ty = crate::sym::sym_m::share_common(s, ty.clone())?;
                        cbv_core(s, &ty, config.clone())
                    })
                })
            },
            false,
            "",
        )?;
        match result.view() {
            ResultView::Rfl { .. } => Ok(Some(mvar_id.clone())),
            ResultView::Step { e_prime, proof, .. } => {
                let (t2, proof) = (e_prime.clone(), proof.clone());
                if crate::data::vocab::expr2::is_false(t2.clone()) {
                    let goal_ty = crate::tactic::meta::tactic::util::get_type(m, mvar_id)?;
                    let h = crate::meta::app_builder::mk_eq_mp(
                        m,
                        proof,
                        crate::data::vocab::local_context::to_expr(local_decl.clone()),
                    )?;
                    let pf = crate::meta::app_builder::mk_false_elim(m, goal_ty, h)?;
                    crate::tactic::calls::assign(m, mvar_id, pf);
                    Ok(None)
                } else {
                    let r = crate::tactic::meta::tactic::replace::replace_local_decl(
                        m, mvar_id, fvar_id, t2, proof,
                    )?;
                    Ok(Some(r.mvar_id))
                }
            }
            ResultView::_Phantom(..) => unreachable!(),
        }
    })
}

/// `cbvGoal mvarId`: the goal preprocessed (`Sym.preprocessMVar`), then [`cbv_goal_core`].
pub fn cbv_goal(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<Option<MVarId>> {
    let g = mvar_id.clone();
    let r: LOption<MVarId> = sym_m_run(m, move |s| {
        let g2 = crate::sym::util::preprocess_mvar(s, g.clone())?;
        Ok(LOption::from_option(cbv_goal_core(s, &g2)?))
    })?;
    Ok(r.get().cloned())
}

/// `cbvDecideGoal m`: a goal `decide P = true` closed by reducing its left-hand side with `cbv`, or
/// an error saying the proposition is false or where the reduction got stuck.
pub fn cbv_decide_goal(m: &mut MetaM<'_>, goal: &MVarId) -> MetaResult<()> {
    let g = goal.clone();
    with_trace_node(
        m,
        TRACE_CBV.get(),
        default_trace_result,
        |_, r: &Result<(), Exception>| {
            Ok(match r {
                Ok(()) => m!("decide_cbv: closed goal"),
                Err(err) => m!(
                    "decide_cbv: ",
                    crate::tactic::calls::exception_to_message_data(err)
                ),
            })
        },
        |m| {
            let config = simp_config(max_steps(m));
            let _: Obj = sym_m_run(m, move |s| {
                let g = crate::sym::util::preprocess_mvar(s, g.clone())?;
                let ty = crate::tactic::meta::tactic::util::get_type(s.inner_mut(), &g)?;
                let Some((_, lhs, _)) = crate::tactic::calls::eq_q(&ty) else {
                    return crate::tactic_meta::helpers::throw_error_meta(
                        s.inner_mut(),
                        m!(
                            "`decide_cbv`: expected goal of the form `decide _ = true`, got: ",
                            indent_expr(&ty)
                        ),
                    );
                };
                let result = cbv_core(s, &lhs, config.clone())?;
                let res_e = crate::sym::simp::result::result_get_result_expr(&lhs, &result);
                trace(s, TRACE_CBV.get(), || {
                    m!(
                        "decide_cbv:",
                        indent_expr(&lhs),
                        "\n==>",
                        indent_expr(&res_e)
                    )
                })?;
                let (e2, on_true): (Expr, Option<Expr>) = match result.view() {
                    ResultView::Rfl { .. } => (lhs.clone(), None),
                    ResultView::Step { e_prime, proof, .. } => {
                        (e_prime.clone(), Some(proof.clone()))
                    }
                    ResultView::_Phantom(..) => unreachable!(),
                };
                if crate::sym::sym_m::is_bool_true_expr(s, &e2)? {
                    match on_true {
                        None => crate::tactic::meta::tactic::refl::refl(s.inner_mut(), &g, true)?,
                        Some(proof) => crate::tactic::calls::assign(s.inner_mut(), &g, proof),
                    }
                    Ok(Obj::boxed(0))
                } else if crate::sym::sym_m::is_bool_false_expr(s, &e2)? {
                    crate::tactic_meta::helpers::throw_error_meta(
                        s.inner_mut(),
                        m!("`decide_cbv` failed: the proposition evaluates to `false`"),
                    )
                } else {
                    crate::tactic_meta::helpers::throw_error_meta(
                        s.inner_mut(),
                        m!(
                            "`decide_cbv` failed: could not reduce the expression to a boolean value; got stuck at: ",
                            indent_expr(&e2)
                        ),
                    )
                }
            })?;
            Ok(())
        },
        false,
        "",
    )
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    macro_rules! simprocs {
        ($($(#[$f_lean:meta])* $f:ident),*) => {$(
            $(#[$f_lean])* pub fn $f(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
                crate::tactic_meta::init_ports();
                super::$f(d, &e)
            }
        )*};
    }
    simprocs!(
        #[lean_obj::lean_export(
            "_private.Lean.Meta.Tactic.Cbv.Main.0.Lean.Meta.Tactic.Cbv.tryEquations",
            boxed
        )]
        try_equations,
        #[lean_obj::lean_export(
            "_private.Lean.Meta.Tactic.Cbv.Main.0.Lean.Meta.Tactic.Cbv.tryUnfold",
            boxed
        )]
        try_unfold,
        #[lean_obj::lean_export(
            "_private.Lean.Meta.Tactic.Cbv.Main.0.Lean.Meta.Tactic.Cbv.tryCbvTheorems",
            boxed
        )]
        try_cbv_theorems,
        #[lean_obj::lean_export(
            "_private.Lean.Meta.Tactic.Cbv.Main.0.Lean.Meta.Tactic.Cbv.handleConstApp",
            boxed
        )]
        handle_const_app,
        #[lean_obj::lean_export(
            "_private.Lean.Meta.Tactic.Cbv.Main.0.Lean.Meta.Tactic.Cbv.handleApp",
            boxed
        )]
        handle_app,
        #[lean_obj::lean_export(
            "_private.Lean.Meta.Tactic.Cbv.Main.0.Lean.Meta.Tactic.Cbv.handleOpaqueConst",
            boxed
        )]
        handle_opaque_const,
        #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Cbv.Main.0.Lean.Meta.Tactic.Cbv.foldLit", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
        fold_lit,
        #[lean_obj::lean_export(
            "_private.Lean.Meta.Tactic.Cbv.Main.0.Lean.Meta.Tactic.Cbv.handleProj",
            boxed
        )]
        handle_proj,
        #[lean_obj::lean_export(
            "_private.Lean.Meta.Tactic.Cbv.Main.0.Lean.Meta.Tactic.Cbv.simplifyAppFn",
            boxed
        )]
        simplify_app_fn,
        #[lean_obj::lean_export(
            "_private.Lean.Meta.Tactic.Cbv.Main.0.Lean.Meta.Tactic.Cbv.handleConst",
            boxed
        )]
        handle_const,
        #[lean_obj::lean_export(
            "_private.Lean.Meta.Tactic.Cbv.Main.0.Lean.Meta.Tactic.Cbv.cbvPreStep",
            boxed
        )]
        cbv_pre_step
    );

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Cbv.Main.0.Lean.Meta.Tactic.Cbv.isPartialApp",
        boxed
    )]
    pub fn is_partial_app(s: &mut SymM<'_>, e: Expr) -> Res<bool> {
        crate::tactic_meta::init_ports();
        super::is_partial_app(s, &e)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Cbv.Main.0.Lean.Meta.Tactic.Cbv.trySpineCongrArg",
        boxed
    )]
    pub fn try_spine_congr_arg(d: &mut SimpM<'_>, e: Expr, cd: bool) -> Res<SResult> {
        crate::tactic_meta::init_ports();
        super::try_spine_congr_arg(d, &e, cd)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Cbv.Main.0.Lean.Meta.Tactic.Cbv.cbvPre",
        boxed
    )]
    pub fn cbv_pre(d: &mut SimpM<'_>, simprocs: &CbvSimprocs, e: Expr) -> Res<SResult> {
        crate::tactic_meta::init_ports();
        super::cbv_pre(d, simprocs, &e)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Cbv.Main.0.Lean.Meta.Tactic.Cbv.cbvPost",
        boxed
    )]
    pub fn cbv_post(d: &mut SimpM<'_>, simprocs: &CbvSimprocs, e: Expr) -> Res<SResult> {
        crate::tactic_meta::init_ports();
        super::cbv_post(d, simprocs, &e)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Cbv.Main.0.Lean.Meta.Tactic.Cbv.mkCbvMethods"
    )]
    pub fn mk_cbv_methods(simprocs: CbvSimprocs) -> Methods {
        crate::tactic_meta::init_ports();
        super::mk_cbv_methods(&simprocs)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Cbv.Main.0.Lean.Meta.Tactic.Cbv.cbvCore",
        boxed
    )]
    pub fn cbv_core(s: &mut SymM<'_>, e: Expr, config: SimpConfig) -> Res<SResult> {
        crate::tactic_meta::init_ports();
        super::cbv_core(s, &e, config)
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.cbvEntry", boxed)]
    pub fn cbv_entry(m: &mut MetaM<'_>, e: Expr) -> MetaResult<SResult> {
        crate::tactic_meta::init_ports();
        super::cbv_entry(m, &e)
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.cbvGoalCore", boxed)]
    pub fn cbv_goal_core(s: &mut SymM<'_>, mvar_id: MVarId) -> Res<LOption<MVarId>> {
        crate::tactic_meta::init_ports();
        super::cbv_goal_core(s, &mvar_id).map(LOption::from_option)
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.cbvHyp", boxed)]
    pub fn cbv_hyp(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
    ) -> MetaResult<LOption<MVarId>> {
        crate::tactic_meta::init_ports();
        super::cbv_hyp(m, &mvar_id, &fvar_id).map(LOption::from_option)
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.cbvGoal", boxed)]
    pub fn cbv_goal(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<LOption<MVarId>> {
        crate::tactic_meta::init_ports();
        super::cbv_goal(m, &mvar_id).map(LOption::from_option)
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.cbvDecideGoal", boxed, types(ret = "()"))]
    pub fn cbv_decide_goal(m: &mut MetaM<'_>, goal: MVarId) -> MetaResult<Obj> {
        crate::tactic_meta::init_ports();
        super::cbv_decide_goal(m, &goal).map(|()| Obj::boxed(0))
    }
}

/// Global ports of the `register_builtin_option` values of src/Lean/Meta/Tactic/Cbv/Main.lean
/// (`Lean.Option` structures; the options' registration stays the compiled initializer's).
pub mod option_globals {
    use lean_obj::{LString, Nat};
    use lean_types::init::prelude::Name;
    use lean_types::lean::data::options::{Option as LeanOption, OptionApi as _};
    use lean_types::prelude::*;

    fn name2(a: &str, b: &str) -> Name {
        Name::str(
            Name::str(Name::anonymous(), LString::new(a)),
            LString::new(b),
        )
    }

    /// `cbv.warning : Option Bool` (`defValue := false`).
    #[lean_obj::lean_export(
        "Lean.Meta.Tactic.Cbv.cbv.warning",
        module = "Lean.Meta.Tactic.Cbv.Main"
    )]
    pub fn cbv_warning() -> LeanOption<lean_types::Boxed<bool>> {
        LeanOption::mk(name2("cbv", "warning"), lean_types::Boxed::new(false))
    }

    /// `cbv.maxSteps : Option Nat` (`defValue := 100_000`).
    #[lean_obj::lean_export(
        "Lean.Meta.Tactic.Cbv.cbv.maxSteps",
        module = "Lean.Meta.Tactic.Cbv.Main"
    )]
    pub fn cbv_max_steps() -> LeanOption<Nat> {
        LeanOption::mk(name2("cbv", "maxSteps"), Nat::from_u64(100_000))
    }
}
