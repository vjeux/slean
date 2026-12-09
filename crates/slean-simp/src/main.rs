//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/Main.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: the `simp` traversal (`@[export lean_simp]` `simpImpl`,
//! `simpLoop`, `simpStep`, congruence, the reduction steps and the result cache).

use crate::runtime::*;
use crate::types::{self as st, R, mk_result, proof_of, result_of};
use lean_calls::lean as lc;
use lean_obj::{LArray, Nat, Value};
use lean_types::lean::data::s_map::SMap;
use slean_core::m;
use slean_core::rt::trace::{add_trace, is_tracing_enabled_for};
use slean_core::rt::views::*;

slean_core::static_name! {
    C_DEBUG_SIMP = "Debug.Meta.Tactic.simp";
    C_SIMP_REWRITE = "Meta.Tactic.simp.rewrite";
    C_SIMP_HEADS = "Meta.Tactic.simp.heads";
    N_OF_NAT = "OfNat.ofNat";
    N_OF_SCIENTIFIC = "OfScientific.ofScientific";
    N_CHAR_OF_NAT = "Char.ofNat";
}

/// `Simp.State` field indices.
const STATE_CACHE: usize = 0;

type Cache = SMap<Expr, SimpResult>;

fn trace_debug(m: &mut SimpM<'_>, msg: impl FnOnce() -> MessageData) -> R<()> {
    if is_tracing_enabled_for(m.meta_m().inner(), C_DEBUG_SIMP.get()) {
        add_trace(m.meta_m(), C_DEBUG_SIMP.get(), msg())?;
    }
    Ok(())
}

/// `e.getArg! i`: the `i`-th argument of the application spine (`getArg!` defaults `n` to
/// `e.getAppNumArgs`).
fn get_arg(e: &Expr, i: usize) -> Expr {
    let n = e.get_app_num_args();
    lc::expr::get_arg_bang(e, &Nat::small(i), &Nat::small(n))
}

/// `isOfNatNatLit e`.
pub fn is_of_nat_nat_lit(e: &Expr) -> bool {
    lc::expr::is_app_of(e, N_OF_NAT.get())
        && e.get_app_num_args() >= 3
        && lc::expr::is_raw_nat_lit(&get_arg(e, 1))
}

/// `isOfScientificLit e`.
pub fn is_of_scientific_lit(e: &Expr) -> bool {
    lc::expr::is_app_of_arity(e, N_OF_SCIENTIFIC.get(), Nat::small(5))
        && lc::expr::is_raw_nat_lit(&get_arg(e, 4))
        && lc::expr::is_raw_nat_lit(&get_arg(e, 2))
}

/// `isCharLit e`.
pub fn is_char_lit(e: &Expr) -> bool {
    lc::expr::is_app_of_arity(e, N_CHAR_OF_NAT.get(), Nat::small(1))
        && lc::expr::is_raw_nat_lit(&lc::expr::app_arg_bang(e))
}

/// `foldRawNatLit e`.
fn fold_raw_nat_lit(m: &mut SimpM<'_>, e: Expr) -> Expr {
    match lc::expr::raw_nat_lit_q(e.clone()).get() {
        Some(n) => {
            if lc::meta::tactic::simp::types::is_decl_to_unfold(m.simp_ctx(), N_OF_NAT.get()) {
                e
            } else {
                lc::expr::mk_nat_lit(n.clone())
            }
        }
        None => e,
    }
}

/// `withSimpIndexConfig x`: `withConfigWithKey (← readThe Simp.Context).indexConfig x`.
pub(crate) fn with_simp_index_config<T>(
    m: &mut SimpM<'_>,
    f: impl FnOnce(&mut SimpM<'_>) -> R<T>,
) -> R<T> {
    let keyed = m.simp_ctx().index_config().clone();
    with_config_with_key(m, keyed, f)
}

pub(crate) fn with_simp_meta_config<T>(
    m: &mut SimpM<'_>,
    f: impl FnOnce(&mut SimpM<'_>) -> R<T>,
) -> R<T> {
    // `withSimpMetaConfig x`: `withConfigWithKey (← readThe Simp.Context).metaConfig x`.
    let keyed = m.simp_ctx().meta_config().clone();
    with_config_with_key(m, keyed, f)
}

fn with_config_with_key<T>(
    m: &mut SimpM<'_>,
    keyed: lean_types::lean::meta::basic::ConfigWithKey,
    f: impl FnOnce(&mut SimpM<'_>) -> R<T>,
) -> R<T> {
    use lean_types::lean::meta::basic::ContextApi as _;
    let ctx = m.meta_m().ctx().clone().with_keyed_config(keyed);
    let methods = m.ctx();
    let mut m2 = lean_obj::monad::ReaderLayer::new(
        methods,
        m.inner_mut().map_inner(|meta| meta.rebind(&ctx)),
    );
    f(&mut m2)
}

/// `unfoldDefinitionAny? e`.
fn unfold_definition_any_q(m: &mut MetaM<'_>, e: &Expr) -> R<Option<Expr>> {
    if let Some(n) = e.get_app_fn().const_name() {
        // `isIrreducible declName`.
        let st = m.with_env_ref(|env| {
            lc::reducibility_attrs::get_reducibility_status_core(env.clone(), n.clone())
        });
        if st == 2 {
            return Ok(None);
        }
    }
    slean_meta::whnf::unfold_definition_q(m, e, true)
}

/// `reduceProjFn? e`.
fn reduce_proj_fn_q(m: &mut SimpM<'_>, e: &Expr) -> R<Option<Expr>> {
    use lean_types::lean::proj_fns::ProjectionFunctionInfoApi as _;
    let Some(name) = e.get_app_fn().const_name().cloned() else {
        return Ok(None);
    };
    // `matchConst e.getAppFn`: the constant must exist.
    if m.meta_m()
        .with_env_ref(|env| slean_meta::imports::environment_find_q(env, &name))
        .is_none()
    {
        return Ok(None);
    }
    let Some(proj_info) = m
        .meta_m()
        .with_env_ref(|env| {
            lc::proj_fns::environment_get_projection_fn_info_q(env.clone(), name.clone())
        })
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    let reduce_proj_cont = |m: &mut SimpM<'_>, e: Option<Expr>| -> R<Option<Expr>> {
        match e {
            None => Ok(None),
            Some(e) => {
                let f = e.get_app_fn().clone();
                match with_simp_meta_config(m, |m| slean_meta::whnf::reduce_proj_q(m.meta_m(), &f))?
                {
                    Some(f) => Ok(Some(e.get_app_args().into_iter().fold(f, Expr::app))),
                    None => Ok(None),
                }
            }
        }
    };
    if proj_info.from_class() {
        if lc::meta::tactic::simp::types::is_decl_to_unfold(m.simp_ctx(), &name) {
            let e2 = m
                .meta_m()
                .with_transparency(slean_meta::basic::TransparencyMode::Instances, |m| {
                    slean_meta::whnf::unfold_definition_q(m, e, false)
                })?;
            if e2.is_some() {
                st::record_simp_theorem(m, origin_decl(name))?;
            }
            Ok(e2)
        } else {
            let num_params = proj_info.num_params().to_small().unwrap_or(usize::MAX);
            if e.get_app_num_args() <= num_params {
                return Ok(None);
            }
            let major = get_arg(e, num_params);
            if !lc::meta::ctor_recognizer::is_constructor_app(m.meta_m(), major)? {
                return Ok(None);
            }
            let opts = m.meta_m().options().clone();
            if option_bool(&opts, lc::meta::whnf::REDUCIBLE_CLASS_FIELD.get()) {
                unfold_definition_any_q(m.meta_m(), e)
            } else {
                let u = unfold_definition_any_q(m.meta_m(), e)?;
                reduce_proj_cont(m, u)
            }
        }
    } else {
        let u = slean_meta::whnf::unfold_definition_q(m.meta_m(), e, false)?;
        reduce_proj_cont(m, u)
    }
}

/// `opt.get opts` for a `Bool` option.
fn option_bool(
    opts: &Options,
    opt: &lean_types::lean::data::options::Option<lean_types::Boxed<bool>>,
) -> bool {
    use lean_types::lean::data::options::OptionApi as _;
    slean_core::rt::imports::options_get_bool(opts, opt.name(), opt.def_value().get())
}

fn origin_decl(n: Name) -> lean_types::lean::meta::tactic::simp::simp_theorems::Origin {
    use lean_types::lean::meta::tactic::simp::simp_theorems::OriginApi as _;
    lean_types::lean::meta::tactic::simp::simp_theorems::Origin::decl(n, true, false)
}

/// `reduceFVar cfg thms e`.
fn reduce_fvar(m: &mut SimpM<'_>, e: Expr) -> R<Expr> {
    let cfg = m.simp_ctx().config().clone();
    let thms = m.simp_ctx().simp_theorems().clone();
    let decl = m.meta_m().get_fvar_local_decl(&e)?;
    let fid = e.fvar_id().clone();
    let let_to_unfold =
        lc::meta::tactic::simp::simp_theorems::simp_theorems_array_is_let_decl_to_unfold(
            &thms, &fid,
        );
    if cfg.zeta_delta() || let_to_unfold || lc::local_context::is_implementation_detail(&decl) {
        if !cfg.zeta_delta() && let_to_unfold {
            use lean_types::lean::meta::tactic::simp::simp_theorems::OriginApi as _;
            st::record_simp_theorem(
                m,
                lean_types::lean::meta::tactic::simp::simp_theorems::Origin::fvar(
                    lc::local_context::fvar_id(&decl),
                ),
            )?;
        }
        match lc::local_context::value_q(&decl, false).get() {
            Some(v) => Ok(v.clone()),
            None => Ok(e),
        }
    } else {
        Ok(e)
    }
}

/// `isMatchDef declName`.
fn is_match_def(m: &mut MetaM<'_>, decl_name: &Name) -> R<bool> {
    let Some(info) = m.with_env_ref(|env| slean_meta::imports::environment_find_q(env, decl_name))
    else {
        return slean_meta::imports::throw_unknown_constant::<lean_obj::Obj>(m, decl_name.clone())
            .map(|_| false);
    };
    let lean_types::lean::declaration::ConstantInfoView::DefnInfo { val } = info.view() else {
        return Ok(false);
    };
    let mut e = val.value().clone();
    while expr_tag(&e) == expr_tag::LAM {
        e = lc::expr::binding_body_bang(&e);
    }
    let f = e.get_app_fn();
    Ok(match f.const_name() {
        Some(n) => m.with_env_ref(|env| {
            lc::meta::r#match::matcher_info::is_matcher_core(env.clone(), n.clone())
        }),
        None => false,
    })
}

/// `unfold? e`.
fn unfold_q(m: &mut SimpM<'_>, e: &Expr) -> R<Option<Expr>> {
    let Some(f_name) = e.get_app_fn().const_name().cloned() else {
        return Ok(None);
    };
    let is_proj = m
        .meta_m()
        .with_env_ref(|env| {
            lc::proj_fns::environment_get_projection_fn_info_q(env.clone(), f_name.clone())
        })
        .get()
        .is_some();
    if is_proj {
        return Ok(None);
    }
    let ctx = m.simp_ctx().clone();
    if ctx.config().auto_unfold() {
        if lc::meta::tactic::simp::simp_theorems::is_erased(
            ctx.simp_theorems(),
            &origin_decl(f_name.clone()),
        ) {
            Ok(None)
        } else if m.meta_m().with_env_ref(|env| {
            lc::meta::whnf::has_smart_unfolding_decl(env.clone(), f_name.clone())
        }) {
            unfold_definition_any_q(m.meta_m(), e)
        } else if is_match_def(m.meta_m(), &f_name)? {
            let Some(value) = unfold_definition_any_q(m.meta_m(), e)? else {
                return Ok(None);
            };
            let r = with_simp_meta_config(m, |m| {
                Ok(slean_meta::whnf::reduce_matcher_q(m.meta_m(), &value)?)
            })?;
            match r {
                slean_meta::whnf::ReduceMatcherResult::Reduced(v) => Ok(Some(v)),
                _ => Ok(None),
            }
        } else {
            Ok(None)
        }
    } else if lc::meta::tactic::simp::types::is_decl_to_unfold(&ctx, &f_name) {
        // `unfoldDeclToUnfold?`.
        let opts = m.meta_m().options().clone();
        let smart = option_bool(&opts, lc::meta::whnf::SMART_UNFOLDING.get());
        if ctx.config().unfold_partial_app()
            || (smart
                && m.meta_m().with_env_ref(|env| {
                    lc::environment::contains(
                        env.clone(),
                        lc::meta::whnf::mk_smart_unfolding_name_for(f_name.clone()),
                        false,
                    )
                }))
        {
            unfold_definition_any_q(m.meta_m(), e)
        } else {
            let Some(cinfo) = m
                .meta_m()
                .with_env_ref(|env| slean_meta::imports::environment_find_q(env, &f_name))
            else {
                return Ok(None);
            };
            let Some(value) = lc::declaration::value_q(cinfo, false).get().cloned() else {
                return Ok(None);
            };
            let arity = lc::expr::get_num_head_lambdas(&value)
                .to_small()
                .unwrap_or(usize::MAX);
            if arity > e.get_app_num_args() {
                return Ok(None);
            }
            unfold_definition_any_q(m.meta_m(), e)
        }
    } else {
        Ok(None)
    }
}

/// `reduceStep e`.
fn reduce_step(m: &mut SimpM<'_>, e: Expr) -> R<Expr> {
    let cfg = m.simp_ctx().config().clone();
    let f = e.get_app_fn().clone();
    if f.is_mvar() {
        return Ok(m.meta_m().instantiate_mvars(e));
    }
    let r = with_simp_meta_config(m, |m| {
        if cfg.beta() && lc::expr::is_head_beta_target_fn(false, &f) {
            let mut rev = e.get_app_args();
            rev.reverse();
            return Ok(Some(lc::expr::beta_rev(
                f.clone(),
                &LArray::from_vec(rev),
                false,
                false,
            )));
        }
        if cfg.proj() {
            if let Some(e2) = slean_meta::whnf::reduce_proj_q(m.meta_m(), &e)? {
                return Ok(Some(e2));
            }
            if let Some(e2) = reduce_proj_fn_q(m, &e)? {
                return Ok(Some(e2));
            }
        }
        if cfg.iota() {
            if let Some(e2) = slean_meta::whnf::reduce_rec_matcher_q(m.meta_m(), &e)? {
                return Ok(Some(e2));
            }
        }
        if let ExprView::LetE {
            value,
            body,
            nondep,
            ..
        } = e.view()
        {
            if cfg.zeta() && (!nondep || cfg.zeta_have()) {
                return Ok(Some(lc::meta::whnf::expand_let(
                    body,
                    LArray::from_vec(vec![value.clone()]),
                    cfg.zeta_have(),
                )));
            } else if cfg.zeta_unused() && !lc::expr::has_loose_b_vars(body) {
                return Ok(Some(lc::meta::whnf::consume_unused_let(body, false)));
            }
        }
        match unfold_q(m, &e)? {
            Some(e2) => {
                if is_tracing_enabled_for(m.meta_m().inner(), C_SIMP_REWRITE.get()) {
                    let msg = m!(
                        "unfold ",
                        lc::pretty_printer::of_const(e.get_app_fn().clone()),
                        ", ",
                        e.clone(),
                        " ==> ",
                        e2.clone()
                    );
                    add_trace(m.meta_m(), C_SIMP_REWRITE.get(), msg)?;
                }
                st::record_simp_theorem(
                    m,
                    origin_decl(e.get_app_fn().const_name().expect("a constant").clone()),
                )?;
                Ok(Some(e2))
            }
            None => Ok(None),
        }
    })?;
    match r {
        Some(e2) => Ok(e2),
        None => Ok(fold_raw_nat_lit(m, e)),
    }
}

/// `reduce e`.
fn reduce(m: &mut SimpM<'_>, e: Expr) -> R<Expr> {
    m.with_inc_rec_depth(|m| {
        let e2 = reduce_step(m, e.clone())?;
        if e2 == e {
            Ok(e2)
        } else {
            trace_debug(m, || m!("reduce ", e.clone(), " => ", e2.clone()))?;
            reduce(m, e2)
        }
    })
}

/// `simpConst e`.
pub fn simp_const(m: &mut SimpM<'_>, e: &Expr) -> R<SimpResult> {
    Ok(result_of(reduce(m, e.clone())?))
}

/// `cacheResult e cfg r`.
pub fn cache_result(m: &mut SimpM<'_>, e: &Expr, cfg: &SimpConfig, r: SimpResult) -> R<SimpResult> {
    if cfg.memoize() && r.cache() {
        let r2 = r.clone();
        let e2 = e.clone();
        m.inner_mut().state().update(|s| {
            use lean_containers::SMapExt;
            let mut o = s.into_obj();
            {
                let mut sm = o.make_mut().expect("Simp.State: a constructor");
                let c = Cache::from_obj(sm.take(STATE_CACHE));
                sm.set(STATE_CACHE, c.insert(e2, r2).into_obj());
            }
            State::from_obj(o)
        });
    }
    Ok(r)
}

/// `visitFn e`.
pub fn visit_fn(m: &mut SimpM<'_>, e: &Expr) -> R<SimpResult> {
    let f = e.get_app_fn().clone();
    let f_new = st::simp(m, f.clone())?;
    if f_new.expr() == &f {
        return Ok(result_of(e.clone()));
    }
    let args = e.get_app_args();
    let e_new = args
        .iter()
        .fold(f_new.expr().clone(), |f, a| Expr::app(f, a.clone()));
    if proof_of(&f_new).is_none() {
        return Ok(result_of(e_new));
    }
    let mut proof = st::result_get_proof(m.meta_m(), &f_new)?;
    for a in &args {
        proof = lc::meta::app_builder::mk_congr_fun(m.meta_m(), proof, a.clone())?;
    }
    Ok(mk_result(e_new, Some(proof), true))
}

/// `congrDefault e`.
pub fn congr_default(m: &mut SimpM<'_>, e: &Expr) -> R<SimpResult> {
    if let Some(result) = st::try_auto_congr_theorem_q(m, e)? {
        let v = visit_fn(m, result.expr())?;
        st::result_mk_eq_trans(m.meta_m(), &result, v)
    } else {
        let ctx = m
            .simp_ctx()
            .clone()
            .with_parent_q(lean_types::Option::from_option(Some(e.clone())));
        m.with_simp_ctx(&ctx, |m| st::simp_app_using_congr(m, e))
    }
}

/// `congr e`.
pub fn congr(m: &mut SimpM<'_>, e: &Expr) -> R<SimpResult> {
    let f = e.get_app_fn();
    if let Some(name) = f.const_name() {
        let congr_thms = m.simp_ctx().congr_theorems().clone();
        let cs = lc::meta::tactic::simp::simp_congr_theorems::get(&congr_thms, name);
        for c in cs.iter() {
            if let Some(r) =
                lc::meta::tactic::simp::main::try_simp_congr_theorem_q(m, c.clone(), e.clone())?
                    .get()
            {
                return Ok(r.clone());
            }
        }
        congr_default(m, e)
    } else {
        congr_default(m, e)
    }
}

/// `simpApp e`.
pub fn simp_app(m: &mut SimpM<'_>, e: &Expr) -> R<SimpResult> {
    if is_of_nat_nat_lit(e) || is_of_scientific_lit(e) || is_char_lit(e) {
        Ok(result_of(e.clone()))
    } else {
        congr(m, e)
    }
}

/// `simpStep e`.
pub fn simp_step(m: &mut SimpM<'_>, e: &Expr) -> R<SimpResult> {
    use lc::meta::tactic::simp::main as cm;
    match expr_tag(e) {
        expr_tag::MDATA => {
            let ExprView::Mdata { data_0, expr } = e.view() else {
                unreachable!()
            };
            let r = st::simp(m, expr.clone())?;
            let ne = Expr::mdata(data_0.clone(), r.expr().clone());
            Ok(r.with_expr(ne))
        }
        expr_tag::PROJ => cm::simp_proj(m, e.clone()),
        expr_tag::APP => simp_app(m, e),
        expr_tag::LAM => cm::simp_lambda(m, e.clone()),
        expr_tag::FORALL_E => cm::simp_forall(m, e.clone()),
        expr_tag::LET_E => cm::simp_let(m, e.clone()),
        expr_tag::CONST => simp_const(m, e),
        expr_tag::BVAR => unreachable!("simpStep: a loose bound variable"),
        expr_tag::SORT | expr_tag::LIT => Ok(result_of(e.clone())),
        expr_tag::MVAR => Ok(result_of(m.meta_m().instantiate_mvars(e.clone()))),
        expr_tag::FVAR => Ok(result_of(reduce_fvar(m, e.clone())?)),
        _ => unreachable!("Expr: a constructor"),
    }
}

/// `pre e` / `post e` (`(← getMethods).pre e`).
fn pre(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    lc::meta::tactic::simp::types::pre(m, e)
}

fn post(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    lc::meta::tactic::simp::types::post(m, e)
}

/// `simpLoop e`.
pub fn simp_loop(m: &mut SimpM<'_>, e: &Expr) -> R<SimpResult> {
    m.with_inc_rec_depth(|m| simp_loop_body(m, e))
}

fn simp_loop_body(m: &mut SimpM<'_>, e: &Expr) -> R<SimpResult> {
    use lean_types::lean::meta::tactic::simp::types::StepView as V;
    let cfg = m.simp_ctx().config().clone();
    if cfg.memoize() {
        let hit = m.with_simp_state(|s| {
            use lean_containers::SMapExt;
            Cache::cast_ref(s.cache()).find(e).cloned()
        });
        if let Some(r) = hit {
            return Ok(r);
        }
    }
    let num_steps = m.with_simp_state(|s| s.num_steps().clone());
    if num_steps > *cfg.max_steps() {
        return slean_meta::imports::throw_error_meta(
            m.meta_m(),
            m!("`simp` failed: maximum number of steps exceeded"),
        );
    }
    m.meta_m().check_system("simp")?;
    let next = num_steps.add(&Nat::small(1));
    m.modify_simp_state(|s| s.with_num_steps(next));
    let step = pre(m, e.clone())?;
    match step.view() {
        V::Done { r } => cache_result(m, e, &cfg, r.clone()),
        V::Visit { e: r } => {
            let r = r.clone();
            let l = simp_loop(m, r.expr())?;
            let t = st::result_mk_eq_trans(m.meta_m(), &r, l)?;
            cache_result(m, e, &cfg, t)
        }
        V::Continue { e_q } => match e_q.get() {
            None => visit_pre_continue(m, e, &cfg, result_of(e.clone())),
            Some(r) => visit_pre_continue(m, e, &cfg, r.clone()),
        },
    }
}

fn visit_pre_continue(
    m: &mut SimpM<'_>,
    e: &Expr,
    cfg: &SimpConfig,
    r: SimpResult,
) -> R<SimpResult> {
    let e_new = reduce_step(m, r.expr().clone())?;
    if &e_new != r.expr() {
        trace_debug(m, || {
            m!("reduceStep (pre) ", e.clone(), " => ", e_new.clone())
        })?;
        let r = r.with_expr(e_new);
        let l = simp_loop(m, r.expr())?;
        let t = st::result_mk_eq_trans(m.meta_m(), &r, l)?;
        cache_result(m, e, cfg, t)
    } else {
        let s = simp_step(m, r.expr())?;
        let r = st::result_mk_eq_trans(m.meta_m(), &r, s)?;
        visit_post(m, e, cfg, r)
    }
}

fn visit_post(m: &mut SimpM<'_>, e: &Expr, cfg: &SimpConfig, r: SimpResult) -> R<SimpResult> {
    use lean_types::lean::meta::tactic::simp::types::StepView as V;
    let step = post(m, r.expr().clone())?;
    match step.view() {
        V::Done { r: r2 } => {
            let t = st::result_mk_eq_trans(m.meta_m(), &r, r2.clone())?;
            cache_result(m, e, cfg, t)
        }
        V::Continue { e_q } => match e_q.get() {
            None => visit_post_continue(m, e, cfg, r),
            Some(r2) => {
                let t = st::result_mk_eq_trans(m.meta_m(), &r, r2.clone())?;
                visit_post_continue(m, e, cfg, t)
            }
        },
        V::Visit { e: r2 } => {
            let t = st::result_mk_eq_trans(m.meta_m(), &r, r2.clone())?;
            visit_post_continue(m, e, cfg, t)
        }
    }
}

fn visit_post_continue(
    m: &mut SimpM<'_>,
    e: &Expr,
    cfg: &SimpConfig,
    r: SimpResult,
) -> R<SimpResult> {
    let mut r = r;
    if !(cfg.single_pass() || e == r.expr()) {
        let l = simp_loop(m, r.expr())?;
        r = st::result_mk_eq_trans(m.meta_m(), &r, l)?;
    }
    cache_result(m, e, cfg, r)
}

/// `simpImpl e` (`@[export lean_simp]`).
pub fn simp_impl(m: &mut SimpM<'_>, e: Expr) -> R<SimpResult> {
    m.with_inc_rec_depth(|m| {
        if slean_meta::infer_type::is_proof(m.meta_m(), &e)? {
            return Ok(result_of(e.clone()));
        }
        if is_tracing_enabled_for(m.meta_m().inner(), C_SIMP_HEADS.get()) {
            let h = lc::head_index::to_head_index(e.clone());
            let msg = slean_core::rt::message::of_format(lc::head_index::repr(h, &Nat::small(0)));
            add_trace(m.meta_m(), C_SIMP_HEADS.get(), msg)?;
        }
        simp_loop(m, &e)
    })
}

/// The compiled entries (signatures as the IR has them).
pub mod exports {
    use super::*;

    /// `simpImpl e` (`@[export lean_simp]`).
    pub fn simp_impl(m: &mut SimpM<'_>, e: Expr) -> R<SimpResult> {
        super::simp_impl(m, e)
    }
}
