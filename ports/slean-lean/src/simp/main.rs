//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/Main.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: the `simp` traversal (`@[export lean_simp]` `simpImpl`,
//! `simpLoop`, `simpStep`, congruence, the reduction steps and the result cache).

use crate::core::rt::trace::{add_trace, is_tracing_enabled_for};
use crate::core::rt::views::*;
use crate::m;
use crate::simp::runtime::*;
use crate::simp::types::{self as st, R, mk_result, proof_of, result_of};
use lean_obj::{LArray, Nat, Value};
use lean_types::lean::data::s_map::SMap;

crate::static_name! {
    C_DEBUG_SIMP = "Debug.Meta.Tactic.simp";
    C_SIMP_REWRITE = "Meta.Tactic.simp.rewrite";
    C_SIMP_HEADS = "Meta.Tactic.simp.heads";
    N_OF_NAT = "OfNat.ofNat";
    N_OF_SCIENTIFIC = "OfScientific.ofScientific";
    N_CHAR_OF_NAT = "Char.ofNat";
    C_DEBUG_SIMP_CONGR = "Debug.Meta.Tactic.simp.congr";
    C_SIMP_CONGR = "Meta.Tactic.simp.congr";
    N_S = "s";
    N_X = "x";
    N_IFF = "Iff";
    N_PROPEXT = "propext";
    N_EQ_SUBSTR = "Eq.substr";
    N_FORALL_PROP_DOMAIN_CONGR = "forall_prop_domain_congr";
}

/// `Simp.State` field indices.
const STATE_CACHE: usize = 0;

type Cache = SMap<Expr, SimpResult>;

pub(crate) fn trace_debug(m: &mut SimpM<'_>, msg: impl FnOnce() -> MessageData) -> R<()> {
    if is_tracing_enabled_for(m.meta_m().inner(), C_DEBUG_SIMP.get()) {
        add_trace(m.meta_m(), C_DEBUG_SIMP.get(), msg())?;
    }
    Ok(())
}

/// `e.getArg! i`: the `i`-th argument of the application spine (`getArg!` defaults `n` to
/// `e.getAppNumArgs`).
/// `e.getArg! i`, read in place (an index past the arguments keeps the compiled panic).
fn get_arg(e: &Expr, i: usize) -> Expr {
    let n = e.get_app_num_args();
    if i < n {
        let mut f = e;
        for _ in 0..(n - i - 1) {
            if let ExprView::App { r#fn, .. } = f.view() {
                f = r#fn;
            }
        }
        if let ExprView::App { arg, .. } = f.view() {
            return arg.clone();
        }
    }
    crate::data::vocab::expr_odb::more_entries::get_arg_bang(e, &Nat::small(i), &Nat::small(n))
}

/// `isOfNatNatLit e`.
pub fn is_of_nat_nat_lit(e: &Expr) -> bool {
    use crate::meta::app_builder::{is_app_of, is_raw_nat_lit};
    is_app_of(e, N_OF_NAT.get()) && e.get_app_num_args() >= 3 && is_raw_nat_lit(&get_arg(e, 1))
}

/// `isOfScientificLit e`.
pub fn is_of_scientific_lit(e: &Expr) -> bool {
    use crate::meta::app_builder::{is_app_of_arity, is_raw_nat_lit};
    is_app_of_arity(e, N_OF_SCIENTIFIC.get(), 5)
        && is_raw_nat_lit(&get_arg(e, 4))
        && is_raw_nat_lit(&get_arg(e, 2))
}

/// `isCharLit e`.
pub fn is_char_lit(e: &Expr) -> bool {
    crate::data::vocab::expr::is_app_of_arity(e, N_CHAR_OF_NAT.get(), Nat::small(1))
        && crate::data::vocab::expr::is_raw_nat_lit(&crate::data::vocab::expr::app_arg_bang(e))
}

/// `foldRawNatLit e`.
fn fold_raw_nat_lit(m: &mut SimpM<'_>, e: Expr) -> Expr {
    match crate::data::vocab::expr::raw_nat_lit_q(e.clone()).get() {
        Some(n) => {
            if crate::simp::types::exports::context_is_decl_to_unfold(m.simp_ctx(), N_OF_NAT.get())
            {
                e
            } else {
                crate::data::vocab::expr::mk_nat_lit(n.clone())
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
    let ctx = crate::core::rt::core_m::copy_of(m.meta_m().ctx()).with_keyed_config(keyed);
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
            crate::env::reducibility_attrs::get_reducibility_status_core_ex(env.clone(), n.clone())
                as u8
        });
        if st == 2 {
            return Ok(None);
        }
    }
    crate::meta::whnf::unfold_definition_q(m, e, true)
}

/// `reduceProjFn? e`.
fn reduce_proj_fn_q(m: &mut SimpM<'_>, e: &Expr) -> R<Option<Expr>> {
    use lean_types::lean::proj_fns::ProjectionFunctionInfoApi as _;
    let Some(name) = e.get_app_fn().const_name().cloned() else {
        return Ok(None);
    };
    // `matchConst e.getAppFn`: the constant must exist (no proof body needed).
    if m.meta_m()
        .with_env_ref(|env| crate::env::environment::find_const_val_info(env, &name, false))
        .is_none()
    {
        return Ok(None);
    }
    let Some(proj_info) = m
        .meta_m()
        .with_env_ref(|env| {
            crate::core::proj_fns::get_projection_fn_info_q(env.clone(), name.clone())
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
                match with_simp_meta_config(m, |m| {
                    crate::meta::whnf::reduce_proj_q(m.meta_m(), &f)
                })? {
                    Some(f) => Ok(Some(e.get_app_args().into_iter().fold(f, Expr::app))),
                    None => Ok(None),
                }
            }
        }
    };
    if proj_info.from_class() {
        if crate::simp::types::exports::context_is_decl_to_unfold(m.simp_ctx(), &name) {
            let e2 = m
                .meta_m()
                .with_transparency(crate::meta::basic::TransparencyMode::Instances, |m| {
                    crate::meta::whnf::unfold_definition_q(m, e, false)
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
            if !crate::meta::dec_level::exports::is_constructor_app(m.meta_m(), major)? {
                return Ok(None);
            }
            let opts = m.meta_m().options().clone();
            if option_bool(
                &opts,
                crate::lean_globals::lean::meta::whnf::REDUCIBLE_CLASS_FIELD.get(),
            ) {
                unfold_definition_any_q(m.meta_m(), e)
            } else {
                let u = unfold_definition_any_q(m.meta_m(), e)?;
                reduce_proj_cont(m, u)
            }
        }
    } else {
        let u = crate::meta::whnf::unfold_definition_q(m.meta_m(), e, false)?;
        reduce_proj_cont(m, u)
    }
}

/// `opt.get opts` for a `Bool` option.
pub(crate) fn option_bool(
    opts: &Options,
    opt: &lean_types::lean::data::options::Option<lean_types::Boxed<bool>>,
) -> bool {
    use lean_types::lean::data::options::OptionApi as _;
    crate::data::data::options::get_bool(opts, opt.name(), opt.def_value().get())
}

fn origin_decl(n: Name) -> lean_types::lean::meta::tactic::simp::simp_theorems::Origin {
    use lean_types::lean::meta::tactic::simp::simp_theorems::OriginApi as _;
    lean_types::lean::meta::tactic::simp::simp_theorems::Origin::decl(n, true, false)
}

/// `reduceFVar cfg thms e`.
pub(crate) fn reduce_fvar(m: &mut SimpM<'_>, e: Expr) -> R<Expr> {
    let cfg = m.simp_ctx().config().clone();
    let thms = m.simp_ctx().simp_theorems().clone();
    let decl = m.meta_m().get_fvar_local_decl(&e)?;
    let fid = e.fvar_id().clone();
    let let_to_unfold =
        crate::simp::simp_theorems::simp_theorems_array_is_let_decl_to_unfold(&thms, &fid);
    if cfg.zeta_delta()
        || let_to_unfold
        || crate::data::vocab::local_context::is_implementation_detail(&decl)
    {
        if !cfg.zeta_delta() && let_to_unfold {
            use lean_types::lean::meta::tactic::simp::simp_theorems::OriginApi as _;
            st::record_simp_theorem(
                m,
                lean_types::lean::meta::tactic::simp::simp_theorems::Origin::fvar(
                    crate::data::vocab::local_context::fvar_id(&decl),
                ),
            )?;
        }
        match crate::data::vocab::local_context::value_q(&decl, false).get() {
            Some(v) => Ok(v.clone()),
            None => Ok(e),
        }
    } else {
        Ok(e)
    }
}

/// `isMatchDef declName`.
fn is_match_def(m: &mut MetaM<'_>, decl_name: &Name) -> R<bool> {
    let Some(info) =
        m.with_env_ref(|env| crate::env::environment::find_meta(env, decl_name, false))
    else {
        return crate::meta::imports::throw_unknown_constant::<lean_obj::Obj>(m, decl_name.clone())
            .map(|_| false);
    };
    let lean_types::lean::declaration::ConstantInfoView::DefnInfo { val } = info.view() else {
        return Ok(false);
    };
    let mut e = val.value().clone();
    while expr_tag(&e) == expr_tag::LAM {
        e = crate::data::vocab::expr::binding_body_bang(&e);
    }
    let f = e.get_app_fn();
    Ok(match f.const_name() {
        Some(n) => m.with_env_ref(|env| crate::meta::imports::is_matcher_core(env, n)),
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
            crate::core::proj_fns::get_projection_fn_info_q(env.clone(), f_name.clone())
        })
        .get()
        .is_some();
    if is_proj {
        return Ok(None);
    }
    let ctx = m.simp_ctx().clone();
    if ctx.config().auto_unfold() {
        if crate::simp::simp_theorems::simp_theorems_array_is_erased(
            ctx.simp_theorems(),
            &origin_decl(f_name.clone()),
        ) {
            Ok(None)
        } else if m.meta_m().with_env_ref(|env| {
            crate::meta::whnf::exports::has_smart_unfolding_decl(env.clone(), f_name.clone())
        }) {
            unfold_definition_any_q(m.meta_m(), e)
        } else if is_match_def(m.meta_m(), &f_name)? {
            let Some(value) = unfold_definition_any_q(m.meta_m(), e)? else {
                return Ok(None);
            };
            let r = with_simp_meta_config(m, |m| {
                Ok(crate::meta::whnf::reduce_matcher_q(m.meta_m(), &value)?)
            })?;
            match r {
                crate::meta::whnf::ReduceMatcherResult::Reduced(v) => Ok(Some(v)),
                _ => Ok(None),
            }
        } else {
            Ok(None)
        }
    } else if crate::simp::types::exports::context_is_decl_to_unfold(&ctx, &f_name) {
        // `unfoldDeclToUnfold?`.
        let opts = m.meta_m().options().clone();
        let smart = option_bool(
            &opts,
            crate::lean_globals::lean::meta::whnf::SMART_UNFOLDING.get(),
        );
        if ctx.config().unfold_partial_app()
            || (smart
                && m.meta_m().with_env_ref(|env| {
                    crate::env::environment::contains(
                        env.clone(),
                        crate::meta::whnf::exports::mk_smart_unfolding_name_for(f_name.clone()),
                        false,
                    )
                }))
        {
            unfold_definition_any_q(m.meta_m(), e)
        } else {
            let Some(cinfo) = m
                .meta_m()
                .with_env_ref(|env| crate::env::environment::find_non_thm(env, &f_name, false))
            else {
                return Ok(None);
            };
            let Some(value) = crate::data::vocab::declaration::value_q(cinfo, false)
                .get()
                .cloned()
            else {
                return Ok(None);
            };
            let arity = crate::data::vocab::expr2::get_num_head_lambdas(&value)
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
        if cfg.beta() && crate::data::vocab::expr2::is_head_beta_target_fn(false, &f) {
            let mut rev = e.get_app_args();
            rev.reverse();
            return Ok(Some(crate::data::vocab::expr2::beta_rev(
                f.clone(),
                &LArray::from_vec(rev),
                false,
                false,
            )));
        }
        if cfg.proj() {
            if let Some(e2) = crate::meta::whnf::reduce_proj_q(m.meta_m(), &e)? {
                return Ok(Some(e2));
            }
            if let Some(e2) = reduce_proj_fn_q(m, &e)? {
                return Ok(Some(e2));
            }
        }
        if cfg.iota() {
            if let Some(e2) = crate::meta::whnf::reduce_rec_matcher_q(m.meta_m(), &e)? {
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
                return Ok(Some(crate::meta::whnf::exports::expand_let(
                    body,
                    LArray::from_vec(vec![value.clone()]),
                    cfg.zeta_have(),
                )));
            } else if cfg.zeta_unused() && !crate::data::vocab::expr::has_loose_bvars(body) {
                return Ok(Some(crate::meta::whnf::exports::consume_unused_let(
                    body, false,
                )));
            }
        }
        match unfold_q(m, &e)? {
            Some(e2) => {
                if is_tracing_enabled_for(m.meta_m().inner(), C_SIMP_REWRITE.get()) {
                    let msg = m!(
                        "unfold ",
                        crate::pp::pretty_printer::entries5::of_const(e.get_app_fn().clone()),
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
pub(crate) fn reduce(m: &mut SimpM<'_>, e: Expr) -> R<Expr> {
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

/// `withMetaCtx ctx x` seen from `SimpM`: `x` with the `MetaM` layer's context replaced.
pub(crate) fn with_meta_ctx<T>(
    m: &mut SimpM<'_>,
    ctx: &lean_types::lean::meta::basic::Context,
    f: impl FnOnce(&mut SimpM<'_>) -> T,
) -> T {
    let methods = m.ctx();
    let mut m2 = lean_obj::monad::ReaderLayer::new(
        methods,
        m.inner_mut().map_inner(|meta| meta.rebind(ctx)),
    );
    f(&mut m2)
}

/// `withLocalDecl n bi type k` seen from `SimpM` (`withLocalDeclImp`, then `withNewFVar`).
pub(crate) fn with_local_decl<T>(
    m: &mut SimpM<'_>,
    n: Name,
    bi: BinderInfo,
    ty: Expr,
    k: impl FnOnce(&mut SimpM<'_>, Expr) -> R<T>,
) -> R<T> {
    use lean_types::lean::meta::basic::ContextApi as _;
    let fvar_id = m.meta_m().mk_fresh_fvar_id();
    let lctx = crate::meta::imports::local_context_mk_local_decl(
        m.meta_m().lctx().clone(),
        fvar_id.clone(),
        n,
        ty.clone(),
        bi,
        0,
    );
    let fvar = Expr::fvar(fvar_id);
    let ctx1 = crate::core::rt::core_m::copy_of(m.meta_m().ctx()).with_lctx(lctx);
    with_meta_ctx(m, &ctx1, |m| with_new_fvar(m, fvar, ty, k))
}

/// `withLetDecl n type val k (nondep := nondep)` seen from `SimpM` (`withLetDeclImp`, a default
/// declaration, then `withNewFVar`).
pub(crate) fn with_let_decl<T>(
    m: &mut SimpM<'_>,
    n: Name,
    ty: Expr,
    val: Expr,
    nondep: bool,
    k: impl FnOnce(&mut SimpM<'_>, Expr) -> R<T>,
) -> R<T> {
    use lean_types::lean::meta::basic::ContextApi as _;
    let fvar_id = m.meta_m().mk_fresh_fvar_id();
    let lctx = crate::meta::imports::local_context_mk_let_decl(
        m.meta_m().lctx().clone(),
        fvar_id.clone(),
        n,
        ty.clone(),
        val,
        nondep,
        0,
    );
    let fvar = Expr::fvar(fvar_id);
    let ctx1 = crate::core::rt::core_m::copy_of(m.meta_m().ctx()).with_lctx(lctx);
    with_meta_ctx(m, &ctx1, |m| with_new_fvar(m, fvar, ty, k))
}

/// `withNewFVar fvar fvarType k` seen from `SimpM`: a class-typed variable that is not an
/// implementation detail becomes a local instance for `k`.
fn with_new_fvar<T>(
    m: &mut SimpM<'_>,
    fvar: Expr,
    ty: Expr,
    k: impl FnOnce(&mut SimpM<'_>, Expr) -> R<T>,
) -> R<T> {
    use lean_types::lean::meta::basic::ContextApi as _;
    match m.meta_m().is_class(ty)? {
        Some(c) => {
            let decl = m.meta_m().get_fvar_local_decl(&fvar)?;
            if crate::data::vocab::local_context::is_implementation_detail(&decl) {
                return k(m, fvar);
            }
            let insts = m.meta_m().local_instances().clone().push({
                use lean_types::lean::metavar_context::LocalInstanceApi as _;
                lean_types::lean::metavar_context::LocalInstance::mk(c, fvar.clone())
            });
            let ctx2 =
                crate::core::rt::core_m::copy_of(m.meta_m().ctx()).with_local_instances(insts);
            with_meta_ctx(m, &ctx2, |m| k(m, fvar.clone()))
        }
        None => k(m, fvar),
    }
}

/// `forallTelescopeReducing type k` seen from `SimpM`: the telescope runs in `MetaM`, and `k`
/// runs in the context it built (all a telescope does after reaching `k` is restore its reader).
pub(crate) fn forall_telescope_reducing<T>(
    m: &mut SimpM<'_>,
    ty: Expr,
    k: impl FnOnce(&mut SimpM<'_>, &[Expr], Expr) -> R<T>,
) -> R<T> {
    let (ctx, xs, body) =
        m.meta_m()
            .forall_telescope_reducing(ty, false, false, |mm, xs, body| {
                Ok((mm.ctx().clone(), xs.to_vec(), body))
            })?;
    with_meta_ctx(m, &ctx, |m| k(m, &xs, body))
}

/// `withFreshCache x`: `x` with an empty cache, the old one put back afterwards.
pub fn with_fresh_cache<T>(m: &mut SimpM<'_>, f: impl FnOnce(&mut SimpM<'_>) -> R<T>) -> R<T> {
    use slean_rt::containers::SMapExt;
    let saved = m.with_simp_state(|s| s.cache().clone());
    m.modify_simp_state(|s| set_state_cache(s, Cache::empty().into_obj()));
    let r = f(m);
    m.modify_simp_state(|s| set_state_cache(s, saved));
    r
}

fn set_state_cache(s: State, c: lean_obj::Obj) -> State {
    let mut o = s.into_obj();
    {
        let mut sm = o.make_mut().expect("Simp.State: a constructor");
        drop(sm.take(STATE_CACHE));
        sm.set(STATE_CACHE, c);
    }
    State::from_obj(o)
}

/// `withNewLemmas xs f`.
pub fn with_new_lemmas<T>(
    m: &mut SimpM<'_>,
    xs: &[Expr],
    f: impl FnOnce(&mut SimpM<'_>) -> R<T>,
) -> R<T> {
    if m.simp_ctx().config().contextual() {
        with_fresh_cache(m, |m| {
            let mut s = m.simp_ctx().simp_theorems().clone();
            let mut updated = false;
            let ctx = m.simp_ctx().clone();
            for x in xs {
                if crate::meta::infer_type::is_proof(m.meta_m(), x)? {
                    use lean_types::lean::meta::tactic::simp::simp_theorems::OriginApi as _;
                    let origin = lean_types::lean::meta::tactic::simp::simp_theorems::Origin::fvar(
                        x.fvar_id().clone(),
                    );
                    s = crate::simp::simp_theorems::simp_theorems_array_add_theorem(
                        m.meta_m(),
                        s,
                        origin,
                        x.clone(),
                        ctx.index_config().clone(),
                    )?;
                    updated = true;
                }
            }
            if updated {
                let ctx2 = crate::core::rt::core_m::copy_of(m.simp_ctx()).with_simp_theorems(s);
                m.with_simp_ctx(&ctx2, f)
            } else {
                f(m)
            }
        })
    } else if m.methods().well_behaved_discharge() {
        f(m)
    } else {
        with_fresh_cache(m, f)
    }
}

/// `lambdaTelescopeDSimp e k`.
pub fn lambda_telescope_dsimp<T>(
    m: &mut SimpM<'_>,
    e: &Expr,
    k: impl FnOnce(&mut SimpM<'_>, &[Expr], Expr) -> R<T>,
) -> R<T> {
    lambda_telescope_dsimp_go(m, Vec::new(), e.clone(), k)
}

fn lambda_telescope_dsimp_go<T>(
    m: &mut SimpM<'_>,
    xs: Vec<Expr>,
    e: Expr,
    k: impl FnOnce(&mut SimpM<'_>, &[Expr], Expr) -> R<T>,
) -> R<T> {
    match e.view() {
        ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let d = st::dsimp(m, binder_type.clone())?;
            let (n, b, bi) = (binder_name.clone(), body.clone(), binder_info);
            with_local_decl(m, n, bi, d, move |m, x| {
                let b = slean_leanobj::instantiate::instantiate1(&b, &x);
                let mut xs = xs;
                xs.push(x);
                lambda_telescope_dsimp_go(m, xs, b, k)
            })
        }
        _ => k(m, &xs, e),
    }
}

/// `withParent e x`.
fn with_parent<T>(m: &mut SimpM<'_>, e: &Expr, f: impl FnOnce(&mut SimpM<'_>) -> R<T>) -> R<T> {
    let ctx = crate::core::rt::core_m::copy_of(m.simp_ctx())
        .with_parent_q(lean_types::Option::from_option(Some(e.clone())));
    m.with_simp_ctx(&ctx, f)
}

/// `simpProj e`.
pub fn simp_proj(m: &mut SimpM<'_>, e: &Expr) -> R<SimpResult> {
    if let Some(e2) = with_simp_meta_config(m, |m| crate::meta::whnf::reduce_proj_q(m.meta_m(), e))?
    {
        return Ok(result_of(e2));
    }
    let s = crate::data::vocab::expr::proj_expr_bang(e);
    // v4.37 simplifies `s` first, and builds the motive only for a proof (type checking it visits
    // `e`, and `simpProj` nests along projection chains; Lean/Meta/Tactic/Simp/Main.lean).
    let early = None;
    if let Some(r) = &early {
        if proof_of(r).is_none() {
            return Ok(result_of(e.update_proj(r.expr().clone())));
        }
    }
    let ts = m.meta_m().infer_type(s.clone())?;
    let motive =
        m.meta_m()
            .with_local_decl(N_S.get().clone(), BinderInfo::Default, ts, |mm, sv| {
                let p = e.update_proj(sv.clone());
                let tp = mm.infer_type(p.clone())?;
                if crate::meta::expr_def_eq::expr_depends_on(mm, &tp, sv.fvar_id())? {
                    return Ok(None);
                }
                let eq = crate::meta::app_builder::exports::mk_eq(mm, e.clone(), p)?;
                let motive = crate::meta::binding::exports::mk_lambda_fvars(
                    mm,
                    &LArray::from_vec(vec![sv]),
                    eq,
                    false,
                    true,
                    false,
                    true,
                    BinderInfo::Implicit,
                )?;
                if !crate::meta::check::exports::is_type_correct(mm, motive.clone())? {
                    Ok(None)
                } else {
                    Ok(Some(motive))
                }
            })?;
    if let Some(motive) = motive {
        let r = match early {
            Some(r) => r,
            None => st::simp(m, s)?,
        };
        let e_new = e.update_proj(r.expr().clone());
        match proof_of(&r) {
            None => Ok(result_of(e_new)),
            Some(h) => {
                let refl = crate::meta::app_builder::exports::mk_eq_refl(m.meta_m(), e.clone())?;
                let h_new =
                    crate::meta::app_builder::exports::mk_eq_nd_rec(m.meta_m(), motive, refl, h)?;
                Ok(mk_result(e_new, Some(h_new), true))
            }
        }
    } else {
        Ok(result_of(st::dsimp(m, e.clone())?))
    }
}

/// `simpLambda e`.
pub fn simp_lambda(m: &mut SimpM<'_>, e: &Expr) -> R<SimpResult> {
    with_parent(m, e, |m| {
        lambda_telescope_dsimp(m, e, |m, xs, b| {
            let xs = xs.to_vec();
            with_new_lemmas(m, &xs, |m| {
                let r = st::simp(m, b)?;
                st::result_add_lambdas(m.meta_m(), &r, &xs)
            })
        })
    })
}

fn bool_text(b: bool) -> &'static str {
    if b { "true" } else { "false" }
}

/// `simpArrow e`.
pub fn simp_arrow(m: &mut SimpM<'_>, e: &Expr) -> R<SimpResult> {
    trace_debug(m, || m!("arrow ", e.clone()))?;
    let p = crate::data::vocab::expr::binding_domain_bang(e);
    let q = crate::data::vocab::expr::binding_body_bang(e);
    let rp = st::simp(m, p.clone())?;
    if is_tracing_enabled_for(m.meta_m().inner(), C_DEBUG_SIMP.get()) {
        let contextual = m.simp_ctx().config().contextual();
        let pp = crate::meta::infer_type::is_prop(m.meta_m(), &p)?;
        let pq = crate::meta::infer_type::is_prop(m.meta_m(), &q)?;
        let msg = m!(
            "arrow [",
            bool_text(contextual),
            "] ",
            p.clone(),
            " [",
            bool_text(pp),
            "] -> ",
            q.clone(),
            " [",
            bool_text(pq),
            "]"
        );
        add_trace(m.meta_m(), C_DEBUG_SIMP.get(), msg)?;
    }
    let contextual = m.simp_ctx().config().contextual()
        && crate::meta::infer_type::is_prop(m.meta_m(), &p)?
        && crate::meta::infer_type::is_prop(m.meta_m(), &q)?;
    if contextual {
        trace_debug(m, || m!("ctx arrow ", rp.expr().clone(), " -> ", q.clone()))?;
        let name = crate::data::vocab::expr::binding_name_bang(e);
        with_local_decl(m, name, BinderInfo::Default, rp.expr().clone(), |m, h| {
            with_new_lemmas(m, std::slice::from_ref(&h), |m| {
                let rq = st::simp(m, q.clone())?;
                match proof_of(&rq) {
                    None => st::mk_imp_congr(m.meta_m(), e, &rp, &rq),
                    Some(hq) => {
                        let hq = crate::meta::binding::exports::mk_lambda_fvars(
                            m.meta_m(),
                            &LArray::from_vec(vec![h.clone()]),
                            hq,
                            false,
                            true,
                            false,
                            true,
                            BinderInfo::Implicit,
                        )?;
                        let rp_proof = st::result_get_proof(m.meta_m(), &rp)?;
                        if crate::data::vocab::expr2::contains_fvar(rq.expr(), h.fvar_id()) {
                            let e_new = crate::meta::binding::exports::mk_forall_fvars(
                                m.meta_m(),
                                &LArray::from_vec(vec![h.clone()]),
                                rq.expr().clone(),
                                false,
                                true,
                                true,
                                BinderInfo::Implicit,
                            )?;
                            let pr = m.meta_m().with_transparency(
                                crate::meta::basic::TransparencyMode::Default,
                                |mm| {
                                    crate::meta::app_builder::exports::mk_imp_dep_congr_ctx(
                                        mm, rp_proof, hq,
                                    )
                                },
                            )?;
                            Ok(mk_result(e_new, Some(pr), true))
                        } else {
                            let e_new = e.update_forall(rp.expr().clone(), rq.expr().clone());
                            let pr = m.meta_m().with_transparency(
                                crate::meta::basic::TransparencyMode::Default,
                                |mm| {
                                    crate::meta::app_builder::exports::mk_imp_congr_ctx(
                                        mm, rp_proof, hq,
                                    )
                                },
                            )?;
                            Ok(mk_result(e_new, Some(pr), true))
                        }
                    }
                }
            })
        })
    } else {
        let rq = st::simp(m, q)?;
        st::mk_imp_congr(m.meta_m(), e, &rp, &rq)
    }
}

/// `simpForall e`.
pub fn simp_forall(m: &mut SimpM<'_>, e: &Expr) -> R<SimpResult> {
    with_parent(m, e, |m| {
        trace_debug(m, || m!("forall ", e.clone()))?;
        if crate::data::vocab::expr::is_arrow(e) {
            return simp_arrow(m, e);
        }
        if !crate::meta::infer_type::is_prop(m.meta_m(), e)? {
            return Ok(result_of(st::dsimp(m, e.clone())?));
        }
        let ExprView::ForallE {
            binder_name,
            binder_type: domain,
            body,
            binder_info,
        } = e.view()
        else {
            unreachable!("simpForall: a forall")
        };
        let (name, domain, body, bi) = (
            binder_name.clone(),
            domain.clone(),
            body.clone(),
            binder_info,
        );
        if crate::meta::infer_type::is_prop(m.meta_m(), &domain)? {
            // The domain is a proposition too: `forall_prop_domain_congr` if it simplifies.
            let rd = st::simp(m, domain.clone())?;
            // v4.37 drops a proof of `p₁ = p₁`: its cast would survive inside proof arguments simp
            // does not visit, and `visitPostContinue` would loop.
            let rd = if false { result_of(domain.clone()) } else { rd };
            if let Some(h1) = proof_of(&rd) {
                let p1 = domain.clone();
                let p2 = rd.expr().clone();
                let q1 = Expr::lam(name.clone(), p1.clone(), body.clone(), bi);
                return with_local_decl(m, name.clone(), bi, p2.clone(), |m, a| {
                    with_new_lemmas(m, std::slice::from_ref(&a), |m| {
                        let prop = Expr::sort(Level::zero());
                        let substr = Expr::r#const(
                            N_EQ_SUBSTR.get().clone(),
                            List::cons(Level::succ(Level::zero()), List::nil()),
                        );
                        let motive = Expr::lam(
                            N_X.get().clone(),
                            prop.clone(),
                            Expr::bvar(Nat::small(0)),
                            BinderInfo::Default,
                        );
                        let h1_substr_a =
                            [prop, motive, p2.clone(), p1.clone(), h1.clone(), a.clone()]
                                .into_iter()
                                .fold(substr, Expr::app);
                        let q = slean_leanobj::instantiate::instantiate1(&body, &h1_substr_a);
                        let rb = st::simp(m, q)?;
                        let pr = st::result_get_proof(m.meta_m(), &rb)?;
                        let xs = LArray::from_vec(vec![a.clone()]);
                        let h2 = crate::meta::binding::exports::mk_lambda_fvars(
                            m.meta_m(),
                            &xs,
                            pr,
                            false,
                            true,
                            false,
                            true,
                            BinderInfo::Implicit,
                        )?;
                        let q2 = crate::meta::binding::exports::mk_lambda_fvars(
                            m.meta_m(),
                            &xs,
                            rb.expr().clone(),
                            false,
                            true,
                            false,
                            true,
                            BinderInfo::Implicit,
                        )?;
                        let result = crate::meta::binding::exports::mk_forall_fvars(
                            m.meta_m(),
                            &xs,
                            rb.expr().clone(),
                            false,
                            true,
                            true,
                            BinderInfo::Implicit,
                        )?;
                        let proof = [p1.clone(), p2.clone(), q1.clone(), q2, h1.clone(), h2]
                            .into_iter()
                            .fold(
                                Expr::r#const(
                                    N_FORALL_PROP_DOMAIN_CONGR.get().clone(),
                                    List::nil(),
                                ),
                                Expr::app,
                            );
                        Ok(mk_result(result, Some(proof), true))
                    })
                });
            }
        }
        let domain = st::dsimp(m, domain)?;
        with_local_decl(m, name, bi, domain, |m, x| {
            with_new_lemmas(m, std::slice::from_ref(&x), |m| {
                let b = slean_leanobj::instantiate::instantiate1(&body, &x);
                let rb = st::simp(m, b)?;
                let xs = LArray::from_vec(vec![x.clone()]);
                let e_new = crate::meta::binding::exports::mk_forall_fvars(
                    m.meta_m(),
                    &xs,
                    rb.expr().clone(),
                    false,
                    true,
                    true,
                    BinderInfo::Implicit,
                )?;
                match proof_of(&rb) {
                    None => Ok(result_of(e_new)),
                    Some(h) => {
                        let l = crate::meta::binding::exports::mk_lambda_fvars(
                            m.meta_m(),
                            &xs,
                            h,
                            false,
                            true,
                            false,
                            true,
                            BinderInfo::Implicit,
                        )?;
                        let pr = crate::meta::app_builder::exports::mk_forall_congr(m.meta_m(), l)?;
                        Ok(mk_result(e_new, Some(pr), true))
                    }
                }
            })
        })
    })
}

/// `simpLet e`.
pub fn simp_let(m: &mut SimpM<'_>, e: &Expr) -> R<SimpResult> {
    let e2 = e.clone();
    let mut t = SimpTrace(m);
    crate::core::rt::trace::with_trace_node(
        &mut t,
        C_DEBUG_SIMP.get(),
        crate::core::rt::trace::default_trace_result,
        |_, _| Ok(m!("let", crate::core::rt::message::indent_expr(&e2))),
        |t| simp_let_body(t.0, e),
        true,
        "",
    )
}

fn simp_let_body(m: &mut SimpM<'_>, e: &Expr) -> R<SimpResult> {
    let ExprView::LetE { nondep, .. } = e.view() else {
        unreachable!("simpLet: a let")
    };
    if nondep {
        return crate::simp::have_telescope::simp_have_telescope(m, e);
    }
    let e = if m.simp_ctx().config().let_to_have() {
        let e_new = crate::meta::let_to_have::let_to_have(m.meta_m(), e)?;
        if let ExprView::LetE { nondep: true, .. } = e_new.view() {
            trace_debug(m, || {
                m!(
                    "letToHave ==>",
                    crate::core::rt::message::indent_expr(&e_new)
                )
            })?;
            return crate::simp::have_telescope::simp_have_telescope(m, &e_new);
        }
        e_new
    } else {
        e.clone()
    };
    Ok(result_of(st::dsimp(m, e)?))
}

/// `throwCongrHypothesisFailed`.
fn throw_congr_hypothesis_failed<T>() -> R<T> {
    let id = crate::lean_globals::lean::meta::tactic::simp::main::CONGR_HYPOTHESIS_EXCEPTION_ID
        .get()
        .clone();
    {
        use lean_types::lean::data::kv_map::KVMapApi as _;
        use lean_types::lean::exception::ExceptionApi as _;
        Err(Exception::internal(
            id,
            lean_types::lean::data::kv_map::KVMap::mk(List::nil()),
        ))
    }
}

/// `processCongrHypothesis h hType`.
pub fn process_congr_hypothesis(m: &mut SimpM<'_>, h: &Expr, h_type: Expr) -> R<bool> {
    forall_telescope_reducing(m, h_type, |m, xs, h_type| {
        let xs = xs.to_vec();
        with_new_lemmas(m, &xs, |m| {
            let lhs = m
                .meta_m()
                .instantiate_mvars(crate::data::vocab::expr::app_arg_bang(
                    &crate::data::vocab::expr::app_fn_bang(&h_type),
                ));
            let r = st::simp(m, lhs.clone())?;
            let rhs = crate::data::vocab::expr::app_arg_bang(&h_type);
            let mv = rhs.get_app_fn().clone();
            let zs = rhs.get_app_args();
            let val = crate::meta::binding::exports::mk_lambda_fvars(
                m.meta_m(),
                &LArray::from_vec(zs),
                r.expr().clone(),
                false,
                true,
                false,
                true,
                BinderInfo::Implicit,
            )?;
            if !with_simp_meta_config(m, |m| m.meta_m().is_def_eq(mv, val))? {
                return throw_congr_hypothesis_failed();
            }
            let mut proof = st::result_get_proof(m.meta_m(), &r)?;
            if crate::data::vocab::expr::is_app_of(&h_type, N_IFF.get()) {
                let p = proof.clone();
                proof = lean_obj::except::try_catch(
                    m,
                    |m| crate::meta::app_builder::exports::mk_iff_of_eq(m.meta_m(), p),
                    |_, _| throw_congr_hypothesis_failed(),
                )?;
            }
            let l = crate::meta::binding::exports::mk_lambda_fvars(
                m.meta_m(),
                &LArray::from_vec(xs.clone()),
                proof,
                false,
                true,
                false,
                true,
                BinderInfo::Implicit,
            )?;
            if !m.meta_m().is_def_eq(h.clone(), l)? {
                return throw_congr_hypothesis_failed();
            }
            Ok(proof_of(&r).is_some() || (!xs.is_empty() && &lhs != r.expr()))
        })
    })
}

/// `trySimpCongrTheorem? c e`.
pub fn try_simp_congr_theorem_q(
    m: &mut SimpM<'_>,
    c: &lean_types::lean::meta::tactic::simp::simp_congr_theorems::SimpCongrTheorem,
    e: &Expr,
) -> R<Option<SimpResult>> {
    use lean_types::lean::meta::tactic::simp::simp_congr_theorems::SimpCongrTheoremApi as _;
    m.with_new_mctx_depth(false, |m| {
        with_parent(m, e, |m| {
            let thm_name = c.theorem_name().clone();
            st::record_congr_theorem(m, thm_name.clone())?;
            if is_tracing_enabled_for(m.meta_m().inner(), C_DEBUG_SIMP_CONGR.get()) {
                add_trace(
                    m.meta_m(),
                    C_DEBUG_SIMP_CONGR.get(),
                    m!(thm_name.clone(), ", ", e.clone()),
                )?;
            }
            let thm =
                crate::meta::meta_basic::mk_const_with_fresh_mvar_levels(m.meta_m(), &thm_name)?;
            let thm_type = m.meta_m().infer_type(thm.clone())?;
            let thm_has_binder_name_hint =
                crate::meta::binder_name_hint::has_binder_name_hint(&thm_type);
            let (xs, bis, ty) =
                crate::simp::main::forall_meta_telescope_reducing(m.meta_m(), thm_type)?;
            let hyps: Vec<usize> = c
                .hypotheses_pos()
                .iter()
                .map(|n| n.to_small().unwrap_or(usize::MAX))
                .collect();
            if hyps.iter().any(|&i| i >= xs.len()) {
                return Ok(None);
            }
            let is_iff = crate::data::vocab::expr::is_app_of(&ty, N_IFF.get());
            let lhs =
                crate::data::vocab::expr::app_arg_bang(&crate::data::vocab::expr::app_fn_bang(&ty));
            let rhs = crate::data::vocab::expr::app_arg_bang(&ty);
            let num_args = lhs.get_app_num_args();
            let mut e = e.clone();
            let mut extra_args: Vec<Expr> = Vec::new();
            if e.get_app_num_args() > num_args {
                let args = e.get_app_args();
                e = args[..num_args]
                    .iter()
                    .fold(e.get_app_fn().clone(), |f, a| Expr::app(f, a.clone()));
                extra_args = args[num_args..].to_vec();
            }
            if !with_simp_meta_config(m, |m| m.meta_m().is_def_eq(lhs.clone(), e.clone()))? {
                return Ok(None);
            }
            let mut modified = false;
            for &i in &hyps {
                let h = xs[i].clone();
                let h_type = m.meta_m().infer_type(h.clone())?;
                let h_type = m.meta_m().instantiate_mvars(h_type);
                let h_type = if thm_has_binder_name_hint {
                    crate::meta::binder_name_hint::resolve_binder_name_hint(
                        m.meta_m().inner_mut(),
                        &h_type,
                    )?
                } else {
                    h_type
                };
                let ht = h_type.clone();
                let r = lean_obj::except::try_catch(
                    m,
                    |m| process_congr_hypothesis(m, &h, ht).map(Some),
                    |m, _| {
                        if is_tracing_enabled_for(m.meta_m().inner(), C_SIMP_CONGR.get()) {
                            add_trace(
                                m.meta_m(),
                                C_SIMP_CONGR.get(),
                                m!(
                                    "processCongrHypothesis ",
                                    thm_name.clone(),
                                    " failed ",
                                    h_type.clone()
                                ),
                            )?;
                        }
                        Ok(None)
                    },
                )?;
                match r {
                    Some(true) => modified = true,
                    Some(false) => {}
                    None => return Ok(None),
                }
            }
            if !modified {
                if is_tracing_enabled_for(m.meta_m().inner(), C_SIMP_CONGR.get()) {
                    add_trace(
                        m.meta_m(),
                        C_SIMP_CONGR.get(),
                        m!(thm_name.clone(), " not modified"),
                    )?;
                }
                return Ok(None);
            }
            if !crate::simp::rewrite::synthesize_args(m, &origin_decl(thm_name.clone()), &bis, &xs)?
            {
                if is_tracing_enabled_for(m.meta_m().inner(), C_SIMP_CONGR.get()) {
                    add_trace(
                        m.meta_m(),
                        C_SIMP_CONGR.get(),
                        m!(thm_name.clone(), " synthesizeArgs failed"),
                    )?;
                }
                return Ok(None);
            }
            let e_new = m.meta_m().instantiate_mvars(rhs);
            let mut proof = m
                .meta_m()
                .instantiate_mvars(xs.iter().fold(thm, |f, x| Expr::app(f, x.clone())));
            if is_iff {
                let p = proof.clone();
                match lean_obj::except::try_catch(
                    m,
                    |m| {
                        crate::meta::app_builder::exports::mk_app_m(
                            m.meta_m(),
                            N_PROPEXT.get().clone(),
                            LArray::from_vec(vec![p]),
                        )
                        .map(Some)
                    },
                    |_, _| Ok(None),
                )? {
                    Some(p) => proof = p,
                    None => return Ok(None),
                }
            }
            if crate::meta::has_assignable_mvar::exports::has_assignable_mvar(
                m.meta_m(),
                proof.clone(),
            )? || crate::meta::has_assignable_mvar::exports::has_assignable_mvar(
                m.meta_m(),
                e_new.clone(),
            )? {
                if is_tracing_enabled_for(m.meta_m().inner(), C_SIMP_CONGR.get()) {
                    add_trace(
                        m.meta_m(),
                        C_SIMP_CONGR.get(),
                        m!(thm_name.clone(), " has unassigned metavariables"),
                    )?;
                }
                return Ok(None);
            }
            Ok(Some(st::congr_args(
                m,
                mk_result(e_new, Some(proof), true),
                &extra_args,
            )?))
        })
    })
}

/// `cacheResult e cfg r`.
pub fn cache_result(m: &mut SimpM<'_>, e: &Expr, cfg: &SimpConfig, r: SimpResult) -> R<SimpResult> {
    if cfg.memoize() && r.cache() {
        let r2 = r.clone();
        let e2 = e.clone();
        m.inner_mut().state().update(|s| {
            use slean_rt::containers::SMapExt;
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
        proof = crate::meta::app_builder::exports::mk_congr_fun(m.meta_m(), proof, a.clone())?;
    }
    Ok(mk_result(e_new, Some(proof), true))
}

/// `congrDefault e`.
pub fn congr_default(m: &mut SimpM<'_>, e: &Expr) -> R<SimpResult> {
    if let Some(result) = st::try_auto_congr_theorem_q(m, e)? {
        let v = visit_fn(m, result.expr())?;
        st::result_mk_eq_trans(m.meta_m(), &result, v)
    } else {
        let ctx = crate::core::rt::core_m::copy_of(m.simp_ctx())
            .with_parent_q(lean_types::Option::from_option(Some(e.clone())));
        m.with_simp_ctx(&ctx, |m| st::simp_app_using_congr(m, e))
    }
}

/// `congr e`.
pub fn congr(m: &mut SimpM<'_>, e: &Expr) -> R<SimpResult> {
    let f = e.get_app_fn();
    if let Some(name) = f.const_name() {
        let congr_thms = m.simp_ctx().congr_theorems().clone();
        let cs = crate::simp::simp_congr_theorems::get(&congr_thms, name);
        for c in cs.iter() {
            if let Some(r) =
                crate::simp::main::exports::try_simp_congr_theorem_q(m, c.clone(), e.clone())?.get()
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
    match expr_tag(e) {
        expr_tag::MDATA => {
            let ExprView::Mdata { data_0, expr } = e.view() else {
                unreachable!()
            };
            let r = st::simp(m, expr.clone())?;
            let ne = Expr::mdata(data_0.clone(), r.expr().clone());
            Ok(r.with_expr(ne))
        }
        expr_tag::PROJ => simp_proj(m, e),
        expr_tag::APP => simp_app(m, e),
        expr_tag::LAM => simp_lambda(m, e),
        expr_tag::FORALL_E => simp_forall(m, e),
        expr_tag::LET_E => simp_let(m, e),
        expr_tag::CONST => simp_const(m, e),
        expr_tag::BVAR => unreachable!("simpStep: a loose bound variable"),
        expr_tag::SORT | expr_tag::LIT => Ok(result_of(e.clone())),
        expr_tag::MVAR => Ok(result_of(m.meta_m().instantiate_mvars(e.clone()))),
        expr_tag::FVAR => Ok(result_of(reduce_fvar(m, e.clone())?)),
        _ => unreachable!("Expr: a constructor"),
    }
}

/// `forallMetaTelescopeReducing e`: slean-meta's telescope directly, as Rust vectors (no round
/// trip through the exported entry and its arrays).
pub(crate) fn forall_meta_telescope_reducing(
    m: &mut MetaM<'_>,
    e: Expr,
) -> R<(Vec<Expr>, Vec<BinderInfo>, Expr)> {
    crate::meta::meta_telescope::forall_meta_telescope_reducing_aux(
        m,
        e,
        true,
        None,
        lean_types::lean::metavar_context::MetavarKind::Natural,
    )
}

/// `pre e` / `post e` (`(← getMethods).pre e`): the ports directly (no round trip through the
/// exported entries).
fn pre(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    crate::simp::types::pre(m, e)
}

fn post(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    crate::simp::types::post(m, e)
}

/// `simpLoop e`.
pub fn simp_loop(m: &mut SimpM<'_>, e: &Expr) -> R<SimpResult> {
    m.with_inc_rec_depth(|m| simp_loop_body(m, e))
}

/// spec 001 FR5: the heartbeats of a subterm `simp` visits beyond the objects the Rust walk allocates
/// itself. Lean's `simpLoop`/`visit` allocate per visit (the `Simp.Step`/`Result` objects, the
/// monadic frames, the cache insert, `congrArgs`' arrays); the Rust walk allocates far less, so a
/// doomed `simp` ran several times longer than Lean before `maxHeartbeats` stopped it. Measured per
/// visited subterm without simp lemmas (stock vs slean before this charge): see
/// tests/lean/simp/heartbeat_simp.lean. A visit charges 30 and a cache hit 5, under
/// Lean's count in every shape measured.
const SIMP_VISIT_HEARTBEATS: u64 = 30;
const SIMP_HIT_HEARTBEATS: u64 = 5;

fn simp_loop_body(m: &mut SimpM<'_>, e: &Expr) -> R<SimpResult> {
    use lean_types::lean::meta::tactic::simp::types::StepView as V;
    let cfg = m.simp_ctx().config().clone();
    if cfg.memoize() {
        let hit = m.with_simp_state(|s| {
            use slean_rt::containers::SMapExt;
            Cache::cast_ref(s.cache()).find(e).cloned()
        });
        if let Some(r) = hit {
            slean_leanobj::abi::add_heartbeats(SIMP_HIT_HEARTBEATS);
            return Ok(r);
        }
    }
    slean_leanobj::abi::add_heartbeats(SIMP_VISIT_HEARTBEATS);
    let num_steps = m.with_simp_state(|s| s.num_steps().clone());
    if num_steps > *cfg.max_steps() {
        return crate::meta::imports::throw_error_meta(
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

thread_local! {
    /// Whether this port of Lean's simp loop runs on this thread ([`on_obj_loop`]): its own
    /// recursive `Simp.simp` calls stay on it.
    static IN_OBJ_LOOP: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Whether this port's simp loop runs ([`on_obj_loop`]): the default methods' steps it takes stay
/// on it ([`crate::simp::rewrite::exports::pre_default`]).
pub(crate) fn in_obj_loop() -> bool {
    IN_OBJ_LOOP.with(|c| c.get())
}

/// `f` run as this port's simp loop: the `Simp.simp` and `Simp.dsimp` calls it makes are its own
/// recursion, which stays on it ([`simp_impl`], [`crate::simp::dsimp::exports::dsimp_impl`]).
pub(crate) fn on_obj_loop<T>(f: impl FnOnce() -> T) -> T {
    // spec 044 FR3: put back when `f` returns or unwinds
    let _on = slean_base::scoped::set(&IN_OBJ_LOOP, true);
    f()
}

/// `simpImpl e` (`@[export lean_simp]`). A call Lean's code makes (a simproc's or a tactic's
/// methods' `Simp.simp` on a subterm, from a closure the native simp runs or not) is answered by
/// the native engine as `Simp.main`'s are (spec 027 FR27); this port's loop answers its own
/// recursion and the calls the engine declines.
pub fn simp_impl(m: &mut SimpM<'_>, e: Expr) -> R<SimpResult> {
    use crate::meta::whnf_shadow::simp_native;
    if !IN_OBJ_LOOP.with(|c| c.get()) && !simp_native::shadow_enabled() {
        if let Some(p) = simp_native::promote(m, &e)? {
            return simp_native::apply(m, p);
        }
    }
    on_obj_loop(|| simp_impl_obj(m, e))
}

/// [`simp_impl`]'s loop: Main.lean's `simpImpl`.
fn simp_impl_obj(m: &mut SimpM<'_>, e: Expr) -> R<SimpResult> {
    m.with_inc_rec_depth(|m| {
        if crate::meta::infer_type::is_proof(m.meta_m(), &e)? {
            return Ok(result_of(e.clone()));
        }
        if is_tracing_enabled_for(m.meta_m().inner(), C_SIMP_HEADS.get()) {
            let h = crate::core::head_index::to_head_index(e.clone());
            let msg = crate::core::rt::message::of_format(
                ::lean_types::lean::head_index::lean_inst_repr_head_index_repr::<
                    crate::data::derive_rt::Rt,
                >(h, &Nat::small(0)),
            );
            add_trace(m.meta_m(), C_SIMP_HEADS.get(), msg)?;
        }
        simp_loop(m, &e)
    })
}

// -------------------------------------------------------------------------------------------------
// Applying a result to a goal (Main.lean's `applySimpResult*`, Types.lean's `applySimpResultToTarget`)

crate::static_name! {
    N_EQ_MP_APPLY = "Eq.mp";
}

fn mvar_type(m: &mut MetaM<'_>, id: &MVarId) -> R<Expr> {
    use lean_types::lean::metavar_context::MetavarDeclApi as _;
    Ok(m.get_mvar_decl(id)?.r#type().clone())
}

/// `e.isFalse`: `False` up to annotations (`cleanupAnnotations`).
fn is_false(e: &Expr) -> bool {
    crate::data::vocab::expr2::is_false(e.clone())
}

/// `applySimpResultToTarget mvarId target r`: the goal with its target replaced by `r.expr`,
/// through `r.proof?` or definitionally, or the goal itself when nothing changed.
pub fn apply_simp_result_to_target(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    target: &Expr,
    r: &SimpResult,
) -> R<MVarId> {
    match r.proof_q().get() {
        Some(proof) => crate::meta::meta_tactic::replace::exports::replace_target_eq(
            m,
            mvar_id,
            r.expr().clone(),
            proof.clone(),
        ),
        None => {
            if target != r.expr() {
                crate::meta::meta_tactic::replace::exports::replace_target_def_eq(
                    m,
                    mvar_id,
                    r.expr().clone(),
                )
            } else {
                Ok(mvar_id)
            }
        }
    }
}

/// `applySimpResult mvarId val type r mayCloseGoal`: `none` when the goal was closed from a
/// `False` result, else the new value and type (`Eq.mp` through the proof, or a type hint for a
/// definitional change).
pub fn apply_simp_result(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    val: Expr,
    ty: Expr,
    r: &SimpResult,
    may_close_goal: bool,
) -> R<Option<(Expr, Expr)>> {
    if may_close_goal && is_false(r.expr()) {
        let goal_ty = mvar_type(m, mvar_id)?;
        let h = match r.proof_q().get() {
            Some(eq_proof) => {
                let c = Expr::r#const(
                    N_EQ_MP_APPLY.get().clone(),
                    lean_types::List::cons(Level::zero(), lean_types::List::nil()),
                );
                Expr::app(
                    Expr::app(
                        Expr::app(Expr::app(c, ty), r.expr().clone()),
                        eq_proof.clone(),
                    ),
                    val,
                )
            }
            None => val,
        };
        let pf = crate::meta::app_builder::mk_false_elim(m, goal_ty, h)?;
        crate::meta::imports::mvar_id_assign(m, mvar_id.clone(), pf)?;
        return Ok(None);
    }
    match r.proof_q().get() {
        Some(eq_proof) => {
            let u = crate::meta::infer_type::get_level(m, &ty)?;
            let c = Expr::r#const(
                N_EQ_MP_APPLY.get().clone(),
                lean_types::List::cons(u, lean_types::List::nil()),
            );
            let v = Expr::app(
                Expr::app(
                    Expr::app(Expr::app(c, ty), r.expr().clone()),
                    eq_proof.clone(),
                ),
                val,
            );
            Ok(Some((v, r.expr().clone())))
        }
        None => {
            if *r.expr() != ty {
                let v = crate::meta::app_builder::mk_expected_type_hint(m, val, r.expr().clone())?;
                Ok(Some((v, r.expr().clone())))
            } else {
                Ok(Some((val, r.expr().clone())))
            }
        }
    }
}

/// `applySimpResultToFVarId mvarId fvarId r mayCloseGoal`.
pub fn apply_simp_result_to_fvar_id(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
    r: &SimpResult,
    may_close_goal: bool,
) -> R<Option<(Expr, Expr)>> {
    use crate::meta::basic::LocalDeclExt as _;
    let decl = crate::meta::imports::fvar_id_get_decl(m, fvar_id.clone())?;
    apply_simp_result(
        m,
        mvar_id,
        Expr::fvar(fvar_id.clone()),
        decl.type_().clone(),
        r,
        may_close_goal,
    )
}

/// `applySimpResultToLocalDeclCore mvarId fvarId r`: the hypothesis asserted with its new type
/// (the old one cleared if possible, the new one introduced) when its type changed.
pub fn apply_simp_result_to_local_decl_core(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    fvar_id: FVarId,
    r: Option<(Expr, Expr)>,
) -> R<Option<(FVarId, MVarId)>> {
    use crate::meta::basic::LocalDeclExt as _;
    let Some((value, type_new)) = r else {
        return Ok(None);
    };
    let decl = crate::meta::imports::fvar_id_get_decl(m, fvar_id.clone())?;
    if *decl.type_() != type_new {
        let user_name = crate::data::vocab::local_context::user_name(&decl);
        let mvar_id = crate::meta::meta_tactic::assert::exports::assert(
            m, mvar_id, user_name, type_new, value,
        )?;
        let mvar_id = crate::meta::meta_tactic::clear::exports::try_clear(
            m,
            mvar_id,
            decl.fvar_id().clone(),
        )?;
        let p = crate::meta::meta_tactic::intro::exports::intro1p(m, mvar_id)?;
        use lean_types::ProdApi as _;
        Ok(Some((p.fst().clone(), p.snd().clone())))
    } else {
        Ok(Some((fvar_id, mvar_id)))
    }
}

/// `applySimpResultToLocalDecl mvarId fvarId r mayCloseGoal`: a definitional result replaces
/// the hypothesis' type in place (closing the goal from `False`); a proof goes through
/// applySimpResultToFVarId and the core.
pub fn apply_simp_result_to_local_decl(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    fvar_id: FVarId,
    r: &SimpResult,
    may_close_goal: bool,
) -> R<Option<(FVarId, MVarId)>> {
    if r.proof_q().get().is_none() {
        let mvar_id = crate::meta::meta_tactic::replace::exports::replace_local_decl_def_eq(
            m,
            mvar_id,
            fvar_id.clone(),
            r.expr().clone(),
        )?;
        if may_close_goal && is_false(r.expr()) {
            let goal_ty = mvar_type(m, &mvar_id)?;
            let pf = crate::meta::app_builder::mk_false_elim(m, goal_ty, Expr::fvar(fvar_id))?;
            crate::meta::imports::mvar_id_assign(m, mvar_id, pf)?;
            Ok(None)
        } else {
            Ok(Some((fvar_id, mvar_id)))
        }
    } else {
        let res = apply_simp_result_to_fvar_id(m, &mvar_id, &fvar_id, r, may_close_goal)?;
        apply_simp_result_to_local_decl_core(m, mvar_id, fvar_id, res)
    }
}

crate::static_name! {
    N_SIMP_TACTIC = "simp";
}

/// `withCatchingRuntimeEx x`: with `catchRuntime` on, a runtime exception reports the
/// diagnostics and is rethrown as a nested `simp` failure (other exceptions after the report too).
pub fn with_catching_runtime_ex<T>(
    m: &mut SimpM<'_>,
    x: impl FnOnce(&mut SimpM<'_>) -> R<T>,
) -> R<T> {
    use lean_types::init::meta_types::SimpConfigApi as _;
    use lean_types::lean::meta::tactic::simp::types::{ContextApi as _, StateApi as _};
    if !m.simp_ctx().config().catch_runtime() {
        return x(m);
    }
    lean_obj::except::try_catch_runtime(m, x, |m, ex| {
        let diag = m.with_simp_state(|s| s.diag().clone());
        crate::simp::diagnostics::report_diag(m.meta_m(), &diag)?;
        if lean_obj::except::LeanException::is_runtime(&ex) {
            crate::meta::tactic_util::exports::throw_nested_tactic_ex(
                m.meta_m(),
                N_SIMP_TACTIC.get().clone(),
                ex,
            )?;
            unreachable!("throwNestedTacticEx returned")
        } else {
            Err(ex)
        }
    })
}

/// `recordSimpUses s` (private): every used non-builtin declaration recorded as an extra module
/// use (not meta), in the used-theorems map's order.
pub fn record_simp_uses(
    m: &mut MetaM<'_>,
    s: &lean_types::lean::meta::tactic::simp::types::State,
) -> R<()> {
    use lean_types::lean::meta::tactic::simp::simp_theorems::OriginView;
    use lean_types::lean::meta::tactic::simp::types::{StateApi as _, UsedSimpsApi as _};
    let decls: Vec<Name> = slean_rt::containers::phash_map::raw::foldl(
        s.used_theorems().map(),
        Vec::new(),
        |mut acc, k, _| {
            if let OriginView::Decl { decl_name, .. } =
                lean_types::lean::meta::tactic::simp::simp_theorems::Origin::cast_ref(k).view()
            {
                acc.push(decl_name.clone());
            }
            acc
        },
    );
    for decl_name in decls {
        if !crate::simp::simproc::exports::is_builtin_simproc(m.inner_mut(), &decl_name)? {
            crate::env::extra_mod_uses::record_extra_mod_use_from_decl(m, &decl_name, false)?;
        }
    }
    Ok(())
}

/// `{ stats with }` as a `Simp.State`: empty caches, no steps.
pub fn state_of_stats(
    stats: &lean_types::lean::meta::tactic::simp::types::Stats,
) -> lean_types::lean::meta::tactic::simp::types::State {
    use lean_types::lean::meta::tactic::simp::types::{StateApi as _, StatsApi as _};
    use slean_rt::containers::smap::SMapExt as _;
    lean_types::lean::meta::tactic::simp::types::State::mk(
        Cache::empty().into_obj(),
        slean_rt::containers::hash_map::raw::empty(8),
        slean_rt::containers::hash_map::raw::empty(8),
        stats.used_theorems().clone(),
        Nat::small(0),
        stats.diag().clone(),
    )
}

/// `{ s with }` as `Simp.Stats`.
fn stats_of_state(
    s: &lean_types::lean::meta::tactic::simp::types::State,
) -> lean_types::lean::meta::tactic::simp::types::Stats {
    use lean_types::lean::meta::tactic::simp::types::{StateApi as _, StatsApi as _};
    lean_types::lean::meta::tactic::simp::types::Stats::mk(
        s.used_theorems().clone(),
        s.diag().clone(),
    )
}

/// `mainCore e ctx s methods`: `simp e` (runtime exceptions caught as configured) run by
/// `SimpM.run`, then the uses recorded.
pub fn main_core(
    m: &mut MetaM<'_>,
    e: Expr,
    ctx: Context,
    s: lean_types::lean::meta::tactic::simp::types::State,
    methods: lean_types::lean::meta::tactic::simp::types::Methods,
) -> R<(
    SimpResult,
    lean_types::lean::meta::tactic::simp::types::State,
)> {
    let (r, s) = st::simp_m_run_with(m, ctx, s, methods, |sm| {
        with_catching_runtime_ex(sm, |sm| {
            use crate::meta::whnf_shadow::simp_native;
            if !simp_native::shadow_enabled() {
                // The native engine answers when it runs the call to the end (spec 027 FR27).
                if let Some(p) = simp_native::promote(sm, &e)? {
                    return simp_native::apply(sm, p);
                }
                return on_obj_loop(|| st::simp(sm, e));
            }
            let before = simp_native::Before::of(sm);
            let t0 = std::time::Instant::now();
            let r = on_obj_loop(|| st::simp(sm, e.clone()))?;
            let obj_ns = t0.elapsed().as_nanos() as u64;
            simp_native::shadow(sm, &e, before, &r, obj_ns)?;
            Ok(r)
        })
    })?;
    record_simp_uses(m, &s)?;
    Ok((r, s))
}

/// `main e ctx stats methods`: `mainCore` from the statistics.
pub fn main(
    m: &mut MetaM<'_>,
    e: Expr,
    ctx: Context,
    stats: lean_types::lean::meta::tactic::simp::types::Stats,
    methods: lean_types::lean::meta::tactic::simp::types::Methods,
) -> R<(
    SimpResult,
    lean_types::lean::meta::tactic::simp::types::Stats,
)> {
    let (r, s) = main_core(m, e, ctx, state_of_stats(&stats), methods)?;
    Ok((r, stats_of_state(&s)))
}

/// `dsimpMainCore e ctx s methods`: `dsimp e` run by `SimpM.run`, then the uses recorded.
pub fn dsimp_main_core(
    m: &mut MetaM<'_>,
    e: Expr,
    ctx: Context,
    s: lean_types::lean::meta::tactic::simp::types::State,
    methods: lean_types::lean::meta::tactic::simp::types::Methods,
) -> R<(Expr, lean_types::lean::meta::tactic::simp::types::State)> {
    let (r, s) = st::simp_m_run_with(m, ctx, s, methods, |sm| {
        with_catching_runtime_ex(sm, |sm| {
            use crate::meta::whnf_shadow::simp_native;
            if !simp_native::shadow_enabled() {
                // The native engine answers when it runs the call to the end (spec 027 FR27).
                if let Some(p) = simp_native::promote_dsimp(sm, &e)? {
                    return simp_native::apply_dsimp(sm, p);
                }
                return on_obj_loop(|| st::dsimp(sm, e));
            }
            let before = simp_native::Before::of(sm);
            let t0 = std::time::Instant::now();
            let r = on_obj_loop(|| st::dsimp(sm, e.clone()))?;
            let obj_ns = t0.elapsed().as_nanos() as u64;
            simp_native::shadow_dsimp(sm, &e, before, &r, obj_ns)?;
            Ok(r)
        })
    })?;
    record_simp_uses(m, &s)?;
    Ok((r, s))
}

/// `dsimpMain e ctx stats methods`: `dsimpMainCore` from the statistics.
pub fn dsimp_main(
    m: &mut MetaM<'_>,
    e: Expr,
    ctx: Context,
    stats: lean_types::lean::meta::tactic::simp::types::Stats,
    methods: lean_types::lean::meta::tactic::simp::types::Methods,
) -> R<(Expr, lean_types::lean::meta::tactic::simp::types::Stats)> {
    let (r, s) = dsimp_main_core(m, e, ctx, state_of_stats(&stats), methods)?;
    Ok((r, stats_of_state(&s)))
}

crate::static_name! {
    N_TRUE_INTRO = "True.intro";
}

/// `e.isTrue`: the constant `True`.
/// `e.isTrue`: `True` up to annotations (`cleanupAnnotations`), as a simplified target wrapped in
/// metadata still closes the goal.
fn is_true(e: &Expr) -> bool {
    crate::data::vocab::expr2::is_true(e.clone())
}

type Stats = lean_types::lean::meta::tactic::simp::types::Stats;

/// `Lean.Meta.simpCore e ctx simprocs discharge? s`: `Simp.mainCore` under `profileitM "simp"`,
/// with the default methods, or with `discharge?` (not well behaved) when one is given.
pub fn meta_simp_core(
    m: &mut MetaM<'_>,
    e: Expr,
    ctx: Context,
    simprocs: crate::simp::simproc::SimprocsArray,
    discharge_q: lean_types::Option<lean_obj::Obj>,
    s: lean_types::lean::meta::tactic::simp::types::State,
) -> R<(
    SimpResult,
    lean_types::lean::meta::tactic::simp::types::State,
)> {
    let opts = crate::core::rt::core_m::CoreOps::options(m.inner()).clone();
    let r = crate::meta::imports::profileit_meta(m, "simp", &opts, Name::anonymous(), move |m| {
        let methods = match discharge_q.get() {
            None => crate::simp::rewrite::mk_default_methods_core(simprocs.clone()),
            Some(d) => crate::simp::rewrite::mk_methods(simprocs.clone(), d.clone(), false),
        };
        let (r, s) = main_core(m, e.clone(), ctx.clone(), s.clone(), methods)?;
        Ok(Some(lean_types::Prod::new(r, s)))
    })?;
    let p = r.expect("profileitM: the action's result");
    Ok((p.fst().clone(), p.snd().clone()))
}

/// `Lean.Meta.simp e ctx simprocs discharge? stats`: `simpCore` from the statistics, under
/// `profileitM "simp"`.
fn meta_simp(
    m: &mut MetaM<'_>,
    e: Expr,
    ctx: Context,
    simprocs: crate::simp::simproc::SimprocsArray,
    discharge_q: lean_types::Option<lean_obj::Obj>,
    stats: &Stats,
) -> R<(SimpResult, Stats)> {
    let opts = crate::core::rt::core_m::CoreOps::options(m.inner()).clone();
    let stats = stats.clone();
    let r = crate::meta::imports::profileit_meta(m, "simp", &opts, Name::anonymous(), move |m| {
        let (r, s) = meta_simp_core(
            m,
            e.clone(),
            ctx.clone(),
            simprocs.clone(),
            discharge_q.clone(),
            state_of_stats(&stats),
        )?;
        Ok(Some(lean_types::Prod::new(r, stats_of_state(&s))))
    })?;
    let p = r.expect("profileitM: the action's result");
    Ok((p.fst().clone(), p.snd().clone()))
}

/// `Lean.Meta.dsimp e ctx simprocs stats`: `Simp.dsimpMain` with the default methods, under
/// `profileitM "dsimp"`.
fn meta_dsimp(
    m: &mut MetaM<'_>,
    e: Expr,
    ctx: Context,
    simprocs: crate::simp::simproc::SimprocsArray,
    stats: Stats,
) -> R<(Expr, Stats)> {
    let opts = crate::core::rt::core_m::CoreOps::options(m.inner()).clone();
    let r = crate::meta::imports::profileit_meta(m, "dsimp", &opts, Name::anonymous(), move |m| {
        let methods = crate::simp::rewrite::mk_default_methods_core(simprocs.clone());
        let (r, s) = dsimp_main(m, e.clone(), ctx.clone(), stats.clone(), methods)?;
        Ok(Some(lean_types::Prod::new(r, s)))
    })?;
    let p = r.expect("profileitM: the action's result");
    Ok((p.fst().clone(), p.snd().clone()))
}

/// `simpTargetCore mvarId ctx simprocs discharge? mayCloseGoal stats`: the instantiated target
/// simplified; a `True` result closes the goal (`of_eq_true` or `True.intro`), otherwise the
/// result is applied to the target.
pub fn simp_target_core(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    ctx: Context,
    simprocs: crate::simp::simproc::SimprocsArray,
    discharge_q: lean_types::Option<lean_obj::Obj>,
    may_close_goal: bool,
    stats: &Stats,
) -> R<(Option<MVarId>, Stats)> {
    let target = mvar_type(m, &mvar_id)?;
    let target = m.instantiate_mvars(target);
    let (r, stats) = meta_simp(m, target.clone(), ctx, simprocs, discharge_q, stats)?;
    if may_close_goal && is_true(r.expr()) {
        match r.proof_q().get() {
            Some(proof) => {
                let p = crate::meta::app_builder::mk_of_eq_true(m, proof.clone())?;
                crate::meta::imports::mvar_id_assign(m, mvar_id, p)?;
            }
            None => {
                crate::meta::imports::mvar_id_assign(
                    m,
                    mvar_id,
                    Expr::r#const(N_TRUE_INTRO.get().clone(), lean_types::List::nil()),
                )?;
            }
        }
        return Ok((None, stats));
    }
    let g = apply_simp_result_to_target(m, mvar_id, &target, &r)?;
    Ok((Some(g), stats))
}

/// `simpTarget …`: `simpTargetCore` in the goal's context, the goal checked unassigned.
pub fn simp_target(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    ctx: Context,
    simprocs: crate::simp::simproc::SimprocsArray,
    discharge_q: lean_types::Option<lean_obj::Obj>,
    may_close_goal: bool,
    stats: Stats,
) -> R<(Option<MVarId>, Stats)> {
    m.with_mvar_context(&mvar_id.clone(), |m| {
        crate::meta::tactic_util::exports::check_not_assigned(
            m,
            mvar_id.clone(),
            N_SIMP_TACTIC.get().clone(),
        )?;
        simp_target_core(
            m,
            mvar_id,
            ctx,
            simprocs,
            discharge_q,
            may_close_goal,
            &stats,
        )
    })
}

/// `Lean.Meta.simpStep mvarId proof prop …`: `prop` simplified and the result applied to
/// `proof`.
pub fn meta_simp_step(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    proof: Expr,
    prop: Expr,
    ctx: Context,
    simprocs: crate::simp::simproc::SimprocsArray,
    discharge_q: lean_types::Option<lean_obj::Obj>,
    may_close_goal: bool,
    stats: &Stats,
) -> R<(Option<(Expr, Expr)>, Stats)> {
    let (r, stats) = meta_simp(m, prop.clone(), ctx, simprocs, discharge_q, stats)?;
    let res = apply_simp_result(m, &mvar_id, proof, prop, &r, may_close_goal)?;
    Ok((res, stats))
}

/// `simpLocalDecl mvarId fvarId …`: the hypothesis' instantiated type simplified, in the goal's
/// context, the result applied to the local declaration.
pub fn simp_local_decl(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    fvar_id: FVarId,
    ctx: Context,
    simprocs: crate::simp::simproc::SimprocsArray,
    discharge_q: lean_types::Option<lean_obj::Obj>,
    may_close_goal: bool,
    stats: Stats,
) -> R<(Option<(FVarId, MVarId)>, Stats)> {
    use crate::meta::basic::LocalDeclExt as _;
    m.with_mvar_context(&mvar_id.clone(), |m| {
        crate::meta::tactic_util::exports::check_not_assigned(
            m,
            mvar_id.clone(),
            N_SIMP_TACTIC.get().clone(),
        )?;
        let decl = crate::meta::imports::fvar_id_get_decl(m, fvar_id.clone())?;
        let ty = m.instantiate_mvars(decl.type_().clone());
        let (r, stats) = meta_simp_step(
            m,
            mvar_id.clone(),
            Expr::fvar(fvar_id.clone()),
            ty,
            ctx,
            simprocs,
            discharge_q,
            may_close_goal,
            &stats,
        )?;
        let res = apply_simp_result_to_local_decl_core(m, mvar_id, fvar_id, r)?;
        Ok((res, stats))
    })
}

/// `simpGoal mvarId ctx simprocs discharge? simplifyTarget fvarIdsToSimp stats`: each listed
/// hypothesis simplified (without itself as a theorem) and asserted anew, or replaced
/// definitionally; then the target; the old hypotheses cleared. `none` once the goal is closed.
pub fn simp_goal(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    ctx: Context,
    simprocs: crate::simp::simproc::SimprocsArray,
    discharge_q: lean_types::Option<lean_obj::Obj>,
    simplify_target: bool,
    fvar_ids_to_simp: LArray<FVarId>,
    stats: Stats,
) -> R<(Option<(LArray<FVarId>, MVarId)>, Stats)> {
    use crate::meta::basic::LocalDeclExt as _;
    use lean_types::init::meta_types::SimpConfigApi as _;
    use lean_types::lean::meta::tactic::assert::HypothesisApi as _;
    use lean_types::lean::meta::tactic::simp::simp_theorems::OriginApi as _;
    use lean_types::lean::meta::tactic::simp::types::ContextApi as _;
    m.with_mvar_context(&mvar_id.clone(), |m| {
        crate::meta::tactic_util::exports::check_not_assigned(
            m,
            mvar_id.clone(),
            N_SIMP_TACTIC.get().clone(),
        )?;
        let mut mvar_id_new = mvar_id.clone();
        let mut to_assert: Vec<lean_types::lean::meta::tactic::assert::Hypothesis> = Vec::new();
        let mut replaced: Vec<FVarId> = Vec::new();
        let mut stats = stats;
        for fvar_id in fvar_ids_to_simp.iter() {
            let decl = crate::meta::imports::fvar_id_get_decl(m, fvar_id.clone())?;
            let ty = m.instantiate_mvars(decl.type_().clone());
            let thms = crate::simp::simp_theorems::simp_theorems_array_erase_theorem(
                ctx.simp_theorems(),
                &lean_types::lean::meta::tactic::simp::simp_theorems::Origin::fvar(
                    decl.fvar_id().clone(),
                ),
            );
            let ctx_h = ctx.clone().with_simp_theorems(thms);
            let (r, stats2) = meta_simp(
                m,
                ty.clone(),
                ctx_h,
                simprocs.clone(),
                discharge_q.clone(),
                &stats,
            )?;
            stats = stats2;
            match r.proof_q().get() {
                Some(_) => {
                    match apply_simp_result(
                        m,
                        &mvar_id_new,
                        Expr::fvar(fvar_id.clone()),
                        ty,
                        &r,
                        true,
                    )? {
                        None => return Ok((None, stats)),
                        Some((value, ty)) => {
                            to_assert.push(lean_types::lean::meta::tactic::assert::Hypothesis::mk(
                                crate::data::vocab::local_context::user_name(&decl),
                                ty,
                                value,
                                lean_types::lean::expr::BinderInfo::Default,
                                lean_types::lean::local_context::LocalDeclKind::Default,
                            ));
                        }
                    }
                }
                None => {
                    if is_false(r.expr()) {
                        let goal_ty = mvar_type(m, &mvar_id_new)?;
                        let pf = crate::meta::app_builder::mk_false_elim(
                            m,
                            goal_ty,
                            Expr::fvar(fvar_id.clone()),
                        )?;
                        crate::meta::imports::mvar_id_assign(m, mvar_id_new, pf)?;
                        return Ok((None, stats));
                    }
                    mvar_id_new =
                        crate::meta::meta_tactic::replace::exports::replace_local_decl_def_eq(
                            m,
                            mvar_id_new,
                            fvar_id.clone(),
                            r.expr().clone(),
                        )?;
                    replaced.push(fvar_id.clone());
                }
            }
        }
        if simplify_target {
            match simp_target(
                m,
                mvar_id_new.clone(),
                ctx.clone(),
                simprocs.clone(),
                discharge_q.clone(),
                true,
                stats.clone(),
            )? {
                (None, stats2) => return Ok((None, stats2)),
                (Some(g), stats2) => {
                    mvar_id_new = g;
                    stats = stats2;
                }
            }
        }
        let p = crate::meta::meta_tactic::assert::exports::assert_hypotheses(
            m,
            mvar_id_new,
            LArray::from_vec(to_assert),
        )?;
        let (fvar_ids_new, g) = (p.fst().clone(), p.snd().clone());
        let to_clear: LArray<FVarId> = fvar_ids_to_simp
            .iter()
            .filter(|f| !replaced.contains(f))
            .cloned()
            .collect();
        let mvar_id_new =
            crate::meta::meta_tactic::clear::exports::try_clear_many(m, g, &to_clear)?;
        if ctx.config().fail_if_unchanged() && mvar_id == mvar_id_new {
            return crate::meta::imports::throw_error_meta(m, m!("`simp` made no progress"));
        }
        Ok((Some((fvar_ids_new, mvar_id_new)), stats))
    })
}

/// `simpTargetStar mvarId ctx simprocs discharge? stats`: the target simplified with every
/// propositional hypothesis as a theorem; closed, unchanged (the incoming statistics) or modified.
pub fn simp_target_star(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    ctx: Context,
    simprocs: crate::simp::simproc::SimprocsArray,
    discharge_q: lean_types::Option<lean_obj::Obj>,
    stats: Stats,
) -> R<(lean_types::lean::meta::tactic::util::TacticResultCNM, Stats)> {
    use lean_types::lean::meta::tactic::simp::simp_theorems::OriginApi as _;
    use lean_types::lean::meta::tactic::simp::types::ContextApi as _;
    use lean_types::lean::meta::tactic::util::TacticResultCNMApi as _;
    m.with_mvar_context(&mvar_id.clone(), |m| {
        let mut ctx = ctx;
        for h in crate::meta::tactic_util::exports::get_prop_hyps(m)?.iter() {
            let _decl = crate::meta::imports::fvar_id_get_decl(m, h.clone())?;
            let proof = Expr::fvar(h.clone());
            let thms = crate::simp::simp_theorems::simp_theorems_array_add_theorem(
                m,
                ctx.simp_theorems().clone(),
                lean_types::lean::meta::tactic::simp::simp_theorems::Origin::fvar(h.clone()),
                proof,
                ctx.index_config().clone(),
            )?;
            ctx = ctx.with_simp_theorems(thms);
        }
        match simp_target(
            m,
            mvar_id.clone(),
            ctx,
            simprocs,
            discharge_q,
            true,
            stats.clone(),
        )? {
            (None, stats) => Ok((
                lean_types::lean::meta::tactic::util::TacticResultCNM::closed(),
                stats,
            )),
            (Some(g), stats2) => {
                let t1 = mvar_type(m, &mvar_id)?;
                let t2 = mvar_type(m, &g)?;
                if t1 == t2 {
                    Ok((
                        lean_types::lean::meta::tactic::util::TacticResultCNM::no_change(),
                        stats,
                    ))
                } else {
                    Ok((
                        lean_types::lean::meta::tactic::util::TacticResultCNM::modified(g),
                        stats2,
                    ))
                }
            }
        }
    })
}

/// `dsimpGoal mvarId ctx simprocs simplifyTarget fvarIdsToSimp stats`: each listed hypothesis'
/// type `dsimp`ed (a `False` closes the goal), then the target (`True` or a reducibly-defeq
/// equation closes it). `none` once the goal is closed.
pub fn dsimp_goal(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    ctx: Context,
    simprocs: crate::simp::simproc::SimprocsArray,
    simplify_target: bool,
    fvar_ids_to_simp: LArray<FVarId>,
    stats: Stats,
) -> R<(Option<MVarId>, Stats)> {
    use crate::meta::basic::LocalDeclExt as _;
    use lean_types::init::meta_types::SimpConfigApi as _;
    use lean_types::lean::meta::tactic::simp::types::ContextApi as _;
    m.with_mvar_context(&mvar_id.clone(), |m| {
        crate::meta::tactic_util::exports::check_not_assigned(
            m,
            mvar_id.clone(),
            N_SIMP_TACTIC.get().clone(),
        )?;
        let mut mvar_id_new = mvar_id.clone();
        let mut stats = stats;
        for fvar_id in fvar_ids_to_simp.iter() {
            let decl = crate::meta::imports::fvar_id_get_decl(m, fvar_id.clone())?;
            let ty = m.instantiate_mvars(decl.type_().clone());
            let empty_stats =
                crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
                    .get()
                    .clone();
            let (type_new, stats2) =
                meta_dsimp(m, ty.clone(), ctx.clone(), simprocs.clone(), empty_stats)?;
            stats = stats2;
            if is_false(&type_new) {
                let goal_ty = mvar_type(m, &mvar_id_new)?;
                let pf = crate::meta::app_builder::mk_false_elim(
                    m,
                    goal_ty,
                    Expr::fvar(fvar_id.clone()),
                )?;
                crate::meta::imports::mvar_id_assign(m, mvar_id_new, pf)?;
                return Ok((None, stats));
            }
            if type_new != ty {
                mvar_id_new =
                    crate::meta::meta_tactic::replace::exports::replace_local_decl_def_eq(
                        m,
                        mvar_id_new,
                        fvar_id.clone(),
                        type_new,
                    )?;
            }
        }
        if simplify_target {
            let target = mvar_type(m, &mvar_id_new)?;
            let (target_new, stats2) = meta_dsimp(
                m,
                target.clone(),
                ctx.clone(),
                simprocs.clone(),
                stats.clone(),
            )?;
            stats = stats2;
            if is_true(&target_new) {
                crate::meta::imports::mvar_id_assign(
                    m,
                    mvar_id_new,
                    Expr::r#const(N_TRUE_INTRO.get().clone(), lean_types::List::nil()),
                )?;
                return Ok((None, stats));
            }
            if let Some((_, lhs, rhs)) = crate::data::util::recognizers::eq_q(
                &crate::data::vocab::expr::consume_mdata(&target_new),
            )
            .get()
            .map(|t| {
                (
                    t.fst().clone(),
                    t.snd().fst().clone(),
                    t.snd().snd().clone(),
                )
            }) {
                if m.with_reducible(|m| m.is_def_eq(lhs.clone(), rhs.clone()))? {
                    let pf = crate::meta::app_builder::mk_eq_refl(m, lhs)?;
                    crate::meta::imports::mvar_id_assign(m, mvar_id_new, pf)?;
                    return Ok((None, stats));
                }
            }
            if target != target_new {
                mvar_id_new = crate::meta::meta_tactic::replace::exports::replace_target_def_eq(
                    m,
                    mvar_id_new,
                    target_new,
                )?;
            }
        }
        if ctx.config().fail_if_unchanged() && mvar_id == mvar_id_new {
            return crate::meta::imports::throw_error_meta(m, m!("`dsimp` made no progress"));
        }
        Ok((Some(mvar_id_new), stats))
    })
}

/// The compiled entries (signatures as the IR has them).
pub mod exports {

    /// Runs the Lean action `x : SimpM α`.
    fn run_simp_action(m: &mut SimpM<'_>, x: &lean_obj::Obj) -> R<lean_obj::Obj> {
        lean_obj::closure::Closure::cast_ref(x)
            .call(m, Vec::new())
            .map_err(lean_types::lean::exception::Exception::from_obj)
    }
    /// `withSimpIndexConfig x`.
    #[lean_obj::lean_export("Lean.Meta.Simp.withSimpIndexConfig", erased = [0], monad = MetaSimpM, boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn with_simp_index_config_e(m: &mut SimpM<'_>, x: lean_obj::Obj) -> R<lean_obj::Obj> {
        super::with_simp_index_config(m, |m| run_simp_action(m, &x))
    }
    /// `withSimpMetaConfig x`.
    #[lean_obj::lean_export("Lean.Meta.Simp.withSimpMetaConfig", erased = [0], monad = MetaSimpM, boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn with_simp_meta_config_e(m: &mut SimpM<'_>, x: lean_obj::Obj) -> R<lean_obj::Obj> {
        super::with_simp_meta_config(m, |m| run_simp_action(m, &x))
    }
    /// `withFreshCache x`.
    #[lean_obj::lean_export("Lean.Meta.Simp.withFreshCache", erased = [0], monad = MetaSimpM, boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn with_fresh_cache_e(m: &mut SimpM<'_>, x: lean_obj::Obj) -> R<lean_obj::Obj> {
        super::with_fresh_cache(m, |m| run_simp_action(m, &x))
    }
    /// `withParent parent f`.
    #[lean_obj::lean_export("Lean.Meta.Simp.withParent", erased = [0], monad = MetaSimpM, boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn with_parent_e(m: &mut SimpM<'_>, parent: Expr, f: lean_obj::Obj) -> R<lean_obj::Obj> {
        super::with_parent(m, &parent, |m| run_simp_action(m, &f))
    }
    /// `withIncDischargeDepth x`: `dischargeDepth + 1` (UInt32, wrapping).
    #[lean_obj::lean_export("Lean.Meta.Simp.withIncDischargeDepth", erased = [0], monad = MetaSimpM, boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn with_inc_discharge_depth_e(m: &mut SimpM<'_>, x: lean_obj::Obj) -> R<lean_obj::Obj> {
        let ctx = crate::core::rt::core_m::copy_of(m.simp_ctx());
        let d = ctx.discharge_depth().wrapping_add(1);
        let ctx = ctx.with_discharge_depth(d);
        m.with_simp_ctx(&ctx, |m| run_simp_action(m, &x))
    }
    /// `withSimpTheorems s x`.
    #[lean_obj::lean_export("Lean.Meta.Simp.withSimpTheorems", erased = [0], monad = MetaSimpM, boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn with_simp_theorems_e(
        m: &mut SimpM<'_>,
        s: lean_obj::LArray<lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems>,
        x: lean_obj::Obj,
    ) -> R<lean_obj::Obj> {
        let ctx = crate::core::rt::core_m::copy_of(m.simp_ctx()).with_simp_theorems(s);
        m.with_simp_ctx(&ctx, |m| run_simp_action(m, &x))
    }
    /// `withInDSimp x`.
    #[lean_obj::lean_export("Lean.Meta.Simp.withInDSimp", erased = [0], monad = MetaSimpM, boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn with_in_dsimp_e(m: &mut SimpM<'_>, x: lean_obj::Obj) -> R<lean_obj::Obj> {
        let ctx = crate::core::rt::core_m::copy_of(m.simp_ctx()).with_in_d_simp(true);
        m.with_simp_ctx(&ctx, |m| run_simp_action(m, &x))
    }
    /// `withUserConfig f x`: the context's user options mapped by the Lean function `f`.
    #[lean_obj::lean_export("Lean.Meta.Simp.withUserConfig", erased = [0], monad = MetaSimpM, boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn with_user_config_e(
        m: &mut SimpM<'_>,
        f: lean_obj::Obj,
        x: lean_obj::Obj,
    ) -> R<lean_obj::Obj> {
        let ctx = crate::core::rt::core_m::copy_of(m.simp_ctx());
        let opts = lean_obj::closure::Closure::from_obj(f)
            .apply1(lean_obj::Value::into_obj(ctx.user_config().clone()));
        let ctx = ctx.with_user_config(
            <lean_types::lean::data::options::Options as lean_obj::Value>::from_obj(opts),
        );
        m.with_simp_ctx(&ctx, |m| run_simp_action(m, &x))
    }
    /// `withDischarger discharge? wellBehavedDischarge x`: in a fresh cache, the methods with
    /// the Lean discharger and its flag.
    #[lean_obj::lean_export("Lean.Meta.Simp.withDischarger", erased = [0], monad = MetaSimpM, boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn with_discharger_e(
        m: &mut SimpM<'_>,
        discharge_q: lean_obj::Obj,
        well_behaved_discharge: bool,
        x: lean_obj::Obj,
    ) -> R<lean_obj::Obj> {
        use lean_types::lean::meta::tactic::simp::types::MethodsApi as _;
        super::with_fresh_cache(m, |m| {
            let methods = m
                .methods()
                .clone()
                .with_discharge_q(discharge_q)
                .with_well_behaved_discharge(well_behaved_discharge);
            m.with_methods(&methods, |m| run_simp_action(m, &x))
        })
    }
    /// `getMethods`: the methods of the reader (`MethodsRef.toMethods`).
    #[lean_obj::lean_export("Lean.Meta.Simp.getMethods", monad = MetaSimpM, boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
    pub fn get_methods_e(
        m: &mut SimpM<'_>,
    ) -> R<lean_types::lean::meta::tactic::simp::types::Methods> {
        Ok(m.methods().clone())
    }
    /// `modifyDiag f`: with diagnostics enabled, the state's diagnostics mapped by the Lean
    /// function `f`.
    #[lean_obj::lean_export("Lean.Meta.Simp.modifyDiag", monad = MetaSimpM, boxed, red_arg(x0, x3 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn modify_diag_e(m: &mut SimpM<'_>, f: lean_obj::Obj) -> R<()> {
        use lean_types::lean::meta::tactic::simp::types::StateApi as _;
        if crate::simp::types::diag_enabled(m) {
            m.modify_simp_state(|s| {
                let d = s.diag().clone();
                let d =
                    lean_obj::closure::Closure::from_obj(f).apply1(lean_obj::Value::into_obj(d));
                s.with_diag(lean_obj::Value::from_obj(d))
            });
        }
        Ok(())
    }
    /// `getUserConfigOption opt` (with its `KVMap.Value` instance): the option's value in the
    /// context's user options, else in the options (`getOptions`, checked: it panics inside a
    /// computation recording its dependencies) with its default.
    #[lean_obj::lean_export("Lean.Meta.Simp.getUserConfigOption", erased = [0], monad = MetaSimpM, boxed, red_arg(x1, x2 borrowed, x4 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn get_user_config_option_e(
        m: &mut SimpM<'_>,
        inst: lean_types::lean::data::kv_map::Value<lean_obj::Obj>,
        opt: &lean_types::lean::data::options::Option<lean_obj::Obj>,
    ) -> R<lean_obj::Obj> {
        use lean_types::lean::data::options::OptionApi as _;
        let uc = m.simp_ctx().user_config().clone();
        if let Some(v) = crate::data::data::options::options_get_q(inst.clone(), &uc, opt.name())
            .get()
            .cloned()
        {
            return Ok(v);
        }
        let opts = crate::env::core_m_ops::checked_options(m.meta_m().inner().ctx());
        Ok(crate::data::data::options::option_get(inst, &opts, &opt))
    }
    /// `getUserConfig`: the context's user options.
    #[lean_obj::lean_export("Lean.Meta.Simp.getUserConfig", monad = MetaSimpM, boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn get_user_config_e(m: &mut SimpM<'_>) -> R<lean_types::lean::data::options::Options> {
        Ok(m.simp_ctx().user_config().clone())
    }

    #[lean_obj::lean_export("Lean.Meta.simpCore", boxed)]
    pub fn meta_simp_core(
        m: &mut MetaM<'_>,
        e: Expr,
        ctx: Context,
        simprocs: crate::simp::simproc::SimprocsArray,
        discharge_q: lean_types::Option<lean_obj::Obj>,
        s: lean_types::lean::meta::tactic::simp::types::State,
    ) -> R<lean_types::Prod<SimpResult, lean_types::lean::meta::tactic::simp::types::State>> {
        let (r, s) = super::meta_simp_core(m, e, ctx, simprocs, discharge_q, s)?;
        Ok(lean_types::Prod::new(r, s))
    }
    #[lean_obj::lean_export("Lean.Meta.simp", boxed)]
    pub fn meta_simp(
        m: &mut MetaM<'_>,
        e: Expr,
        ctx: Context,
        simprocs: crate::simp::simproc::SimprocsArray,
        discharge_q: lean_types::Option<lean_obj::Obj>,
        stats: &lean_types::lean::meta::tactic::simp::types::Stats,
    ) -> R<lean_types::Prod<SimpResult, lean_types::lean::meta::tactic::simp::types::Stats>> {
        let (r, s) = super::meta_simp(m, e, ctx, simprocs, discharge_q, stats)?;
        Ok(lean_types::Prod::new(r, s))
    }
    #[lean_obj::lean_export("Lean.Meta.dsimp", boxed)]
    pub fn meta_dsimp(
        m: &mut MetaM<'_>,
        e: Expr,
        ctx: Context,
        simprocs: crate::simp::simproc::SimprocsArray,
        stats: lean_types::lean::meta::tactic::simp::types::Stats,
    ) -> R<lean_types::Prod<Expr, lean_types::lean::meta::tactic::simp::types::Stats>> {
        let (r, s) = super::meta_dsimp(m, e, ctx, simprocs, stats)?;
        Ok(lean_types::Prod::new(r, s))
    }

    type SimprocsArray = crate::simp::simproc::SimprocsArray;
    type StatsT = lean_types::lean::meta::tactic::simp::types::Stats;
    type Discharge = lean_types::Option<lean_obj::Obj>;
    fn opt<T: lean_obj::Value>(o: Option<T>) -> lean_types::Option<T> {
        lean_types::Option::from_option(o)
    }
    #[lean_obj::lean_export("Lean.Meta.simpTargetCore", boxed)]
    pub fn simp_target_core(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        ctx: Context,
        simprocs: SimprocsArray,
        discharge_q: Discharge,
        may_close_goal: bool,
        stats: &StatsT,
    ) -> R<lean_types::Prod<lean_types::Option<MVarId>, StatsT>> {
        let (g, s) = super::simp_target_core(
            m,
            mvar_id,
            ctx,
            simprocs,
            discharge_q,
            may_close_goal,
            stats,
        )?;
        Ok(lean_types::Prod::new(opt(g), s))
    }
    #[lean_obj::lean_export("Lean.Meta.simpTarget", boxed)]
    pub fn simp_target(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        ctx: Context,
        simprocs: SimprocsArray,
        discharge_q: Discharge,
        may_close_goal: bool,
        stats: StatsT,
    ) -> R<lean_types::Prod<lean_types::Option<MVarId>, StatsT>> {
        let (g, s) = super::simp_target(
            m,
            mvar_id,
            ctx,
            simprocs,
            discharge_q,
            may_close_goal,
            stats,
        )?;
        Ok(lean_types::Prod::new(opt(g), s))
    }
    #[lean_obj::lean_export("Lean.Meta.simpStep", boxed)]
    pub fn meta_simp_step(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        proof: Expr,
        prop: Expr,
        ctx: Context,
        simprocs: SimprocsArray,
        discharge_q: Discharge,
        may_close_goal: bool,
        stats: &StatsT,
    ) -> R<lean_types::Prod<lean_types::Option<lean_types::Prod<Expr, Expr>>, StatsT>> {
        let (r, s) = super::meta_simp_step(
            m,
            mvar_id,
            proof,
            prop,
            ctx,
            simprocs,
            discharge_q,
            may_close_goal,
            stats,
        )?;
        Ok(lean_types::Prod::new(
            opt(r.map(|(a, b)| lean_types::Prod::new(a, b))),
            s,
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.simpLocalDecl", boxed)]
    pub fn simp_local_decl(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
        ctx: Context,
        simprocs: SimprocsArray,
        discharge_q: Discharge,
        may_close_goal: bool,
        stats: StatsT,
    ) -> R<lean_types::Prod<lean_types::Option<lean_types::Prod<FVarId, MVarId>>, StatsT>> {
        let (r, s) = super::simp_local_decl(
            m,
            mvar_id,
            fvar_id,
            ctx,
            simprocs,
            discharge_q,
            may_close_goal,
            stats,
        )?;
        Ok(lean_types::Prod::new(
            opt(r.map(|(a, b)| lean_types::Prod::new(a, b))),
            s,
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.simpGoal", boxed)]
    pub fn simp_goal(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        ctx: Context,
        simprocs: SimprocsArray,
        discharge_q: Discharge,
        simplify_target: bool,
        fvar_ids_to_simp: LArray<FVarId>,
        stats: StatsT,
    ) -> R<lean_types::Prod<lean_types::Option<lean_types::Prod<LArray<FVarId>, MVarId>>, StatsT>>
    {
        let (r, s) = super::simp_goal(
            m,
            mvar_id,
            ctx,
            simprocs,
            discharge_q,
            simplify_target,
            fvar_ids_to_simp,
            stats,
        )?;
        Ok(lean_types::Prod::new(
            opt(r.map(|(a, b)| lean_types::Prod::new(a, b))),
            s,
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.simpTargetStar", boxed)]
    pub fn simp_target_star(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        ctx: Context,
        simprocs: SimprocsArray,
        discharge_q: Discharge,
        stats: StatsT,
    ) -> R<lean_types::Prod<lean_types::lean::meta::tactic::util::TacticResultCNM, StatsT>> {
        let (r, s) = super::simp_target_star(m, mvar_id, ctx, simprocs, discharge_q, stats)?;
        Ok(lean_types::Prod::new(r, s))
    }
    #[lean_obj::lean_export("Lean.Meta.dsimpGoal", boxed)]
    pub fn dsimp_goal(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        ctx: Context,
        simprocs: SimprocsArray,
        simplify_target: bool,
        fvar_ids_to_simp: LArray<FVarId>,
        stats: StatsT,
    ) -> R<lean_types::Prod<lean_types::Option<MVarId>, StatsT>> {
        let (g, s) = super::dsimp_goal(
            m,
            mvar_id,
            ctx,
            simprocs,
            simplify_target,
            fvar_ids_to_simp,
            stats,
        )?;
        Ok(lean_types::Prod::new(opt(g), s))
    }

    #[lean_obj::lean_export("Lean.Meta.Simp.withCatchingRuntimeEx", erased = [0], monad = MetaSimpM, boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn with_catching_runtime_ex(m: &mut SimpM<'_>, x: lean_obj::Obj) -> R<lean_obj::Obj> {
        super::with_catching_runtime_ex(m, |m| {
            lean_obj::closure::Closure::cast_ref(&x)
                .call(m, vec![])
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Simp.Main.0.Lean.Meta.Simp.recordSimpUses",
        boxed
    )]
    pub fn record_simp_uses(
        m: &mut MetaM<'_>,
        s: &lean_types::lean::meta::tactic::simp::types::State,
    ) -> R<()> {
        super::record_simp_uses(m, s)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.mainCore", boxed)]
    pub fn main_core(
        m: &mut MetaM<'_>,
        e: Expr,
        ctx: Context,
        s: lean_types::lean::meta::tactic::simp::types::State,
        methods: lean_types::lean::meta::tactic::simp::types::Methods,
    ) -> R<lean_types::Prod<SimpResult, lean_types::lean::meta::tactic::simp::types::State>> {
        let (r, s) = super::main_core(m, e, ctx, s, methods)?;
        Ok(lean_types::Prod::new(r, s))
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.main", boxed)]
    pub fn main(
        m: &mut MetaM<'_>,
        e: Expr,
        ctx: Context,
        stats: lean_types::lean::meta::tactic::simp::types::Stats,
        methods: lean_types::lean::meta::tactic::simp::types::Methods,
    ) -> R<lean_types::Prod<SimpResult, lean_types::lean::meta::tactic::simp::types::Stats>> {
        let (r, s) = super::main(m, e, ctx, stats, methods)?;
        Ok(lean_types::Prod::new(r, s))
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.dsimpMainCore", boxed)]
    pub fn dsimp_main_core(
        m: &mut MetaM<'_>,
        e: Expr,
        ctx: Context,
        s: lean_types::lean::meta::tactic::simp::types::State,
        methods: lean_types::lean::meta::tactic::simp::types::Methods,
    ) -> R<lean_types::Prod<Expr, lean_types::lean::meta::tactic::simp::types::State>> {
        let (r, s) = super::dsimp_main_core(m, e, ctx, s, methods)?;
        Ok(lean_types::Prod::new(r, s))
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.dsimpMain", boxed)]
    pub fn dsimp_main(
        m: &mut MetaM<'_>,
        e: Expr,
        ctx: Context,
        stats: lean_types::lean::meta::tactic::simp::types::Stats,
        methods: lean_types::lean::meta::tactic::simp::types::Methods,
    ) -> R<lean_types::Prod<Expr, lean_types::lean::meta::tactic::simp::types::Stats>> {
        let (r, s) = super::dsimp_main(m, e, ctx, stats, methods)?;
        Ok(lean_types::Prod::new(r, s))
    }

    fn opt_pair(o: Option<(Expr, Expr)>) -> lean_types::Option<lean_types::Prod<Expr, Expr>> {
        lean_types::Option::from_option(o.map(|(a, b)| lean_types::Prod::new(a, b)))
    }
    fn opt_pair_fm(
        o: Option<(FVarId, MVarId)>,
    ) -> lean_types::Option<lean_types::Prod<FVarId, MVarId>> {
        lean_types::Option::from_option(o.map(|(a, b)| lean_types::Prod::new(a, b)))
    }
    #[lean_obj::lean_export("Lean.Meta.applySimpResultToTarget", boxed)]
    pub fn apply_simp_result_to_target(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        target: &Expr,
        r: SimpResult,
    ) -> R<MVarId> {
        super::apply_simp_result_to_target(m, mvar_id, target, &r)
    }
    #[lean_obj::lean_export("Lean.Meta.applySimpResult", boxed)]
    pub fn apply_simp_result(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        val: Expr,
        ty: Expr,
        r: SimpResult,
        may_close_goal: bool,
    ) -> R<lean_types::Option<lean_types::Prod<Expr, Expr>>> {
        Ok(opt_pair(super::apply_simp_result(
            m,
            &mvar_id,
            val,
            ty,
            &r,
            may_close_goal,
        )?))
    }
    #[lean_obj::lean_export("Lean.Meta.applySimpResultToFVarId", boxed)]
    pub fn apply_simp_result_to_fvar_id(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
        r: SimpResult,
        may_close_goal: bool,
    ) -> R<lean_types::Option<lean_types::Prod<Expr, Expr>>> {
        Ok(opt_pair(super::apply_simp_result_to_fvar_id(
            m,
            &mvar_id,
            &fvar_id,
            &r,
            may_close_goal,
        )?))
    }
    #[lean_obj::lean_export("Lean.Meta.applySimpResultToLocalDeclCore", boxed)]
    pub fn apply_simp_result_to_local_decl_core(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
        r: lean_types::Option<lean_types::Prod<Expr, Expr>>,
    ) -> R<lean_types::Option<lean_types::Prod<FVarId, MVarId>>> {
        use lean_types::ProdApi as _;
        let r = r.get().map(|p| (p.fst().clone(), p.snd().clone()));
        Ok(opt_pair_fm(super::apply_simp_result_to_local_decl_core(
            m, mvar_id, fvar_id, r,
        )?))
    }
    #[lean_obj::lean_export("Lean.Meta.applySimpResultToLocalDecl", boxed)]
    pub fn apply_simp_result_to_local_decl(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
        r: SimpResult,
        may_close_goal: bool,
    ) -> R<lean_types::Option<lean_types::Prod<FVarId, MVarId>>> {
        Ok(opt_pair_fm(super::apply_simp_result_to_local_decl(
            m,
            mvar_id,
            fvar_id,
            &r,
            may_close_goal,
        )?))
    }

    // The helpers' own entries (the module's sweep).

    #[lean_obj::lean_export("Lean.Meta.Simp.throwCongrHypothesisFailed", erased = [0], boxed, red_arg(void), red_arg_boxed)]
    pub fn throw_congr_hypothesis_failed_obj(_m: &mut MetaM<'_>) -> R<lean_obj::Obj> {
        super::throw_congr_hypothesis_failed()
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Simp.Main.0.Lean.Meta.Simp.unfoldDefinitionAny?",
        boxed
    )]
    pub fn unfold_definition_any_q_e(m: &mut MetaM<'_>, e: Expr) -> R<lean_types::Option<Expr>> {
        Ok(lean_types::Option::from_option(
            super::unfold_definition_any_q(m, &e)?,
        ))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.Main.0.Lean.Meta.Simp.reduceProjFn?", monad = MetaSimpM, boxed)]
    pub fn reduce_proj_fn_q_e(m: &mut SimpM<'_>, e: Expr) -> R<lean_types::Option<Expr>> {
        Ok(lean_types::Option::from_option(super::reduce_proj_fn_q(
            m, &e,
        )?))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.Main.0.Lean.Meta.Simp.unfold?", monad = MetaSimpM, boxed)]
    pub fn unfold_q_e(m: &mut SimpM<'_>, e: Expr) -> R<lean_types::Option<Expr>> {
        Ok(lean_types::Option::from_option(super::unfold_q(m, &e)?))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.Main.0.Lean.Meta.Simp.reduceStep", monad = MetaSimpM, boxed)]
    pub fn reduce_step_e(m: &mut SimpM<'_>, e: Expr) -> R<Expr> {
        super::reduce_step(m, e)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.Main.0.Lean.Meta.Simp.reduce", monad = MetaSimpM, owned_slots = [5], boxed)]
    pub fn reduce_e(m: &mut SimpM<'_>, e: Expr) -> R<Expr> {
        super::reduce(m, e)
    }
    /// `withNewLemmas xs f` (`f` a `SimpM α`).
    #[lean_obj::lean_export("Lean.Meta.Simp.withNewLemmas", erased = [0], monad = MetaSimpM, boxed, red_arg(x1 borrowed, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn with_new_lemmas_obj(
        m: &mut SimpM<'_>,
        xs: &lean_obj::LArray<Expr>,
        f: lean_obj::Obj,
    ) -> R<lean_obj::Obj> {
        let xs: Vec<Expr> = xs.iter().cloned().collect();
        let c = lean_obj::closure::Closure::from_obj(f);
        super::with_new_lemmas(m, &xs, |m| {
            c.call(m, vec![])
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.Main.0.Lean.Meta.Simp.simpLoop.visitPost", monad = MetaSimpM, boxed)]
    pub fn visit_post_e(m: &mut SimpM<'_>, e: Expr, cfg: &SimpConfig, r: SimpResult) -> Res {
        super::visit_post(m, &e, cfg, r)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.Main.0.Lean.Meta.Simp.simpLoop.visitPostContinue", monad = MetaSimpM, boxed)]
    pub fn visit_post_continue_e(
        m: &mut SimpM<'_>,
        e: Expr,
        cfg: &SimpConfig,
        r: SimpResult,
    ) -> Res {
        super::visit_post_continue(m, &e, cfg, r)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.Main.0.Lean.Meta.Simp.simpLoop.visitPreContinue", monad = MetaSimpM, boxed)]
    pub fn visit_pre_continue_e(
        m: &mut SimpM<'_>,
        e: Expr,
        cfg: &SimpConfig,
        r: SimpResult,
    ) -> Res {
        super::visit_pre_continue(m, &e, cfg, r)
    }
    use super::*;
    type Res = R<SimpResult>;

    #[lean_obj::lean_export("Lean.Meta.Simp.simpImpl", symbol = "lean_simp", monad = MetaSimpM, owned_slots = [0, 1, 2, 3, 4, 5, 6], boxed)]
    pub fn simp_impl(m: &mut SimpM<'_>, e: Expr) -> Res {
        super::simp_impl(m, e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.simpProj", monad = MetaSimpM, boxed)]
    pub fn simp_proj(m: &mut SimpM<'_>, e: Expr) -> Res {
        super::simp_proj(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.simpLambda", monad = MetaSimpM, boxed)]
    pub fn simp_lambda(m: &mut SimpM<'_>, e: Expr) -> Res {
        super::simp_lambda(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.simpArrow", monad = MetaSimpM, boxed)]
    pub fn simp_arrow(m: &mut SimpM<'_>, e: Expr) -> Res {
        super::simp_arrow(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.simpForall", monad = MetaSimpM, boxed)]
    pub fn simp_forall(m: &mut SimpM<'_>, e: Expr) -> Res {
        super::simp_forall(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.simpLet", monad = MetaSimpM, boxed)]
    pub fn simp_let(m: &mut SimpM<'_>, e: Expr) -> Res {
        super::simp_let(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.simpConst", monad = MetaSimpM, boxed)]
    pub fn simp_const(m: &mut SimpM<'_>, e: Expr) -> Res {
        super::simp_const(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.simpStep", monad = MetaSimpM, boxed)]
    pub fn simp_step(m: &mut SimpM<'_>, e: Expr) -> Res {
        super::simp_step(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.simpApp", monad = MetaSimpM, boxed)]
    pub fn simp_app(m: &mut SimpM<'_>, e: Expr) -> Res {
        super::simp_app(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.congr", monad = MetaSimpM, boxed)]
    pub fn congr(m: &mut SimpM<'_>, e: Expr) -> Res {
        super::congr(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.congrDefault", monad = MetaSimpM, boxed)]
    pub fn congr_default(m: &mut SimpM<'_>, e: Expr) -> Res {
        super::congr_default(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.visitFn", monad = MetaSimpM, boxed)]
    pub fn visit_fn(m: &mut SimpM<'_>, e: Expr) -> Res {
        super::visit_fn(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.cacheResult", monad = MetaSimpM, boxed, red_arg(x0, x1 borrowed, x2, x5 borrowed, void), red_arg_boxed)]
    pub fn cache_result(m: &mut SimpM<'_>, e: Expr, cfg: &SimpConfig, r: SimpResult) -> Res {
        super::cache_result(m, &e, cfg, r)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.simpLoop", monad = MetaSimpM, boxed)]
    pub fn simp_loop(m: &mut SimpM<'_>, e: Expr) -> Res {
        super::simp_loop(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.processCongrHypothesis", monad = MetaSimpM, boxed)]
    pub fn process_congr_hypothesis(m: &mut SimpM<'_>, h: Expr, h_type: Expr) -> R<bool> {
        super::process_congr_hypothesis(m, &h, h_type)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.trySimpCongrTheorem?", monad = MetaSimpM, boxed)]
    pub fn try_simp_congr_theorem_q(
        m: &mut SimpM<'_>,
        c: lean_types::lean::meta::tactic::simp::simp_congr_theorems::SimpCongrTheorem,
        e: Expr,
    ) -> R<lean_types::Option<SimpResult>> {
        Ok(lean_types::Option::from_option(
            super::try_simp_congr_theorem_q(m, &c, &e)?,
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.isOfNatNatLit", boxed)]
    pub fn is_of_nat_nat_lit(e: &Expr) -> bool {
        super::is_of_nat_nat_lit(e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.isOfScientificLit", boxed)]
    pub fn is_of_scientific_lit(e: &Expr) -> bool {
        super::is_of_scientific_lit(e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.isCharLit", boxed)]
    pub fn is_char_lit(e: &Expr) -> bool {
        super::is_char_lit(e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.foldRawNatLit", monad = MetaSimpM, boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn fold_raw_nat_lit(m: &mut SimpM<'_>, e: Expr) -> R<Expr> {
        Ok(super::fold_raw_nat_lit(m, e))
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj};
    lean_obj::import! {
        pap fn p_l_lean_meta_simp_dsimp_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Simp_dsimp___boxed" / 9;
        pap fn p_l_lean_meta_simp_instmonadsimpsimpm_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Simp_instMonadSimpSimpM___lam__0___boxed" / 9;
        pap fn p_l_lean_meta_simp_withnewlemmas_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Simp_withNewLemmas___boxed" / 11;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Simp.instMonadSimpSimpM", module = "Lean.Meta.Tactic.Simp.Main")] pub c_l_lean_meta_simp_instmonadsimpsimpm "Lean.Meta.Simp.instMonadSimpSimpM" = {
        let v1069_x_1 = obj(p_l_lean_meta_simp_instmonadsimpsimpm_lam_0_boxed_0());
        let v1069_x_2 = obj(p_l_lean_meta_simp_dsimp_boxed_0());
        let v1069_x_3 = obj(p_l_lean_meta_simp_withnewlemmas_boxed_0());
        ctor(0, [v1069_x_3.clone(), v1069_x_2.clone(), v1069_x_1.clone()], 0).finish()
    } }
}
