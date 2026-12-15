//! TermElabM and MetaM plumbing the ports share. A TermElabM continuation of a MetaM telescope or
//! local declaration runs under the Meta context the telescope built: Lean's telescopes only extend
//! the local context and local instances (`withReader`) and do nothing after their continuation, so
//! running the compiled telescope with a continuation that returns its context, then running the
//! TermElabM continuation under that context, is the `MonadControlT` lifting Lean does.

use crate::util::*;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::expr::{Expr, FVarId};
use lean_types::lean::local_context::{LocalContext, LocalDecl};
use lean_types::lean::meta::basic::{Context as MetaContext, ContextApi as _, StateApi as _};
use lean_types::lean::metavar_context::{LocalInstance, LocalInstanceApi};
use lean_types::monad::{MetaFamily, MetaM, TermM};
use lean_types::prelude::*;
use lean_types::{Option as LOption, Prod, ProdApi};

/// `withReader (fun ctx => ...)` at the Meta layer of a `TermElabM` computation: `f` with the Meta
/// context `ctx`.
pub(crate) fn with_meta_ctx<T>(
    m: &mut TermM<'_>,
    ctx: &MetaContext,
    f: impl FnOnce(&mut TermM<'_>) -> T,
) -> T {
    m.with_inner(|meta| meta.rebind(ctx), |m| f(m))
}

/// `withLCtx lctx localInsts x` in `TermElabM`.
pub(crate) fn with_lctx<T>(
    m: &mut TermM<'_>,
    lctx: LocalContext,
    local_insts: LArray<LocalInstance>,
    f: impl FnOnce(&mut TermM<'_>) -> T,
) -> T {
    let ctx = m
        .inner()
        .ctx()
        .clone()
        .with_lctx(lctx)
        .with_local_instances(local_insts);
    with_meta_ctx(m, &ctx, f)
}

/// The Meta context, free variables and body a compiled telescope gives its continuation: `run`
/// calls the telescope with the continuation closure it is given.
fn telescope_ctx(
    m: &mut MetaM<'_>,
    run: impl FnOnce(&mut MetaM<'_>, Obj) -> R<Obj>,
) -> R<(MetaContext, LArray<Expr>, Expr)> {
    let (k, _scope_k) = slean_elab::scoped::scoped_monadic_fn::<MetaFamily>(2, |mm, args| {
        let mut it = args.into_iter();
        let xs = it.next().expect("a telescope's free variables");
        let body = it.next().expect("a telescope's body");
        let r = Prod::new(
            mm.ctx().clone(),
            Prod::new(LArray::<Expr>::from_obj(xs), Expr::from_obj(body)),
        );
        Ok(r.into_obj())
    });
    let r = run(m, k.into_obj())?;
    let p = Prod::<MetaContext, Prod<LArray<Expr>, Expr>>::from_obj(r);
    Ok((
        p.fst().clone(),
        p.snd().fst().clone(),
        p.snd().snd().clone(),
    ))
}

/// `forallTelescopeReducing type k cleanupAnnotations whnfType`'s context, variables and body.
pub(crate) fn forall_telescope_reducing_ctx(
    m: &mut MetaM<'_>,
    ty: Expr,
    cleanup: bool,
    whnf_type: bool,
) -> R<(MetaContext, LArray<Expr>, Expr)> {
    telescope_ctx(m, |m, k| {
        slean_meta::scoped::exports::forall_telescope_reducing_imp(m, ty, k, cleanup, whnf_type)
    })
}

/// `forallTelescope type k cleanupAnnotations`'s context, variables and body.
pub(crate) fn forall_telescope_ctx(
    m: &mut MetaM<'_>,
    ty: Expr,
    cleanup: bool,
) -> R<(MetaContext, LArray<Expr>, Expr)> {
    telescope_ctx(m, |m, k| {
        slean_meta::scoped::exports::forall_telescope_imp(m, ty, k, cleanup, false)
    })
}

/// `forallBoundedTelescope type maxFVars? k cleanupAnnotations whnfType`'s context, variables
/// and body.
pub(crate) fn forall_bounded_telescope_ctx(
    m: &mut MetaM<'_>,
    ty: Expr,
    max_fvars: Option<usize>,
    cleanup: bool,
    whnf_type: bool,
) -> R<(MetaContext, LArray<Expr>, Expr)> {
    let max = match max_fvars {
        Some(n) => LOption::some(nat(n)),
        None => LOption::none(),
    };
    telescope_ctx(m, |m, k| {
        slean_meta::scoped::exports::forall_bounded_telescope_imp(m, ty, max, k, cleanup, whnf_type)
    })
}

/// `forallTelescopeReducing type fun xs _ => ...`'s local context and variables (for a
/// continuation that only reads them).
pub(crate) fn forall_telescope_reducing_fvars(
    m: &mut MetaM<'_>,
    ty: Expr,
) -> R<(LocalContext, LArray<Expr>)> {
    let (ctx, xs, _) = forall_telescope_reducing_ctx(m, ty, false, false)?;
    Ok((ctx.lctx().clone(), xs))
}

/// The local declaration of the free variable `x` in `lctx` (`getFVarLocalDecl x` there).
pub(crate) fn get_fvar_local_decl_in(lctx: &LocalContext, x: &Expr) -> LocalDecl {
    let fvar_id = slean_data::vocab::expr::fvar_id_bang(x);
    slean_data::vocab::local_context::find_q(lctx.clone(), fvar_id)
        .get()
        .cloned()
        .expect("a telescope's free variable is in its local context")
}

/// `x.fvarId!.getDecl` in a monad with a local context (Lean's "unknown free variable" error when
/// it is not there).
pub(crate) fn get_fvar_local_decl(m: &mut MetaM<'_>, x: &Expr) -> R<LocalDecl> {
    let fvar_id = slean_data::vocab::expr::fvar_id_bang(x);
    get_local_decl(m, fvar_id)
}

/// `fvarId.getDecl`.
pub(crate) fn get_local_decl(m: &mut MetaM<'_>, fvar_id: FVarId) -> R<LocalDecl> {
    slean_meta::meta_basic::exports::fvar_id_get_decl(m, fvar_id)
}

/// `withNewFVar fvar fvarType k` (`Lean/Meta/Basic.lean`): `k` with the variable registered as a
/// local instance when its type is a class (and it is not an implementation detail).
fn with_new_fvar<T>(
    m: &mut TermM<'_>,
    fvar: Expr,
    fvar_type: Expr,
    k: impl FnOnce(&mut TermM<'_>, Expr) -> R<T>,
) -> R<T> {
    let c = slean_meta::basic_misc::exports::is_class_q(m.inner_mut(), fvar_type)?;
    let Some(c) = c.get().cloned() else {
        return k(m, fvar);
    };
    let decl = get_fvar_local_decl(m.inner_mut(), &fvar)?;
    if slean_data::vocab::local_context::is_implementation_detail(&decl) {
        return k(m, fvar);
    }
    let ctx = m.inner().ctx().clone();
    let insts = ctx
        .local_instances()
        .clone()
        .push(LocalInstance::mk(c, fvar.clone()));
    let ctx = ctx.with_local_instances(insts);
    with_meta_ctx(m, &ctx, |m| k(m, fvar))
}

/// `withLocalDecl n bi type k kind` in `TermElabM`.
pub(crate) fn with_local_decl<T>(
    m: &mut TermM<'_>,
    n: Name,
    bi: u8,
    ty: Expr,
    kind: u8,
    k: impl FnOnce(&mut TermM<'_>, Expr) -> R<T>,
) -> R<T> {
    let fvar_id = lean_calls::lean::elab::binders::mk_fresh_fvar_id_at_elab_fun_binder_views(m)?;
    let ctx = m.inner().ctx().clone();
    let lctx = slean_data::vocab::local_context::mk_local_decl(
        ctx.lctx().clone(),
        fvar_id.clone(),
        n,
        ty.clone(),
        lean_types::lean::expr::BinderInfo::from_repr(bi),
        lean_types::lean::local_context::LocalDeclKind::from_repr(kind),
    );
    let fvar = slean_data::vocab::expr::mk_fvar(fvar_id);
    let ctx = ctx.with_lctx(lctx);
    with_meta_ctx(m, &ctx, |m| with_new_fvar(m, fvar, ty, k))
}

/// `withLetDecl n type val k nondep kind` in `TermElabM`.
pub(crate) fn with_let_decl<T>(
    m: &mut TermM<'_>,
    n: Name,
    ty: Expr,
    val: Expr,
    nondep: bool,
    kind: u8,
    k: impl FnOnce(&mut TermM<'_>, Expr) -> R<T>,
) -> R<T> {
    let fvar_id = lean_calls::lean::elab::binders::mk_fresh_fvar_id_at_elab_fun_binder_views(m)?;
    let ctx = m.inner().ctx().clone();
    let lctx = slean_data::vocab::local_context::mk_let_decl(
        ctx.lctx().clone(),
        fvar_id.clone(),
        n,
        ty.clone(),
        val,
        nondep,
        lean_types::lean::local_context::LocalDeclKind::from_repr(kind),
    );
    let fvar = slean_data::vocab::expr::mk_fvar(fvar_id);
    let ctx = ctx.with_lctx(lctx);
    with_meta_ctx(m, &ctx, |m| with_new_fvar(m, fvar, ty, k))
}

/// `instantiateMVars e` at `MetaM` (`instantiateMVarsCore` on the metavariable context, which is
/// updated with the delayed assignments it resolved).
pub(crate) fn instantiate_mvars(m: &mut MetaM<'_>, e: Expr) -> Expr {
    use lean_types::expr_data::ExprDataApi;
    if !e.has_expr_mvar() && !e.has_level_mvar() {
        return e;
    }
    let mctx = m.with_state(|s| s.mctx().clone());
    let p = slean_data::vocab::metavar_context::instantiate::instantiate_mvars_core(mctx, e);
    let (r, mctx) = (p.fst().clone(), p.snd().clone());
    drop(p);
    m.state().update(|s| s.with_mctx(mctx));
    r
}

/// `instantiateMVars e` at `TermElabM`.
pub(crate) fn term_instantiate_mvars(m: &mut TermM<'_>, e: Expr) -> R<Expr> {
    Ok(instantiate_mvars(m.inner_mut(), e))
}

static_names! {
    BY_TACTIC = "Lean.Parser.Term.byTactic";
}

/// `liftMacroM <| expandMacros stx` in `TermElabM` (with `expandMacros`' default filter, which
/// stops at `by` blocks).
pub(crate) fn expand_macros(m: &mut TermM<'_>, stx: Syntax) -> R<Syntax> {
    let (p, _scope_p) = slean_elab::scoped::scoped_fn(1, |args| {
        let k = Name::from_obj(args.into_iter().next().expect("a node kind"));
        Obj::boxed(!name_eq(&k, BY_TACTIC.get()) as usize)
    });
    let p = p.into_obj();
    let (action, _scope_action) = slean_elab::scoped::scoped_fn(2, move |args| {
        let mut it = args.into_iter();
        let ctx = lean_types::init::prelude::Context::from_obj(it.next().expect("macro context"));
        let st = lean_types::init::prelude::State::from_obj(it.next().expect("macro state"));
        slean_init::core_data::init::meta::defs::expand_macros(stx.clone(), p.clone(), ctx, st)
            .into_obj()
    });
    let r = slean_elab::util::lift_macro_m(m, &action.into_obj())?;
    Ok(Syntax::from_obj(r))
}

/// The Meta context and variable a compiled one-variable binder (`withLocalDeclImp`,
/// `withAuxDeclImp`, `withLetDeclImp`; `run`, given its continuation) gives its continuation.
fn binder_ctx(
    m: &mut MetaM<'_>,
    run: impl FnOnce(&mut MetaM<'_>, Obj) -> R<Obj>,
) -> R<(MetaContext, Expr)> {
    let (k, _scope_k) = slean_elab::scoped::scoped_monadic_fn::<MetaFamily>(1, |mm, args| {
        let x = args.into_iter().next().expect("the binder's variable");
        Ok(Prod::new(mm.ctx().clone(), Expr::from_obj(x)).into_obj())
    });
    let r = run(m, k.into_obj())?;
    let p = Prod::<MetaContext, Expr>::from_obj(r);
    Ok((p.fst().clone(), p.snd().clone()))
}

/// `withLocalDecl n bi type k kind`'s context and variable (MetaM).
pub(crate) fn local_decl_ctx(
    m: &mut MetaM<'_>,
    n: Name,
    bi: u8,
    ty: Expr,
    kind: u8,
) -> R<(MetaContext, Expr)> {
    binder_ctx(m, |m, k| {
        slean_meta::scoped::exports::with_local_decl_imp(
            m,
            n,
            lean_types::lean::expr::BinderInfo::from_repr(bi),
            ty,
            k,
            lean_types::lean::local_context::LocalDeclKind::from_repr(kind),
        )
    })
}

/// `withAuxDecl shortDeclName type declName k`'s context and variable (MetaM).
pub(crate) fn aux_decl_ctx(
    m: &mut MetaM<'_>,
    short_decl_name: Name,
    ty: Expr,
    decl_name: Name,
) -> R<(MetaContext, Expr)> {
    binder_ctx(m, |m, k| {
        slean_meta::scoped::exports::with_aux_decl_imp(m, short_decl_name, ty, decl_name, k)
    })
}

/// `withLetDecl n type val k nondep kind`'s context and variable (MetaM).
pub(crate) fn let_decl_ctx(
    m: &mut MetaM<'_>,
    n: Name,
    ty: Expr,
    val: Expr,
    nondep: bool,
    kind: u8,
) -> R<(MetaContext, Expr)> {
    binder_ctx(m, |m, k| {
        slean_meta::scoped::exports::with_let_decl_imp(
            m,
            n,
            ty,
            val,
            k,
            nondep,
            lean_types::lean::local_context::LocalDeclKind::from_repr(kind),
        )
    })
}

/// `forallTelescopeCompatible type₁ type₂ numParams k`'s context, variables and both bodies.
pub(crate) fn forall_telescope_compatible_ctx(
    m: &mut MetaM<'_>,
    type1: Expr,
    type2: Expr,
    num_params: usize,
) -> R<(MetaContext, LArray<Expr>, Expr, Expr)> {
    let (k, _scope_k) = slean_elab::scoped::scoped_monadic_fn::<MetaFamily>(3, |mm, args| {
        let mut it = args.into_iter();
        let xs = LArray::<Expr>::from_obj(it.next().expect("the variables"));
        let t1 = Expr::from_obj(it.next().expect("the first body"));
        let t2 = Expr::from_obj(it.next().expect("the second body"));
        Ok(Prod::new(mm.ctx().clone(), Prod::new(xs, Prod::new(t1, t2))).into_obj())
    });
    let r = slean_elab::decl_util::forall_telescope_compatible_aux(
        m,
        k.into_obj(),
        &nat(num_params),
        type1,
        type2,
        LArray::new(),
    )?;
    let p = Prod::<MetaContext, Prod<LArray<Expr>, Prod<Expr, Expr>>>::from_obj(r);
    Ok((
        p.fst().clone(),
        p.snd().fst().clone(),
        p.snd().snd().fst().clone(),
        p.snd().snd().snd().clone(),
    ))
}

/// `instantiateLevelMVars l` at `MetaM` (the metavariable context is replaced by the one
/// `instantiateLevelMVarsImp` returns).
pub(crate) fn instantiate_level_mvars(
    m: &mut MetaM<'_>,
    l: lean_types::lean::level::Level,
) -> lean_types::lean::level::Level {
    let mctx = m.with_state(|s| s.mctx().clone());
    let p = lean_calls::lean::metavar_context::instantiate_level_m_vars_imp(mctx, l);
    let (mctx, r) = (p.fst().clone(), p.snd().clone());
    drop(p);
    m.state().update(|s| s.with_mctx(mctx));
    r
}

/// `assignLevelMVar mvarId val` at `MetaM`.
pub(crate) fn assign_level_mvar(
    m: &mut MetaM<'_>,
    mvar_id: lean_types::lean::level::LevelMVarId,
    val: lean_types::lean::level::Level,
) {
    m.state().update(|s| {
        let mctx = slean_data::vocab::metavar_context::assign_level_mvar_exp(
            s.mctx().clone(),
            mvar_id,
            val,
        );
        s.with_mctx(mctx)
    });
}

/// `modifyEnv f` in `MetaM` (and above): the Core and Meta caches reset, as `MonadEnv MetaM` does.
pub(crate) fn meta_modify_env(
    m: &mut MetaM<'_>,
    f: impl FnOnce(
        lean_types::lean::environment::LeanEnvironment,
    ) -> lean_types::lean::environment::LeanEnvironment,
) {
    use slean_core::rt::CoreOps as _;
    m.inner_mut().modify_env(f);
    let cache = slean_meta::lean_globals::lean::meta::basic::INST_INHABITED_CACHE_DEFAULT
        .get()
        .clone();
    m.state().update(|s| s.with_cache(cache));
}

/// `withRef ref x` in `TermElabM` (`ref` replaces the reference when it has a position).
pub(crate) fn with_ref<T>(
    m: &mut TermM<'_>,
    r: &Syntax,
    x: impl FnOnce(&mut TermM<'_>) -> R<T>,
) -> R<T> {
    use slean_core::rt::CoreOps;
    let core = m.inner().inner();
    let r = replace_ref(r, &core.ref_());
    let ctx = core.ctx().clone();
    let ctx = lean_types::lean::core_m::ContextApi::with_ref(ctx, r);
    m.with_inner(|meta| meta.map_inner(|c| c.rebind(&ctx)), |m| x(m))
}

/// `withoutExporting (when := when) x` in `TermElabM` (the compiled `withExporting`, which resets
/// the caches when it changes the environment's exporting flag).
pub(crate) fn without_exporting_when<T: Value>(
    m: &mut TermM<'_>,
    when: bool,
    x: impl Fn(&mut TermM<'_>) -> R<T> + 'static,
) -> R<T> {
    if !when {
        return x(m);
    }
    with_exporting(m, false, x)
}

/// `withExporting (isExporting := isExporting) x` in `TermElabM` (slean-elab's).
pub(crate) fn with_exporting<T: Value>(
    m: &mut TermM<'_>,
    is_exporting: bool,
    x: impl Fn(&mut TermM<'_>) -> R<T> + 'static,
) -> R<T> {
    slean_elab::mutual_def::with_exporting_term(m, is_exporting, |m| x(m))
}

/// `withOptions f x` in `TermElabM` (`MonadWithOptions CoreM` lifted: the options, their flags and
/// `maxRecDepth`, the kernel's diagnostics switched to match; or the violation report when the
/// core context records its dependencies).
pub(crate) fn with_options<T>(
    m: &mut TermM<'_>,
    f: impl FnOnce(lean_types::lean::data::options::Options) -> lean_types::lean::data::options::Options,
    x: impl FnOnce(&mut TermM<'_>) -> T,
) -> T {
    use slean_core::rt::CoreOps;
    let recording = lean_types::compat::core_ctx_is_recording_deps(m.inner().inner().ctx());
    let f: Box<
        dyn FnOnce(
            lean_types::lean::data::options::Options,
        ) -> lean_types::lean::data::options::Options,
    > = if recording {
        Box::new(slean_core::rt::compat::report_violation)
    } else {
        Box::new(f)
    };
    let ctx = m
        .inner_mut()
        .inner_mut()
        .with_options_unrestricted(f, |core| core.ctx().clone());
    m.with_inner(|meta| meta.map_inner(|core| core.rebind(&ctx)), x)
}

/// `withOptions (warn.sorry.set · false) x` in `TermElabM`.
pub(crate) fn without_sorry_warning<T>(
    m: &mut TermM<'_>,
    x: impl FnOnce(&mut TermM<'_>) -> T,
) -> T {
    use lean_types::lean::data::options::OptionApi;
    let name = slean_env::lean_globals::lean::add_decl::SORRY
        .get()
        .name()
        .clone();
    with_options(
        m,
        move |o| slean_data::data::options::set_bool(o, name, false),
        x,
    )
}

/// `{}`: the empty metavariable context (Lean/MetavarContext.lean, every field at its default).
pub(crate) fn empty_mctx() -> lean_types::lean::metavar_context::MetavarContext {
    use lean_containers::phash_map::PersistentHashMapExt;
    use lean_types::lean::metavar_context::{MetavarContext, MetavarContextApi};
    let zero = || lean_obj::Nat::from_u64(0);
    // v4.36 alone has the `synthNormMemo` slot; v4.37 dropped it.
    slean_version::if_else_ge_4_37!({
        MetavarContext::mk(
            zero(),
            zero(),
            zero(),
            zero(),
            PersistentHashMapExt::empty(),
            PersistentHashMapExt::empty(),
            PersistentHashMapExt::empty(),
            PersistentHashMapExt::empty(),
            PersistentHashMapExt::empty(),
            PersistentHashMapExt::empty(),
            PersistentHashMapExt::empty(),
        )
    } else { slean_version::if_else_ge_4_36!({
        {
            use lean_types::lean::metavar_context::{SynthNormMemoSlot, SynthNormMemoSlotApi};
            MetavarContext::mk(
                zero(),
                zero(),
                zero(),
                zero(),
                PersistentHashMapExt::empty(),
                PersistentHashMapExt::empty(),
                PersistentHashMapExt::empty(),
                PersistentHashMapExt::empty(),
                PersistentHashMapExt::empty(),
                PersistentHashMapExt::empty(),
                PersistentHashMapExt::empty(),
                SynthNormMemoSlot::mk(lean_types::Option::none()),
            )
        }
    } else {
        // `instanceTypedMVars` arrived in v4.35 (Lean/MetavarContext.lean)
        slean_version::if_else_ge_4_35!({
            MetavarContext::mk(
                zero(),
                zero(),
                zero(),
                zero(),
                PersistentHashMapExt::empty(),
                PersistentHashMapExt::empty(),
                PersistentHashMapExt::empty(),
                PersistentHashMapExt::empty(),
                PersistentHashMapExt::empty(),
                PersistentHashMapExt::empty(),
                PersistentHashMapExt::empty(),
            )
        } else {
            MetavarContext::mk(
                zero(),
                zero(),
                zero(),
                zero(),
                PersistentHashMapExt::empty(),
                PersistentHashMapExt::empty(),
                PersistentHashMapExt::empty(),
                PersistentHashMapExt::empty(),
                PersistentHashMapExt::empty(),
                PersistentHashMapExt::empty(),
            )
        })
    }) })
}

/// `throwError msg` in `CommandElabM`: `throw (.error (← getRef) (← addMessageContext msg))`, its
/// `addMessageContext` being `addMessageContextPartial` (the environment and the scope's options,
/// with an empty metavariable and local context).
pub(crate) fn command_throw_error<T>(
    m: &mut lean_types::monad::CommandM<'_>,
    msg: lean_types::lean::message::MessageData,
) -> R<T> {
    use lean_types::lean::elab::command::scope::ScopeApi;
    use lean_types::lean::elab::command::{
        ContextApi as CommandContextApi, StateApi as CommandStateApi,
    };
    use lean_types::lean::exception::{Exception, ExceptionApi};
    use lean_types::lean::message::{MessageDataContext, MessageDataContextApi};
    let r = m.ctx().r#ref().clone();
    let (env, opts) = m.with_state(|s| {
        let scope = s
            .scopes()
            .iter()
            .next()
            .cloned()
            .expect("the scope stack is never empty");
        (s.env().clone(), scope.opts().clone())
    });
    let ctx = MessageDataContext::mk(
        env,
        empty_mctx(),
        slean_data::lean_globals::lean::local_context::EMPTY
            .get()
            .clone(),
        opts,
    );
    Err(Exception::error(
        r,
        lean_types::lean::message::MessageData::with_context(ctx, msg),
    ))
}

/// The default `Term.Context` (`{}`, as `TermElabM.run'` takes it): every field at its default
/// (Lean/Elab/Term/TermElabM.lean, `structure Context`).
pub(crate) fn default_term_context() -> lean_types::lean::elab::term::term_elab_m::Context {
    use lean_containers::TreeMapExt as _;
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    lean_types::compat::term_context_mk(
        lean_types::Option::none(),
        lean_types::List::nil(),
        true,
        true,
        lean_types::Option::none(),
        // `autoBoundImplicitForbidden := fun _ => false`
        lean_obj::closure::Closure::from_fn(1, |_| lean_obj::Obj::boxed(0)).into_obj(),
        TreeMap::<lean_types::init::prelude::Name, lean_types::init::prelude::Name>::empty()
            .into_obj(),
        TreeMap::<lean_types::init::prelude::Name, lean_types::lean::expr::Expr>::empty()
            .into_obj(),
        true,
        true,
        false,
        false,
        false,
        false,
        lean_types::Option::none(),
        true,
        false,
        true,
        lean_obj::LArray::new(),
    )
}
