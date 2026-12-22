//! grind's preprocessing passes' host (spec 027 FR45): the native questions that run
//! `slean_meta_arena::grind::preprocess` on a fact (Lean v4.36.0's
//! `src/Lean/Meta/Tactic/Grind/Simp.lean` and `src/Lean/Meta/Tactic/Grind/MarkNestedSubsingletons.lean`),
//! and the steps those passes hand to Lean's code. grind's code, mounted in the native `simp`'s
//! module for the question, its re-entry into Lean and the Meta caches it follows.

use super::*;
use lean_types::lean::meta::tactic::simp::types::State as SimpState;
use slean_meta_arena::grind::preprocess::{self as pre, PreprocessHost};

/// The pass grind's own native question runs on a term ([`preprocess`]).
#[derive(Clone, Copy, Debug)]
pub(crate) enum Pass {
    /// `preprocessImpl`'s passes on `simp`'s result.
    PostSimp,
    /// `preprocessLight`'s.
    Light,
    /// `markProof`'s.
    MarkProof,
    /// `markNestedSubsingletons`.
    Mark,
}

/// grind's request to the native `Simp.main` question at a closure depth: its passes after
/// `simp` ([`with_post_simp`]), or one in place of it ([`preprocess`]).
struct Request {
    depth: u32,
    /// grind's Meta configuration, which the passes and the Lean code they call run at (the
    /// question's own is `simp`'s).
    cfg: lean_types::lean::meta::basic::Config,
    only: Option<Pass>,
    /// Once a run answered, the match gadgets its term holds (`pre::post_simp`).
    flags: Option<u8>,
}

thread_local! {
    /// The innermost [`Request`].
    static REQUEST: RefCell<Option<Request>> = const { RefCell::new(None) };
}

/// How many closures the engine is running: a request is its depth's.
fn depth() -> u32 {
    foreign::IN_CLOSURE.with(|c| c.get())
}

/// `f` with `request` the innermost: `f`'s answer, and the flags a run answered with.
fn with_request<T>(request: Request, f: impl FnOnce() -> T) -> (T, Option<u8>) {
    let outer = REQUEST.with(|r| r.borrow_mut().replace(request));
    let out = f();
    let request = REQUEST.with(|r| std::mem::replace(&mut *r.borrow_mut(), outer));
    (out, request.and_then(|r| r.flags))
}

/// spec 027 FR45: `f` (grind's `legacySimpCore`, whose `Simp.main` call is answered natively) with
/// its call's result run through grind's preprocessing passes in the same native question, at
/// grind's Meta configuration `cfg`: `f`'s answer, and where the passes ran, the match gadgets
/// their term holds.
pub(crate) fn with_post_simp<T>(
    cfg: lean_types::lean::meta::basic::Config,
    f: impl FnOnce() -> T,
) -> (T, Option<u8>) {
    let request = Request {
        depth: depth(),
        cfg,
        only: None,
        flags: None,
    };
    with_request(request, f)
}

/// spec 027 FR45: grind's preprocessing question `pass` on `e`, answered natively: a `Simp.main`
/// question in a `SimpM` of its own over grind's `simp` context and methods and the state `s`,
/// the pass in place of `simp`, at the caller's Meta configuration, its effects written into
/// Meta's state. The term, and for [`Pass::PostSimp`] the match gadgets it holds.
pub(crate) fn preprocess(
    m: &mut MetaM<'_>,
    ctx: SimpContext,
    s: SimpState,
    methods: Methods,
    e: &Expr,
    pass: Pass,
) -> crate::meta::imports::MetaResult<(Expr, u8)> {
    use lean_obj::monad::MonadHandle as _;
    use lean_types::lean::meta::tactic::simp::types::ResultApi as _;
    let request = Request {
        depth: depth(),
        cfg: m.config_ref().clone(),
        only: Some(pass),
        flags: None,
    };
    let ((r, _), flags) = with_request(request, || {
        lean_obj::monad::Layer::run(&ctx, s, m.reborrow(), |layer| {
            let mut sm = lean_obj::monad::ReaderLayer::new(&methods, layer.reborrow());
            let p = promote(&mut sm, e)?;
            Ok(apply(&mut sm, p)?.expr().clone())
        })
    });
    Ok((r?, flags.unwrap_or(0)))
}

/// The native `Simp.main` question's `simp e` ([`run`]'s): where grind's request is this closure
/// depth's, its passes after `simp`, or the pass it names in place of `simp`, at grind's Meta
/// configuration (the proof `simp`'s, and the entries of `simp`'s cache too).
pub(super) fn simp(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    s: &mut slean_meta_arena::simp::Simp,
    e: ExprId,
) -> slean_kernel::R<Answer> {
    let d = depth();
    let Some((cfg, only)) = REQUEST.with(|r| {
        let r = r.borrow();
        r.as_ref()
            .filter(|r| r.depth == d)
            .map(|r| (r.cfg.clone(), r.only))
    }) else {
        return slean_meta_arena::simp::simp(chk, s, e).map(Answer::Result);
    };
    let simped = match only {
        None => Some(slean_meta_arena::simp::simp(chk, s, e)?),
        Some(_) => None,
    };
    let t = simped.as_ref().map_or(e, |r| r.expr);
    use slean_meta_arena::ArenaCtx as _;
    let acfg = arena_config(&cfg, chk.ctx.config());
    let (expr, flags) =
        MetaCtx::with_config(chk, acfg, |chk| match only.unwrap_or(Pass::PostSimp) {
            Pass::PostSimp => pre::post_simp(chk, t),
            Pass::Light => pre::light(chk, t).map(|t| (t, 0)),
            Pass::MarkProof => pre::mark_proof(chk, t).map(|t| (t, 0)),
            Pass::Mark => pre::mark_nested_subsingletons(chk, t).map(|t| (t, 0)),
        })?;
    REQUEST.with(|r| {
        if let Some(r) = r.borrow_mut().as_mut() {
            r.flags = Some(flags);
        }
    });
    let r = match simped {
        Some(r) => slean_meta_arena::simp::Res { expr, ..r },
        None => slean_meta_arena::simp::Res {
            expr,
            proof: None,
            cache: true,
        },
    };
    Ok(match only {
        // `eraseIrrelevantMData` and `Sym.normalizeLevels` end these: each a `Core.transform`.
        None | Some(Pass::PostSimp | Pass::Light) => Answer::Rebuilt(r),
        Some(Pass::MarkProof | Pass::Mark) => Answer::Result(r),
    })
}

/// The Meta configuration of the passes running (the innermost request's).
fn cfg() -> lean_types::lean::meta::basic::Config {
    REQUEST
        .with(|r| r.borrow().as_ref().map(|r| r.cfg.clone()))
        .expect("grind's preprocessing passes run")
}

/// `run`, Lean's code a pass hands `e` to, run by Lean in the question's own context
/// ([`foreign::call_with`]), at the passes' Meta configuration: its term, decoded. That code sees
/// Meta's caches as Lean's would: what the question filed there so far is written there first.
/// After it, the question follows them as it left them, emptied included (Meta's `modifyEnv`,
/// which an added declaration makes, empties them: Lean v4.36.0's `src/Lean/Meta/Basic.lean`).
fn lean_code(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    run: impl FnOnce(&mut MetaM<'_>, Expr) -> crate::meta::imports::MetaResult<Expr>,
    why: &'static str,
) -> slean_kernel::R<ExprId> {
    use crate::simp::runtime::SimpOps as _;
    let cfg = cfg();
    let tiers = chk.ctx.meta_tiers.take();
    // The question's own tiers are rebuilt after the code as the native `simp` question builds
    // them (`Before::of`: the inference caches as it follows them, not Meta's `whnf` cache).
    let follows = tiers.as_ref().map(|t| t.infer_follow);
    let after = std::rc::Rc::new(RefCell::new(None));
    let after_run = after.clone();
    let run = move |sm: &mut crate::simp::runtime::SimpM<'_>, eo: Expr| {
        if let Some(t) = tiers {
            t.flush(sm.meta_m());
        }
        let x = crate::meta::imports::with_config(sm.meta_m(), cfg, |m| run(m, eo))?;
        if let Some(infer_follow) = follows {
            let t = meta_tiers::MetaTiers::of(sm.meta_m(), infer_follow, false);
            *after_run.borrow_mut() = Some(t);
        }
        Ok(x.into_obj())
    };
    let r = foreign::call_with(chk, e, None, run, |chk, mctx, names, o| {
        foreign::decode_term(chk, mctx, names, <Expr as Value>::cast_ref(o))
    })?;
    let Some(x) = r else {
        return slean_meta_arena::decline(why);
    };
    // What the question filed is in Meta's caches now, or gone with them.
    chk.ctx.meta_tiers = after.borrow_mut().take();
    if follows.is_some() {
        use slean_meta_arena::ArenaCtx as _;
        chk.ctx.mctx_mut().forget_lean_caches();
    }
    Ok(x)
}

/// grind's preprocessing passes' steps handed to Lean (spec 027 FR45).
impl PreprocessHost for MetaCtx<'_> {
    fn pre_mk_aux_theorem(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        ty: ExprId,
        proof: ExprId,
        cache: bool,
    ) -> slean_kernel::R<ExprId> {
        // The type and the proof go over as the application `type proof`.
        let pair = chk.st.mk_app(ty, proof);
        let run = move |m: &mut MetaM<'_>, eo: Expr| {
            let ExprView::App { r#fn, arg } = eo.view() else {
                unreachable!("the type applied to the proof");
            };
            let none = lean_types::Option::none();
            crate::meta::closure::mk_aux_theorem(m, r#fn, arg, true, none, cache)
        };
        lean_code(
            chk,
            pair,
            run,
            "abstractProof: a proof that cannot be handed over",
        )
    }

    fn pre_fold_projs(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        e: ExprId,
    ) -> slean_kernel::R<ExprId> {
        let run = crate::grind::util::fold_projs;
        lean_code(chk, e, run, "foldProjs: a term that cannot be handed over")
    }

    fn pre_env_contains(chk: &mut slean_meta_arena::Checker<'_, Self>, n: NameId) -> bool {
        let n = chk.ctx.name_obj(&chk.st, n);
        crate::env::environment::contains_name(&chk.ctx.env, &n, true)
    }

    fn pre_without_exporting<T>(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        k: impl FnOnce(&mut slean_meta_arena::Checker<'_, Self>) -> slean_kernel::R<T>,
    ) -> slean_kernel::R<T> {
        use lean_types::lean::environment::LeanEnvironmentApi as _;
        if !chk.ctx.env.is_exporting() {
            return k(chk);
        }
        let ko = cache_key(&chk.ctx);
        chk.ctx.env = crate::env::environment::set_exporting(chk.ctx.env.clone(), false);
        let kc = cache_key(&chk.ctx);
        switch_caches(chk, ko, kc);
        let r = k(chk);
        chk.ctx.env = crate::env::environment::set_exporting(chk.ctx.env.clone(), true);
        switch_caches(chk, kc, ko);
        r
    }
}
