//! The inner layers of grind's monad handles (lean-types' `GoalM`, spec 023 FR58), for calling
//! compiled functions of the inner monads and reading their contexts.

use lean_types::lean::meta::tactic::grind::types::Context as GrindContext;
use lean_types::monad::{CoreM, GoalM, MetaM, SymM};
use lean_types::prelude::*;

/// The `SymM` layer of a `GoalM` handle (under the goal cell, the methods and the grind layer).
pub fn sym<'b, 'a>(g: &'b mut GoalM<'a>) -> &'b mut SymM<'a> {
    g.inner_mut().inner_mut().inner_mut()
}

/// The `MetaM` layer of a `GoalM` handle.
pub fn meta<'b, 'a>(g: &'b mut GoalM<'a>) -> &'b mut MetaM<'a> {
    sym(g).inner_mut()
}

/// The `CoreM` layer of a `GoalM` handle.
pub fn core<'b, 'a>(g: &'b mut GoalM<'a>) -> &'b mut CoreM<'a> {
    meta(g).inner_mut()
}

/// The grind context (`readThe Grind.Context`).
pub fn grind_ctx<'a>(g: &GoalM<'a>) -> &'a GrindContext {
    g.inner().inner().ctx()
}

/// A monadic result: the value, or Lean's exception.
pub type Res<T> = Result<T, lean_types::lean::exception::Exception>;

/// The `GrindM` layer of a `GoalM` handle.
pub fn grind<'b, 'a>(g: &'b mut GoalM<'a>) -> &'b mut lean_types::monad::GrindM<'a> {
    g.inner_mut()
}

/// `getConfig` (`GrindM`): the grind configuration.
pub fn config<'a>(g: &GoalM<'a>) -> &'a lean_types::init::grind::config::Config {
    grind_ctx(g).config()
}

/// `getIdentity` (`GrindM`): the name of the tactic running `grind` (e.g. `lia`, `grind_order`).
pub fn identity<'a>(g: &GoalM<'a>) -> &'a lean_types::init::prelude::Name {
    grind_ctx(g).identity()
}

/// What a step of a solver's takes in Lean, `n` heartbeats (spec 001 FR5).
pub(crate) fn charge(n: usize) {
    slean_leanobj::abi::add_heartbeats(slean_meta_arena::beats::charged(n as u64));
}

/// What a step takes in Lean, as heartbeats, charged as it is.
pub(crate) fn called(n: usize) {
    slean_leanobj::abi::add_heartbeats(n as u64);
}

/// What a function gives that a program calls by name. Its steps have counted the object around the result, which Lean's function makes, and
/// here it's made after them.
pub(crate) fn once<T>(r: Res<T>) -> Res<T> {
    let n = slean_leanobj::abi::heartbeats();
    slean_leanobj::abi::set_heartbeats(n.saturating_sub(1));
    r
}

/// `throwError msg`: an error at the current reference with the full message context.
pub fn throw_error<T>(g: &mut GoalM<'_>, msg: lean_types::lean::message::MessageData) -> Res<T> {
    use crate::core::rt::core_m::CoreOps;
    use crate::core::rt::trace::TraceM;
    let r = core(g).ref_();
    let msg = meta(g).add_message_context(msg)?;
    Err(lean_types::lean::exception::Exception::error(r, msg))
}

/// `isTracingEnabledFor cls`.
pub fn is_tracing_enabled(g: &mut GoalM<'_>, cls: &lean_types::init::prelude::Name) -> bool {
    crate::core::rt::trace::is_tracing_enabled_for(core(g), cls)
}

/// `trace[cls] msg`: `msg` built only when the class is enabled.
pub fn trace(
    g: &mut GoalM<'_>,
    cls: &lean_types::init::prelude::Name,
    msg: impl FnOnce(&mut GoalM<'_>) -> Res<lean_types::lean::message::MessageData>,
) -> Res<()> {
    if !is_tracing_enabled(g, cls) {
        return Ok(());
    }
    let m = msg(g)?;
    crate::core::rt::trace::add_trace(meta(g), cls, m)
}

/// `reportIssue! msg` (`Sym.reportIssueIfVerbose`).
pub fn report_issue(g: &mut GoalM<'_>, msg: lean_types::lean::message::MessageData) -> Res<()> {
    crate::sym::sym_m::report_issue_if_verbose(sym(g), msg).map(|_| ())
}

/// `instantiateMVars e` in `MetaM` (Lean/MetavarContext.lean), the metavariable context updated.
pub fn instantiate_mvars(
    m: &mut MetaM<'_>,
    e: lean_types::lean::expr::Expr,
) -> lean_types::lean::expr::Expr {
    if !(e.has_expr_mvar() || e.has_level_mvar()) {
        return e;
    }
    let mctx = m.with_state(|st| st.mctx().clone());
    let r = crate::data::vocab::metavar_context::instantiate::instantiate_mvars_core(mctx, e);
    let (e, mctx) = (r.fst().clone(), r.snd().clone());
    m.state().update(|st| st.with_mctx(mctx));
    e
}

/// Runs `x` with the core context replaced by `ctx` (`withTheReader Core.Context`), the goal's
/// other layers unchanged.
pub fn with_core_ctx<R>(
    g: &mut GoalM<'_>,
    ctx: &lean_types::lean::core_m::Context,
    x: impl FnOnce(&mut GoalM<'_>) -> R,
) -> R {
    let mut g2 = g.map_inner(|grind| {
        grind.map_inner(|gctx| {
            gctx.map_inner(|sym| sym.map_inner(|meta| meta.map_inner(|core| core.rebind(ctx))))
        })
    });
    x(&mut g2)
}

/// `withIncRecDepth x`: the maximal recursion depth error at the current reference when the
/// depth is at a nonzero maximum, otherwise `x` one level deeper.
pub fn with_inc_rec_depth<R>(
    g: &mut GoalM<'_>,
    x: impl FnOnce(&mut GoalM<'_>) -> Res<R>,
) -> Res<R> {
    let deeper = crate::core::rt::core_m::one_deeper(core(g).ctx())?;
    with_core_ctx(g, &deeper, x)
}

/// The report of a `panic!`, `assert!` or `unreachable!` (`PANIC at <decl> <module>:<line>:<col>: <msg>`, the compiled code's
/// literal). What the action gives then follows from the instance that Lean finds: a monad with a state over `GoalM` (`ProofM`,
/// `SearchM`, `EMatch.M`) has `instInhabitedOfMonad` before it asks for the inner one, and goes on with the type's default.
pub fn report_panic(msg: &str) {
    crate::core::rt::monad_env::report_panic(lean_obj::LString::new(msg));
}

/// `panic! msg` at `GoalM`, or at a monad of readers over it (`ACM`, `RingM`, `LinearM`, `OrderM`): `GoalM`'s own default, an error.
pub fn panic_goal<T>(g: &mut GoalM<'_>, msg: &str) -> Res<T> {
    report_panic(msg);
    throw_error(g, crate::m!("<GoalM action default value>"))
}

/// The report of a goal that has no state for a solver.
pub(crate) const NO_SOLVER_STATE: &str =
    "PANIC at outOfBounds Init.GetElem:18:2: index out of bounds";

/// A solver's state in a goal that has none. Lean casts the default of `goal.sstates[id]!` to the solver's own type and ends at the
/// first field that it reads.
pub fn no_solver_state<T>() -> Res<T> {
    crate::core::rt::monad_env::panic_throw_default(lean_obj::LString::new(NO_SOLVER_STATE))
}

/// `get` of `GoalM`: the goal.
pub fn get_goal(g: &mut GoalM<'_>) -> lean_types::lean::meta::tactic::grind::types::Goal {
    g.with_state(|goal| goal.clone())
}

/// `getENode e`: `e`'s E-node (`Goal.getENode`, an error when `e` is not internalized).
pub fn get_enode(
    g: &mut GoalM<'_>,
    e: lean_types::lean::expr::Expr,
) -> Res<lean_types::lean::meta::tactic::grind::types::ENode> {
    let goal = get_goal(g);
    crate::grind::goal_types::goal_get_enode(meta(g), &goal, e)
}

/// `trace_goal[cls] msg`: `updateLastTag` before the trace when `cls` is enabled.
pub fn trace_goal(
    g: &mut GoalM<'_>,
    cls: &lean_types::init::prelude::Name,
    msg: impl FnOnce(&mut GoalM<'_>) -> Res<lean_types::lean::message::MessageData>,
) -> Res<()> {
    if !is_tracing_enabled(g, cls) {
        return Ok(());
    }
    crate::grind::goal_limits::update_last_tag(g)?;
    trace(g, cls, msg)
}

/// `withNewMCtxDepth x` seen from `GoalM` (`withNewMCtxDepthImp`): the metavariable context one
/// level deeper and no postponed constraints while `x` runs, both put back afterwards.
pub fn with_new_mctx_depth<R>(
    g: &mut GoalM<'_>,
    allow_level_assignments: bool,
    x: impl FnOnce(&mut GoalM<'_>) -> R,
) -> R {
    let (saved_mctx, saved_postponed) =
        meta(g).with_state(|s| (s.mctx().clone(), s.postponed().clone()));
    meta(g).state().update(|s| {
        let m = s.mctx().clone();
        s.with_mctx(crate::data::vocab::metavar_context::inc_depth(
            m,
            allow_level_assignments,
        ))
        .with_postponed(crate::core::rt::imports::persistent_array_empty())
    });
    let r = x(g);
    meta(g)
        .state()
        .update(|s| s.with_mctx(saved_mctx).with_postponed(saved_postponed));
    r
}

/// `x` with the meta context replaced by `ctx` (`withReader` at the `MetaM` layer).
pub fn with_meta_ctx<R>(
    g: &mut GoalM<'_>,
    ctx: &lean_types::lean::meta::basic::Context,
    x: impl FnOnce(&mut GoalM<'_>) -> R,
) -> R {
    let mut g2 = g.map_inner(|grind| {
        grind.map_inner(|gctx| gctx.map_inner(|sym| sym.map_inner(|meta| meta.rebind(ctx))))
    });
    x(&mut g2)
}

/// `withLocalDecl n bi type k` from `GoalM`: the declaration is made by slean-meta's
/// `withLocalDecl` (fresh free variable, local instance when `type` is a class), and `k` runs
/// under the context it builds.
pub fn with_local_decl_goal<R>(
    g: &mut GoalM<'_>,
    n: lean_types::init::prelude::Name,
    bi: lean_types::lean::expr::BinderInfo,
    ty: lean_types::lean::expr::Expr,
    k: impl FnOnce(&mut GoalM<'_>, lean_types::lean::expr::Expr) -> Res<R>,
) -> Res<R> {
    use crate::meta::basic::MetaOps;
    let (ctx, x) = meta(g).with_local_decl(n, bi, ty, |m, x| Ok((m.ctx().clone(), x)))?;
    with_meta_ctx(g, &ctx, |g| k(g, x))
}

/// `forallTelescopeReducing type k` from `GoalM` (`whnfType := false`, `cleanupAnnotations :=
/// false`): slean-meta's telescope builds the context and the free variables, and `k` runs
/// under that context.
pub fn forall_telescope_reducing_goal<R>(
    g: &mut GoalM<'_>,
    ty: lean_types::lean::expr::Expr,
    k: impl FnOnce(
        &mut GoalM<'_>,
        Vec<lean_types::lean::expr::Expr>,
        lean_types::lean::expr::Expr,
    ) -> Res<R>,
) -> Res<R> {
    use crate::meta::basic::MetaOps;
    let (ctx, xs, body) = meta(g).forall_telescope_reducing(ty, false, false, |m, xs, b| {
        Ok((m.ctx().clone(), xs.to_vec(), b))
    })?;
    with_meta_ctx(g, &ctx, |g| k(g, xs, body))
}

thread_local! {
    /// The bodies of the `profileit_goal` calls in progress on this thread, innermost last: the
    /// Lean action handed to `profileitIOUnsafe` captures no Lean value (spec 003 FR13) and runs
    /// the innermost body; `profileitIOUnsafe` runs it on the calling thread, once.
    static PROFILE_BODIES: std::cell::RefCell<Vec<ProfileBody>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

type ProfileBody = Box<dyn for<'a> Fn(&mut GoalM<'a>) -> Result<lean_obj::Obj, lean_obj::Obj>>;

/// `profileitM Exception category (← getOptions) x` in `GoalM`: `x` timed under the profiler's
/// `category` when the `profiler` option is on (through the runtime's `profileitIOUnsafe`), else
/// run directly, as `lean_profileit` does.
pub fn profileit_goal<T: lean_obj::Value>(
    g: &mut GoalM<'_>,
    category: &str,
    x: impl Fn(&mut GoalM<'_>) -> Res<T> + 'static,
) -> Res<T> {
    use lean_obj::Value;
    use lean_obj::closure::Closure;
    use lean_types::monad::GoalFamily;
    let opts = meta(g).inner().ctx().to_cold().options().clone();
    if !crate::data::util::profile::is_on(&opts) {
        return x(g);
    }
    let depth = PROFILE_BODIES.with(|s| {
        let mut s = s.borrow_mut();
        s.push(Box::new(move |g| match x(g) {
            Ok(v) => Ok(v.into_obj()),
            Err(e) => Err(e.into_obj()),
        }));
        s.len() - 1
    });
    let action = Closure::from_monadic_fn_with::<GoalFamily>(Vec::new(), 0, |g, _, _| {
        let body = PROFILE_BODIES
            .with(|s| s.borrow_mut().pop())
            .expect("profileit_goal's body is pushed before its action runs");
        body(g)
    });
    // The action applied to the handle's context arguments: an `EIO Exception T`.
    let n = <GoalM<'static> as lean_obj::monad::MonadHandle>::ARGS;
    let bind = Closure::from_fn_with(vec![action.into_obj()], n + 1, |caps, mut args| {
        args.pop();
        lean_obj::closure::est_out(Ok(Closure::from_obj(caps[0].take()).into_apply(args)))
    });
    let eio = bind
        .call(g, Vec::new())
        .unwrap_or_else(|_| unreachable!("a partial application"));
    let r = crate::data::util::profile::profileit_io_unsafe_as::<
        lean_types::lean::exception::Exception,
        T,
    >(
        &lean_obj::LString::new(category),
        &opts,
        eio,
        lean_types::init::prelude::Name::anonymous(),
    );
    PROFILE_BODIES.with(|s| s.borrow_mut().truncate(depth));
    r
}

thread_local! {
    /// The bodies of the `profileit_grind` calls in progress on this thread (as
    /// `PROFILE_BODIES`, for `GrindM` actions).
    static PROFILE_BODIES_GRIND: std::cell::RefCell<Vec<ProfileBodyGrind>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

slean_base::noted! {
    /// Noted before an evaluation (`slean_base::scoped`).
    pub(crate) fn note { bodies: stack(PROFILE_BODIES), grind: stack(PROFILE_BODIES_GRIND) }
}

type ProfileBodyGrind =
    Box<dyn for<'a> Fn(&mut lean_types::monad::GrindM<'a>) -> Result<lean_obj::Obj, lean_obj::Obj>>;

/// `profileitM Exception category (← getOptions) x` in `GrindM` (as [`profileit_goal`]).
pub fn profileit_grind<T: lean_obj::Value>(
    m: &mut lean_types::monad::GrindM<'_>,
    category: &str,
    x: impl Fn(&mut lean_types::monad::GrindM<'_>) -> Res<T> + 'static,
) -> Res<T> {
    use lean_obj::Value;
    use lean_obj::closure::Closure;
    use lean_types::monad::GrindFamily;
    let opts = m
        .inner()
        .inner()
        .inner()
        .inner()
        .ctx()
        .to_cold()
        .options()
        .clone();
    if !crate::data::util::profile::is_on(&opts) {
        return x(m);
    }
    let depth = PROFILE_BODIES_GRIND.with(|s| {
        let mut s = s.borrow_mut();
        s.push(Box::new(move |m| match x(m) {
            Ok(v) => Ok(v.into_obj()),
            Err(e) => Err(e.into_obj()),
        }));
        s.len() - 1
    });
    let action = Closure::from_monadic_fn_with::<GrindFamily>(Vec::new(), 0, |m, _, _| {
        let body = PROFILE_BODIES_GRIND
            .with(|s| s.borrow_mut().pop())
            .expect("profileit_grind's body is pushed before its action runs");
        body(m)
    });
    let n = <lean_types::monad::GrindM<'static> as lean_obj::monad::MonadHandle>::ARGS;
    let bind = Closure::from_fn_with(vec![action.into_obj()], n + 1, |caps, mut args| {
        args.pop();
        lean_obj::closure::est_out(Ok(Closure::from_obj(caps[0].take()).into_apply(args)))
    });
    let eio = bind
        .call(m, Vec::new())
        .unwrap_or_else(|_| unreachable!("a partial application"));
    let r = crate::data::util::profile::profileit_io_unsafe_as::<
        lean_types::lean::exception::Exception,
        T,
    >(
        &lean_obj::LString::new(category),
        &opts,
        eio,
        lean_types::init::prelude::Name::anonymous(),
    );
    PROFILE_BODIES_GRIND.with(|s| s.borrow_mut().truncate(depth));
    r
}

/// `ext.add b kind` (`ScopedEnvExtension.add`, `Lean/ScopedEnvExtension.lean`) in the caller's
/// monad: `modifyEnv (ext.addCore · b kind (← getCurrNamespace))`, through that monad's
/// `MonadEnv`. At `CoreM` it clears `Core.Cache`; at and above `MetaM` it also clears
/// `Meta.Cache`, as `MetaM`'s instance does (spec 023 FR29). A later step of the same `MetaM`
/// run (the right-hand side of a `grind _=_` theorem after its left-hand side's entry) then
/// recomputes what the reference recomputes, fresh names included.
pub fn scoped_env_extension_add<'a>(
    m: &mut impl crate::core::rt::trace::TraceM<'a>,
    ext: &lean_obj::Obj,
    b: lean_obj::Obj,
    kind: lean_types::lean::attributes::AttributeKind,
) -> Res<()> {
    use lean_types::lean::core_m::{ColdApi, ContextApi};
    let ns = m.trace_core().ctx().to_cold().curr_namespace().clone();
    let ext = lean_types::lean::scoped_env_extension::ScopedEnvExtension::<
        lean_obj::Obj,
        lean_obj::Obj,
        lean_obj::Obj,
    >::from_obj(ext.clone());
    m.modify_env_m(|env| crate::env::scoped_env_extension::add_core(env, ext, b, kind, ns));
    Ok(())
}
