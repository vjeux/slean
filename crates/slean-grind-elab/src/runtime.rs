//! The `GrindTacticM` layer (`Lean/Elab/Tactic/Grind/Basic.lean`'s monad parts) on lean-types'
//! handle: `GrindTacticM := ReaderT Grind.Context (StateRefT Grind.State TermElabM)`.
//!
//! - the inner layers (`TermElabM`, `MetaM`, `CoreM`), for compiled callees and their contexts;
//! - the state (goals, grind's and Sym's states, the caches) through the state guard;
//! - context rebuilds seen from `GrindTacticM` (`withReader`, `withTheReader`, `withRef`,
//!   `mvarId.withContext`), each `f` run on a reborrowed handle;
//! - the info tree (`MonadInfoTree` lifted from `CoreM`): slean-elab's `withInfoContext` over the
//!   handle.
//!
//! Safe code over lean-types handles.

use lean_types::init::prelude::Syntax;
use lean_types::lean::core_m::{Context as CoreContext, ContextApi as CoreContextApi};
use lean_types::lean::elab::info_tree::types::{Info, InfoState};
use lean_types::lean::elab::tactic::grind::basic::{Context, State, StateApi};
use lean_types::lean::elab::term::term_elab_m::Context as TermContext;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::MVarId;
use lean_types::lean::meta::basic::{Context as MetaContext, ContextApi as MetaContextApi};
use lean_types::lean::metavar_context::MetavarDeclApi;
use lean_types::monad::{CoreM, GrindTacticM, MetaM, TermM};
use lean_types::prelude::*;
use slean_elab::info_tree::main::InfoTreeM;
use slean_meta::basic::MetaOps;

/// A monadic result: the value, or Lean's exception.
pub type Res<T> = Result<T, Exception>;

/// The `TermElabM` layer of a `GrindTacticM` handle.
pub fn term<'b, 'a>(t: &'b mut GrindTacticM<'a>) -> &'b mut TermM<'a> {
    t.inner_mut()
}

/// The `MetaM` layer of a `GrindTacticM` handle.
pub fn meta<'b, 'a>(t: &'b mut GrindTacticM<'a>) -> &'b mut MetaM<'a> {
    t.inner_mut().inner_mut()
}

/// The `CoreM` layer of a `GrindTacticM` handle.
pub fn core<'b, 'a>(t: &'b mut GrindTacticM<'a>) -> &'b mut CoreM<'a> {
    t.inner_mut().inner_mut().inner_mut()
}

/// The `CoreM` context (`readThe Core.Context`).
pub fn core_ctx<'a>(t: &GrindTacticM<'a>) -> &'a CoreContext {
    t.inner().inner().inner().ctx()
}

/// `get`: the `GrindTacticM` state.
pub fn get(t: &GrindTacticM<'_>) -> State {
    t.get_state()
}

/// `set s`.
pub fn set(t: &mut GrindTacticM<'_>, s: State) {
    t.state().set(s);
}

/// `modify f`, the state exclusive when nothing else holds it.
pub fn modify(t: &mut GrindTacticM<'_>, f: impl FnOnce(State) -> State) {
    t.state().update(f);
}

/// The goal list of the state (`(← get).goals`).
pub fn goals(
    t: &GrindTacticM<'_>,
) -> lean_types::List<lean_types::lean::meta::tactic::grind::types::Goal> {
    t.with_state(|s| s.goals().clone())
}

/// `withReader (fun _ => ctx) f`.
pub fn with_ctx<R>(
    t: &mut GrindTacticM<'_>,
    ctx: &Context,
    f: impl FnOnce(&mut GrindTacticM<'_>) -> R,
) -> R {
    t.with_ctx(ctx, f)
}

/// `withTheReader Term.Context (fun _ => ctx) f`.
pub fn with_term_ctx<R>(
    t: &mut GrindTacticM<'_>,
    ctx: &TermContext,
    f: impl FnOnce(&mut GrindTacticM<'_>) -> R,
) -> R {
    t.with_inner(|term| term.rebind(ctx), f)
}

/// `withTheReader Meta.Context (fun _ => ctx) f`.
pub fn with_meta_ctx<R>(
    t: &mut GrindTacticM<'_>,
    ctx: &MetaContext,
    f: impl FnOnce(&mut GrindTacticM<'_>) -> R,
) -> R {
    t.with_inner(|term| term.map_inner(|meta| meta.rebind(ctx)), f)
}

/// `withTheReader Core.Context (fun _ => ctx) f`.
pub fn with_core_ctx<R>(
    t: &mut GrindTacticM<'_>,
    ctx: &CoreContext,
    f: impl FnOnce(&mut GrindTacticM<'_>) -> R,
) -> R {
    t.with_inner(
        |term| term.map_inner(|meta| meta.map_inner(|core| core.rebind(ctx))),
        f,
    )
}

/// `withRef ref f`: the reference replaced when `ref` has a position (`replaceRef`).
pub fn with_ref<R>(
    t: &mut GrindTacticM<'_>,
    r: &Syntax,
    f: impl FnOnce(&mut GrindTacticM<'_>) -> R,
) -> R {
    let core = core_ctx(t);
    let r = slean_tactic::syntax::replace_ref(r, core.r#ref());
    let ctx = core.clone().with_ref(r);
    with_core_ctx(t, &ctx, f)
}

/// `mvarId.withContext x` at `GrindTacticM`: `x` in the goal's local context and instances.
pub fn with_mvar_context<R>(
    t: &mut GrindTacticM<'_>,
    id: &MVarId,
    f: impl FnOnce(&mut GrindTacticM<'_>) -> Res<R>,
) -> Res<R> {
    let m = meta(t);
    let d = m.get_mvar_decl(id)?;
    let ctx = m
        .ctx()
        .clone()
        .with_lctx(d.lctx().clone())
        .with_local_instances(d.local_instances().clone());
    with_meta_ctx(t, &ctx, f)
}

/// A `GrindTacticM` handle seen as a `MonadInfoTree` (the instance lifted from `CoreM`'s
/// `Core.State.infoState`).
pub struct InfoHandle<'b, 'a>(pub &'b mut GrindTacticM<'a>);

impl InfoTreeM for InfoHandle<'_, '_> {
    fn get_info_state(&self) -> InfoState {
        self.0
            .inner()
            .inner()
            .inner()
            .with_state(|s| s.info_state().clone())
    }
    fn modify_info_state(&mut self, f: impl FnOnce(InfoState) -> InfoState) {
        core(self.0).state().update(|s| {
            let i = s.info_state().clone();
            s.with_info_state(f(i))
        })
    }
}

/// `GrindTacticM`'s `MonadRef`, `MonadOptions`, `MonadError` and `MonadLog` (lifted from
/// `TermElabM`) for `SetOption.lean`'s functions.
impl slean_elab::set_option::SetOptionM for InfoHandle<'_, '_> {
    fn get_ref(&mut self) -> Syntax {
        core_ctx(self.0).r#ref().clone()
    }
    fn get_options(&mut self) -> lean_types::lean::data::options::Options {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        core_ctx(self.0).to_cold().options().clone()
    }
    fn throw_error<T>(&mut self, msg: lean_types::lean::message::MessageData) -> Res<T> {
        throw_error(self.0, msg)
    }
    fn log_warning(&mut self, msg: lean_types::lean::message::MessageData) -> Res<()> {
        crate::log::log_warning(self.0, msg)
    }
}

/// `withInfoContext x mkInfo` at `GrindTacticM`: `x` run as a new child node with header
/// `mkInfo`.
pub fn with_info_context<R>(
    t: &mut GrindTacticM<'_>,
    x: impl FnOnce(&mut GrindTacticM<'_>) -> Res<R>,
    mk_info: impl FnOnce(&mut GrindTacticM<'_>) -> Res<Info>,
) -> Res<R> {
    slean_elab::info_tree::main::with_info_context(
        &mut InfoHandle(t),
        |h| x(&mut *h.0),
        |h| mk_info(&mut *h.0),
    )
}

/// `withMacroExpansionInfo stx output x` at `GrindTacticM`.
pub fn with_macro_expansion_info<R>(
    t: &mut GrindTacticM<'_>,
    stx: &Syntax,
    output: &Syntax,
    x: impl FnOnce(&mut GrindTacticM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::elab::info_tree::types::{
        InfoApi, MacroExpansionInfo, MacroExpansionInfoApi,
    };
    let lctx = meta(t).ctx().lctx().clone();
    let (stx, output) = (stx.clone(), output.clone());
    with_info_context(t, x, move |_| {
        Ok(Info::of_macro_expansion_info(MacroExpansionInfo::mk(
            lctx, stx, output,
        )))
    })
}

/// `logErrorAt ref msg` (the `TermElabM` instance `GrindTacticM` lifts).
pub fn log_error_at(
    t: &mut GrindTacticM<'_>,
    r: &Syntax,
    msg: lean_types::lean::message::MessageData,
) -> Res<()> {
    crate::log::log_error_at(t, r, msg)
}

/// `logError msg`: at the current reference.
pub fn log_error(t: &mut GrindTacticM<'_>, msg: lean_types::lean::message::MessageData) -> Res<()> {
    let r = core_ctx(t).r#ref().clone();
    log_error_at(t, &r, msg)
}

/// `logException ex`.
pub fn log_exception(t: &mut GrindTacticM<'_>, ex: Exception) -> Res<()> {
    lean_calls::lean::elab::synthetic_m_vars::term_log_exception(term(t), ex).map(drop)
}

/// `throwError msg`: an error at the current reference with the full message context.
pub fn throw_error<T>(
    t: &mut GrindTacticM<'_>,
    msg: lean_types::lean::message::MessageData,
) -> Res<T> {
    slean_tactic::meta::tactic::util::throw_error(meta(t), msg)
}

/// `throwErrorAt ref msg`.
pub fn throw_error_at<T>(
    t: &mut GrindTacticM<'_>,
    r: &Syntax,
    msg: lean_types::lean::message::MessageData,
) -> Res<T> {
    slean_tactic::calls::throw_error_at(meta(t), r, msg)
}

/// `throwAbortTactic`.
pub fn throw_abort_tactic<T>() -> Res<T> {
    use lean_types::lean::data::kv_map::{KVMap, KVMapApi};
    use lean_types::lean::exception::ExceptionApi;
    Err(Exception::internal(
        lean_calls::lean::elab::exception::ABORT_TACTIC_EXCEPTION_ID
            .get()
            .clone(),
        KVMap::mk(lean_types::List::nil()),
    ))
}

/// `addRawTrace msg`: the message, with the full message context, pushed at the current
/// reference.
pub fn add_raw_trace(
    t: &mut GrindTacticM<'_>,
    msg: lean_types::lean::message::MessageData,
) -> Res<()> {
    use lean_containers::PersistentArrayExt;
    use lean_types::lean::util::trace::{TraceElem, TraceElemApi, TraceStateApi};
    use slean_core::rt::trace::TraceM;
    let r = core_ctx(t).r#ref().clone();
    let msg = TraceM::add_message_context(t, msg)?;
    let elem = TraceElem::mk(r, msg);
    core(t).state().update(|s| {
        let ts = s.trace_state().clone();
        let traces = ts.traces().clone().push(elem);
        s.with_trace_state(ts.with_traces(traces))
    });
    Ok(())
}

/// `Core.getMessageLog`.
pub fn get_message_log(t: &GrindTacticM<'_>) -> lean_types::lean::message::MessageLog {
    t.inner()
        .inner()
        .inner()
        .with_state(|s| s.messages().clone())
}

/// `Core.setMessageLog log`.
pub fn set_message_log(t: &mut GrindTacticM<'_>, log: lean_types::lean::message::MessageLog) {
    core(t).state().update(|s| s.with_messages(log));
}

/// `Term.withoutTacticIncrementality cond act` at `GrindTacticM`: `tacSnap?` dropped when `cond`
/// (with `trace.Elab.reuse`'s debug line when an old snapshot is dropped).
pub fn without_tactic_incrementality<R>(
    t: &mut GrindTacticM<'_>,
    cond: bool,
    act: impl FnOnce(&mut GrindTacticM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::elab::term::term_elab_m::ContextApi as TermContextApi;
    use lean_types::lean::language::basic::{SnapshotBundleApi, SyntaxGuardedApi};
    let term_ctx: TermContext = t.inner().ctx().clone();
    let Some(s) = term_ctx.tac_snap_q().get().cloned() else {
        // `none.filter p = none`: the same context.
        return act(t);
    };
    if !cond {
        return act(t);
    }
    if let Some(old) = s.old_q().get() {
        let opts = core_ctx(t).to_cold().options().clone();
        if slean_core::rt::options::get_bool(&opts, TRACE_ELAB_REUSE.get(), false) {
            let f = lean_calls::init::data::format::syntax::format_stx(
                old.stx().clone(),
                lean_types::Option::none(),
                false,
            );
            let s = lean_calls::init::data::format::basic::pretty(
                f,
                &lean_obj::Nat::small(120),
                lean_obj::Nat::small(0),
                lean_obj::Nat::small(0),
            );
            eprintln!("reuse stopped: guard failed at {}", s.as_str());
        }
    }
    let ctx = term_ctx.with_tac_snap_q(lean_types::Option::none());
    with_term_ctx(t, &ctx, act)
}

slean_sym::name! {
    TRACE_ELAB_REUSE = "trace.Elab.reuse",
}

slean_sym::name! {
    MISSING_KIND = "missing",
    IDENT_KIND = "ident",
    NULL_KIND = "null",
}

/// `stx.getKind`: a node's kind, or the pseudo-kinds `` `missing ``, the atom's text and `ident`
/// (built here: slean-tactic's helpers read closed terms its own entries initialize).
pub fn stx_kind(stx: &Syntax) -> lean_types::init::prelude::Name {
    use lean_types::init::prelude::{Name, SyntaxView};
    match stx.view() {
        SyntaxView::Node { kind, .. } => kind.clone(),
        SyntaxView::Missing => MISSING_KIND.get().clone(),
        SyntaxView::Atom { val, .. } => Name::str(Name::anonymous(), val.clone()),
        SyntaxView::Ident { .. } => IDENT_KIND.get().clone(),
        _ => unreachable!("a syntax view"),
    }
}

/// `stx.isOfKind k`.
pub fn stx_is_of_kind(stx: &Syntax, k: &lean_types::init::prelude::Name) -> bool {
    &stx_kind(stx) == k
}

/// `stx.isNone`: an empty null node, or `missing`.
pub fn stx_is_none(stx: &Syntax) -> bool {
    use lean_types::init::prelude::SyntaxView;
    match stx.view() {
        SyntaxView::Node { kind, args, .. } => kind == NULL_KIND.get() && args.is_empty(),
        SyntaxView::Missing => true,
        _ => false,
    }
}

/// `withOptions f x` at `GrindTacticM` (`MonadWithOptions CoreM`, lifted): inside a computation
/// recording its dependencies the call is reported and the options kept (`reportViolation`);
/// then `withOptionsUnrestricted`: the options, their flags and `maxRecDepth` replaced, the
/// kernel's diagnostics switched to match.
pub fn with_options<R>(
    t: &mut GrindTacticM<'_>,
    f: impl FnOnce(lean_types::lean::data::options::Options) -> lean_types::lean::data::options::Options,
    x: impl FnOnce(&mut GrindTacticM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::core_m::{ColdApi, ContextApi};
    use slean_core::rt::core_m::CoreOps;
    use slean_core::rt::imports as core_lean;
    let ctx = core_ctx(t).clone();
    let opts0 = ctx.to_cold().options().clone();
    let options = if ctx.is_recording_deps() {
        lean_calls::lean::core_m::report_violation(opts0)
    } else {
        f(opts0)
    };
    let flags = core_lean::option_flags_of_options(&options);
    let diag = flags & slean_core::rt::core_m::OPTION_FLAG_DIAG != 0;
    if core_lean::kernel_is_diagnostics_enabled(&core(t).env()) != diag {
        core(t).modify_env(|env| core_lean::kernel_enable_diag(env, diag));
    }
    let (name, default) = core_lean::max_rec_depth_option();
    let max_rec_depth = slean_core::rt::options::get_nat(&options, &name, default);
    let cold = slean_core::rt::core_m::copy_of(ctx.to_cold())
        .with_options(options)
        .with_max_rec_depth(lean_obj::Nat::small(max_rec_depth));
    let cctx = ctx.with_to_cold(cold).with_option_flags(flags);
    with_core_ctx(t, &cctx, x)
}

/// `throwError msg` at `CoreM`: the current reference and `CoreM`'s message context
/// (`addMessageContextPartial`).
pub fn core_throw_error<T>(
    c: &mut lean_types::monad::CoreM<'_>,
    msg: lean_types::lean::message::MessageData,
) -> Res<T> {
    use slean_core::rt::trace::TraceM;
    let r = c.ctx().r#ref().clone();
    let msg = c.add_message_context(msg)?;
    Err(lean_types::lean::exception::Exception::error(r, msg))
}

/// `withExporting x isExporting` at `CommandElabM` (`Environment.lean`): `x` with the
/// environment's `isExporting` set, restored after (also on error); `x` alone when the module
/// is not a `module` or the flag already has that value (`modifyEnv` would invalidate caches).
pub fn command_with_exporting<R>(
    c: &mut lean_types::monad::CommandM<'_>,
    is_exporting: bool,
    x: impl FnOnce(&mut lean_types::monad::CommandM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::elab::command::StateApi;
    use lean_types::lean::environment::{EnvironmentHeaderApi, LeanEnvironmentApi};
    let env = c.with_state(|s| s.env().clone());
    let old = env.is_exporting();
    if !lean_calls::lean::environment::header(&env).is_module() || old == is_exporting {
        return x(c);
    }
    let set = |c: &mut lean_types::monad::CommandM<'_>, b: bool| {
        c.state().update(|s| {
            let env = s.env().clone();
            s.with_env(lean_calls::lean::environment::set_exporting(env, b))
        });
    };
    set(c, is_exporting);
    let r = x(c);
    set(c, old);
    r
}

/// `withDeclNameForAuxNaming name x` at `TermElabM` (`CoreM.lean`): `x` with auxiliary
/// declarations named under `name` (the generator restored after, also on error), `x` alone when
/// the generator already has that prefix.
pub fn term_with_decl_name_for_aux_naming<R>(
    m: &mut lean_types::monad::TermM<'_>,
    name: &lean_types::init::prelude::Name,
    x: impl FnOnce(&mut lean_types::monad::TermM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::core_m::{DeclNameGenerator, DeclNameGeneratorApi, StateApi};
    let ngen = m
        .inner_mut()
        .inner_mut()
        .with_state(|s| s.aux_decl_n_gen().clone());
    if ngen.name_prefix() == name {
        return x(m);
    }
    let set = |m: &mut lean_types::monad::TermM<'_>, g: DeclNameGenerator| {
        m.inner_mut()
            .inner_mut()
            .state()
            .update(|s| s.with_aux_decl_n_gen(g));
    };
    set(
        m,
        DeclNameGenerator::mk(
            name.clone(),
            lean_obj::Nat::small(1),
            lean_types::List::nil(),
        ),
    );
    let r = x(m);
    set(m, ngen);
    r
}

/// Lean values a closure captures, as its one fixed argument (an array): the closure trampolines
/// take at most 15 arguments in all, which a `GrindM` action with two captures exceeds (spec 003
/// FR13 captures).
pub fn pack_captures(caps: Vec<lean_obj::Obj>) -> Vec<lean_obj::Obj> {
    use lean_obj::Value as _;
    vec![lean_obj::LArray::<lean_obj::Obj>::from_vec(caps).into_obj()]
}

/// The values [`pack_captures`] packed.
pub fn unpack_captures(caps: &[lean_obj::Obj]) -> Vec<lean_obj::Obj> {
    use lean_obj::Value as _;
    lean_obj::LArray::<lean_obj::Obj>::cast_ref(&caps[0])
        .iter()
        .cloned()
        .collect()
}
