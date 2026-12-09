//! The inner layers of grind's monad handles (lean-types' `GoalM`, spec 025 FR9), for calling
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

/// `throwError msg`: an error at the current reference with the full message context.
pub fn throw_error<T>(g: &mut GoalM<'_>, msg: lean_types::lean::message::MessageData) -> Res<T> {
    use slean_core::rt::core_m::CoreOps;
    use slean_core::rt::trace::TraceM;
    let r = core(g).ref_();
    let msg = meta(g).add_message_context(msg)?;
    Err(lean_types::lean::exception::Exception::error(r, msg))
}

/// `isTracingEnabledFor cls`.
pub fn is_tracing_enabled(g: &mut GoalM<'_>, cls: &lean_types::init::prelude::Name) -> bool {
    slean_core::rt::trace::is_tracing_enabled_for(core(g), cls)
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
    slean_core::rt::trace::add_trace(meta(g), cls, m)
}

/// `reportIssue! msg` (`Sym.reportIssueIfVerbose`).
pub fn report_issue(g: &mut GoalM<'_>, msg: lean_types::lean::message::MessageData) -> Res<()> {
    lean_calls::lean::meta::sym::sym_m::report_issue_if_verbose(sym(g), msg).map(|_| ())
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
    let r = lean_calls::lean::metavar_context::instantiate_m_vars_core(mctx, e);
    let (e, mctx) = (r.fst().clone(), r.snd().clone());
    m.state().update(|st| st.with_mctx(mctx));
    e
}
