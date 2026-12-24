//! Lean's built-in simprocs that slean's `simp` has itself (`slean_meta_arena::simp::simproc`), called by their names:
//! each is one step of the engine's (spec 027 FR27), with the call's methods, context and state.
//!
//! Most of them read nothing of `SimpM` but its `MetaM`. Lean's compiler sees that, and leaves the rest out where it
//! calls one (`_redArg`): there's nothing in its place then. So these are asked with a `MetaM` ([`meta_simproc`],
//! [`meta_dsimproc`]), and the engine gets Lean's defaults for what it isn't told. Four look at the term alone, and have
//! only `Meta`'s state: they're written for both forms of a term, so nothing is asked ([`value`], [`rewritten`]).

use super::*;
use crate::meta::arena::simp_native::Op;
use crate::meta::form::MetaObjects;
use crate::simp::rewrite::exports::native_step;
use lean_types::derive::Inhabited as _;
use lean_types::lean::meta::tactic::simp::types::Context;
use slean_leanobj::form::{Kept, Term};
use slean_meta_arena::simp::simproc::{OwnSimproc, is_value};

fn own(decl: &str) -> OwnSimproc {
    OwnSimproc::of(decl).unwrap_or_else(|| panic!("the engine has no {decl}"))
}

/// The `Simproc` `decl` at `e`.
pub(crate) fn simproc(m: &mut SimpM<'_>, decl: &str, e: &Expr) -> R<Step> {
    native_step(m, e, Op::Simproc(own(decl)))
}

/// The `DSimproc` `decl` at `e`.
pub(crate) fn dsimproc(m: &mut SimpM<'_>, decl: &str, e: &Expr) -> R<TransformStep> {
    native_step(m, e, Op::DSimproc(own(decl)))
}

/// The `Simproc` `decl` at `e`, one that reads only `MetaM`.
pub(crate) fn meta_simproc(m: &mut MetaM<'_>, decl: &str, e: &Expr) -> R<Step> {
    in_simp(m, &Context::default_value(), |m| simproc(m, decl, e))
}

/// The `DSimproc` `decl` at `e`, one that reads only `MetaM`.
pub(crate) fn meta_dsimproc(m: &mut MetaM<'_>, decl: &str, e: &Expr) -> R<TransformStep> {
    in_simp(m, &Context::default_value(), |m| dsimproc(m, decl, e))
}

/// The `DSimproc` `decl` at `e`, one that reads `MetaM` and `simp`'s context.
pub(crate) fn dsimproc_in(
    m: &mut MetaM<'_>,
    ctx: &Context,
    decl: &str,
    e: &Expr,
) -> R<TransformStep> {
    in_simp(m, ctx, |m| dsimproc(m, decl, e))
}

/// `f` in `simp`'s context `ctx`, with an empty state and methods that nobody asks for.
fn in_simp<T>(m: &mut MetaM<'_>, ctx: &Context, f: impl FnOnce(&mut SimpM<'_>) -> R<T>) -> R<T> {
    use lean_obj::monad::{Layer, MonadHandle as _, ReaderLayer};
    let stats = lean_types::lean::meta::tactic::simp::types::Stats::default_value();
    let state = crate::simp::main::state_of_stats(&stats);
    let methods = crate::simp::rewrite::mk_default_methods_core(LArray::new());
    let run = |layer: &mut Layer<'_, _, _, _>| f(&mut ReaderLayer::new(&methods, layer.reborrow()));
    Layer::run(ctx, state, m.reborrow(), run).0
}

/// `Nat.isValue` and `Int.isPosValue` at `e`.
pub(crate) fn value(m: &mut MetaM<'_>, e: Expr) -> TransformStep {
    let mut kept = Kept::default();
    match is_value(&mut MetaObjects::new(&mut kept, m), Term(&e)) {
        true => TransformStep::done(e),
        false => dcontinue(),
    }
}

/// The simproc `by` at `e`: what `e` is rewritten to, and the proof.
pub(crate) fn rewritten(
    m: &mut MetaM<'_>,
    e: &Expr,
    by: impl for<'a> FnOnce(&mut MetaObjects<'a, '_, '_>, Term<'a>) -> Option<(Term<'a>, Term<'a>)>,
) -> Step {
    let mut kept = Kept::default();
    match by(&mut MetaObjects::new(&mut kept, m), Term(e)) {
        Some((to, proof)) => Step::visit(mk_result(to.0.clone(), Some(proof.0.clone()), true)),
        None => scontinue(),
    }
}
