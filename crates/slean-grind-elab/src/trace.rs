//! Port of Lean v4.36.0's `src/Lean/Elab/Tactic/Grind/Trace.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0), the part without syntax quotations: `withTracing`.
//!
//! Stay Lean's: `symInit` and `evalFinishTrace`, which build the `grind` script they suggest from
//! quotations.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::runtime::{Res, with_ctx};
use lean_obj::{Obj, Value};
use lean_types::init::grind::config::ConfigApi;
use lean_types::lean::elab::tactic::grind::basic::ContextApi;
use lean_types::lean::meta::tactic::grind::types::ContextApi as GrindContextApi;
use lean_types::monad::GrindTacticM;

/// `withTracing x`: `x` with grind's `trace` configuration on.
pub fn with_tracing<R>(
    t: &mut GrindTacticM<'_>,
    x: impl FnOnce(&mut GrindTacticM<'_>) -> Res<R>,
) -> Res<R> {
    let c = t.ctx().clone();
    let gctx = c.ctx().clone();
    let config = gctx.config().clone().with_trace(true);
    let c = c.with_ctx(gctx.with_config(config));
    with_ctx(t, &c, x)
}

/// The export of `withTracing`: `x` is the Lean closure.
pub fn entry_with_tracing(t: &mut GrindTacticM<'_>, x: Obj) -> Res<Obj> {
    let x = lean_obj::closure::Closure::from_obj(x);
    with_tracing(t, |t| {
        x.call(t, vec![])
            .map_err(lean_types::lean::exception::Exception::from_obj)
    })
}
