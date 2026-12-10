//! Port of Lean v4.36.0's `src/Lean/Elab/Tactic/Grind/Config.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0), the part written by hand: `withConfigItems`.
//!
//! Stay Lean's: the configuration elaborators the module's macros generate
//! (`declare_term_config_elab`, `make_elab_grind_config`) and `elabConfigItems`, which hands one
//! of them a Lean closure.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::runtime::{Res, term, with_ctx};
use lean_obj::LArray;
use lean_obj::Value;
use lean_types::init::prelude::Syntax;
use lean_types::lean::elab::tactic::grind::basic::ContextApi;
use lean_types::lean::meta::tactic::grind::types::ContextApi as GrindContextApi;
use lean_types::monad::GrindTacticM;

/// `withConfigItems items k`: `k` with the configuration items applied to grind's configuration.
pub fn with_config_items<R>(
    t: &mut GrindTacticM<'_>,
    items: LArray<Syntax>,
    k: impl FnOnce(&mut GrindTacticM<'_>) -> Res<R>,
) -> Res<R> {
    if items.len() == 0 {
        return k(t);
    }
    let config = t.ctx().ctx().config().clone();
    let config =
        lean_calls::lean::elab::tactic::grind::config::elab_config_items(term(t), config, items)?;
    let c = t.ctx().clone();
    let gctx = c.ctx().clone().with_config(config);
    let c = c.with_ctx(gctx);
    with_ctx(t, &c, k)
}

/// The export of `withConfigItems`: `k` is the Lean closure.
pub fn entry_with_config_items(
    t: &mut GrindTacticM<'_>,
    items: LArray<Syntax>,
    k: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    let k = lean_obj::closure::Closure::from_obj(k);
    with_config_items(t, items, |t| {
        k.call(t, vec![])
            .map_err(lean_types::lean::exception::Exception::from_obj)
    })
}
