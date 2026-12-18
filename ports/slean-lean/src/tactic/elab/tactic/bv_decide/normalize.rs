//! Port of Lean v4.33.1's `src/Lean/Elab/Tactic/BVDecide/Normalize.lean` (Copyright (c) 2024
//! Lean FRO, LLC, Apache 2.0): the `bv_normalize` tactic.

use super::{elab_config, meta, opt_config_arg};
use crate::core::rt::names::name_dotted;
use crate::tactic::runtime::TacticResult;
use crate::tactic::syntax;
use lean_types::List;
use lean_types::init::prelude::Syntax;
use lean_types::monad::TacticM;
use lean_types::prelude::*;

/// `evalBVNormalize`: `bv_normalize config`, the main goal replaced by its preprocessed form
/// (closed when the preprocessing closes it).
pub fn eval_bv_normalize(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let Some(cfg) = syntax::is_node_of(stx, &name_dotted("Lean.Parser.Tactic.bvNormalize"), 2)
        .then(|| opt_config_arg(stx, 1))
        .flatten()
    else {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    let cfg = elab_config(t, cfg)?;
    let g = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
    match crate::sym::bv_decide::normalize::bv_normalize(meta(t), g, &cfg)? {
        Some(goal) => {
            crate::tactic::elab::tactic::basic::replace_main_goal(t, &List::cons(goal, List::nil()))
        }
        None => crate::tactic::elab::tactic::basic::replace_main_goal(t, &List::nil()),
    }
}

/// `evalBVNormalize`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.bvNormalize",
    decl = "_private.Lean.Elab.Tactic.BVDecide.Normalize.0.Lean.Elab.Tactic.BVDecide.Normalize.evalBVNormalize",
    lean_src = "Lean/Elab/Tactic/BVDecide/Normalize.lean:14"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.BVDecide.Normalize.0.Lean.Elab.Tactic.BVDecide.Normalize.evalBVNormalize",
    boxed
)]
pub fn entry_eval_bv_normalize(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
    crate::tactic::init_ports();
    eval_bv_normalize(t, &stx)
}
