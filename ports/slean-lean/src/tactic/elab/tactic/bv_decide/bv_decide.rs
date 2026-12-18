//! Port of Lean v4.33.1's `src/Lean/Elab/Tactic/BVDecide/BVDecide.lean` (Copyright (c) 2024
//! Lean FRO, LLC, Apache 2.0): the `bv_decide` frontend itself.

use super::{elab_config, opt_config_arg, with_temp_file};
use crate::core::rt::names::name_dotted;
use crate::tactic::runtime::TacticResult;
use crate::tactic::syntax;
use lean_types::init::prelude::Syntax;
use lean_types::monad::TacticM;

/// `evalBvDecide`: `bv_decide config`, the main goal closed by bitblasting (the LRAT proof in a
/// temporary file).
pub fn eval_bv_decide(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let Some(cfg) = syntax::is_node_of(stx, &name_dotted("Lean.Parser.Tactic.bvDecide"), 2)
        .then(|| opt_config_arg(stx, 1))
        .flatten()
    else {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    let cfg = elab_config(t, cfg)?;
    with_temp_file(t, move |t, _handle, lrat_file| {
        let ctx = crate::sym::bv_decide::tactic_context::tactic_context_new(
            t.inner_mut(),
            lrat_file,
            cfg,
        )?;
        crate::tactic::elab::tactic::basic::lift_meta_finishing_tactic(t, move |m, g| {
            crate::sym::bv_decide::main::bv_decide(m, &g, &ctx).map(drop)
        })
    })
}

/// `evalBvDecide`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.bvDecide",
    decl = "Lean.Elab.Tactic.BVDecide.evalBvDecide",
    lean_src = "Lean/Elab/Tactic/BVDecide/BVDecide.lean:22"
)]
#[lean_obj::lean_export("Lean.Elab.Tactic.BVDecide.evalBvDecide", boxed)]
pub fn entry_eval_bv_decide(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
    crate::tactic::init_ports();
    eval_bv_decide(t, &stx)
}
