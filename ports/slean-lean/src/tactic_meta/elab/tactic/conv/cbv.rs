//! `Lean.Elab.Tactic.Conv.Cbv` (`Lean/Elab/Tactic/Conv/Cbv.lean`): the `cbv` conv tactic, which
//! rewrites the left-hand side with the cbv evaluator.

use crate::core::rt::core_m::CoreOps;
use crate::tactic::runtime::TacticResult;
use lean_types::init::prelude::Syntax;
use lean_types::lean::meta::sym::simp::simp_m::ResultView;
use lean_types::monad::{MetaM, TacticM};

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

/// `evalCbv stx`: the goal's left-hand side evaluated by `cbv`, replaced by the result when it
/// changed (warning first under `cbv.warning`).
pub fn eval_cbv(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    crate::tactic::elab::tactic::basic::with_main_context(t, |t| {
        let opts = meta(t).inner().options().clone();
        if crate::data::data::options::get(
            &opts,
            crate::lean_globals::lean::meta::tactic::cbv::main::WARNING.get(),
        ) {
            crate::core::rt::log::log_warning_at(
                meta(t),
                stx,
                crate::core::rt::message::of_str(
                    "The `cbv` usage warning option is enabled. Disable it by setting `set_option cbv.warning false`.",
                ),
            )?;
        }
        let lhs = crate::tactic::elab::tactic::conv::basic::get_lhs(t)?;
        let eval_result = crate::tactic_meta::meta::tactic::cbv::main::cbv_entry(meta(t), &lhs)?;
        match eval_result.view() {
            ResultView::Step { e_prime, proof, .. } => {
                crate::tactic::elab::tactic::conv::basic::update_lhs(
                    t,
                    e_prime.clone(),
                    proof.clone(),
                )
            }
            _ => Ok(()),
        }
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.Conv.cbv",
        decl = "Lean.Elab.Tactic.Conv.evalCbv",
        lean_src = "Lean/Elab/Tactic/Conv/Cbv.lean:19"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalCbv", boxed, types(ret = "()"))]
    pub fn eval_cbv(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<lean_obj::Obj> {
        crate::tactic_meta::init_ports();
        super::eval_cbv(t, &stx).map(|()| lean_obj::Obj::boxed(0))
    }
}
