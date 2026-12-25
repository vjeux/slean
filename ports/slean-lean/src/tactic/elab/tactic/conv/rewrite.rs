//! `Lean.Elab.Tactic.Conv.Rewrite` (`Lean/Elab/Tactic/Conv/Rewrite.lean`): `rw`/`rewrite` in
//! `conv` mode.

use crate::tactic::elab::tactic::basic::{get_main_goal, replace_main_goal, with_main_context};
use crate::tactic::elab::tactic::conv::basic::{get_lhs, update_lhs};
use crate::tactic::elab::tactic::rewrite::{
    default_rewrite_config, elab_rewrite, finish_elab_rewrite, with_synthesize,
};
use crate::tactic::runtime::TacticResult;
use crate::tactic::syntax;
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::List;
use lean_types::init::prelude::Syntax;
use lean_types::lean::meta::tactic::rewrite::RewriteResultApi;
use lean_types::monad::{TacticFamily, TacticM};
use lean_types::prelude::*;

/// `evalRewrite`: `rewrite [rules]` on the left-hand side.
pub fn eval_rewrite(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let config = crate::tactic::elab::tactic::config_elabs::elab_rewrite_config(
        t,
        syntax::arg(stx, 1),
        default_rewrite_config(),
        true,
    )?;
    let x = Closure::monadic_over::<TacticFamily, _>(config, 2, move |t, config, mut args| {
        let term = Syntax::from_obj(args.pop().expect("two arguments"));
        let symm = args.pop().expect("two arguments").unbox() == Some(1);
        let cfg = config.clone();
        let r: TacticResult<()> = with_main_context(t, |t| {
            let r = with_synthesize(t, |t| {
                let g = get_main_goal(t)?;
                let lhs = get_lhs(t)?;
                elab_rewrite(t, &g, &lhs, &term, symm, &cfg)
            })?;
            let r = finish_elab_rewrite(t.inner_mut().inner_mut(), r)?;
            update_lhs(t, r.e_new().clone(), r.eq_proof().clone())?;
            let g = get_main_goal(t)?;
            let mut gs = vec![g];
            gs.extend(r.mvar_ids().iter().cloned());
            replace_main_goal(t, &List::from_vec(gs))
        });
        r.map(|()| Obj::boxed(0)).map_err(|e| e.into_obj())
    });
    crate::tactic::elab::tactic::rewrite::exports::with_rw_rules_seq(
        t,
        syntax::arg(stx, 0),
        &syntax::arg(stx, 2),
        x.into_obj(),
    )
    .map(drop)
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.Conv.rewrite",
        decl = "Lean.Elab.Tactic.Conv.evalRewrite",
        lean_src = "Lean/Elab/Tactic/Conv/Rewrite.lean:14",
        range = "14:50-21:52",
        selection = "14:54-14:65"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalRewrite", boxed)]
    pub fn eval_rewrite(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_rewrite(t, stx)
    }
}
