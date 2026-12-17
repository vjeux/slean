//! `Lean.Elab.Tactic.Generalize` (`Lean/Elab/Tactic/Generalize.lean`): the `generalize` tactic.

use crate::meta::basic::{MetaOps, TransparencyMode};
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::{get_main_goal, replace_main_goal, with_main_context};
use crate::tactic::elab::tactic::elab_term::{elab_term, get_fvar_ids};
use crate::tactic::elab::tactic::location::expand_opt_location;
use crate::tactic::meta::tactic::fvar_subst;
use crate::tactic::runtime::{TacticOps, TacticResult};
use crate::tactic::syntax;
use lean_types::List;
use lean_types::init::prelude::Syntax;
use lean_types::lean::elab::tactic::location::LocationView;
use lean_types::lean::expr::{Expr, ExprApi, FVarId};
use lean_types::lean::meta::tactic::generalize::{GeneralizeArg, GeneralizeArgApi};
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

/// `getLocalHyps`: the context's free variables, implementation details excepted.
pub fn get_local_hyps(m: &MetaM<'_>) -> Vec<FVarId> {
    use lean_types::lean::local_context::{LocalDeclKind, LocalDeclView};
    let lctx = m.lctx();
    calls::lctx_decls(&lctx)
        .into_iter()
        .filter_map(|d| match d.view() {
            LocalDeclView::Cdecl { fvar_id, kind, .. }
            | LocalDeclView::Ldecl { fvar_id, kind, .. }
                if kind == LocalDeclKind::Default =>
            {
                Some(fvar_id.clone())
            }
            _ => None,
        })
        .collect()
}

/// `evalGeneralize`: `generalize h : e = x, ... at loc`.
pub fn eval_generalize(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    with_main_context(t, |t| {
        let mut x_idents = Vec::new();
        let mut h_idents = Vec::new();
        let mut args = Vec::new();
        for arg in syntax::sep_args(&syntax::arg(stx, 1)) {
            let h0 = syntax::arg(&arg, 0);
            let h_name = if syntax::is_none(&h0) {
                None
            } else {
                let h = syntax::arg(&h0, 0);
                let n = syntax::get_id(&h);
                h_idents.push(h);
                Some(n)
            };
            let expr = elab_term(t, &syntax::arg(&arg, 1), None, false)?;
            let x = syntax::arg(&arg, 3);
            let x_name = syntax::get_id(&x);
            x_idents.push(x);
            args.push(GeneralizeArg::mk(
                expr,
                lean_types::Option::some(x_name),
                match h_name {
                    Some(n) => lean_types::Option::some(n),
                    None => lean_types::Option::none(),
                },
            ));
        }
        let loc = expand_opt_location(&syntax::arg(stx, 2));
        let hyps = match loc.view() {
            LocationView::Targets { hypotheses, .. } => {
                let hs: Vec<Syntax> = hypotheses.iter().cloned().collect();
                get_fvar_ids(t, &hs)?
            }
            LocationView::Wildcard => get_local_hyps(meta(t)),
            _ => unreachable!(),
        };
        let g = get_main_goal(t)?;
        t.with_mvar_context_tactic(&g, |t| {
            let (_, new_vars, g) = crate::tactic::meta::tactic::generalize::generalize_hyp(
                meta(t),
                &g,
                &args,
                &hyps,
                fvar_subst::empty(),
                TransparencyMode::Instances,
            )?;
            t.with_mvar_context_tactic(&g, |t| {
                let ids = x_idents.iter().chain(h_idents.iter());
                for (v, id) in new_vars.iter().zip(ids) {
                    calls::add_local_var_info(t.inner_mut(), id.clone(), Expr::fvar(v.clone()))?;
                }
                replace_main_goal(t, &List::cons(g.clone(), List::nil()))
            })
        })
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.generalize",
        decl = "Lean.Elab.Tactic.evalGeneralize",
        lean_src = "Lean/Elab/Tactic/Generalize.lean:17",
        range = "17:48-40:32",
        selection = "17:52-17:66"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalGeneralize", boxed)]
    pub fn eval_generalize(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_generalize(t, &stx)
    }
}
