//! `Lean.Elab.Tactic.Unfold` (`Lean/Elab/Tactic/Unfold.lean`): the `unfold` tactic.

use crate::m;
use crate::tactic::elab::tactic::basic::{get_main_goal, replace_main_goal, with_main_context};
use crate::tactic::elab::tactic::elab_term::elab_term_for_apply;
use crate::tactic::elab::tactic::location::{expand_opt_location, with_location};
use crate::tactic::meta::tactic::util::{throw_error, throw_tactic_ex};
use crate::tactic::names;
use crate::tactic::runtime::{TacticCtxOps, TacticOps, TacticResult};
use crate::tactic::syntax;
use lean_obj::LeanStatic;
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::tactic::location::Location;
use lean_types::lean::expr::{Expr, ExprApi, ExprView, FVarId};
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;

static NAME_UNFOLD: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_UNFOLD.set(names::simple("unfold"));
}

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

/// `unfoldLocalDecl declName fvarId`.
pub fn unfold_local_decl(
    t: &mut TacticM<'_>,
    decl_name: &Name,
    fvar_id: &FVarId,
) -> TacticResult<()> {
    let g = get_main_goal(t)?;
    let g2 = crate::tactic::meta::tactic::unfold::exports::unfold_local_decl(
        meta(t),
        g,
        fvar_id.clone(),
        decl_name.clone(),
    )?;
    replace_main_goal(t, &List::cons(g2, List::nil()))
}

/// `unfoldTarget declName`.
pub fn unfold_target(t: &mut TacticM<'_>, decl_name: &Name) -> TacticResult<()> {
    let g = get_main_goal(t)?;
    let g2 =
        crate::tactic::meta::tactic::unfold::exports::unfold_target(meta(t), g, decl_name.clone())?;
    replace_main_goal(t, &List::cons(g2, List::nil()))
}

/// `zetaDeltaLocalDecl declFVarId fvarId`.
pub fn zeta_delta_local_decl(
    t: &mut TacticM<'_>,
    decl_fvar_id: &FVarId,
    fvar_id: &FVarId,
) -> TacticResult<()> {
    let g = get_main_goal(t)?;
    let g2 = crate::tactic::meta::tactic::unfold::exports::zeta_delta_local_decl(
        meta(t),
        g,
        fvar_id.clone(),
        decl_fvar_id.clone(),
    )?;
    replace_main_goal(t, &List::cons(g2, List::nil()))
}

/// `zetaDeltaTarget declFVarId`.
pub fn zeta_delta_target(t: &mut TacticM<'_>, decl_fvar_id: &FVarId) -> TacticResult<()> {
    let g = get_main_goal(t)?;
    let g2 = crate::tactic::meta::tactic::unfold::exports::zeta_delta_target(
        meta(t),
        g,
        decl_fvar_id.clone(),
    )?;
    replace_main_goal(t, &List::cons(g2, List::nil()))
}

/// `evalUnfold`: `unfold c₁ ... cₙ at loc`, a constant or a `let` variable each.
pub fn eval_unfold(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let loc = expand_opt_location(&syntax::arg(stx, 2));
    for id in syntax::args(&syntax::arg(stx, 1)).iter() {
        unfold_go(t, id, &loc)?;
    }
    Ok(())
}

fn unfold_go(t: &mut TacticM<'_>, id: &Syntax, loc: &Location) -> TacticResult<()> {
    with_main_context(t, |t| {
        t.with_ref_tactic(id, |t| {
            // Unfolding acts on occurrences that are already in the goal, so deprecated constants are
            // not reported.
            let e = t.without_recover(|t| {
                crate::tactic::elab::tactic::basic::without_check_deprecated(t, |t| {
                    elab_term_for_apply(t, id, false)
                })
            })?;
            match e.view() {
                ExprView::Const { decl_name, .. } => {
                    let (n1, n2, n3) = (decl_name.clone(), decl_name.clone(), decl_name.clone());
                    with_location(
                        t,
                        loc,
                        move |t, f| unfold_local_decl(t, &n1, &f),
                        move |t| unfold_target(t, &n2),
                        move |t, g| {
                            let msg = m!("did not unfold '", n3.clone(), "'");
                            throw_tactic_ex(meta(t), NAME_UNFOLD.get(), &g, Some(&msg))
                        },
                    )
                }
                ExprView::Fvar { fvar_id } => {
                    let fvar_id = fvar_id.clone();
                    if !crate::meta::meta_basic::exports::fvar_id_is_let_var(
                        meta(t),
                        fvar_id.clone(),
                        false,
                    )? {
                        let msg = m!(
                            "Tactic `unfold` failed: Local variable `",
                            Expr::fvar(fvar_id.clone()),
                            "` has no definition"
                        );
                        return throw_error(meta(t), msg);
                    }
                    let (f1, f2) = (fvar_id.clone(), fvar_id);
                    let e2 = e.clone();
                    with_location(
                        t,
                        loc,
                        move |t, f| zeta_delta_local_decl(t, &f1, &f),
                        move |t| zeta_delta_target(t, &f2),
                        move |t, g| {
                            let msg = m!("did not unfold '", e2.clone(), "'");
                            throw_tactic_ex(meta(t), NAME_UNFOLD.get(), &g, Some(&msg))
                        },
                    )
                }
                _ => {
                    let g = get_main_goal(t)?;
                    let msg = m!(
                        "expression ",
                        e.clone(),
                        " is not a global or local constant"
                    );
                    throw_tactic_ex(meta(t), NAME_UNFOLD.get(), &g, Some(&msg))
                }
            }
        })
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    /// "unfold " ident+ (location)?
    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.unfold",
        decl = "Lean.Elab.Tactic.evalUnfold",
        lean_src = "Lean/Elab/Tactic/Unfold.lean:21",
        doc,
        range = "21:44-28:129",
        selection = "21:48-21:58"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalUnfold", boxed)]
    pub fn eval_unfold(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_unfold(t, stx)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.unfoldLocalDecl", boxed, red_arg(x0, x1, x3 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn unfold_local_decl(
        t: &mut TacticM<'_>,
        decl_name: Name,
        fvar_id: FVarId,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::unfold_local_decl(t, &decl_name, &fvar_id)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.unfoldTarget", boxed, red_arg(x0, x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn unfold_target(t: &mut TacticM<'_>, decl_name: Name) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::unfold_target(t, &decl_name)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.zetaDeltaLocalDecl", boxed, red_arg(x0, x1, x3 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn zeta_delta_local_decl(
        t: &mut TacticM<'_>,
        decl_fvar_id: FVarId,
        fvar_id: FVarId,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::zeta_delta_local_decl(t, &decl_fvar_id, &fvar_id)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.zetaDeltaTarget", boxed, red_arg(x0, x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn zeta_delta_target(t: &mut TacticM<'_>, decl_fvar_id: FVarId) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::zeta_delta_target(t, &decl_fvar_id)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Unfold.0.Lean.Elab.Tactic.evalUnfold.go",
        boxed
    )]
    pub fn eval_unfold_go(t: &mut TacticM<'_>, id: Syntax, loc: Location) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::unfold_go(t, &id, &loc)
    }
}
