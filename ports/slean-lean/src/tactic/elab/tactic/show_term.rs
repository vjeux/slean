//! Port of Lean v4.36.0's `Lean.Elab.Tactic.ShowTerm` (Lean/Elab/Tactic/ShowTerm.lean): the
//! `show_term tac` tactic and the `show_term e` term elaborator, which suggest the term they
//! built.

use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::elab::tactic::basic::{eval_tactic, get_main_goal, with_main_context};
use crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax;
use crate::tactic::runtime::{TacticOps, TacticResult};
use lean_obj::{LeanStatic, Nat};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::expr::Expr;
use lean_types::monad::{MetaM, TacticM, TermM};
use lean_types::prelude::*;

static K_SHOW_TERM: LeanStatic<Name> = LeanStatic::new();
static K_SHOW_TERM_ELAB_IMPL: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    K_SHOW_TERM.set(crate::tactic::elab::deriving::dotted(&[
        "Lean", "Parser", "Tactic", "showTerm",
    ]));
    K_SHOW_TERM_ELAB_IMPL.set(crate::tactic::elab::deriving::dotted(&[
        "Lean",
        "Parser",
        "Term",
        "showTermElabImpl",
    ]));
}

fn meta<'m, 'a>(t: &'m mut TacticM<'a>) -> &'m mut MetaM<'a> {
    t.inner_mut().inner_mut()
}

fn get_ref(m: &MetaM<'_>) -> Syntax {
    m.inner().ctx().r#ref().clone()
}

/// `evalShowTerm`: `show_term tac` runs `tac`, then suggests `exact e` for the term it built.
pub fn eval_show_term(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), K_SHOW_TERM.get()) {
        return throw_unsupported_syntax();
    }
    let tk = slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(0));
    let tac = slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(1));
    with_main_context(t, |t| {
        let g = get_main_goal(t)?;
        let initial_state = t.save_state()?;
        eval_tactic(t, tac)?;
        let e = meta(t).instantiate_mvars(Expr::mvar(g));
        let e = crate::tactic::calls::head_beta(e);
        let orig_span = get_ref(meta(t));
        crate::tactic_meta::meta::tactic::try_this::exports::add_exact_suggestion(
            t,
            tk,
            e,
            lean_types::Option::some(orig_span),
            false,
            lean_types::Option::none(),
            lean_types::Option::some(initial_state),
            true,
        )?;
        Ok(())
    })
}

/// `elabShowTerm`: `show_term e` elaborates `e` against the expected type, then suggests the term
/// it built.
pub fn elab_show_term(
    t: &mut TermM<'_>,
    stx: &Syntax,
    ty: lean_types::Option<Expr>,
) -> MetaResult<Expr> {
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        K_SHOW_TERM_ELAB_IMPL.get(),
    ) {
        return throw_unsupported_syntax();
    }
    let tk = slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(0));
    let term = slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(1));
    let e = crate::elab::term::term_elab_m::elab_term_ensuring_type(
        t,
        term,
        ty,
        true,
        true,
        lean_types::Option::none(),
    )?;
    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(t, false)?;
    let m: &mut MetaM<'_> = t.inner_mut();
    let shown = m.instantiate_mvars(e.clone());
    let shown = crate::tactic::calls::head_beta(shown);
    let orig_span = get_ref(m);
    crate::tactic_meta::meta::tactic::try_this::exports::add_term_suggestion(
        m,
        tk,
        shown,
        lean_types::Option::some(orig_span),
        lean_obj::LString::new("Try this:"),
        lean_types::Option::none(),
    )?;
    Ok(e)
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.showTerm",
        decl = "Lean.Elab.Tactic.ShowTerm.evalShowTerm",
        lean_src = "Lean/Elab/Tactic/ShowTerm.lean:13",
        range = "13:27-19:31",
        selection = "13:31-13:43"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.ShowTerm.evalShowTerm", boxed)]
    pub fn eval_show_term(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_show_term(t, &stx)
    }

    /// Implementation of `show_term` term elaborator.
    #[lean_obj::builtin_term_elab(
        "Lean.Parser.Term.showTermElabImpl",
        decl = "Lean.Elab.Tactic.ShowTerm.elabShowTerm",
        lean_src = "Lean/Elab/Tactic/ShowTerm.lean:22",
        doc,
        doc_end = " ",
        range = "22:38-28:34",
        selection = "22:42-22:54"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.ShowTerm.elabShowTerm", boxed)]
    pub fn elab_show_term(
        t: &mut TermM<'_>,
        stx: Syntax,
        ty: lean_types::Option<Expr>,
    ) -> MetaResult<Expr> {
        crate::tactic::init_ports();
        super::elab_show_term(t, &stx, ty)
    }
}
