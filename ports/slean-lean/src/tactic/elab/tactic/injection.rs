//! `Lean.Elab.Tactic.Injection` (`Lean/Elab/Tactic/Injection.lean`): the `injection` and
//! `injections` tactics.

use crate::m;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::{get_name_of_ident_prime, lift_meta_tactic};
use crate::tactic::elab::tactic::elab_term::elab_as_fvar;
use crate::tactic::meta::tactic::util::throw_tactic_ex;
use crate::tactic::names;
use crate::tactic::runtime::TacticResult;
use crate::tactic::syntax;
use lean_obj::{LeanStatic, Nat};
use lean_types::List;
use lean_types::containers::ListView;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::expr::MVarId;
use lean_types::lean::meta::tactic::injection::{InjectionResultView, InjectionsResultView};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;
use slean_rt::containers::TreeSetExt;

static NAME_INJECTION: LeanStatic<Name> = LeanStatic::new();
static NAME_INJECTIONS: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_INJECTION.set(names::simple("injection"));
    NAME_INJECTIONS.set(names::simple("injections"));
}

/// `getInjectionNewIds stx`: the names of ` with x y ...`.
fn get_injection_new_ids(stx: &Syntax) -> List<Name> {
    if syntax::is_none(stx) {
        return List::nil();
    }
    let ids: Vec<Name> = syntax::args(&syntax::arg(stx, 1))
        .iter()
        .map(get_name_of_ident_prime)
        .collect();
    List::from_vec(ids)
}

/// `checkUnusedIds tacticName mvarId unusedIds`.
fn check_unused_ids(
    m: &mut MetaM<'_>,
    tactic_name: &Name,
    mvar_id: &MVarId,
    unused: &List<Name>,
) -> MetaResult<()> {
    if matches!(unused.view(), ListView::Nil) {
        return Ok(());
    }
    let names: Vec<Name> = unused.iter().cloned().collect();
    let msg = m!(
        "too many identifiers provided, unused: ",
        calls::message_of_name_list(&names)
    );
    throw_tactic_ex(m, tactic_name, mvar_id, Some(&msg))
}

/// `tryAssumption mvarId`: no goals when `assumption` closes it.
fn try_assumption(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<List<MVarId>> {
    if crate::tactic::meta::tactic::assumption::assumption_core(m, mvar_id)? {
        Ok(List::nil())
    } else {
        Ok(List::cons(mvar_id.clone(), List::nil()))
    }
}

/// `evalInjection`: `injection e with x y ...`.
pub fn eval_injection(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let fvar_id = elab_as_fvar(t, &syntax::arg(stx, 1), None)?;
    let ids = get_injection_new_ids(&syntax::arg(stx, 2));
    lift_meta_tactic(t, |m, g| {
        let r = crate::tactic::meta::tactic::injection::injection(m, &g, &fvar_id, ids.clone())?;
        match r.view() {
            InjectionResultView::Solved => {
                check_unused_ids(m, NAME_INJECTION.get(), &g, &ids)?;
                Ok(List::nil())
            }
            InjectionResultView::Subgoal {
                mvar_id,
                remaining_names,
                ..
            } => {
                check_unused_ids(m, NAME_INJECTION.get(), &g, remaining_names)?;
                try_assumption(m, mvar_id)
            }
            _ => unreachable!(),
        }
    })
}

/// `evalInjections`: `injections x y ...`.
pub fn eval_injections(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let ids: Vec<Name> = syntax::args(&syntax::arg(stx, 1))
        .iter()
        .map(get_name_of_ident_prime)
        .collect();
    let ids = List::from_vec(ids);
    lift_meta_tactic(t, |m, g| {
        let r = crate::tactic::meta::tactic::injection::exports::injections(
            m,
            g.clone(),
            ids.clone(),
            Nat::small(5),
            TreeSet::empty(),
        )?;
        match r.view() {
            InjectionsResultView::Solved => {
                check_unused_ids(m, NAME_INJECTIONS.get(), &g, &ids)?;
                Ok(List::nil())
            }
            InjectionsResultView::Subgoal {
                mvar_id,
                remaining_names,
                ..
            } => {
                check_unused_ids(m, NAME_INJECTIONS.get(), &g, remaining_names)?;
                try_assumption(m, mvar_id)
            }
            _ => unreachable!(),
        }
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.injection",
        decl = "Lean.Elab.Tactic.evalInjection",
        lean_src = "Lean/Elab/Tactic/Injection.lean:30",
        range = "30:30-37:103",
        selection = "30:34-30:47"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalInjection", boxed)]
    pub fn eval_injection(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_injection(t, stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.injections",
        decl = "Lean.Elab.Tactic.evalInjections",
        lean_src = "Lean/Elab/Tactic/Injection.lean:39",
        range = "39:31-44:102",
        selection = "39:35-39:49"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalInjections", boxed)]
    pub fn eval_injections(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_injections(t, stx)
    }
}
