//! `Lean.Elab.Tactic.Split` (`Lean/Elab/Tactic/Split.lean`): the `split` tactic. Its error
//! helpers (the `where` functions, with their lazy hints) are the compiled originals.

use crate::elab::tactic::basic::lift_meta_tactic;
use crate::elab::tactic::elab_term::get_fvar_id;
use crate::elab::tactic::location::expand_opt_location;
use crate::names;
use crate::runtime::TacticResult;
use crate::syntax;
use lean_calls::lean::elab::tactic::split as split_calls;
use lean_calls::lean::meta::tactic::split::{split_local_decl_q, split_target_q};
use lean_obj::{LArray, LeanStatic};
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::tactic::location::LocationView;
use lean_types::lean::expr::{FVarId, MVarId};
use lean_types::monad::TacticM;
use lean_types::prelude::*;

static KIND_SPLIT: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    KIND_SPLIT.set(
        ["Lean", "Parser", "Tactic", "split"]
            .iter()
            .fold(names::anonymous(), |n, s| {
                lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
            }),
    );
}

/// `evalSplit`: `split`, `split at h` or `split at *`.
pub fn eval_split(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    // `split $t:term $[at $loc]?`: a term to split is not supported.
    if syntax::is_node_of(stx, KIND_SPLIT.get(), 3) {
        if let Some(term) = syntax::get_optional(&syntax::arg(stx, 1)) {
            let loc = syntax::get_optional(&syntax::arg(stx, 2)).map(|l| syntax::arg(&l, 1));
            let loc = match loc {
                Some(l) => lean_types::Option::some(l),
                None => lean_types::Option::none(),
            };
            // A `TSyntax` is its syntax at runtime.
            let tsyn =
                lean_types::init::prelude::TSyntax::from_obj(lean_obj::Value::into_obj(term));
            return split_calls::throw_term_unsupported(t, tsyn, loc).map(drop);
        }
    }
    let loc_stx = syntax::arg(stx, 2);
    let loc = expand_opt_location(&loc_stx);
    match loc.view() {
        LocationView::Targets {
            hypotheses,
            r#type: simplify_target,
        } => {
            let hyps: Vec<Syntax> = hypotheses.iter().cloned().collect();
            if (!hyps.is_empty() && simplify_target) || hyps.len() > 1 {
                return split_calls::throw_multiple_locations_at::<lean_obj::Obj>(
                    t.inner_mut().inner_mut(),
                    &loc_stx,
                    simplify_target,
                    LArray::from_vec(hyps),
                )
                .map(drop);
            }
            if simplify_target {
                lift_meta_tactic(t, |m, g| {
                    match split_target_q(m, g.clone(), true, false)?.get() {
                        Some(gs) => Ok(gs.clone()),
                        None => split_calls::throw_could_not_split_goal(m, g),
                    }
                })
            } else {
                let fvar_id = get_fvar_id(t, &hyps[0])?;
                lift_meta_tactic(t, |m, g| {
                    match split_local_decl_q(m, g.clone(), fvar_id.clone())?.get() {
                        Some(gs) => Ok(gs.clone()),
                        None => split_calls::throw_could_not_split_hyp(m, fvar_id, g),
                    }
                })
            }
        }
        LocationView::Wildcard => lift_meta_tactic(t, |m, g| {
            let fvar_ids: Vec<FVarId> =
                lean_calls::lean::meta::tactic::util::get_nondep_prop_hyps(m, g.clone())?
                    .iter()
                    .cloned()
                    .collect();
            for f in &fvar_ids {
                if let Some(gs) = split_local_decl_q(m, g.clone(), f.clone())?.get() {
                    return Ok(gs.clone());
                }
            }
            match split_target_q(m, g.clone(), true, false)?.get() {
                Some(gs) => Ok(gs.clone()),
                None => split_calls::throw_could_not_split_wildcard::<List<MVarId>>(
                    m,
                    LArray::from_vec(fvar_ids),
                    g,
                ),
            }
        }),
    }
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    pub fn eval_split(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::init_ports();
        super::eval_split(t, &stx)
    }
}
