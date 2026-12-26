//! `Lean.Elab.Tactic.Location` (`Lean/Elab/Tactic/Location.lean`): the `at h₁ h₂ ⊢` / `at *`
//! locations of tactics (`expandLocation`, `expandOptLocation`).
//! `withLocation` too, with `withSaveInfoContext` (Lean/Elab/InfoTree/Main.lean) in Rust.

use crate::tactic::names;
use crate::tactic::syntax;
use lean_obj::{LArray, LeanStatic};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::tactic::location::{Location, LocationApi};
use lean_types::prelude::*;

static KIND_LOCATION: LeanStatic<Name> = LeanStatic::new();
static KIND_WILDCARD: LeanStatic<Name> = LeanStatic::new();
static KIND_TYPE: LeanStatic<Name> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    KIND_LOCATION.set(dotted(&["Lean", "Parser", "Tactic", "location"]));
    KIND_WILDCARD.set(dotted(&["Lean", "Parser", "Tactic", "locationWildcard"]));
    KIND_TYPE.set(dotted(&["Lean", "Parser", "Tactic", "locationType"]));
}

/// `expandLocation stx`: ` at *`, or the hypotheses and whether `⊢` occurs.
pub fn expand_location(stx: &Syntax) -> Location {
    let arg = syntax::arg(stx, 1);
    if syntax::kind(&arg) == *KIND_WILDCARD.get() {
        return Location::wildcard();
    }
    let hyps = syntax::args(&syntax::arg(&arg, 0));
    let hypotheses: Vec<Syntax> = hyps
        .iter()
        .filter(|h| syntax::kind(h) != *KIND_TYPE.get())
        .cloned()
        .collect();
    let num_turnstiles = hyps.len() - hypotheses.len();
    Location::targets(LArray::from_vec(hypotheses), num_turnstiles > 0)
}

/// `expandOptLocation stx`: no location is the target alone.
pub fn expand_opt_location(stx: &Syntax) -> Location {
    if syntax::is_none(stx) {
        Location::targets(LArray::new(), true)
    } else {
        expand_location(&syntax::arg(stx, 0))
    }
}

/// `$[$loc:location]?` in a pattern, and what `expandOptLocation (mkOptionalNode loc)` makes of it:
/// `None` where the pattern fails.
pub fn match_opt_location(stx: &Syntax) -> Option<Location> {
    Some(
        match syntax::match_optional_kind(stx, KIND_LOCATION.get())? {
            Some(loc) => expand_location(&loc),
            None => Location::targets(LArray::new(), true),
        },
    )
}

/// `$[at $loc]?` in a pattern: `None` where it fails.
pub fn match_opt_at(stx: &Syntax) -> Option<Option<Syntax>> {
    Some(syntax::match_optional_kind(stx, KIND_LOCATION.get())?.map(|l| syntax::arg(&l, 1)))
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Tactic.expandLocation", boxed)]
    pub fn expand_location(stx: &Syntax) -> Location {
        crate::tactic::init_ports();
        super::expand_location(stx)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.expandOptLocation", boxed)]
    pub fn expand_opt_location(stx: &Syntax) -> Location {
        crate::tactic::init_ports();
        super::expand_opt_location(stx)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.withLocation", boxed)]
    pub fn with_location(
        t: &mut lean_types::monad::TacticM<'_>,
        loc: &Location,
        at_local: lean_obj::Obj,
        at_target: lean_obj::Obj,
        failed: lean_obj::Obj,
    ) -> crate::tactic::runtime::TacticResult<()> {
        use lean_obj::closure::Closure;
        use lean_obj::{Obj, Value};
        use lean_types::lean::exception::Exception;
        crate::tactic::init_ports();
        let (at_local, at_target, failed) = (
            Closure::from_obj(at_local),
            Closure::from_obj(at_target),
            Closure::from_obj(failed),
        );
        let call = |t: &mut lean_types::monad::TacticM<'_>, f: &Closure, args: Vec<Obj>| {
            f.call(t, args).map(drop).map_err(Exception::from_obj)
        };
        super::with_location(
            t,
            loc,
            |t, f| call(t, &at_local, vec![f.into_obj()]),
            |t| call(t, &at_target, vec![]),
            |t, g| call(t, &failed, vec![g.into_obj()]),
        )
    }
}

/// `withLocation loc atLocal atTarget failed`: each hypothesis, then the target; with `*`, the
/// target then the hypotheses in reverse (implementation details skipped), each under
/// `withSaveInfoContext` and backtracking when it fails, `failed` when nothing worked.
pub fn with_location(
    t: &mut lean_types::monad::TacticM<'_>,
    loc: &Location,
    at_local: impl Fn(
        &mut lean_types::monad::TacticM<'_>,
        lean_types::lean::expr::FVarId,
    ) -> crate::tactic::runtime::TacticResult<()>,
    at_target: impl Fn(&mut lean_types::monad::TacticM<'_>) -> crate::tactic::runtime::TacticResult<()>,
    failed: impl Fn(
        &mut lean_types::monad::TacticM<'_>,
        lean_types::lean::expr::MVarId,
    ) -> crate::tactic::runtime::TacticResult<()>,
) -> crate::tactic::runtime::TacticResult<()> {
    use crate::meta::basic::MetaOps;
    use crate::tactic::elab::tactic::basic::{
        get_main_goal, try_tactic, with_main_context, with_save_info_context,
    };
    use crate::tactic::runtime::TacticOps;
    use lean_types::lean::elab::tactic::location::LocationView;
    match loc.view() {
        LocationView::Targets { hypotheses, r#type } => {
            for hyp in hypotheses.iter() {
                with_main_context(t, |t| {
                    let f = crate::tactic::elab::tactic::elab_term::get_fvar_id(t, hyp)?;
                    at_local(t, f)
                })?;
            }
            if r#type {
                with_main_context(t, |t| at_target(t))?;
            }
            Ok(())
        }
        LocationView::Wildcard => {
            let worked = try_tactic(t, |t| {
                with_save_info_context(t, |t| with_main_context(t, |t| at_target(t)))
            })?;
            // `try getMainGoal catch _ => return ()`: `atTarget` closed the goal.
            let Some(g) = t.try_catch_restore(|t| get_main_goal(t).map(Some), |_, _| Ok(None))?
            else {
                return Ok(());
            };
            t.with_mvar_context_tactic(&g, |t| {
                let mut worked = worked;
                let fvars =
                    crate::data::vocab::local_context::get_fvar_ids(t.inner().inner().lctx());
                let fvars: Vec<lean_types::lean::expr::FVarId> = fvars.iter().cloned().collect();
                for f in fvars.iter().rev() {
                    let decl = t
                        .inner_mut()
                        .inner_mut()
                        .get_fvar_local_decl(&lean_types::lean::expr::Expr::fvar(f.clone()))?;
                    if crate::data::vocab::local_context::is_implementation_detail(&decl) {
                        continue;
                    }
                    let w = try_tactic(t, |t| {
                        with_save_info_context(t, |t| {
                            with_main_context(t, |t| at_local(t, f.clone()))
                        })
                    })?;
                    worked = worked || w;
                }
                if !worked {
                    let g = get_main_goal(t)?;
                    failed(t, g)?;
                }
                Ok(())
            })
        }
    }
}
