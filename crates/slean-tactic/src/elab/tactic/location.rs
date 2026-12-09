//! `Lean.Elab.Tactic.Location` (`Lean/Elab/Tactic/Location.lean`): the `at h₁ h₂ ⊢` / `at *`
//! locations of tactics (`expandLocation`, `expandOptLocation`).
//!
//! Not ported yet (the compiled original runs): `withLocation`, whose wildcard case saves info
//! contexts (`withSaveInfoContext`).

use crate::names;
use crate::syntax;
use lean_obj::{LArray, LeanStatic};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::tactic::location::{Location, LocationApi};
use lean_types::prelude::*;

static KIND_WILDCARD: LeanStatic<Name> = LeanStatic::new();
static KIND_TYPE: LeanStatic<Name> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    KIND_WILDCARD.set(dotted(&["Lean", "Parser", "Tactic", "locationWildcard"]));
    KIND_TYPE.set(dotted(&["Lean", "Parser", "Tactic", "locationType"]));
}

/// `expandLocation stx`: ` at *`, or the hypotheses and whether `⊢` occurs.
pub fn expand_location(stx: &Syntax) -> Location {
    let arg = syntax::arg(stx, 1);
    if crate::calls::name_beq(&syntax::kind(&arg), KIND_WILDCARD.get()) {
        return Location::wildcard();
    }
    let hyps = syntax::args(&syntax::arg(&arg, 0));
    let hypotheses: Vec<Syntax> = hyps
        .iter()
        .filter(|h| !crate::calls::name_beq(&syntax::kind(h), KIND_TYPE.get()))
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

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    pub fn expand_location(stx: &Syntax) -> Location {
        crate::init_ports();
        super::expand_location(stx)
    }

    pub fn expand_opt_location(stx: &Syntax) -> Location {
        crate::init_ports();
        super::expand_opt_location(stx)
    }
}

/// `withLocation loc atLocal atTarget failed` (the compiled original, given Rust actions as Lean
/// closures): each hypothesis, then the target; with `*`, the target then the hypotheses in
/// reverse, `failed` when nothing worked.
pub fn with_location(
    t: &mut lean_types::monad::TacticM<'_>,
    loc: &Location,
    at_local: impl Fn(
        &mut lean_types::monad::TacticM<'_>,
        lean_types::lean::expr::FVarId,
    ) -> crate::runtime::TacticResult<()>
    + 'static,
    at_target: impl Fn(&mut lean_types::monad::TacticM<'_>) -> crate::runtime::TacticResult<()>
    + 'static,
    failed: impl Fn(
        &mut lean_types::monad::TacticM<'_>,
        lean_types::lean::expr::MVarId,
    ) -> crate::runtime::TacticResult<()>
    + 'static,
) -> crate::runtime::TacticResult<()> {
    use lean_obj::closure::Closure;
    use lean_obj::{Obj, Value};
    use lean_types::monad::TacticFamily;
    let unit =
        |r: crate::runtime::TacticResult<()>| r.map(|()| Obj::boxed(0)).map_err(|e| e.into_obj());
    let at_local = Closure::from_monadic_fn::<TacticFamily>(1, move |t, mut args| {
        let f = lean_types::lean::expr::FVarId::from_obj(args.pop().expect("one argument"));
        unit(at_local(t, f))
    });
    let at_target = Closure::from_monadic_fn::<TacticFamily>(0, move |t, _| unit(at_target(t)));
    let failed = Closure::from_monadic_fn::<TacticFamily>(1, move |t, mut args| {
        let g = lean_types::lean::expr::MVarId::from_obj(args.pop().expect("one argument"));
        unit(failed(t, g))
    });
    lean_calls::lean::elab::tactic::location::with_location(
        t,
        loc,
        at_local.into_obj(),
        at_target.into_obj(),
        failed.into_obj(),
    )
    .map(drop)
}
