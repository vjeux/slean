//! What Meta does with a term by the constant at its head, before it looks at the arguments (spec 027 FR57). The
//! engine's steps go by these answers ([`super::arena`]). So do Meta's functions on Lean's objects ([`super::whnf`]),
//! which ask the engine nothing where the answer is that nothing happens.

#![forbid(unsafe_code)]

use crate::meta::basic::TransparencyMode;
use lean_types::init::prelude::Name;
use lean_types::lean::environment::{ConstantKind, LeanEnvironment};

/// The kind of the constant `name` as `env` shows it (`env.findAsync? name`). While it exports, a definition whose
/// value isn't exported is an axiom there, and a private constant isn't there.
pub(crate) fn kind_in_view(env: &LeanEnvironment, name: &Name) -> Option<ConstantKind> {
    crate::env::environment::find_async_either_with(env, name, false, |c| c.map(|c| c.kind()))
}

/// What `whnfCore` does with an application of a constant (`whnfCore.go`, once the head is reduced).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CoreStep {
    /// Nothing, whatever the arguments are.
    Stays,
    /// The same, of a definition, once it's known that it's no auxiliary one.
    Definition,
    /// `reduceMatcher?`
    Matcher,
    /// `reduceRec`
    Rec,
    /// `reduceQuotRec`
    Quot,
    /// An auxiliary definition (`isAuxDef`): unfolded.
    AuxDef,
    /// `recordUnfoldAxiom`, and it stays.
    Axiom,
}

/// The step of `whnfCore` on an application of a constant that is shown as `kind`; `matcher` and `aux_def` say whether
/// it's a matcher (`getMatcherInfo?`) and an auxiliary definition, asked in Lean's order.
#[inline]
pub(crate) fn core_step(
    kind: Option<ConstantKind>,
    matcher: impl FnOnce() -> bool,
    aux_def: impl FnOnce() -> bool,
) -> CoreStep {
    if matcher() {
        return CoreStep::Matcher;
    }
    match kind {
        Some(ConstantKind::Recursor) => CoreStep::Rec,
        Some(ConstantKind::Quot) => CoreStep::Quot,
        Some(ConstantKind::Defn) if aux_def() => CoreStep::AuxDef,
        Some(ConstantKind::Defn) => CoreStep::Definition,
        Some(ConstantKind::Axiom) => CoreStep::Axiom,
        Some(
            ConstantKind::Thm | ConstantKind::Opaque | ConstantKind::Induct | ConstantKind::Ctor,
        )
        | None => CoreStep::Stays,
    }
}

/// What `unfoldDefinition?` does with a constant, alone or applied.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DeltaStep {
    /// `none`
    Stays,
    /// `throwUnknownConstant`
    Unknown,
    /// `recordUnfoldAxiom`, and `none`.
    Axiom,
    /// `unfoldProjInstWhenInstances?`: a class's projection unfolds where its instance does.
    Instance,
    /// Its value, as far as smart unfolding lets it.
    Unfolds,
}

/// How a definition is unfolded: `alone`, without arguments; `ignoring` its transparency (`ignoreTransparency`); else
/// under `mode`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Unfolding {
    pub(crate) alone: bool,
    pub(crate) ignoring: bool,
    pub(crate) mode: TransparencyMode,
}

/// The step of `unfoldDefinition?` on a constant that is shown as `kind`; `unfolds` says whether a definition does here
/// (`canUnfold`).
#[inline]
pub(crate) fn delta_step(
    kind: Option<ConstantKind>,
    how: Unfolding,
    unfolds: impl FnOnce() -> bool,
) -> DeltaStep {
    let Unfolding {
        alone,
        ignoring,
        mode,
    } = how;
    match kind {
        // Of the lookups, `getUnfoldableConst?` alone throws: an application's, by its transparency.
        None if alone || ignoring => DeltaStep::Stays,
        None => DeltaStep::Unknown,
        // … and it alone doesn't note the attempt.
        Some(ConstantKind::Axiom) if alone || ignoring => DeltaStep::Axiom,
        Some(ConstantKind::Defn) if ignoring || unfolds() => DeltaStep::Unfolds,
        Some(ConstantKind::Defn)
            if !alone
                && matches!(
                    mode,
                    TransparencyMode::Instances | TransparencyMode::Implicit
                ) =>
        {
            DeltaStep::Instance
        }
        Some(_) => DeltaStep::Stays,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_step_goes_by_the_kind_that_is_shown() {
        let step = |kind, matcher, aux| core_step(kind, || matcher, || aux);
        let kinds = [
            (None, CoreStep::Stays),
            (Some(ConstantKind::Defn), CoreStep::Definition),
            (Some(ConstantKind::Thm), CoreStep::Stays),
            (Some(ConstantKind::Opaque), CoreStep::Stays),
            (Some(ConstantKind::Induct), CoreStep::Stays),
            (Some(ConstantKind::Ctor), CoreStep::Stays),
            (Some(ConstantKind::Recursor), CoreStep::Rec),
            (Some(ConstantKind::Quot), CoreStep::Quot),
            (Some(ConstantKind::Axiom), CoreStep::Axiom),
        ];
        for (kind, plain) in kinds {
            assert_eq!(step(kind, false, false), plain);
            // `getMatcherInfo?` comes first, whatever the constant is.
            assert_eq!(step(kind, true, true), CoreStep::Matcher);
        }
        // An auxiliary definition that is shown as an axiom has no value to unfold.
        assert_eq!(
            step(Some(ConstantKind::Defn), false, true),
            CoreStep::AuxDef
        );
        assert_eq!(
            step(Some(ConstantKind::Axiom), false, true),
            CoreStep::Axiom
        );
    }

    #[test]
    fn a_constant_unfolds_as_it_is_asked_for() {
        use TransparencyMode as T;
        let step = |kind, alone, ignoring, mode, unfolds| {
            let how = Unfolding {
                alone,
                ignoring,
                mode,
            };
            delta_step(kind, how, || unfolds)
        };
        for mode in [T::All, T::Default, T::Reducible, T::Instances, T::Implicit] {
            // Only `getUnfoldableConst?` throws at a name that nobody has, and only it doesn't note an axiom.
            assert_eq!(step(None, false, false, mode, true), DeltaStep::Unknown);
            let axiom = Some(ConstantKind::Axiom);
            assert_eq!(step(axiom, false, false, mode, true), DeltaStep::Stays);
            for (alone, ignoring) in [(true, false), (false, true), (true, true)] {
                assert_eq!(step(None, alone, ignoring, mode, true), DeltaStep::Stays);
                assert_eq!(step(axiom, alone, ignoring, mode, true), DeltaStep::Axiom);
            }
            let defn = Some(ConstantKind::Defn);
            for alone in [true, false] {
                assert_eq!(step(defn, alone, false, mode, true), DeltaStep::Unfolds);
                assert_eq!(step(defn, alone, true, mode, false), DeltaStep::Unfolds);
            }
            assert_eq!(step(defn, true, false, mode, false), DeltaStep::Stays);
            let instance = matches!(mode, T::Instances | T::Implicit);
            let left = if instance {
                DeltaStep::Instance
            } else {
                DeltaStep::Stays
            };
            assert_eq!(step(defn, false, false, mode, false), left);
            for kind in [
                ConstantKind::Thm,
                ConstantKind::Opaque,
                ConstantKind::Induct,
                ConstantKind::Ctor,
                ConstantKind::Recursor,
                ConstantKind::Quot,
            ] {
                assert_eq!(step(Some(kind), false, true, mode, true), DeltaStep::Stays);
            }
        }
    }
}
