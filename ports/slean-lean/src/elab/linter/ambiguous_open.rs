//! `Lean.Linter.AmbiguousOpen` (src/Lean/Linter/AmbiguousOpen.lean): the `linter.ambiguousOpen`
//! option's value and `scopeCandidates`, the namespaces an `open` could also have meant (the
//! tactic-meta track). `checkAmbiguousOpen` itself runs compiled, at its callers' specializations.

use lean_types::Boxed;
use lean_types::init::prelude::Name;
use lean_types::lean::data::options::{Option as LeanOption, OptionApi as _};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::prelude::*;

use crate::core::rt::names::name;

/// `linter.ambiguousOpen : Option Bool` (`defValue := true`).
#[lean_obj::lean_export(
    "Lean.Linter.linter.ambiguousOpen",
    module = "Lean.Linter.AmbiguousOpen"
)]
pub fn linter_ambiguous_open() -> LeanOption<Boxed<bool>> {
    LeanOption::mk(name(&["linter", "ambiguousOpen"]), Boxed::new(true))
}

/// `scopeCandidates env id ns`: every namespace `p ++ id` with `p` a prefix of `ns`, innermost
/// first, then the root one (`id` without `_root_`).
pub fn scope_candidates(env: &LeanEnvironment, id: &Name, ns: &Name) -> Vec<Name> {
    match ns.view() {
        lean_types::init::prelude::NameView::Str { pre, .. } => {
            let mut rest = scope_candidates(env, id, pre);
            let cand = slean_init::core_data::init::prelude::name_append(ns.clone(), id.clone());
            if crate::env::namespace::is_namespace(env.clone(), &cand) {
                rest.insert(0, cand);
            }
            rest
        }
        _ => {
            let id = slean_init::core_data::init::meta::defs::name_replace_prefix(
                id.clone(),
                &name(&["_root_"]),
                &Name::anonymous(),
            );
            if crate::env::namespace::is_namespace(env.clone(), &id) {
                vec![id]
            } else {
                Vec::new()
            }
        }
    }
}

/// Entries for the generated exports (`ports.txt`).
pub mod entries {
    use super::*;

    /// `scopeCandidates env id ns` (private).
    #[lean_obj::lean_export("_private.Lean.Linter.AmbiguousOpen.0.Lean.Linter.scopeCandidates")]
    pub fn scope_candidates(env: LeanEnvironment, id: Name, ns: Name) -> lean_types::List<Name> {
        lean_types::List::from_vec(super::scope_candidates(&env, &id, &ns))
    }
}
