//! `Lean.Linter.AmbiguousOpen` (src/Lean/Linter/AmbiguousOpen.lean): the `linter.ambiguousOpen`
//! option's value and `scopeCandidates`, the namespaces an `open` could also have meant (the
//! tactic-meta track). `checkAmbiguousOpen` itself runs compiled, at its callers' specializations.

use lean_obj::LString;
use lean_types::Boxed;
use lean_types::init::prelude::Name;
use lean_types::lean::data::options::{Option as LeanOption, OptionApi as _};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::prelude::*;

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)))
}

/// `linter.ambiguousOpen : Option Bool` (`defValue := true`).
pub fn linter_ambiguous_open() -> LeanOption<Boxed<bool>> {
    LeanOption::mk(name(&["linter", "ambiguousOpen"]), Boxed::new(true))
}

/// `scopeCandidates env id ns`: every namespace `p ++ id` with `p` a prefix of `ns`, innermost
/// first, then the root one (`id` without `_root_`).
pub fn scope_candidates(env: &LeanEnvironment, id: &Name, ns: &Name) -> Vec<Name> {
    match ns.view() {
        lean_types::init::prelude::NameView::Str { pre, .. } => {
            let mut rest = scope_candidates(env, id, pre);
            let cand = lean_calls::init::prelude::name_append(ns.clone(), id.clone());
            if lean_calls::lean::namespace::is_namespace(env.clone(), &cand) {
                rest.insert(0, cand);
            }
            rest
        }
        _ => {
            let id = lean_calls::init::meta::defs::replace_prefix(
                id.clone(),
                &name(&["_root_"]),
                &Name::anonymous(),
            );
            if lean_calls::lean::namespace::is_namespace(env.clone(), &id) {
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
    pub fn scope_candidates(env: LeanEnvironment, id: Name, ns: Name) -> lean_types::List<Name> {
        lean_types::List::from_vec(super::scope_candidates(&env, &id, &ns))
    }
}

/// `register_builtin_option linter.ambiguousOpen : Bool` (src/Lean/Linter/AmbiguousOpen.lean):
/// its `initFn`.
pub fn init_fn_linter_ambiguous_open() -> Result<
    lean_types::lean::data::options::Option<lean_obj::Obj>,
    lean_types::init::system::io_error::Error,
> {
    slean_data::data::options::register_builtin_bool_option(
        slean_core::rt::names::name(&["linter", "ambiguousOpen"]),
        true,
        "if true, warn when the namespace of an `open` declaration could also refer to a namespace that is silently not opened, e.g. `open B` inside `namespace A` only opens `A.B` even if the namespace `B` exists as well",
        slean_core::rt::names::name(&["Lean", "Linter", "linter", "ambiguousOpen"]),
    )
}
