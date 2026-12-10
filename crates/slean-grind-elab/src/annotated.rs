//! Port of Lean v4.36.0's `src/Lean/Elab/Tactic/Grind/Annotated.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0), the query: `isGrindAnnotatedModule`.
//!
//! Stays Lean's for now: `elabGrindAnnotated` (its date check is `Std.Time.PlainDate.parse`) and
//! the extension's registration.
//!
//! Safe code over lean-types handles; entries from export!.

use lean_obj::Nat;
use lean_types::init::prelude::Name;
use lean_types::lean::environment::{EnvironmentHeaderApi, LeanEnvironment};
use lean_types::prelude::*;

/// `isGrindAnnotatedModule env modIdx`: the module was marked `grind_annotated`.
pub fn is_grind_annotated_module(env: LeanEnvironment, mod_idx: &Nat) -> bool {
    let state = crate::lint::ext_get_state(
        &lean_calls::lean::elab::tactic::grind::annotated::GRIND_ANNOTATED_EXT
            .get()
            .clone(),
        env.clone(),
    );
    // `env.header.moduleNames[modIdx.toNat]!` (the default name when out of range)
    let names = lean_calls::lean::environment::header(&env)
        .module_names()
        .clone();
    let module_name = mod_idx
        .to_small()
        .and_then(|i| names.iter().nth(i).cloned())
        .unwrap_or_else(Name::anonymous);
    crate::lint::name_set_contains(&state, &module_name)
}
