//! Startup code: the `register_builtin_option` / `register_option` initFns of slean-tactic-meta's modules (their
//! `OptionDecl`s, each registered under the option constant's declaration name, as the reference's
//! `getOptionDecls` shows them).

use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::options::Option as LeanOption;
use slean_core::rt::names::name;
use slean_data::data::options::{register_builtin_bool_option, register_builtin_nat_option};

/// `register_builtin_option linter.unnecessaryRwa : Bool` (src/Lean/Elab/Tactic/Rwa.lean).
pub fn init_fn_linter_unnecessary_rwa() -> Result<LeanOption<lean_obj::Obj>, IoError> {
    register_builtin_bool_option(
        name(&["linter", "unnecessaryRwa"]),
        true,
        "enable the unnecessary `rwa` linter",
        name(&["Lean", "Elab", "Tactic", "linter", "unnecessaryRwa"]),
    )
}

/// `register_builtin_option linter.unnecessarySimpa : Bool` (src/Lean/Elab/Tactic/Simpa.lean).
pub fn init_fn_linter_unnecessary_simpa() -> Result<LeanOption<lean_obj::Obj>, IoError> {
    register_builtin_bool_option(
        name(&["linter", "unnecessarySimpa"]),
        true,
        "enable the 'unnecessary simpa' linter",
        name(&["Lean", "linter", "unnecessarySimpa"]),
    )
}

/// `public register_builtin_option cbv.warning : Bool` (src/Lean/Meta/Tactic/Cbv/Main.lean).
pub fn init_fn_cbv_warning() -> Result<LeanOption<lean_obj::Obj>, IoError> {
    register_builtin_bool_option(
        name(&["cbv", "warning"]),
        false,
        "When enabled, displays a warning that the `cbv` tactic is being used.",
        name(&["Lean", "Meta", "Tactic", "Cbv", "cbv", "warning"]),
    )
}

/// `public register_builtin_option cbv.maxSteps : Nat` (src/Lean/Meta/Tactic/Cbv/Main.lean).
pub fn init_fn_cbv_max_steps() -> Result<LeanOption<lean_obj::Obj>, IoError> {
    register_builtin_nat_option(
        name(&["cbv", "maxSteps"]),
        lean_obj::Nat::small(100_000),
        "Controls the maximum number of steps for the `cbv` tactic.",
        name(&["Lean", "Meta", "Tactic", "Cbv", "cbv", "maxSteps"]),
    )
}
