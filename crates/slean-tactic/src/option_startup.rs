//! Startup code: the `register_builtin_option` / `register_option` initFns of slean-tactic's modules (their
//! `OptionDecl`s, each registered under the option constant's declaration name, as the reference's
//! `getOptionDecls` shows them).

use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::options::Option as LeanOption;
use slean_core::rt::names::{name, private_name};
use slean_data::data::options::{register_builtin_bool_option, register_builtin_nat_option};

/// `register_builtin_option deriving.beq.linear_construction_threshold : Nat`
/// (src/Lean/Elab/Deriving/BEq.lean).
pub fn init_fn_deriving_beq_threshold() -> Result<LeanOption<lean_obj::Obj>, IoError> {
    register_builtin_nat_option(
        name(&["deriving", "beq", "linear_construction_threshold"]),
        lean_obj::Nat::small(10),
        "If the inductive data type has this many or more constructors, use a different implementation for implementing `BEq` that avoids the quadratic code size produced by the default implementation.\n\nThe alternative construction compiles to less efficient code in some cases, so by default it is only used for inductive types with 10 or more constructors.",
        private_name(
            &["Lean", "Elab", "Deriving", "BEq"],
            &[
                "Lean",
                "Elab",
                "Deriving",
                "BEq",
                "deriving",
                "beq",
                "linear_construction_threshold",
            ],
        ),
    )
}

/// `register_builtin_option deriving.decEq.linear_construction_threshold : Nat`
/// (src/Lean/Elab/Deriving/DecEq.lean).
pub fn init_fn_deriving_dec_eq_threshold() -> Result<LeanOption<lean_obj::Obj>, IoError> {
    register_builtin_nat_option(
        name(&["deriving", "decEq", "linear_construction_threshold"]),
        lean_obj::Nat::small(10),
        "If the inductive data type has this many or more constructors, use a different implementation for deciding equality that avoids the quadratic code size produced by the default implementation.\n\nThe alternative construction compiles to less efficient code in some cases, so by default it is only used for inductive types with 10 or more constructors.",
        private_name(
            &["Lean", "Elab", "Deriving", "DecEq"],
            &[
                "Lean",
                "Elab",
                "Deriving",
                "DecEq",
                "deriving",
                "decEq",
                "linear_construction_threshold",
            ],
        ),
    )
}

/// `register_builtin_option deriving.ord.linear_construction_threshold : Nat` (outside any
/// namespace; src/Lean/Elab/Deriving/Ord.lean).
pub fn init_fn_deriving_ord_threshold() -> Result<LeanOption<lean_obj::Obj>, IoError> {
    register_builtin_nat_option(
        name(&["deriving", "ord", "linear_construction_threshold"]),
        lean_obj::Nat::small(10),
        "If the inductive data type has this many or more constructors, use a different implementation for implementing `Ord` that avoids the quadratic code size produced by the default implementation.\n\nThe alternative construction compiles to less efficient code in some cases, so by default it is only used for inductive types with 10 or more constructors.",
        private_name(
            &["Lean", "Elab", "Deriving", "Ord"],
            &["deriving", "ord", "linear_construction_threshold"],
        ),
    )
}

/// `public register_option linter.unusedRCasesPattern : Bool` (src/Lean/Elab/Tactic/RCases.lean).
pub fn init_fn_linter_unused_rcases_pattern() -> Result<LeanOption<lean_obj::Obj>, IoError> {
    register_builtin_bool_option(
        name(&["linter", "unusedRCasesPattern"]),
        true,
        "enable the 'unused rcases pattern' linter",
        name(&[
            "Lean",
            "Elab",
            "Tactic",
            "RCases",
            "linter",
            "unusedRCasesPattern",
        ]),
    )
}

/// `register_builtin_option tactic.hygienic : Bool` (src/Lean/Meta/Tactic/Intro.lean).
pub fn init_fn_tactic_hygienic() -> Result<LeanOption<lean_obj::Obj>, IoError> {
    register_builtin_bool_option(
        name(&["tactic", "hygienic"]),
        true,
        "make sure tactics are hygienic",
        name(&["Lean", "Meta", "tactic", "hygienic"]),
    )
}
