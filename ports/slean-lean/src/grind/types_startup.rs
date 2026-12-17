//! Startup code of `Lean.Meta.Tactic.Grind.Types` (`src/Lean/Meta/Tactic/Grind/Types.lean`): its
//! `register_builtin_option` blocks' `initFn`s (each registers the option and returns it; `ref :=
//! decl_name%`, the option's `Lean.Meta.Grind.…` constant) and `solverExtensionsRef`'s. Ported by
//! compiler-ir for kernel (the coordinator's startup work).

use lean_obj::{Obj, Value as _};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::options::Option as LeanOption;

/// The option's name and its `decl_name%`, in `namespace Lean.Meta.Grind`.
fn option(
    name: &str,
) -> (
    lean_types::init::prelude::Name,
    lean_types::init::prelude::Name,
) {
    let parts: Vec<&str> = name.split('.').collect();
    let mut r = vec!["Lean", "Meta", "Grind"];
    r.extend_from_slice(&parts);
    (
        crate::core::rt::names::name(&parts),
        crate::core::rt::names::name(&r),
    )
}

macro_rules! bool_options {
    ($($(#[$init_lean:meta])* $init:ident = $name:literal, $def:literal, $descr:literal;)*) => {$(
        #[doc = concat!("`register_builtin_option ", $name, " : Bool`.")]
        $(#[$init_lean])* pub fn $init() -> Result<LeanOption<Obj>, IoError> {
            let (n, r) = option($name);
            crate::data::data::options::register_builtin_bool_option(n, $def, $descr, r)
        }
    )*};
}

macro_rules! nat_options {
    ($($(#[$init_lean:meta])* $init:ident = $name:literal, $def:literal, $descr:literal;)*) => {$(
        #[doc = concat!("`register_builtin_option ", $name, " : Nat`.")]
        $(#[$init_lean])* pub fn $init() -> Result<LeanOption<Obj>, IoError> {
            let (n, r) = option($name);
            crate::data::data::options::register_builtin_nat_option(
                n,
                lean_obj::Nat::from_u64($def),
                $descr,
                r,
            )
        }
    )*};
}

bool_options! {
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.initFn._@.Lean.Meta.Tactic.Grind.Types.1294673021._hygCtx._hyg.4", io, boxed)] init_fn_grind_debug = "grind.debug", false, "check invariants after updates";
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.initFn._@.Lean.Meta.Tactic.Grind.Types.4279394152._hygCtx._hyg.4", io, boxed)] init_fn_backward_grind_normalizer = "backward.grind.normalizer", true,
        "use the legacy `simp`-based `grind` normalizer instead of the `Sym.simp`-based one";
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.initFn._@.Lean.Meta.Tactic.Grind.Types.669249035._hygCtx._hyg.4", io, boxed)] init_fn_grind_debug_proofs = "grind.debug.proofs", false,
        "check proofs between the elements of all equivalence classes";
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.initFn._@.Lean.Meta.Tactic.Grind.Types.4176544910._hygCtx._hyg.4", io, boxed)] init_fn_grind_warning = "grind.warning", false, "generate a warning whenever `grind` is used";
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.initFn._@.Lean.Meta.Tactic.Grind.Types.1317293615._hygCtx._hyg.4", io, boxed)] init_fn_grind_ematch_diagnostics = "grind.ematch.diagnostics", false,
        "enable E-matching theorem instantiation diagnostics";
}

nat_options! {
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.initFn._@.Lean.Meta.Tactic.Grind.Types.4222408854._hygCtx._hyg.4", io, boxed)] init_fn_grind_unused_lemma_threshold = "grind.unusedLemmaThreshold", 0,
        "report E-matching lemmas activated at least this many times but not used in the proof (0 = disabled)";
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.initFn._@.Lean.Meta.Tactic.Grind.Types.54529337._hygCtx._hyg.4", io, boxed)] init_fn_grind_ematch_diagnostics_cost_threshold = "grind.ematch.diagnostics.costThreshold", 10,
        "report E-matching instances that were at least this costly (roughly the size of their transitive closure of follow up instances)";
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.initFn._@.Lean.Meta.Tactic.Grind.Types.2473001889._hygCtx._hyg.4", io, boxed)] init_fn_grind_ematch_diagnostics_branch_threshold = "grind.ematch.diagnostics.branchThreshold", 10,
        "report E-matching instances that participated in at least this many other instances directly";
}

/// `private builtin_initialize solverExtensionsRef : IO.Ref (Array (SolverExtension
/// SolverExtensionState)) ← IO.mkRef #[]`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.initFn._@.Lean.Meta.Tactic.Grind.Types.4050349543._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_solver_extensions_ref() -> Result<Obj, IoError> {
    let empty = lean_obj::LArray::<Obj>::new().into_obj();
    Ok(lean_obj::monad::LeanRef::<Obj>::alloc(empty)
        .as_obj()
        .clone())
}
