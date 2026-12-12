//! Startup code of `Lean.Elab.Tactic.Grind.Lint` (`src/Lean/Elab/Tactic/Grind/Lint.lean`, spec 002
//! FR24): its three `SimplePersistentEnvExtension Name NameSet`s (`skipExt`, `skipSuffixExt`,
//! `muteExt`), whose callbacks are the paps the compiled closed terms build (spec 002 FR26):
//! `addEntryFn := (·.insert)` (`NameSet.insert`), `addImportedFn := mkStateFromImportedEntries
//! (·.insert) {}` (slean-env's `mkStateFromImportedEntries` with those two arguments) and the default `toArrayFn` (`initFn._lam_0`,
//! ported here). Ported by compiler-ir (the coordinator's Lean.Elab.* startup slice).

use lean_obj::{LArray, Obj, Value};
use lean_types::init::system::io_error::Error as IoError;

/// `toArrayFn es := es.toArray` (`initFn._lam_0` of `skipExt`'s `initFn`, the three extensions'
/// shared closed term).
pub fn to_array_fn(es: Obj) -> Obj {
    use lean_types::containers::ListApi as _;
    LArray::from_iter(lean_types::List::<Obj>::from_obj(es).iter().cloned()).into_obj()
}

/// `registerSimplePersistentEnvExtension { addEntryFn := (·.insert), addImportedFn :=
/// mkStateFromImportedEntries (·.insert) {} }` named `Lean.Elab.Tactic.Grind.<name>` (the
/// defaults: `asyncMode := .mainOnly`, no export or replay functions).
fn name_set_ext(name: &str) -> Result<Obj, IoError> {
    use lean_types::containers::OptionApi as _;
    use lean_types::lean::env_extension::{
        SimplePersistentEnvExtensionDescr, SimplePersistentEnvExtensionDescrApi as _,
    };
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let shared = |o: Obj| lean_obj::Shared::new(o).into_inner();
    let empty = Obj::boxed(1); // `NameSet.empty`: `Std.TreeSet`'s leaf.
    let descr = SimplePersistentEnvExtensionDescr::<Obj, Obj>::mk(
        lean_obj::Shared::new(slean_core::rt::names::name(&[
            "Lean", "Elab", "Tactic", "Grind", name,
        ]))
        .into_inner(),
        shared(name_set_insert().into_obj()),
        shared(imported(name_set_insert().into_obj(), empty.clone()).into_obj()),
        shared(to_array().into_obj()),
        lean_types::Option::none(),
        AsyncMode::main_only(),
        lean_types::Option::none(),
        false,
    );
    let inhabited = lean_types::init::prelude::Inhabited::<Obj>::from_obj(empty);
    lean_calls::lean::env_extension::register_simple_persistent_env_extension(
        &inhabited,
        lean_obj::Shared::new(descr).into_inner(),
    )
    .map(Value::into_obj)
}

/// `builtin_initialize skipExt : SimplePersistentEnvExtension Name NameSet ← …`: its `initFn`.
pub fn init_fn_skip_ext() -> Result<Obj, IoError> {
    name_set_ext("skipExt")
}

/// `builtin_initialize skipSuffixExt : SimplePersistentEnvExtension Name NameSet ← …`: its
/// `initFn`.
pub fn init_fn_skip_suffix_ext() -> Result<Obj, IoError> {
    name_set_ext("skipSuffixExt")
}

/// `builtin_initialize muteExt : SimplePersistentEnvExtension Name NameSet ← …`: its `initFn`.
pub fn init_fn_mute_ext() -> Result<Obj, IoError> {
    name_set_ext("muteExt")
}

lean_obj::import! {
    pap fn name_set_insert() -> lean_obj::closure::Closure = "l_Lean_NameSet_insert" / 2;
    pap fn imported(add: Obj, init: Obj) -> lean_obj::closure::Closure = "l_Lean_mkStateFromImportedEntries___redArg" / 3;
    pap fn to_array() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Grind_Lint_0__Lean_Elab_Tactic_Grind_initFn___lam__0_00___x40_Lean_Elab_Tactic_Grind_Lint_2628943379____hygCtx___hyg_2_" / 1;
}
