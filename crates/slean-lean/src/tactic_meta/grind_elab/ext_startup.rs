//! Startup code of `Lean.Elab.Tactic.Grind.Lint` and `.Annotated` (spec 002 FR24): `grindAnnotatedExt`
//! and Lint's three `SimplePersistentEnvExtension Name NameSet`s (`skipExt`, `skipSuffixExt`,
//! `muteExt`), whose callbacks are the paps the compiled closed terms build (spec 002 FR26):
//! `addEntryFn := (·.insert)` (`NameSet.insert`), `addImportedFn := mkStateFromImportedEntries
//! (·.insert) {}` (slean-env's `mkStateFromImportedEntries` with those two arguments) and the default `toArrayFn` (`initFn._lam_0`,
//! ported here). Ported by compiler-ir (the coordinator's Lean.Elab.* startup slice).

use lean_obj::{LArray, Obj, Value};
use lean_types::init::system::io_error::Error as IoError;

/// `toArrayFn es := es.toArray` (`initFn._lam_0` of `skipExt`'s `initFn`, the three extensions'
/// shared closed term).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Annotated.0.Lean.Elab.Tactic.Grind.initFn._lam_0._@.Lean.Elab.Tactic.Grind.Annotated.476932661._hygCtx._hyg.2"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.initFn._lam_0._@.Lean.Elab.Tactic.Grind.Lint.2628943379._hygCtx._hyg.2"
)]
pub fn to_array_fn(es: Obj) -> Obj {
    use lean_types::containers::ListApi as _;
    LArray::from_iter(lean_types::List::<Obj>::from_obj(es).iter().cloned()).into_obj()
}

/// `registerSimplePersistentEnvExtension { addEntryFn := (·.insert), addImportedFn :=
/// mkStateFromImportedEntries (·.insert) {} }` named `_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.<name>` (private: the module declares it outside a `public section`; the
/// defaults: `asyncMode := .mainOnly`, no export or replay functions).
fn name_set_ext(name: &str) -> Result<Obj, IoError> {
    use lean_types::containers::OptionApi as _;
    use lean_types::lean::env_extension::{
        SimplePersistentEnvExtensionDescr, SimplePersistentEnvExtensionDescrApi as _,
    };
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let shared = |o: Obj| lean_obj::Shared::new(o).into_inner();
    let empty = Obj::boxed(1); // `NameSet.empty`: `Std.TreeSet`'s leaf.
    let descr = lean_types::compat::simple_persistent_env_ext_descr_mk::<Obj, Obj>(
        lean_obj::Shared::new(crate::data::data::options::private_name(
            "Lean.Elab.Tactic.Grind.Lint",
            &format!("Lean.Elab.Tactic.Grind.{name}"),
        ))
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
    crate::env::env_extension::register_simple_persistent_env_extension(
        &inhabited,
        lean_obj::Shared::new(descr).into_inner(),
    )
    .map(Value::into_obj)
}

/// `builtin_initialize skipExt : SimplePersistentEnvExtension Name NameSet ← …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.initFn._@.Lean.Elab.Tactic.Grind.Lint.2628943379._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_skip_ext() -> Result<Obj, IoError> {
    name_set_ext("skipExt")
}

/// `builtin_initialize skipSuffixExt : SimplePersistentEnvExtension Name NameSet ← …`: its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.initFn._@.Lean.Elab.Tactic.Grind.Lint.989560566._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_skip_suffix_ext() -> Result<Obj, IoError> {
    name_set_ext("skipSuffixExt")
}

/// `builtin_initialize muteExt : SimplePersistentEnvExtension Name NameSet ← …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.initFn._@.Lean.Elab.Tactic.Grind.Lint.2605288574._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_mute_ext() -> Result<Obj, IoError> {
    name_set_ext("muteExt")
}

lean_obj::import! {
    pap fn name_set_insert() -> lean_obj::closure::Closure = "l_Lean_NameSet_insert" / 2;
    pap fn imported(add: Obj, init: Obj) -> lean_obj::closure::Closure = "l_Lean_mkStateFromImportedEntries___redArg" / 3;
    pap fn to_array() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Grind_Lint_0__Lean_Elab_Tactic_Grind_initFn___lam__0_00___x40_Lean_Elab_Tactic_Grind_Lint_2628943379____hygCtx___hyg_2_" / 1;
}

/// `Lean.Elab.Tactic.Grind.Annotated`'s `addImportedFn := fun entries => entries.foldl (fun s arr =>
/// arr.foldl NameSet.insert s) ∅` (`initFn._lam_1`, the fold's start index `start` the closed
/// term's fixed `0`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Annotated.0.Lean.Elab.Tactic.Grind.initFn._lam_1._@.Lean.Elab.Tactic.Grind.Annotated.476932661._hygCtx._hyg.2",
    boxed
)]
pub fn annotated_imported(start: &Obj, entries: &Obj) -> Obj {
    let start = lean_obj::Nat::cast_ref(start).to_u64().unwrap_or(u64::MAX) as usize;
    let modules = LArray::<LArray<lean_types::init::prelude::Name>>::cast_ref(entries);
    modules.iter().skip(start).fold(Obj::boxed(1), |s, es| {
        es.iter().fold(s, |s, n| {
            crate::data::data::name_map::basic::name_set_insert(
                lean_types::lean_std::data::tree_set::basic::TreeSet::from_obj(s),
                n.clone(),
            )
            .into_obj()
        })
    })
}

/// `builtin_initialize grindAnnotatedExt : SimplePersistentEnvExtension Name NameSet ←
/// registerSimplePersistentEnvExtension { addEntryFn := fun s modName => s.insert modName,
/// addImportedFn := …, asyncMode := .sync }` (private): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Annotated.0.Lean.Elab.Tactic.Grind.initFn._@.Lean.Elab.Tactic.Grind.Annotated.476932661._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_grind_annotated_ext() -> Result<Obj, IoError> {
    use lean_types::containers::OptionApi as _;
    use lean_types::lean::env_extension::{
        SimplePersistentEnvExtensionDescr, SimplePersistentEnvExtensionDescrApi as _,
    };
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let shared = |o: Obj| lean_obj::Shared::new(o).into_inner();
    let descr = lean_types::compat::simple_persistent_env_ext_descr_mk::<Obj, Obj>(
        lean_obj::Shared::new(crate::data::data::options::private_name(
            "Lean.Elab.Tactic.Grind.Annotated",
            "Lean.Elab.Tactic.Grind.grindAnnotatedExt",
        ))
        .into_inner(),
        shared(name_set_insert().into_obj()),
        shared(annotated_imported_pap(Obj::boxed(0)).into_obj()),
        shared(annotated_to_array().into_obj()),
        lean_types::Option::none(),
        AsyncMode::sync(),
        lean_types::Option::none(),
        false,
    );
    let inhabited = lean_types::init::prelude::Inhabited::<Obj>::from_obj(Obj::boxed(1));
    crate::env::env_extension::register_simple_persistent_env_extension(
        &inhabited,
        lean_obj::Shared::new(descr).into_inner(),
    )
    .map(Value::into_obj)
}

lean_obj::import! {
    pap fn annotated_imported_pap(start: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Grind_Annotated_0__Lean_Elab_Tactic_Grind_initFn___lam__1_00___x40_Lean_Elab_Tactic_Grind_Annotated_476932661____hygCtx___hyg_2____boxed" / 2;
    pap fn annotated_to_array() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Grind_Annotated_0__Lean_Elab_Tactic_Grind_initFn___lam__0_00___x40_Lean_Elab_Tactic_Grind_Annotated_476932661____hygCtx___hyg_2_" / 1;
}

/// `mkElabAttribute γ attrBuiltinName attrName parserNamespace typeName kind` with
/// `attrDeclName := decl_name%`, every value multi-threaded (spec 002 FR25).
fn elab_attribute(
    builtin: &str,
    attr: &str,
    parser_namespace: &[&str],
    type_name: &[&str],
    kind: &str,
    decl: &[&str],
) -> Result<Obj, IoError> {
    let s = |p: &[&str]| lean_obj::Shared::new(crate::core::rt::names::name(p)).into_inner();
    crate::elab::util::mk_elab_attribute(
        s(&[builtin]),
        s(&[attr]),
        s(parser_namespace),
        s(type_name),
        lean_obj::Shared::new(lean_obj::LString::new(kind)).into_inner(),
        s(decl),
    )
    .map(Value::into_obj)
}

/// `src/Lean/Elab/Tactic/Grind/Basic.lean`'s `unsafe builtin_initialize grindTacElabAttribute :
/// KeyedDeclsAttribute GrindTactic ← mkElabAttribute GrindTactic `builtin_grind_tactic
/// `grind_tactic `Lean.Parser.Tactic.Grind `Lean.Elab.Tactic.Grind.GrindTactic "grind"`: its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Basic.0.Lean.Elab.Tactic.Grind.initFn._@.Lean.Elab.Tactic.Grind.Basic.3052342337._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_grind_tac_elab_attribute() -> Result<Obj, IoError> {
    elab_attribute(
        "builtin_grind_tactic",
        "grind_tactic",
        &["Lean", "Parser", "Tactic", "Grind"],
        &["Lean", "Elab", "Tactic", "Grind", "GrindTactic"],
        "grind",
        &["Lean", "Elab", "Tactic", "Grind", "grindTacElabAttribute"],
    )
}

/// `src/Lean/Elab/Tactic/Grind/DSimprocDSL.lean`'s `symDSimprocElabAttribute`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.DSimprocDSL.0.Lean.Elab.Tactic.Grind.initFn._@.Lean.Elab.Tactic.Grind.DSimprocDSL.94594544._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_sym_dsimproc_elab_attribute() -> Result<Obj, IoError> {
    elab_attribute(
        "builtin_sym_dsimproc",
        "sym_dsimproc",
        &["Lean", "Parser", "Sym", "DSimp"],
        &["Lean", "Elab", "Tactic", "Grind", "SymDSimprocElab"],
        "sym_dsimproc",
        &[
            "Lean",
            "Elab",
            "Tactic",
            "Grind",
            "symDSimprocElabAttribute",
        ],
    )
}

/// `src/Lean/Elab/Tactic/Grind/SimprocDSL.lean`'s `symSimprocElabAttribute`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.SimprocDSL.0.Lean.Elab.Tactic.Grind.initFn._@.Lean.Elab.Tactic.Grind.SimprocDSL.3970955078._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_sym_simproc_elab_attribute() -> Result<Obj, IoError> {
    elab_attribute(
        "builtin_sym_simproc",
        "sym_simproc",
        &["Lean", "Parser", "Sym", "Simp"],
        &["Lean", "Elab", "Tactic", "Grind", "SymSimprocElab"],
        "sym_simproc",
        &["Lean", "Elab", "Tactic", "Grind", "symSimprocElabAttribute"],
    )
}

/// `src/Lean/Elab/Tactic/Grind/SimprocDSL.lean`'s `symDischargerElabAttribute`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.SimprocDSL.0.Lean.Elab.Tactic.Grind.initFn._@.Lean.Elab.Tactic.Grind.SimprocDSL.2342394239._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_sym_discharger_elab_attribute() -> Result<Obj, IoError> {
    elab_attribute(
        "builtin_sym_discharger",
        "sym_discharger",
        &["Lean", "Parser", "Sym", "Simp"],
        &["Lean", "Elab", "Tactic", "Grind", "SymDischargerElab"],
        "sym_discharger",
        &[
            "Lean",
            "Elab",
            "Tactic",
            "Grind",
            "symDischargerElabAttribute",
        ],
    )
}
