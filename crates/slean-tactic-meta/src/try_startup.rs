//! Startup code of `Lean.Elab.Tactic.Try` (`src/Lean/Elab/Tactic/Try.lean`, spec 002 FR24): its
//! `builtin_initialize` `initFn`s. Ported by compiler-ir (the coordinator's startup assignment of
//! Dec 11).

use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;

/// `builtin_initialize tryTacticElabAttribute : KeyedDeclsAttribute TryTactic ← do unsafe
/// mkElabAttribute TryTactic `builtin_try_tactic `try_tactic `Lean.Parser.Tactic
/// `Lean.Elab.Tactic.Try.TryTactic "try_tactic"`: its `initFn` (the compiled `unsafe_1` inlined,
/// `attrDeclName` its `decl_name%`), every value multi-threaded (spec 002 FR25).
pub fn init_fn_try_tactic_elab_attribute() -> Result<Obj, IoError> {
    try_tactic_elab_attribute_unsafe_1()
}

/// `tryTacticElabAttribute.unsafe_1`, the `unsafe` term's auxiliary definition: the
/// `mkElabAttribute` call.
pub fn try_tactic_elab_attribute_unsafe_1() -> Result<Obj, IoError> {
    let s = |p: &[&str]| lean_obj::Shared::new(slean_core::rt::names::name(p)).into_inner();
    slean_elab::util::mk_elab_attribute(
        s(&["builtin_try_tactic"]),
        s(&["try_tactic"]),
        s(&["Lean", "Parser", "Tactic"]),
        s(&["Lean", "Elab", "Tactic", "Try", "TryTactic"]),
        lean_obj::Shared::new(lean_obj::LString::new("try_tactic")).into_inner(),
        s(&["Lean", "Elab", "Tactic", "Try", "tryTacticElabAttribute"]),
    )
    .map(lean_obj::Value::into_obj)
}

/// `builtin_initialize trySuggestionExtension : SimpleScopedEnvExtension TrySuggestionEntry (Array
/// TrySuggestionEntry) ← registerSimpleScopedEnvExtension { addEntry := fun entries entry =>
/// (entries.push entry).qsort (·.prio > ·.prio), initial := #[] }`: its `initFn`, the callbacks the
/// paps of the exported lambdas (spec 002 FR26), `finalizeImport`/`exportEntry?` the defaults.
pub fn init_fn_try_suggestion_extension() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    use lean_types::OptionApi as _;
    use lean_types::lean::scoped_env_extension::{
        SimpleScopedEnvExtensionDescr, SimpleScopedEnvExtensionDescrApi as _,
    };
    let descr = SimpleScopedEnvExtensionDescr::<Obj, Obj>::mk(
        slean_core::rt::names::name(&["Lean", "Elab", "Tactic", "Try", "trySuggestionExtension"]),
        try_suggestion_add_entry().into_obj(),
        lean_obj::LArray::<Obj>::from_vec(Vec::new()).into_obj(),
        try_suggestion_finalize_import().into_obj(),
        try_suggestion_export_entry().into_obj(),
        false,
        false,
        lean_types::Option::none(),
    );
    lean_calls::lean::scoped_env_extension::register_simple_scoped_env_extension(
        lean_obj::Shared::new(descr).into_inner(),
    )
}

/// `trySuggestionExtension`'s `addEntry` (`initFn._lam_0`): the entry pushed, then Lean's
/// `qsort` by descending priority.
pub fn try_suggestion_extension_lam_0(entries: Obj, entry: Obj) -> Obj {
    use lean_obj::Value as _;
    use lean_types::lean::elab::tactic::r#try::{TrySuggestionEntry, TrySuggestionEntryApi as _};
    let mut v: Vec<TrySuggestionEntry> = lean_obj::LArray::<TrySuggestionEntry>::from_obj(entries)
        .iter()
        .cloned()
        .collect();
    v.push(TrySuggestionEntry::from_obj(entry));
    slean_data::util::misc::lean_qsort(
        &mut v,
        &mut |a: &TrySuggestionEntry, b: &TrySuggestionEntry| a.prio() > b.prio(),
    );
    lean_obj::LArray::from_vec(v).into_obj()
}

/// `trySuggestionExtension`'s `exportEntry?`, the default (`initFn._lam_1`): the entry at every
/// `.olean` level.
pub fn try_suggestion_extension_lam_1(_s: &Obj, e: Obj) -> Obj {
    use lean_types::OptionApi as _;
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    let s = lean_types::Option::<Obj>::some(e);
    OLeanEntries::<lean_types::Option<Obj>>::mk(s.clone(), s.clone(), s).into_obj()
}

/// `trySuggestionExtension`'s `finalizeImport := id` (`initFn._lam_2`).
pub fn try_suggestion_extension_lam_2(s: &Obj) -> Obj {
    s.clone()
}

lean_obj::import! {
    pap fn try_suggestion_add_entry() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Try_0__Lean_Elab_Tactic_Try_initFn___lam__0_00___x40_Lean_Elab_Tactic_Try_1536556303____hygCtx___hyg_2_" / 2;
    pap fn try_suggestion_export_entry() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Try_0__Lean_Elab_Tactic_Try_initFn___lam__1_00___x40_Lean_Elab_Tactic_Try_1536556303____hygCtx___hyg_2____boxed" / 2;
    pap fn try_suggestion_finalize_import() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Try_0__Lean_Elab_Tactic_Try_initFn___lam__2_00___x40_Lean_Elab_Tactic_Try_1536556303____hygCtx___hyg_2____boxed" / 1;
}
