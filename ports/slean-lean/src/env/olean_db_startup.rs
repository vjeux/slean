//! Startup code of olean/db's modules in this crate (spec 002 FR26): the `builtin_initialize`
//! blocks of src/Lean/DeclarationRange.lean (`builtinDeclRanges`, `declRangeExt`) as their
//! `initFn`s, with the lambdas they register, each its own exported entry.

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Shared, Value as _};
use lean_types::init::prelude::{Name, NameApi as _};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::env_extension::SimplePersistentEnvExtensionDescrApi as _;
use lean_types::lean::environment::PersistentEnvExtensionDescrCoreApi as _;
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::environment::{
    AsyncBranch, AsyncMode, AsyncModeApi as _, OLeanEntries, OLeanEntriesApi as _,
};
use lean_types::{OptionApi as _, Prod, ProdApi as _};

/// `Lean.<last>`.
fn lean_name(last: &str) -> Name {
    Name::str(
        Name::str(Name::anonymous(), LString::new("Lean")),
        LString::new(last),
    )
}

/// `s.toArray` of a `NameMap α`: its `(name, value)` pairs in key order.
fn name_map_pairs(s: &Obj) -> LArray<Obj> {
    LArray::from_iter(slean_rt::containers::tree_map::raw::foldl(
        s,
        Vec::new(),
        |mut acc, k, v| {
            acc.push(Prod::<Obj, Obj>::new(k.clone(), v.clone()).into_obj());
            acc
        },
    ))
}

/// `builtin_initialize builtinDeclRanges : IO.Ref (NameMap DeclarationRanges) ← IO.mkRef {}`: its
/// `initFn`, a reference to the empty map (`Impl.leaf`).
#[lean_obj::lean_export(
    "_private.Lean.DeclarationRange.0.Lean.initFn._@.Lean.DeclarationRange.3757377111._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_builtin_decl_ranges() -> Result<Obj, IoError> {
    Ok(
        lean_obj::monad::LeanRef::<Obj>::alloc(slean_rt::containers::tree_map::raw::empty())
            .as_obj()
            .clone(),
    )
}

lean_obj::import! {
    /// `declRangeExt`'s `exportEntriesFn` (`initFn._lam_0`).
    pap fn decl_range_ext_export_pap() -> Closure = "l___private_Lean_DeclarationRange_0__Lean_initFn___lam__0_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2____boxed" / 2;
}

/// `builtin_initialize declRangeExt : MapDeclarationExtension DeclarationRanges ←
/// mkMapDeclarationExtension (exportEntriesFn := …)`: its `initFn`, the defaults spelled out
/// (`asyncMode := .async .mainEnv`, `logWrites := false`).
#[lean_obj::lean_export(
    "_private.Lean.DeclarationRange.0.Lean.initFn._@.Lean.DeclarationRange.1764327334._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_decl_range_ext() -> Result<Obj, IoError> {
    crate::env::env_extension::mk_map_declaration_extension(
        Shared::new(lean_name("declRangeExt")).into_inner(),
        Shared::new(AsyncMode::r#async(AsyncBranch::MainEnv)).into_inner(),
        false,
        Shared::new(decl_range_ext_export_pap().into_obj()).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `declRangeExt`'s `exportEntriesFn`: `fun _ s => let ents := s.toArray; { exported := #[],
/// server := ents, «private» := ents }` (declaration ranges are not exported).
#[lean_obj::lean_export(
    "_private.Lean.DeclarationRange.0.Lean.initFn._lam_0._@.Lean.DeclarationRange.1764327334._hygCtx._hyg.2",
    boxed
)]
pub fn decl_range_ext_export(_env: &Obj, s: &Obj) -> Obj {
    let ents = name_map_pairs(s);
    OLeanEntries::<LArray<Obj>>::mk(LArray::new(), ents.clone(), ents).into_obj()
}

// ----- src/Lean/ErrorExplanation.lean -----

type NameMapObj = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, Obj>;

lean_obj::import! {
    /// `errorExplanationExt`'s `addEntryFn` (`initFn._lam_0`).
    pap fn error_explanation_ext_add_entry_pap() -> Closure = "l___private_Lean_ErrorExplanation_0__Lean_initFn___lam__0_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2_" / 2;
    /// Its `addImportedFn` (`initFn._lam_1`).
    pap fn error_explanation_ext_add_imported_pap() -> Closure = "l___private_Lean_ErrorExplanation_0__Lean_initFn___lam__1_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2____boxed" / 1;
    /// Its `toArrayFn` (`initFn._lam_2`, the default `fun es => es.toArray`).
    pap fn error_explanation_ext_to_array_pap() -> Closure = "l___private_Lean_ErrorExplanation_0__Lean_initFn___lam__2_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2_" / 1;
}

/// `builtin_initialize errorExplanationExt : SimplePersistentEnvExtension (Name × ErrorExplanation)
/// (NameMap ErrorExplanation) ← registerSimplePersistentEnvExtension {…}`: its `initFn`, the
/// defaults spelled out (`name := decl_name%`, `asyncMode := .mainOnly`, no `exportEntriesFnEx?`,
/// no `replay?`, `logWrites := false`).
#[lean_obj::lean_export(
    "_private.Lean.ErrorExplanation.0.Lean.initFn._@.Lean.ErrorExplanation.3643637962._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_error_explanation_ext() -> Result<Obj, IoError> {
    let descr = lean_types::lean::env_extension::SimplePersistentEnvExtensionDescr::<Obj, Obj>::mk(
        lean_name("errorExplanationExt"),
        error_explanation_ext_add_entry_pap().into_obj(),
        error_explanation_ext_add_imported_pap().into_obj(),
        error_explanation_ext_to_array_pap().into_obj(),
        lean_types::Option::none(),
        AsyncMode::main_only(),
        lean_types::Option::none(),
        false,
    );
    let inhabited = lean_types::init::prelude::Inhabited::<Obj>::from_obj(
        slean_rt::containers::tree_map::raw::empty(),
    );
    crate::env::env_extension::register_simple_persistent_env_extension(
        &inhabited,
        Shared::new(descr).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `NameMap.insert m n v` (`Name.quickCmp`).
fn name_map_insert(m: Obj, n: Obj, v: Obj) -> Obj {
    use slean_rt::containers::TreeMapExt as _;
    NameMapObj::from_obj(m)
        .insert(slean_rt::containers::name::quick_cmp, Name::from_obj(n), v)
        .into_obj()
}

/// `errorExplanationExt`'s `addEntryFn`: `fun s (n, v) => s.insert n v`.
#[lean_obj::lean_export(
    "_private.Lean.ErrorExplanation.0.Lean.initFn._lam_0._@.Lean.ErrorExplanation.3643637962._hygCtx._hyg.2"
)]
pub fn error_explanation_ext_add_entry(s: Obj, p: Obj) -> Obj {
    let p = Prod::<Obj, Obj>::from_obj(p);
    name_map_insert(s, p.fst().clone(), p.snd().clone())
}

/// `errorExplanationExt`'s `addImportedFn`: every imported module's entries inserted into `∅`, in
/// order.
#[lean_obj::lean_export(
    "_private.Lean.ErrorExplanation.0.Lean.initFn._lam_1._@.Lean.ErrorExplanation.3643637962._hygCtx._hyg.2",
    boxed
)]
pub fn error_explanation_ext_add_imported(ess: &Obj) -> Obj {
    LArray::<LArray<Obj>>::cast_ref(ess).iter().fold(
        slean_rt::containers::tree_map::raw::empty(),
        |acc, es| {
            es.iter().fold(acc, |acc, p| {
                let p = Prod::<Obj, Obj>::cast_ref(p);
                name_map_insert(acc, p.fst().clone(), p.snd().clone())
            })
        },
    )
}

/// `errorExplanationExt`'s `toArrayFn`: `fun es => es.toArray`.
#[lean_obj::lean_export(
    "_private.Lean.ErrorExplanation.0.Lean.initFn._lam_2._@.Lean.ErrorExplanation.3643637962._hygCtx._hyg.2"
)]
pub fn error_explanation_ext_to_array(es: Obj) -> Obj {
    use lean_types::ListApi as _;
    LArray::from_iter(lean_types::List::<Obj>::from_obj(es).iter().cloned()).into_obj()
}

// ----- src/Lean/ExtraModUses.lean -----

/// `_private.Lean.ExtraModUses.0.Lean.<last>`.
fn extra_mod_uses_private(last: &str) -> Name {
    let n = ["_private", "Lean", "ExtraModUses"]
        .iter()
        .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)));
    let n = Name::num(n, lean_obj::Nat::from_u64(0));
    Name::str(Name::str(n, LString::new("Lean")), LString::new(last))
}

/// `registerSimplePersistentEnvExtension descr` with the state's `Inhabited` default.
fn register_simple(default: Obj, descr: Obj) -> Result<Obj, IoError> {
    use lean_types::lean::env_extension::SimplePersistentEnvExtensionDescr;
    crate::env::env_extension::register_simple_persistent_env_extension(
        &lean_types::init::prelude::Inhabited::<Obj>::from_obj(default),
        Shared::new(SimplePersistentEnvExtensionDescr::<Obj, Obj>::from_obj(
            descr,
        ))
        .into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// A `SimplePersistentEnvExtensionDescr` (`asyncMode := .sync`, `logWrites := false`).
fn simple_descr(
    name: Name,
    add_entry: Closure,
    add_imported: Closure,
    to_array: Closure,
    export_ex: Option<Closure>,
    replay: Option<Obj>,
) -> Obj {
    lean_types::lean::env_extension::SimplePersistentEnvExtensionDescr::<Obj, Obj>::mk(
        name,
        add_entry.into_obj(),
        add_imported.into_obj(),
        to_array.into_obj(),
        lean_types::Option::from_option(export_ex.map(|c| c.into_obj())),
        AsyncMode::sync(),
        lean_types::Option::from_option(replay),
        false,
    )
    .into_obj()
}

/// `fun es => es.toArray`, the extensions' `toArrayFn`.
fn list_to_array(es: Obj) -> Obj {
    use lean_types::ListApi as _;
    LArray::from_iter(lean_types::List::<Obj>::from_obj(es).iter().cloned()).into_obj()
}

lean_obj::import! {
    pap fn indirect_mod_use_ext_to_array_pap() -> Closure = "l___private_Lean_ExtraModUses_0__Lean_initFn___lam__0_00___x40_Lean_ExtraModUses_1766255300____hygCtx___hyg_2_" / 1;
    pap fn indirect_mod_use_ext_add_entry_pap() -> Closure = "l___private_Lean_ExtraModUses_0__Lean_initFn___lam__1_00___x40_Lean_ExtraModUses_1766255300____hygCtx___hyg_2____boxed" / 2;
    pap fn indirect_mod_use_ext_add_imported_pap() -> Closure = "l___private_Lean_ExtraModUses_0__Lean_initFn___lam__2_00___x40_Lean_ExtraModUses_1766255300____hygCtx___hyg_2____boxed" / 1;
    pap fn extra_mod_uses_export_pap() -> Closure = "l___private_Lean_ExtraModUses_0__Lean_initFn___lam__0_00___x40_Lean_ExtraModUses_231983239____hygCtx___hyg_2____boxed" / 3;
    pap fn extra_mod_uses_to_array_pap() -> Closure = "l___private_Lean_ExtraModUses_0__Lean_initFn___lam__1_00___x40_Lean_ExtraModUses_231983239____hygCtx___hyg_2_" / 1;
    pap fn extra_mod_uses_add_imported_pap() -> Closure = "l___private_Lean_ExtraModUses_0__Lean_initFn___lam__2_00___x40_Lean_ExtraModUses_231983239____hygCtx___hyg_2____boxed" / 1;
    pap fn extra_mod_uses_add_entry_pap() -> Closure = "l___private_Lean_ExtraModUses_0__Lean_initFn___lam__3_00___x40_Lean_ExtraModUses_231983239____hygCtx___hyg_2_" / 2;
    pap fn extra_mod_uses_contains_pap() -> Closure = "l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_initFn_00___x40_Lean_ExtraModUses_231983239____hygCtx___hyg_2__spec__0___redArg___boxed" / 2;
    pap fn is_extra_rev_mod_use_ext_add_entry_pap() -> Closure = "l___private_Lean_ExtraModUses_0__Lean_initFn___lam__0_00___x40_Lean_ExtraModUses_2233475121____hygCtx___hyg_2_" / 2;
    pap fn is_extra_rev_mod_use_ext_add_imported_pap() -> Closure = "l___private_Lean_ExtraModUses_0__Lean_initFn___lam__1_00___x40_Lean_ExtraModUses_2233475121____hygCtx___hyg_2____boxed" / 1;
    pap fn is_extra_rev_mod_use_ext_to_array_pap() -> Closure = "l___private_Lean_ExtraModUses_0__Lean_initFn___lam__2_00___x40_Lean_ExtraModUses_2233475121____hygCtx___hyg_2_" / 1;
    /// `SimplePersistentEnvExtension.replayOfFilter p f` (its two type arguments erased).
    pap fn replay_of_filter_pap(a: Obj, b: Obj, p: Obj, f: Obj) -> Closure = "l_Lean_SimplePersistentEnvExtension_replayOfFilter___boxed" / 7;
}

type Indirect = lean_types::lean_std::data::hash_map::basic::HashMap<Name, LArray<lean_obj::Nat>>;
type ExtraSet = lean_types::lean::data::persistent_hash_set::PersistentHashSet<
    lean_types::lean::extra_mod_uses::ExtraModUse,
>;

/// `public builtin_initialize indirectModUseExt : SimplePersistentEnvExtension IndirectModUse
/// (Std.HashMap Name (Array ModuleIdx)) ← registerSimplePersistentEnvExtension {…}`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.ExtraModUses.0.Lean.initFn._@.Lean.ExtraModUses.1766255300._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_indirect_mod_use_ext() -> Result<Obj, IoError> {
    use slean_rt::containers::HashMapExt as _;
    register_simple(
        Indirect::empty().into_obj(),
        simple_descr(
            lean_name("indirectModUseExt"),
            indirect_mod_use_ext_add_entry_pap(),
            indirect_mod_use_ext_add_imported_pap(),
            indirect_mod_use_ext_to_array_pap(),
            None,
            None,
        ),
    )
}

/// `indirectModUseExt`'s `toArrayFn`.
#[lean_obj::lean_export(
    "_private.Lean.ExtraModUses.0.Lean.initFn._lam_0._@.Lean.ExtraModUses.1766255300._hygCtx._hyg.2"
)]
pub fn indirect_mod_use_ext_to_array(es: Obj) -> Obj {
    list_to_array(es)
}

/// `indirectModUseExt`'s `addEntryFn s _ := s`.
#[lean_obj::lean_export(
    "_private.Lean.ExtraModUses.0.Lean.initFn._lam_1._@.Lean.ExtraModUses.1766255300._hygCtx._hyg.2",
    boxed
)]
pub fn indirect_mod_use_ext_add_entry(s: &Obj, _e: &Obj) -> Obj {
    s.clone()
}

/// `indirectModUseExt`'s `addImportedFn`: each imported module's index recorded under every
/// declaration it uses indirectly (`s.alter e.declName (·.getD #[] |>.push modIdx)`).
#[lean_obj::lean_export(
    "_private.Lean.ExtraModUses.0.Lean.initFn._lam_2._@.Lean.ExtraModUses.1766255300._hygCtx._hyg.2",
    boxed
)]
pub fn indirect_mod_use_ext_add_imported(es: &Obj) -> Obj {
    use lean_types::lean::extra_mod_uses::{IndirectModUse, IndirectModUseApi as _};
    use slean_rt::containers::HashMapExt as _;
    let mut s = Indirect::empty();
    for (mod_idx, es) in LArray::<LArray<IndirectModUse>>::cast_ref(es)
        .iter()
        .enumerate()
    {
        for e in es.iter() {
            let n = e.decl_name().clone();
            let idxs = s.get(&n).cloned().unwrap_or_else(LArray::new);
            s = s.insert(n, idxs.push(lean_obj::Nat::from_u64(mod_idx as u64)));
        }
    }
    s.into_obj()
}

/// `builtin_initialize extraModUses : SimplePersistentEnvExtension ExtraModUse (PHashSet
/// ExtraModUse) ← registerSimplePersistentEnvExtension {…}`: its `initFn` (private).
#[lean_obj::lean_export(
    "_private.Lean.ExtraModUses.0.Lean.initFn._@.Lean.ExtraModUses.231983239._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_extra_mod_uses() -> Result<Obj, IoError> {
    use slean_rt::containers::PersistentHashMapExt as _;
    let replay = replay_of_filter_pap(
        Obj::boxed(0),
        Obj::boxed(0),
        extra_mod_uses_contains_pap().into_obj(),
        extra_mod_uses_add_entry_pap().into_obj(),
    );
    register_simple(
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Name, lean_obj::Nat>::empty()
            .into_obj(),
        simple_descr(
            extra_mod_uses_private("extraModUses"),
            extra_mod_uses_add_entry_pap(),
            extra_mod_uses_add_imported_pap(),
            extra_mod_uses_to_array_pap(),
            Some(extra_mod_uses_export_pap()),
            Some(replay.into_obj()),
        ),
    )
}

/// `extraModUses`' `exportEntriesFnEx?`: `fun _ _ entries => { exported := #[], server := #[],
/// «private» := entries.toArray }`.
#[lean_obj::lean_export(
    "_private.Lean.ExtraModUses.0.Lean.initFn._lam_0._@.Lean.ExtraModUses.231983239._hygCtx._hyg.2",
    boxed
)]
pub fn extra_mod_uses_export(_env: &Obj, _s: &Obj, entries: Obj) -> Obj {
    OLeanEntries::<LArray<Obj>>::mk(
        LArray::new(),
        LArray::new(),
        LArray::<Obj>::from_obj(list_to_array(entries)),
    )
    .into_obj()
}

/// `extraModUses`' `toArrayFn`.
#[lean_obj::lean_export(
    "_private.Lean.ExtraModUses.0.Lean.initFn._lam_1._@.Lean.ExtraModUses.231983239._hygCtx._hyg.2"
)]
pub fn extra_mod_uses_to_array(es: Obj) -> Obj {
    list_to_array(es)
}

/// `extraModUses`' `addImportedFn _ := {}`.
#[lean_obj::lean_export(
    "_private.Lean.ExtraModUses.0.Lean.initFn._lam_2._@.Lean.ExtraModUses.231983239._hygCtx._hyg.2",
    boxed
)]
pub fn extra_mod_uses_add_imported(_es: &Obj) -> Obj {
    use slean_rt::containers::PersistentHashMapExt as _;
    lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Name, lean_obj::Nat>::empty()
        .into_obj()
}

/// `extraModUses`' `addEntryFn m k := m.insert k` (`instBEqExtraModUse`, `instHashableExtraModUse`).
#[lean_obj::lean_export(
    "_private.Lean.ExtraModUses.0.Lean.initFn._lam_3._@.Lean.ExtraModUses.231983239._hygCtx._hyg.2"
)]
pub fn extra_mod_uses_add_entry(s: Obj, e: Obj) -> Obj {
    crate::data::data::persistent_hash_set::insert(
        ::lean_obj::retype(
            crate::env::extra_mod_uses::INST_BEQ_EXTRA_MOD_USE
                .get()
                .clone(),
        ),
        ::lean_obj::retype(
            crate::lean_globals::lean::extra_mod_uses::INST_HASHABLE_EXTRA_MOD_USE
                .get()
                .clone(),
        ),
        ::lean_obj::retype(ExtraSet::from_obj(s)),
        ::lean_obj::retype(lean_types::lean::extra_mod_uses::ExtraModUse::from_obj(e)),
    )
    .into_obj()
}

/// `(·.contains ·)`, `extraModUses`' replay filter (its specialization's entry).
#[lean_obj::lean_export(
    "Lean.PersistentHashMap.contains._at_._private.Lean.ExtraModUses.0.Lean.initFn._@.Lean.ExtraModUses.231983239._hygCtx._hyg.2.spec_0._redArg",
    boxed
)]
pub fn extra_mod_uses_contains(s: &Obj, e: &Obj) -> u8 {
    u8::from(crate::data::data::persistent_hash_set::contains(
        ::lean_obj::retype(
            crate::env::extra_mod_uses::INST_BEQ_EXTRA_MOD_USE
                .get()
                .clone(),
        ),
        ::lean_obj::retype(
            crate::lean_globals::lean::extra_mod_uses::INST_HASHABLE_EXTRA_MOD_USE
                .get()
                .clone(),
        ),
        ::lean_obj::retype(ExtraSet::from_obj(s.clone())),
        ::lean_obj::retype(lean_types::lean::extra_mod_uses::ExtraModUse::from_obj(
            e.clone(),
        )),
    ))
}

/// `builtin_initialize isExtraRevModUseExt : SimplePersistentEnvExtension Unit Unit ←
/// registerSimplePersistentEnvExtension {…}`: its `initFn` (private).
#[lean_obj::lean_export(
    "_private.Lean.ExtraModUses.0.Lean.initFn._@.Lean.ExtraModUses.2233475121._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_is_extra_rev_mod_use_ext() -> Result<Obj, IoError> {
    register_simple(
        Obj::boxed(0),
        simple_descr(
            extra_mod_uses_private("isExtraRevModUseExt"),
            is_extra_rev_mod_use_ext_add_entry_pap(),
            is_extra_rev_mod_use_ext_add_imported_pap(),
            is_extra_rev_mod_use_ext_to_array_pap(),
            None,
            None,
        ),
    )
}

/// `isExtraRevModUseExt`'s `addEntryFn s e := ()`.
#[lean_obj::lean_export(
    "_private.Lean.ExtraModUses.0.Lean.initFn._lam_0._@.Lean.ExtraModUses.2233475121._hygCtx._hyg.2"
)]
pub fn is_extra_rev_mod_use_ext_add_entry(_s: Obj, _e: Obj) -> Obj {
    Obj::boxed(0)
}

/// `isExtraRevModUseExt`'s `addImportedFn _ := ()`.
#[lean_obj::lean_export(
    "_private.Lean.ExtraModUses.0.Lean.initFn._lam_1._@.Lean.ExtraModUses.2233475121._hygCtx._hyg.2",
    boxed
)]
pub fn is_extra_rev_mod_use_ext_add_imported(_es: &Obj) -> Obj {
    Obj::boxed(0)
}

/// `isExtraRevModUseExt`'s `toArrayFn`.
#[lean_obj::lean_export(
    "_private.Lean.ExtraModUses.0.Lean.initFn._lam_2._@.Lean.ExtraModUses.2233475121._hygCtx._hyg.2"
)]
pub fn is_extra_rev_mod_use_ext_to_array(es: Obj) -> Obj {
    list_to_array(es)
}

/// `builtin_initialize registerTraceClass `extraModUses`: its `initFn` (`ref := decl_name%`).
#[lean_obj::lean_export(
    "_private.Lean.ExtraModUses.0.Lean.initFn._@.Lean.ExtraModUses.4259277863._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_trace_extra_mod_uses() -> Result<(), IoError> {
    crate::core::rt::trace::register_trace_classes(
        &[("extraModUses", false)],
        crate::core::rt::names::hygienic_private_name(
            &["Lean", "ExtraModUses"],
            &["Lean", "initFn"],
            4259277863,
            2,
        ),
    )
    .map(drop)
}

// ----- src/Lean/Namespace.lean -----

type NamespaceState = lean_types::lean::data::s_map::SMap<Name, Obj>;

lean_obj::import! {
    /// `namespacesExt`'s `addEntryFn` (`initFn._lam_0`).
    pap fn namespaces_ext_add_entry_pap() -> Closure = "l___private_Lean_Namespace_0__Lean_initFn___lam__0_00___x40_Lean_Namespace_2944694996____hygCtx___hyg_2_" / 2;
    /// Its `statsFn` (`initFn._lam_1`).
    pap fn namespaces_ext_stats_pap() -> Closure = "l___private_Lean_Namespace_0__Lean_initFn___lam__1_00___x40_Lean_Namespace_2944694996____hygCtx___hyg_2____boxed" / 1;
    /// Its `exportEntriesFn` (`initFn._lam_2`, given the sort's lifted lower bound `0`).
    pap fn namespaces_ext_export_pap(lo: Obj) -> Closure = "l___private_Lean_Namespace_0__Lean_initFn___lam__2_00___x40_Lean_Namespace_2944694996____hygCtx___hyg_2____boxed" / 2;
    /// The core's `exportEntriesFnEx` (`initFn._lam_3`, given the same `0`).
    pap fn namespaces_ext_export_ex_pap(lo: Obj) -> Closure = "l___private_Lean_Namespace_0__Lean_initFn___lam__3_00___x40_Lean_Namespace_2944694996____hygCtx___hyg_2____boxed" / 3;
    /// Its `addImportedFn` (`initFn._lam_4`, an `ImportM` action given the lifted `0` and
    /// `stage₁ := true`).
    pap fn namespaces_ext_add_imported_pap(zero: Obj, stage1: Obj) -> Closure = "l___private_Lean_Namespace_0__Lean_initFn___lam__4_00___x40_Lean_Namespace_2944694996____hygCtx___hyg_2____boxed" / 5;
    /// Its `mkInitial` (`initFn._lam_5`, `pure {}` given `{}`).
    pap fn namespaces_ext_mk_initial_pap(empty: Obj) -> Closure = "l___private_Lean_Namespace_0__Lean_initFn___lam__5_00___x40_Lean_Namespace_2944694996____hygCtx___hyg_2____boxed" / 2;
}

/// `Environment.Visibility.public` (`.private` is `0`).
const VISIBILITY_PUBLIC: usize = 1;

/// `builtin_initialize namespacesExt : PersistentEnvExtension Name Name State ←
/// registerPersistentEnvExtension {…}` (private): its `initFn`, the defaults spelled out
/// (`asyncMode := .local`, no `replay?`, `logWrites := false`).
#[lean_obj::lean_export(
    "_private.Lean.Namespace.0.Lean.initFn._@.Lean.Namespace.2944694996._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_namespaces_ext() -> Result<Obj, IoError> {
    use lean_types::lean::environment::{
        PersistentEnvExtensionDescr, PersistentEnvExtensionDescrApi as _,
    };
    use slean_rt::containers::SMapExt as _;
    let name = ["_private", "Lean", "Namespace"]
        .iter()
        .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)));
    let name = Name::str(
        Name::str(
            Name::num(name, lean_obj::Nat::from_u64(0)),
            LString::new("Lean"),
        ),
        LString::new("namespacesExt"),
    );
    let core = lean_types::lean::environment::PersistentEnvExtensionDescrCore::<Obj, Obj, Obj>::mk(
        name,
        namespaces_ext_mk_initial_pap(NamespaceState::empty().into_obj()).into_obj(),
        namespaces_ext_add_imported_pap(Obj::boxed(0), Obj::boxed(1)).into_obj(),
        namespaces_ext_add_entry_pap().into_obj(),
        namespaces_ext_export_ex_pap(Obj::boxed(0)).into_obj(),
        namespaces_ext_stats_pap().into_obj(),
        AsyncMode::local(),
        lean_types::Option::none(),
        false,
        false,
    );
    let d = PersistentEnvExtensionDescr::<Obj, Obj, Obj>::mk(
        core,
        namespaces_ext_export_pap(Obj::boxed(0)).into_obj(),
    );
    crate::env::environment::register_persistent_env_extension_unsafe(
        &lean_types::init::prelude::Inhabited::<Obj>::from_obj(Obj::boxed(0)),
        Shared::new(d).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `namespacesExt`'s `addEntryFn`: `fun s n => s.insert n .public` (local entries are not from
/// private imports).
#[lean_obj::lean_export(
    "_private.Lean.Namespace.0.Lean.initFn._lam_0._@.Lean.Namespace.2944694996._hygCtx._hyg.2"
)]
pub fn namespaces_ext_add_entry(s: Obj, n: Obj) -> Obj {
    use slean_rt::containers::SMapExt as _;
    NamespaceState::from_obj(s)
        .insert(Name::from_obj(n), Obj::boxed(VISIBILITY_PUBLIC))
        .into_obj()
}

/// `namespacesExt`'s `statsFn`: the default `fun _ => Format.nil`.
#[lean_obj::lean_export(
    "_private.Lean.Namespace.0.Lean.initFn._lam_1._@.Lean.Namespace.2944694996._hygCtx._hyg.2",
    boxed
)]
pub fn namespaces_ext_stats(_s: &Obj) -> Obj {
    Obj::boxed(0)
}

/// `exportEntriesFn s`: the namespaces declared in this module (`map₂`), sorted by
/// `Name.quickLt`.
fn namespaces_sorted(s: &Obj) -> LArray<Obj> {
    use lean_types::lean::data::s_map::SMapApi as _;
    let s = NamespaceState::cast_ref(s);
    let mut names: Vec<Name> =
        slean_rt::containers::phash_map::raw::foldl(s.map2(), Vec::new(), |mut acc, k, _| {
            acc.push(Name::from_obj(k.clone()));
            acc
        });
    names.sort_by(slean_rt::containers::name::quick_cmp);
    LArray::from_iter(names.into_iter().map(lean_obj::Value::into_obj))
}

/// `namespacesExt`'s `exportEntriesFn` (`_lo` is the sort's lifted lower bound).
#[lean_obj::lean_export(
    "_private.Lean.Namespace.0.Lean.initFn._lam_2._@.Lean.Namespace.2944694996._hygCtx._hyg.2",
    boxed
)]
pub fn namespaces_ext_export(_lo: Obj, s: &Obj) -> Obj {
    namespaces_sorted(s).into_obj()
}

/// The core's `exportEntriesFnEx`: every level gets the same entries (`OLeanEntries.uniform`).
#[lean_obj::lean_export(
    "_private.Lean.Namespace.0.Lean.initFn._lam_3._@.Lean.Namespace.2944694996._hygCtx._hyg.2",
    boxed
)]
pub fn namespaces_ext_export_ex(_lo: Obj, _env: &Obj, s: &Obj) -> Obj {
    let e = namespaces_sorted(s);
    OLeanEntries::<LArray<Obj>>::mk(e.clone(), e.clone(), e).into_obj()
}

/// `namespacesExt`'s `addImportedFn`: a `Std.HashMap` sized for every imported entry, each
/// namespace at the highest visibility of the modules declaring it, as the stage-2 `SMap` (Lean
/// computes the `HashMap` first for start-up time; spec 002 FR26 keeps that shape).
#[lean_obj::lean_export(
    "_private.Lean.Namespace.0.Lean.initFn._lam_4._@.Lean.Namespace.2944694996._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn namespaces_ext_add_imported(_zero: Obj, stage1: u8, entries: Obj, ctx: &Obj) -> Obj {
    use lean_types::lean::data::s_map::SMapApi as _;
    use lean_types::lean::environment::{
        ContextApi as _, EffectiveImportApi as _, EnvironmentHeaderApi as _,
    };
    use lean_types::lean::setup::ImportApi as _;
    use slean_rt::containers::{HashMapExt as _, SMapExt as _};
    type Map = lean_types::lean_std::data::hash_map::basic::HashMap<Name, Obj>;
    let entries = LArray::<LArray<Name>>::from_obj(entries);
    let capacity: usize = entries.iter().map(|e| e.len()).sum();
    let mut map = Map::from_obj(slean_rt::containers::hash_map::raw::empty(capacity));
    let env = lean_types::lean::environment::Context::cast_ref(ctx).env();
    let header = crate::env::environment::header(env);
    for (module, mod_entries) in header.modules().iter().zip(entries.iter()) {
        let vis = usize::from(module.to_import().is_exported());
        for e in mod_entries.iter() {
            let v = match map.get(e) {
                Some(old) if old.unbox() == Some(VISIBILITY_PUBLIC) => VISIBILITY_PUBLIC,
                _ => vis,
            };
            map = map.insert(e.clone(), Obj::boxed(v));
        }
    }
    let s = NamespaceState::mk(
        stage1 != 0,
        map,
        slean_rt::containers::phash_map::raw::mk_empty_entries(),
    );
    lean_obj::closure::est_out(Ok(s.switch().into_obj()))
}

/// `namespacesExt`'s `mkInitial`: `pure {}`.
#[lean_obj::lean_export(
    "_private.Lean.Namespace.0.Lean.initFn._lam_5._@.Lean.Namespace.2944694996._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn namespaces_ext_mk_initial(s: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(s))
}

// ----- src/Lean/Class.lean -----

lean_obj::import! {
    /// `classExtension`'s `toArrayFn` (`initFn._lam_0`).
    pap fn class_extension_to_array_pap() -> Closure = "l___private_Lean_Class_0__Lean_initFn___lam__0_00___x40_Lean_Class_2142862903____hygCtx___hyg_2_" / 1;
    /// Its `addImportedFn` (`initFn._lam_1`).
    pap fn class_extension_add_imported_pap() -> Closure = "l___private_Lean_Class_0__Lean_initFn___lam__1_00___x40_Lean_Class_2142862903____hygCtx___hyg_2____boxed" / 1;
    /// `ClassState.addEntry`, its `addEntryFn`.
    pap fn class_state_add_entry_pap() -> Closure = "l_Lean_ClassState_addEntry" / 2;
}

/// `builtin_initialize classExtension : SimplePersistentEnvExtension ClassEntry ClassState ←
/// registerSimplePersistentEnvExtension {…}`: its `initFn`, the defaults spelled out
/// (`asyncMode := .mainOnly`, no `exportEntriesFnEx?`, no `replay?`; `logWrites := true`).
#[lean_obj::lean_export(
    "_private.Lean.Class.0.Lean.initFn._@.Lean.Class.2142862903._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_class_extension() -> Result<Obj, IoError> {
    let descr = lean_types::lean::env_extension::SimplePersistentEnvExtensionDescr::<Obj, Obj>::mk(
        lean_name("classExtension"),
        class_state_add_entry_pap().into_obj(),
        class_extension_add_imported_pap().into_obj(),
        class_extension_to_array_pap().into_obj(),
        lean_types::Option::none(),
        AsyncMode::main_only(),
        lean_types::Option::none(),
        true,
    );
    let inhabited = lean_types::init::prelude::Inhabited::<Obj>::from_obj(
        ::lean_types::lean::class::lean_inst_inhabited_class_state_default::<
            crate::data::derive_rt::Rt,
        >()
        .into_obj(),
    );
    crate::env::env_extension::register_simple_persistent_env_extension(
        &inhabited,
        Shared::new(descr).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `classExtension`'s `toArrayFn`: `fun es => es.toArray`.
#[lean_obj::lean_export(
    "_private.Lean.Class.0.Lean.initFn._lam_0._@.Lean.Class.2142862903._hygCtx._hyg.2"
)]
pub fn class_extension_to_array(es: Obj) -> Obj {
    list_to_array(es)
}

/// `classExtension`'s `addImportedFn`: `(mkStateFromImportedEntries ClassState.addEntry {} es).switch`.
#[lean_obj::lean_export(
    "_private.Lean.Class.0.Lean.initFn._lam_1._@.Lean.Class.2142862903._hygCtx._hyg.2",
    boxed
)]
pub fn class_extension_add_imported(es: &Obj) -> Obj {
    use lean_types::lean::class::ClassEntry;
    let s = LArray::<LArray<ClassEntry>>::cast_ref(es).iter().fold(
        ::lean_types::lean::class::lean_inst_inhabited_class_state_default::<
            crate::data::derive_rt::Rt,
        >(),
        |s, es| {
            es.iter().fold(s, |s, e| {
                crate::env::class::class_state_add_entry(s, e.clone())
            })
        },
    );
    crate::env::class::class_state_switch(s).into_obj()
}

lean_obj::import! {
    /// `@[class]`'s `add` (`init._lam_0`, given the attribute's name).
    pap fn class_attr_add_pap(attr_name: Obj) -> Closure = "l___private_Lean_Class_0__Lean_init___lam__0___boxed" / 7;
    /// The `erase` both attributes share (`init._lam_1`, `AttributeImpl`'s default, given the
    /// attribute's name).
    pap fn class_attr_erase_pap(attr_name: Obj) -> Closure = "l___private_Lean_Class_0__Lean_init___lam__1___boxed" / 5;
    /// `@[univ_out_params]`'s `add` (`initFn._lam_1`, given `modifyState`'s `asyncDecl :=
    /// .anonymous`, the loop's `0` and the attribute's name).
    pap fn univ_out_params_add_pap(async_decl: Obj, zero: Obj, attr_name: Obj) -> Closure = "l___private_Lean_Class_0__Lean_initFn___lam__1_00___x40_Lean_Class_4052238930____hygCtx___hyg_2____boxed" / 9;
}

crate::static_name! {
    CLASS_ATTR = "class";
    UNIV_OUT_PARAMS_ATTR = "univ_out_params";
}

type CoreRes = Result<Obj, lean_types::lean::exception::Exception>;

/// `registerBuiltinAttribute { ref, name, descr, add, erase }` (`.afterTypeChecking`), everything
/// stored shared.
fn register_attribute(
    r: Name,
    name: Name,
    descr: &str,
    add: Closure,
    erase: Closure,
) -> Result<(), IoError> {
    use lean_types::lean::attributes::{
        AttributeApplicationTime, AttributeImpl, AttributeImplApi as _, AttributeImplCore,
        AttributeImplCoreApi as _,
    };
    let core = AttributeImplCore::mk(
        r,
        name,
        LString::new(descr),
        AttributeApplicationTime::AfterTypeChecking,
    );
    let imp = AttributeImpl::mk(
        core,
        add.into_obj(),
        erase.into_obj(),
        crate::env::attributes::default_forwarded_attrs(),
    );
    crate::env::attributes::register_builtin_attribute(Shared::new(imp).into_inner()).map(drop)
}

/// Registers an inductive type or structure as a type class. Using `class` or `class inductive` is
/// generally preferred over using `@[class] structure` or `@[class] inductive` directly.
#[lean_obj::builtin_doc(
    decl = "_private.Lean.Class.0.Lean.init",
    lean_src = "Lean/Class.lean:185",
    doc
)]
#[lean_obj::lean_export("_private.Lean.Class.0.Lean.init", io, boxed)]
pub fn class_attr_init() -> Result<(), IoError> {
    let n = ["_private", "Lean", "Class"]
        .iter()
        .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)));
    let r = Name::str(
        Name::str(
            Name::num(n, lean_obj::Nat::from_u64(0)),
            LString::new("Lean"),
        ),
        LString::new("init"),
    );
    let attr = CLASS_ATTR.get().clone();
    register_attribute(
        r,
        attr.clone(),
        "type class",
        class_attr_add_pap(attr.clone().into_obj()),
        class_attr_erase_pap(attr.into_obj()),
    )
}

/// `@[class]`'s `add`: no arguments, global only, then `addClass` (its error thrown) on the
/// environment read first.
#[lean_obj::lean_export(
    "_private.Lean.Class.0.Lean.init._lam_0",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn class_attr_add(
    m: &mut lean_types::monad::CoreM<'_>,
    attr_name: Obj,
    decl: Obj,
    stx: Obj,
    kind: u8,
) -> CoreRes {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::init::prelude::Except;
    let env = m.env();
    crate::env::attributes::ensure_no_args(m, lean_types::init::prelude::Syntax::from_obj(stx))?;
    if kind != 0 {
        return crate::env::attributes::throw_attr_must_be_global(
            m,
            &Name::from_obj(attr_name),
            kind,
        );
    }
    let r: Except<
        lean_types::lean::message::MessageData,
        lean_types::lean::environment::LeanEnvironment,
    > = crate::env::class::add_class(env, Name::from_obj(decl));
    match r.view() {
        lean_types::init::prelude::ExceptView::Ok { a0: env } => {
            let env = env.clone();
            m.modify_env(|_| env);
            Ok(Obj::boxed(0))
        }
        lean_types::init::prelude::ExceptView::Error { a0: msg } => {
            let msg = msg.clone();
            crate::core::rt::monad_env::throw_error(m, msg)
        }
        lean_types::init::prelude::ExceptView::_Phantom(never, _) => match never {},
    }
}

/// `AttributeImpl`'s default `erase`: ``throwError m!"Attribute `[{attrName}]` cannot be erased"``.
#[lean_obj::lean_export(
    "_private.Lean.Class.0.Lean.init._lam_1",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn class_attr_erase(
    m: &mut lean_types::monad::CoreM<'_>,
    attr_name: Obj,
    _decl: &Obj,
) -> CoreRes {
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    let s =
        |x: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(x));
    let msg = MessageData::compose(
        MessageData::compose(
            s("Attribute `["),
            crate::data::vocab::message::message_of_name(Name::from_obj(attr_name)),
        ),
        s("]` cannot be erased"),
    );
    crate::core::rt::monad_env::throw_error(m, msg)
}

/// `builtin_initialize registerBuiltinAttribute { name := `univ_out_params, … }`: its `initFn`
/// (`ref := decl_name%`).
#[lean_obj::lean_export(
    "_private.Lean.Class.0.Lean.initFn._@.Lean.Class.4052238930._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_univ_out_params_attr() -> Result<(), IoError> {
    let attr = UNIV_OUT_PARAMS_ATTR.get().clone();
    let add_closure =
        univ_out_params_add_pap(Obj::boxed(0), Obj::boxed(0), attr.clone().into_obj());
    register_attribute(
        crate::core::rt::names::hygienic_private_name(
            &["Lean", "Class"],
            &["Lean", "initFn"],
            4052238930,
            2,
        ),
        attr.clone(),
        "universe output parameters for a type class",
        add_closure,
        class_attr_erase_pap(attr.into_obj()),
    )
}

/// `@[univ_out_params u v …]`'s `add`: global only, on a class; each argument a universe parameter
/// of the class (else the error at the argument); the class entry gets the positions of the named
/// universe parameters and the class's out-parameter positions (`classExtension.addEntry (log :=
/// .decl decl)`).
#[lean_obj::lean_export(
    "_private.Lean.Class.0.Lean.initFn._lam_1._@.Lean.Class.4052238930._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn univ_out_params_add(
    m: &mut lean_types::monad::CoreM<'_>,
    async_decl: Obj,
    _zero: Obj,
    attr_name: Obj,
    decl: Obj,
    stx: &Obj,
    kind: u8,
) -> CoreRes {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::class::{ClassEntry, ClassEntryApi as _};
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    use slean_init::core_data::init::prelude::{
        syntax_get_arg as get_arg, syntax_get_id as get_id,
    };
    if kind != 0 {
        return crate::env::attributes::throw_attr_must_be_global(
            m,
            &Name::from_obj(attr_name),
            kind,
        );
    }
    let s =
        |x: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(x));
    let env = m.env();
    let decl = Name::from_obj(decl);
    if !crate::env::class::is_class(env.clone(), &decl) {
        let msg = MessageData::compose(
            MessageData::compose(
                s("invalid `univ_out_params`, `"),
                crate::data::vocab::message::message_of_name(decl.clone()),
            ),
            s("` is not a class"),
        );
        return crate::core::rt::monad_env::throw_error(m, msg);
    }
    let info = crate::core::rt::monad_env::get_const_info(m, decl.clone())?;
    let us: Vec<Name> = {
        use lean_types::ListApi as _;
        crate::data::vocab::declaration::level_params(&info)
            .iter()
            .cloned()
            .collect()
    };
    let stx = lean_types::init::prelude::Syntax::cast_ref(stx);
    let args = slean_init::core_data::init::prelude::syntax_get_args(&get_arg(
        stx,
        &lean_obj::Nat::from_u64(1),
    ));
    for arg in args.iter() {
        let id = slean_init::core_data::init::prelude::syntax_get_id(arg);
        if !us
            .iter()
            .any(|u| lean_types::externs::init::prelude::name_beq(&id, u))
        {
            let msg = MessageData::compose(
                MessageData::compose(
                    MessageData::compose(
                        MessageData::compose(
                            s("`"),
                            crate::data::vocab::message_format::of_syntax(arg.clone()),
                        ),
                        s("` is not a universe parameter of `"),
                    ),
                    crate::data::vocab::message::message_of_name(decl.clone()),
                ),
                s("`"),
            );
            return crate::core::rt::monad_env::throw_error_at(m, arg, msg);
        }
    }
    let ids: Vec<Name> = args.iter().map(get_id).collect();
    let out_level_params = LArray::from_iter(
        us.iter()
            .enumerate()
            .filter(|(_, u)| {
                ids.iter()
                    .any(|a| lean_types::externs::init::prelude::name_beq(u, a))
            })
            .map(|(i, _)| lean_obj::Nat::from_u64(i as u64)),
    );
    let out_params = crate::env::class::get_out_param_positions_q(env, &decl)
        .get()
        .cloned()
        .unwrap_or_else(LArray::new);
    let entry = ClassEntry::mk(decl.clone(), out_params, out_level_params);
    let ext = lean_types::lean::environment::PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(
        crate::lean_globals::lean::class::CLASS_EXTENSION.get(),
    )
    .clone();
    let mode = ext.to_env_extension().async_mode().clone();
    m.modify_env(|env| {
        crate::env::environment::add_entry(
            ext,
            env,
            entry.into_obj(),
            &mode,
            Name::from_obj(async_decl),
            lean_types::lean::environment::WriteLog::decl(decl),
        )
    });
    Ok(Obj::boxed(0))
}

/// `List.elem n l` in `univ_out_params`' initializer (Lean/Class.lean; its `Name`
/// specialization, `Name.beq`): whether `l` contains `n`.
#[lean_obj::lean_export(
    "List.elem._at_._private.Lean.Class.0.Lean.initFn._@.Lean.Class.4052238930._hygCtx._hyg.2.spec_1",
    boxed
)]
pub fn list_elem_name(n: &Obj, l: &Obj) -> u8 {
    use lean_types::ListApi as _;
    let n = Name::cast_ref(n);
    let l = <lean_types::List<Name> as lean_obj::Value>::cast_ref(l);
    u8::from(l.iter().any(|m| lean_types::derive::BEq::beq(m, n)))
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "olean_db_startup/derived.rs"]
pub mod derived;
