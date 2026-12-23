//! Startup code of `Lean.DocString.Extension` (`src/Lean/DocString/Extension.lean`): its
//! declaration-docstring map extensions (`docStringExt`, `inheritDocStringExt`,
//! `versoDocStringExt`) and module-docstring extensions (`moduleDocExt`, `versoModuleDocExt`), the
//! `initFn`s and their exported lambdas (spec 002 FR24/FR26). Ported by compiler-ir (runtime's
//! finish-line init steps).

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value as _};
use lean_types::init::prelude::Name;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::env_extension::SimplePersistentEnvExtensionDescrApi as _;

fn sh<T: lean_obj::Value>(v: T) -> T {
    lean_obj::Shared::new(v).into_inner()
}

/// `{ exported := #[], server := ents, «private» := ents }`, the entries of every docstring
/// extension's export function.
fn server_only_entries(ents: lean_obj::LArray<Obj>) -> Obj {
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    OLeanEntries::<lean_obj::LArray<Obj>>::mk(lean_obj::LArray::new(), ents.clone(), ents)
        .into_obj()
}

/// The map extensions' `exportEntriesFn := fun _ s => let ents := s.toArray; { exported := #[],
/// server := ents, «private» := ents }` (each `initFn`'s `_lam_0`).
fn map_ext_export(s: &Obj) -> Obj {
    use lean_types::{Prod, ProdApi as _};
    let ents: Vec<Obj> =
        slean_rt::containers::tree_map::raw::foldl(s, Vec::new(), |mut acc, k, v| {
            acc.push(Prod::<Obj, Obj>::new(k.clone(), v.clone()).into_obj());
            acc
        });
    server_only_entries(lean_obj::LArray::from_iter(ents))
}

fn map_ext(
    name: Name,
    branch: lean_types::lean::environment::AsyncBranch,
    export: Closure,
) -> Result<Obj, IoError> {
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    crate::env::env_extension::mk_map_declaration_extension(
        sh(name),
        AsyncMode::r#async(branch),
        false,
        sh(export.into_obj()),
    )
    .map(lean_obj::Value::into_obj)
}

/// `builtin_initialize docStringExt : MapDeclarationExtension String ← mkMapDeclarationExtension
/// (asyncMode := .async .asyncEnv) (exportEntriesFn := …)`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Extension.0.Lean.initFn._@.Lean.DocString.Extension.101684723._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_doc_string_ext() -> Result<Obj, IoError> {
    map_ext(
        crate::core::rt::names::name(&["Lean", "docStringExt"]),
        lean_types::lean::environment::AsyncBranch::AsyncEnv,
        doc_string_ext_export(),
    )
}

/// `docStringExt`'s `exportEntriesFn` (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.DocString.Extension.0.Lean.initFn._lam_0._@.Lean.DocString.Extension.101684723._hygCtx._hyg.2",
    boxed
)]
pub fn doc_string_ext_lam_0(_env: &Obj, s: &Obj) -> Obj {
    map_ext_export(s)
}

/// `private builtin_initialize inheritDocStringExt : MapDeclarationExtension Name ←
/// mkMapDeclarationExtension (exportEntriesFn := …)`: its `initFn` (`asyncMode` the default
/// `.async .mainEnv`).
#[lean_obj::lean_export(
    "_private.Lean.DocString.Extension.0.Lean.initFn._@.Lean.DocString.Extension.2763720193._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_inherit_doc_string_ext() -> Result<Obj, IoError> {
    map_ext(
        crate::data::data::options::private_name(
            name!("Lean.DocString.Extension"),
            name!("Lean.inheritDocStringExt"),
        ),
        lean_types::lean::environment::AsyncBranch::MainEnv,
        inherit_doc_string_ext_export(),
    )
}

/// `inheritDocStringExt`'s `exportEntriesFn` (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.DocString.Extension.0.Lean.initFn._lam_0._@.Lean.DocString.Extension.2763720193._hygCtx._hyg.2",
    boxed
)]
pub fn inherit_doc_string_ext_lam_0(_env: &Obj, s: &Obj) -> Obj {
    map_ext_export(s)
}

/// `builtin_initialize versoDocStringExt : MapDeclarationExtension VersoDocString ←
/// mkMapDeclarationExtension (asyncMode := .async .asyncEnv) (exportEntriesFn := …)`: its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Extension.0.Lean.initFn._@.Lean.DocString.Extension.2538023809._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_verso_doc_string_ext() -> Result<Obj, IoError> {
    map_ext(
        crate::core::rt::names::name(&["Lean", "versoDocStringExt"]),
        lean_types::lean::environment::AsyncBranch::AsyncEnv,
        verso_doc_string_ext_export(),
    )
}

/// `versoDocStringExt`'s `exportEntriesFn` (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.DocString.Extension.0.Lean.initFn._lam_0._@.Lean.DocString.Extension.2538023809._hygCtx._hyg.2",
    boxed
)]
pub fn verso_doc_string_ext_lam_0(_env: &Obj, s: &Obj) -> Obj {
    map_ext_export(s)
}

/// A module-docstring extension: `registerSimplePersistentEnvExtension { addImportedFn := fun _
/// => {}, addEntryFn, exportEntriesFnEx? := some fun _ _ es => let ents := es.toArray; { exported
/// := #[], server := ents, «private» := ents } }` (`toArrayFn` the default, `asyncMode :=
/// .mainOnly`), its callbacks the paps of the exported lambdas.
fn module_doc_ext(
    name: Name,
    add_entry: Closure,
    add_imported: Closure,
    to_array: Closure,
    export: Closure,
) -> Result<Obj, IoError> {
    use lean_types::OptionApi as _;

    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let descr = lean_types::lean::env_extension::SimplePersistentEnvExtensionDescr::<Obj, Obj>::mk(
        sh(name),
        sh(add_entry.into_obj()),
        sh(add_imported.into_obj()),
        sh(to_array.into_obj()),
        lean_types::Option::some(sh(export.into_obj())),
        AsyncMode::main_only(),
        lean_types::Option::none(),
        false,
    );
    let inhabited = lean_types::init::prelude::Inhabited::<Obj>::from_obj(Obj::boxed(0));
    crate::env::env_extension::register_simple_persistent_env_extension(&inhabited, sh(descr))
        .map(lean_obj::Value::into_obj)
}

/// The module-docstring extensions' `toArrayFn` (`initFn._lam_0`): `es.toArray`.
fn list_to_array(es: Obj) -> Obj {
    use lean_types::containers::ListApi as _;
    lean_obj::LArray::from_iter(lean_types::List::<Obj>::from_obj(es).iter().cloned()).into_obj()
}

/// The module-docstring extensions' `exportEntriesFnEx?` (`initFn._lam_1`).
fn module_doc_export(es: Obj) -> Obj {
    use lean_types::containers::ListApi as _;
    server_only_entries(lean_obj::LArray::from_iter(
        lean_types::List::<Obj>::from_obj(es).iter().cloned(),
    ))
}

/// The module-docstring extensions' `addImportedFn := fun _ => {}` (`initFn._lam_2`, over the
/// hoisted `0` of the empty array's size): the empty `PersistentArray` (`VersoModuleDocs` is one
/// too).
fn empty_persistent_array() -> Obj {
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    lean_types::lean::data::persistent_array::PersistentArray::<Obj>::empty().into_obj()
}

/// `private builtin_initialize moduleDocExt : SimplePersistentEnvExtension ModuleDoc
/// (PersistentArray ModuleDoc) ← registerSimplePersistentEnvExtension { addEntryFn := fun s e =>
/// s.push e, … }`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Extension.0.Lean.initFn._@.Lean.DocString.Extension.1709132598._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_module_doc_ext() -> Result<Obj, IoError> {
    module_doc_ext(
        crate::data::data::options::private_name(
            name!("Lean.DocString.Extension"),
            name!("Lean.moduleDocExt"),
        ),
        persistent_array_push(),
        module_doc_ext_add_imported(Obj::boxed(0)),
        module_doc_ext_to_array(),
        module_doc_ext_export(),
    )
}

/// `moduleDocExt`'s `toArrayFn` (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.DocString.Extension.0.Lean.initFn._lam_0._@.Lean.DocString.Extension.1709132598._hygCtx._hyg.2"
)]
pub fn module_doc_ext_lam_0(es: Obj) -> Obj {
    list_to_array(es)
}

/// `moduleDocExt`'s `exportEntriesFnEx?` (`initFn._lam_1`).
#[lean_obj::lean_export(
    "_private.Lean.DocString.Extension.0.Lean.initFn._lam_1._@.Lean.DocString.Extension.1709132598._hygCtx._hyg.2",
    boxed
)]
pub fn module_doc_ext_lam_1(_env: &Obj, _s: &Obj, es: Obj) -> Obj {
    module_doc_export(es)
}

/// `moduleDocExt`'s `addImportedFn` (`initFn._lam_2`).
#[lean_obj::lean_export(
    "_private.Lean.DocString.Extension.0.Lean.initFn._lam_2._@.Lean.DocString.Extension.1709132598._hygCtx._hyg.2",
    boxed
)]
pub fn module_doc_ext_lam_2(_zero: Obj, _imported: &Obj) -> Obj {
    empty_persistent_array()
}

/// `private builtin_initialize versoModuleDocExt : SimplePersistentEnvExtension
/// VersoModuleDocs.Snippet VersoModuleDocs ← registerSimplePersistentEnvExtension { addEntryFn
/// := fun s e => s.add! e, … }`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Extension.0.Lean.initFn._@.Lean.DocString.Extension.1795461544._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_verso_module_doc_ext() -> Result<Obj, IoError> {
    module_doc_ext(
        crate::data::data::options::private_name(
            name!("Lean.DocString.Extension"),
            name!("Lean.versoModuleDocExt"),
        ),
        verso_module_docs_add(),
        verso_module_doc_ext_add_imported(Obj::boxed(0)),
        verso_module_doc_ext_to_array(),
        verso_module_doc_ext_export(),
    )
}

/// `versoModuleDocExt`'s `toArrayFn` (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.DocString.Extension.0.Lean.initFn._lam_0._@.Lean.DocString.Extension.1795461544._hygCtx._hyg.2"
)]
pub fn verso_module_doc_ext_lam_0(es: Obj) -> Obj {
    list_to_array(es)
}

/// `versoModuleDocExt`'s `exportEntriesFnEx?` (`initFn._lam_1`).
#[lean_obj::lean_export(
    "_private.Lean.DocString.Extension.0.Lean.initFn._lam_1._@.Lean.DocString.Extension.1795461544._hygCtx._hyg.2",
    boxed
)]
pub fn verso_module_doc_ext_lam_1(_env: &Obj, _s: &Obj, es: Obj) -> Obj {
    module_doc_export(es)
}

/// `versoModuleDocExt`'s `addImportedFn` (`initFn._lam_2`).
#[lean_obj::lean_export(
    "_private.Lean.DocString.Extension.0.Lean.initFn._lam_2._@.Lean.DocString.Extension.1795461544._hygCtx._hyg.2",
    boxed
)]
pub fn verso_module_doc_ext_lam_2(_zero: Obj, _imported: &Obj) -> Obj {
    empty_persistent_array()
}

lean_obj::import! {
    pap fn doc_string_ext_export() -> Closure = "l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2____boxed" / 2;
    pap fn inherit_doc_string_ext_export() -> Closure = "l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2____boxed" / 2;
    pap fn verso_doc_string_ext_export() -> Closure = "l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2____boxed" / 2;
    pap fn persistent_array_push() -> Closure = "l_Lean_PersistentArray_push___redArg" / 2;
    pap fn module_doc_ext_to_array() -> Closure = "l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2_" / 1;
    pap fn module_doc_ext_export() -> Closure = "l___private_Lean_DocString_Extension_0__Lean_initFn___lam__1_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2____boxed" / 3;
    pap fn module_doc_ext_add_imported(zero: Obj) -> Closure = "l___private_Lean_DocString_Extension_0__Lean_initFn___lam__2_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2____boxed" / 2;
    pap fn verso_module_docs_add() -> Closure = "l_Lean_VersoModuleDocs_add_x21" / 2;
    pap fn verso_module_doc_ext_to_array() -> Closure = "l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2_" / 1;
    pap fn verso_module_doc_ext_export() -> Closure = "l___private_Lean_DocString_Extension_0__Lean_initFn___lam__1_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2____boxed" / 3;
    pap fn verso_module_doc_ext_add_imported(zero: Obj) -> Closure = "l___private_Lean_DocString_Extension_0__Lean_initFn___lam__2_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2____boxed" / 2;
}
