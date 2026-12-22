//! Startup code of `Lean.Modifiers`, `Lean.AuxRecursor`, `Lean.OriginalConstKind` and
//! `Lean.ProjFns` (src/Lean/{Modifiers,AuxRecursor,OriginalConstKind,ProjFns}.lean): the
//! `builtin_initialize` extensions' `initFn`s and the `exportEntriesFn` lambdas they register,
//! each its own exported entry (spec 002 FR26).

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Shared, Value as _};
use lean_types::init::prelude::{Name, NameApi as _};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::environment::{
    AsyncBranch, AsyncMode, AsyncModeApi as _, LeanEnvironment, OLeanEntries, OLeanEntriesApi as _,
};
use lean_types::{Prod, ProdApi as _};

/// `Lean.<last>`.
fn lean_name(last: &str) -> Name {
    Name::str(
        Name::str(Name::anonymous(), LString::new("Lean")),
        LString::new(last),
    )
}

/// `_private.Lean.<module>.0.Lean.<last>`: a `private` declaration of `module` in namespace `Lean`.
fn private_lean_name(module: &str, last: &str) -> Name {
    let n = Name::str(Name::anonymous(), LString::new("_private"));
    let n = Name::str(n, LString::new("Lean"));
    let n = Name::str(n, LString::new(module));
    let n = Name::num(n, Nat::from_u64(0));
    let n = Name::str(n, LString::new("Lean"));
    Name::str(n, LString::new(last))
}

/// `mkTagDeclarationExtension name asyncMode logWrites`, its name shared (spec 002 FR26: an
/// `initFn` stores what it registers in global tables).
fn tag_ext(name: Name, async_mode: AsyncMode, log_writes: bool) -> Result<Obj, IoError> {
    let _ = log_writes;

    ::lean_obj::retype_result(crate::env::env_extension::mk_tag_declaration_extension(
        Shared::new(name).into_inner(),
        Shared::new(async_mode).into_inner(),
        log_writes,
    ))
}

/// `mkMapDeclarationExtension name asyncMode logWrites exportEntriesFn`.
fn map_ext(
    name: Name,
    async_mode: AsyncMode,
    log_writes: bool,
    export_entries_fn: Closure,
) -> Result<Obj, IoError> {
    let _ = log_writes;

    crate::env::env_extension::mk_map_declaration_extension(
        Shared::new(name).into_inner(),
        Shared::new(async_mode).into_inner(),
        log_writes,
        Shared::new(export_entries_fn.into_obj()).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `s.toArray` of a `NameMap α`: its `(name, value)` pairs in key order.
fn name_map_pairs(s: &Obj) -> Vec<Obj> {
    slean_rt::containers::tree_map::raw::foldl(s, Vec::new(), |mut acc, k, v| {
        acc.push(Prod::<Obj, Obj>::new(k.clone(), v.clone()).into_obj());
        acc
    })
}

/// `mkMapDeclarationExtension`'s default `exportEntriesFn` (Lean/EnvExtension.lean), as each
/// `initFn` below inlines it: the entries of declarations the environment has (`skipRealize :=
/// false`), exported (and to the server) only those it has when exporting.
pub fn default_export(env: LeanEnvironment, s: &Obj) -> Obj {
    let pair_name = |p: &Obj| Name::from_obj(Prod::<Obj, Obj>::cast_ref(p).fst().clone());
    let all: Vec<Obj> = name_map_pairs(s)
        .into_iter()
        .filter(|p| crate::env::environment::contains(env.clone(), pair_name(p), false))
        .collect();

    {
        let exporting = crate::env::environment::set_exporting(env, true);
        let exported: Vec<Obj> = all
            .iter()
            .filter(|p| crate::env::environment::contains(exporting.clone(), pair_name(p), false))
            .cloned()
            .collect();
        let exported = LArray::from_iter(exported);
        OLeanEntries::<LArray<Obj>>::mk(exported.clone(), exported, LArray::from_iter(all))
            .into_obj()
    }
}

lean_obj::import! {
    /// `noConfusionExt`'s `exportEntriesFn` (`initFn._lam_0`, Lean/AuxRecursor.lean).
    pap fn no_confusion_ext_export_pap() -> Closure = "l___private_Lean_AuxRecursor_0__Lean_initFn___lam__0_00___x40_Lean_AuxRecursor_3873369295____hygCtx___hyg_2____boxed" / 2;
    /// `privateConstKindsExt`'s `exportEntriesFn` (`initFn._lam_0`, given its lifted `#[]`'s
    /// capacity).
    pap fn private_const_kinds_ext_export_pap(capacity: Obj) -> Closure = "l___private_Lean_OriginalConstKind_0__Lean_initFn___lam__0_00___x40_Lean_OriginalConstKind_661381987____hygCtx___hyg_2____boxed" / 3;
    /// `projectionFnInfoExt`'s `exportEntriesFn` (`initFn._lam_0`, Lean/ProjFns.lean).
    pap fn projection_fn_info_ext_export_pap() -> Closure = "l___private_Lean_ProjFns_0__Lean_initFn___lam__0_00___x40_Lean_ProjFns_2949225815____hygCtx___hyg_2____boxed" / 2;
    /// `auxParentProjInfoExt`'s `exportEntriesFn` (`initFn._lam_0`).
    pap fn aux_parent_proj_info_ext_export_pap() -> Closure = "l___private_Lean_ProjFns_0__Lean_initFn___lam__0_00___x40_Lean_ProjFns_2425873161____hygCtx___hyg_2____boxed" / 2;
}

/// `builtin_initialize protectedExt : TagDeclarationExtension ← mkTagDeclarationExtension`
/// (Lean/Modifiers.lean): its `initFn`, the defaults spelled out (`asyncMode := .mainOnly`,
/// `logWrites := false`).
#[lean_obj::lean_export(
    "_private.Lean.Modifiers.0.Lean.initFn._@.Lean.Modifiers.2938752216._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_protected_ext() -> Result<Obj, IoError> {
    tag_ext(lean_name("protectedExt"), AsyncMode::main_only(), false)
}

/// `builtin_initialize auxRecExt : TagDeclarationExtension ← mkTagDeclarationExtension (asyncMode
/// := .async .mainEnv) (logWrites := true)` (Lean/AuxRecursor.lean): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.AuxRecursor.0.Lean.initFn._@.Lean.AuxRecursor.4193738739._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_aux_rec_ext() -> Result<Obj, IoError> {
    // version-diff 4.35..4.36 (V4_36): `logWrites` exists from v4.36, where tag_ext and map_ext
    // pass it (`if_else_ge_4_36!`).
    tag_ext(
        lean_name("auxRecExt"),
        AsyncMode::r#async(AsyncBranch::MainEnv),
        true,
    )
}

/// `private builtin_initialize sparseCasesOnExt : TagDeclarationExtension ←
/// mkTagDeclarationExtension (asyncMode := .async .mainEnv) (logWrites := true)`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.AuxRecursor.0.Lean.initFn._@.Lean.AuxRecursor.163548097._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_sparse_cases_on_ext() -> Result<Obj, IoError> {
    // version-diff 4.35..4.36 (V4_36): `logWrites` exists from v4.36, where tag_ext and map_ext
    // pass it (`if_else_ge_4_36!`).
    tag_ext(
        private_lean_name("AuxRecursor", "sparseCasesOnExt"),
        AsyncMode::r#async(AsyncBranch::MainEnv),
        true,
    )
}

/// `builtin_initialize noConfusionExt : MapDeclarationExtension NoConfusionInfo ←
/// mkMapDeclarationExtension (asyncMode := .mainOnly) (logWrites := true)`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.AuxRecursor.0.Lean.initFn._@.Lean.AuxRecursor.3873369295._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_no_confusion_ext() -> Result<Obj, IoError> {
    // version-diff 4.35..4.36 (V4_36): `logWrites` exists from v4.36, where tag_ext and map_ext
    // pass it (`if_else_ge_4_36!`).
    map_ext(
        lean_name("noConfusionExt"),
        AsyncMode::main_only(),
        true,
        no_confusion_ext_export_pap(),
    )
}

/// `noConfusionExt`'s `exportEntriesFn`: [`default_export`].
#[lean_obj::lean_export(
    "_private.Lean.AuxRecursor.0.Lean.initFn._lam_0._@.Lean.AuxRecursor.3873369295._hygCtx._hyg.2",
    boxed
)]
pub fn no_confusion_ext_export(env: Obj, s: &Obj) -> Obj {
    default_export(LeanEnvironment::from_obj(env), s)
}

/// `builtin_initialize privateConstKindsExt : MapDeclarationExtension ConstantKind ←
/// mkMapDeclarationExtension (asyncMode := .sync)` (Lean/OriginalConstKind.lean, private): its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.OriginalConstKind.0.Lean.initFn._@.Lean.OriginalConstKind.661381987._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_private_const_kinds_ext() -> Result<Obj, IoError> {
    map_ext(
        private_lean_name("OriginalConstKind", "privateConstKindsExt"),
        AsyncMode::sync(),
        false,
        private_const_kinds_ext_export_pap(Obj::boxed(0)),
    )
}

/// `privateConstKindsExt`'s `exportEntriesFn`: [`default_export`] (`_capacity` is the lifted
/// `#[]`'s initial capacity).
#[lean_obj::lean_export(
    "_private.Lean.OriginalConstKind.0.Lean.initFn._lam_0._@.Lean.OriginalConstKind.661381987._hygCtx._hyg.2",
    boxed
)]
pub fn private_const_kinds_ext_export(_capacity: &Obj, env: Obj, s: &Obj) -> Obj {
    default_export(LeanEnvironment::from_obj(env), s)
}

/// `builtin_initialize projectionFnInfoExt : MapDeclarationExtension ProjectionFunctionInfo ←
/// mkMapDeclarationExtension (logWrites := true)` (Lean/ProjFns.lean): its `initFn`, the default
/// `asyncMode := .async .mainEnv`.
#[lean_obj::lean_export(
    "_private.Lean.ProjFns.0.Lean.initFn._@.Lean.ProjFns.2949225815._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_projection_fn_info_ext() -> Result<Obj, IoError> {
    // version-diff 4.35..4.36 (V4_36): `logWrites` exists from v4.36, where tag_ext and map_ext
    // pass it (`if_else_ge_4_36!`).
    map_ext(
        lean_name("projectionFnInfoExt"),
        AsyncMode::r#async(AsyncBranch::MainEnv),
        true,
        projection_fn_info_ext_export_pap(),
    )
}

/// `projectionFnInfoExt`'s `exportEntriesFn`: [`default_export`].
#[lean_obj::lean_export(
    "_private.Lean.ProjFns.0.Lean.initFn._lam_0._@.Lean.ProjFns.2949225815._hygCtx._hyg.2",
    boxed
)]
pub fn projection_fn_info_ext_export(env: Obj, s: &Obj) -> Obj {
    default_export(LeanEnvironment::from_obj(env), s)
}

/// `builtin_initialize auxParentProjInfoExt : MapDeclarationExtension AuxParentProjectionInfo ←
/// mkMapDeclarationExtension (logWrites := true)`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.ProjFns.0.Lean.initFn._@.Lean.ProjFns.2425873161._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_aux_parent_proj_info_ext() -> Result<Obj, IoError> {
    // version-diff 4.35..4.36 (V4_36): `logWrites` exists from v4.36, where tag_ext and map_ext
    // pass it (`if_else_ge_4_36!`).
    map_ext(
        lean_name("auxParentProjInfoExt"),
        AsyncMode::r#async(AsyncBranch::MainEnv),
        true,
        aux_parent_proj_info_ext_export_pap(),
    )
}

/// `auxParentProjInfoExt`'s `exportEntriesFn`: [`default_export`].
#[lean_obj::lean_export(
    "_private.Lean.ProjFns.0.Lean.initFn._lam_0._@.Lean.ProjFns.2425873161._hygCtx._hyg.2",
    boxed
)]
pub fn aux_parent_proj_info_ext_export(env: Obj, s: &Obj) -> Obj {
    default_export(LeanEnvironment::from_obj(env), s)
}
