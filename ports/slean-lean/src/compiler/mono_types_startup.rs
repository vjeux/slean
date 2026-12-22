//! Startup code of `Lean.Compiler.LCNF.MonoTypes` (`src/Lean/Compiler/LCNF/MonoTypes.lean`): its
//! two `mkMapDeclarationExtension (asyncMode := .sync)` extensions (`name := decl_name%`) and
//! the default `exportEntriesFn` each `initFn` inlines as its `_lam_0`. Ported by kernel for
//! compiler-ir's startup work.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Shared, Value as _};
use lean_types::init::prelude::Name;
use lean_types::init::system::io_error::Error as IoError;

crate::static_name! {
    MONO_TYPE_EXT = "Lean.Compiler.LCNF.monoTypeExt";
}

lean_obj::import! {
    /// `trivialStructureInfoExt`'s `exportEntriesFn` (`initFn._lam_0`, over a hoisted `0`).
    pap fn trivial_structure_info_export(zero: Obj) -> Closure = "l___private_Lean_Compiler_LCNF_MonoTypes_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_MonoTypes_1308376395____hygCtx___hyg_2____boxed" / 3;
    /// `monoTypeExt`'s `exportEntriesFn` (`initFn._lam_0`).
    pap fn mono_type_export() -> Closure = "l___private_Lean_Compiler_LCNF_MonoTypes_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_MonoTypes_735612717____hygCtx___hyg_2____boxed" / 2;
}

/// `_private.Lean.Compiler.LCNF.MonoTypes.0.Lean.Compiler.LCNF.trivialStructureInfoExt`, the
/// private extension's `decl_name%`.
fn trivial_structure_info_ext_name() -> Name {
    use lean_obj::{LString, Nat};
    use lean_types::init::prelude::NameApi as _;
    let mut n = Name::str(Name::anonymous(), LString::new("_private"));
    for p in ["Lean", "Compiler", "LCNF", "MonoTypes"] {
        n = Name::str(n, LString::new(p));
    }
    n = Name::num(n, Nat::from_u64(0));
    for p in ["Lean", "Compiler", "LCNF", "trivialStructureInfoExt"] {
        n = Name::str(n, LString::new(p));
    }
    n
}

/// `mkMapDeclarationExtension`'s default `exportEntriesFn env s`: the entries of declarations
/// the environment has (`skipRealize := false`), the exported and server levels only those it
/// has when exporting (one array for both).
fn map_declaration_export(env: Obj, s: &Obj) -> Obj {
    use lean_types::lean::environment::{LeanEnvironment, OLeanEntries, OLeanEntriesApi as _};
    use lean_types::{Prod, ProdApi as _};
    let env = LeanEnvironment::from_obj(env);
    let exporting = crate::env::environment::set_exporting(env.clone(), true);
    let pairs: Vec<(Obj, Obj)> =
        slean_rt::containers::tree_map::raw::foldl(s, Vec::new(), |mut acc, k, v| {
            acc.push((k.clone(), v.clone()));
            acc
        });
    let all: Vec<Obj> = pairs
        .into_iter()
        .filter(|(n, _)| {
            crate::env::environment::contains(env.clone(), Name::cast_ref(n).clone(), false)
        })
        .map(|(n, v)| Prod::<Obj, Obj>::new(n, v).into_obj())
        .collect();
    let exported: Vec<Obj> = all
        .iter()
        .filter(|p| {
            let n = Prod::<Obj, Obj>::cast_ref(p).fst().clone();
            crate::env::environment::contains(exporting.clone(), Name::from_obj(n), false)
        })
        .cloned()
        .collect();
    let exported = lean_obj::LArray::from_iter(exported);
    let all = lean_obj::LArray::from_iter(all);
    OLeanEntries::<lean_obj::LArray<Obj>>::mk(exported.clone(), exported, all).into_obj()
}

fn sync_map_declaration_extension(name: Name, export: Obj) -> Result<Obj, IoError> {
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    crate::env::env_extension::mk_map_declaration_extension(
        Shared::new(name).into_inner(),
        AsyncMode::sync(),
        false,
        Shared::new(export).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `private builtin_initialize trivialStructureInfoExt : MapDeclarationExtension (Option
/// TrivialStructureInfo) ← mkMapDeclarationExtension (asyncMode := .sync)`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.MonoTypes.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.MonoTypes.1308376395._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_trivial_structure_info_ext() -> Result<Obj, IoError> {
    sync_map_declaration_extension(
        trivial_structure_info_ext_name(),
        trivial_structure_info_export(Obj::boxed(0)).into_obj(),
    )
}

/// `trivialStructureInfoExt`'s `exportEntriesFn` (`initFn._lam_0`; its first argument is the
/// hoisted `0` of the arrays' capacity).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.MonoTypes.0.Lean.Compiler.LCNF.initFn._lam_0._@.Lean.Compiler.LCNF.MonoTypes.1308376395._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_trivial_structure_info_ext_lam_0(_zero: &Obj, env: Obj, s: &Obj) -> Obj {
    map_declaration_export(env, s)
}

/// `builtin_initialize monoTypeExt : MapDeclarationExtension Expr ← mkMapDeclarationExtension
/// (asyncMode := .sync)`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.MonoTypes.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.MonoTypes.735612717._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_mono_type_ext() -> Result<Obj, IoError> {
    sync_map_declaration_extension(MONO_TYPE_EXT.get().clone(), mono_type_export().into_obj())
}

/// `monoTypeExt`'s `exportEntriesFn` (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.MonoTypes.0.Lean.Compiler.LCNF.initFn._lam_0._@.Lean.Compiler.LCNF.MonoTypes.735612717._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_mono_type_ext_lam_0(env: Obj, s: &Obj) -> Obj {
    map_declaration_export(env, s)
}
