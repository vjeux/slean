//! Startup code of olean/db's modules in this crate (spec 002 FR26): the `builtin_initialize`
//! blocks of src/Lean/DeclarationRange.lean (`builtinDeclRanges`, `declRangeExt`) as their
//! `initFn`s, with the lambdas they register, each its own exported entry.

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Shared, Value as _};
use lean_types::init::prelude::{Name, NameApi as _};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::environment::{
    AsyncBranch, AsyncMode, AsyncModeApi as _, OLeanEntries, OLeanEntriesApi as _,
};
use lean_types::{Prod, ProdApi as _};

/// `Lean.<last>`.
fn lean_name(last: &str) -> Name {
    Name::str(
        Name::str(Name::anonymous(), LString::new("Lean")),
        LString::new(last),
    )
}

/// `s.toArray` of a `NameMap α`: its `(name, value)` pairs in key order.
fn name_map_pairs(s: &Obj) -> LArray<Obj> {
    LArray::from_iter(lean_containers::tree_map::raw::foldl(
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
pub fn init_fn_builtin_decl_ranges() -> Result<Obj, IoError> {
    Ok(
        lean_obj::monad::LeanRef::<Obj>::alloc(lean_containers::tree_map::raw::empty())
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
pub fn init_fn_decl_range_ext() -> Result<Obj, IoError> {
    crate::env_extension::mk_map_declaration_extension(
        Shared::new(lean_name("declRangeExt")).into_inner(),
        Shared::new(AsyncMode::r#async(AsyncBranch::MainEnv)).into_inner(),
        false,
        Shared::new(decl_range_ext_export_pap().into_obj()).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `declRangeExt`'s `exportEntriesFn`: `fun _ s => let ents := s.toArray; { exported := #[],
/// server := ents, «private» := ents }` (declaration ranges are not exported).
pub fn decl_range_ext_export(_env: &Obj, s: &Obj) -> Obj {
    let ents = name_map_pairs(s);
    OLeanEntries::<LArray<Obj>>::mk(LArray::new(), ents.clone(), ents).into_obj()
}
