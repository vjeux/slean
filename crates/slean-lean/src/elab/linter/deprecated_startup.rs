//! Startup code of `Lean.Linter.Deprecated` (`src/Lean/Linter/Deprecated.lean`): `builtin_initialize
//! deprecatedAttr : ParametricAttribute DeprecationEntry ← …`, its `initFn` (the attribute's
//! `getParam`/`afterSet`/`filterExport` lambdas are the compiled ones, as paps). Ported by kernel
//! perf (the all-Rust finish line's init steps).
//!
//! v4.37 rewrote this `initFn` (v4.37.0-rc2: `findConstVal?`, its lambdas renumbered under another
//! hygiene hash): there it and its lambdas stay compiled (ports-compat.txt `>=4.37 … = pending`), so
//! this port and its imports of v4.36's lambdas exist only before v4.37.

// spec 036 FR4: hygiene hash 182370376 exists only on v4.36 (v4.35's is 1425340232; v4.33, v4.34 and
// v4.37 have others).
slean_version::if_ge_4_36! {
slean_version::if_lt_4_37! {
    use lean_obj::closure::Closure;
    use lean_obj::{LString, Obj, Value as _};
    use crate::core::rt::names::name;

    type IoResult<T> = Result<T, lean_types::init::system::io_error::Error>;

    lean_obj::import! {
        /// `initFn._lam_0`, a closure `getParam` takes.
        pap fn lam_0_pap() -> Closure = "l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_182370376____hygCtx___hyg_2____boxed" / 1;
        /// `afterSet` (`initFn._lam_1`).
        pap fn after_set_pap() -> Closure = "l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__1_00___x40_Lean_Linter_Deprecated_182370376____hygCtx___hyg_2____boxed" / 5;
        /// `filterExport` (`initFn._lam_2`, over `false`).
        pap fn filter_export_pap(b: Obj) -> Closure = "l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__2_00___x40_Lean_Linter_Deprecated_182370376____hygCtx___hyg_2____boxed" / 4;
        /// `getParam` (`initFn._lam_3`, over its seven captured values).
        pap fn get_param_pap(lean: Obj, deprecated: Obj, lam_0: Obj, b: Obj, empty: Obj, default_entry: Obj, ext: Obj) -> Closure = "l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3_00___x40_Lean_Linter_Deprecated_182370376____hygCtx___hyg_2____boxed" / 12;
    }

    /// `builtin_initialize deprecatedAttr : ParametricAttribute DeprecationEntry ← let ext ←
    /// registerParametricAttributeExt `Lean.Linter.deprecatedAttr (preserveOrder := false);
    /// registerParametricAttributeForExt (ext := ext) { name := `deprecated, descr := "mark
    /// declaration as deprecated", getParam := … }`: its `initFn`, built as the compiled one is.
    pub fn init_fn_deprecated_attr() -> IoResult<Obj> {
        use lean_types::lean::attributes::{
            AttributeApplicationTime, AttributeImplCore, AttributeImplCoreApi as _,
            ParametricAttributeImpl, ParametricAttributeImplApi as _,
        };
        let attr_decl = name(&["Lean", "Linter", "deprecatedAttr"]);
        let filter_export = filter_export_pap(Obj::boxed(0)).into_obj();
        let ext = crate::env::attributes::register_parametric_attribute_ext(
            attr_decl.clone(),
            false,
            filter_export.clone(),
            false,
        )?;
        let default_entry = crate::derived::lean_linter_inst_inhabited_deprecation_entry_default();
        // `NameMap.empty`, a tree map's leaf.
        let empty = Obj::boxed(1);
        let get_param = get_param_pap(
            LString::new("Lean").into_obj(),
            LString::new("deprecated").into_obj(),
            lam_0_pap().into_obj(),
            Obj::boxed(0),
            empty,
            default_entry.into_obj(),
            ext.clone().into_obj(),
        );
        let core = AttributeImplCore::mk(
            attr_decl,
            name(&["deprecated"]),
            LString::new("mark declaration as deprecated"),
            AttributeApplicationTime::AfterTypeChecking,
        );
        let r#impl = ParametricAttributeImpl::<Obj>::mk(
            core,
            get_param.into_obj(),
            after_set_pap().into_obj(),
            false,
            filter_export,
        );
        crate::env::attributes::register_parametric_attribute_for_ext(r#impl, ext)
            .map(lean_obj::Value::into_obj)
    }
}
}
