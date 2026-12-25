//! Port of `Lean.Compiler.ExportAttr` (`src/Lean/Compiler/ExportAttr.lean`): `@[export]`
//! names. The attribute's registration (its `initFn`) is Rust too.

use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::{Name, NameView};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::attributes::{
    AttributeApplicationTime, AttributeImplCore, ParametricAttribute, ParametricAttributeImpl,
};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;
use lean_types::{Option as LOption, OptionApi};

/// `Lean.isValidCppId` (private): a letter followed by letters, digits and `_` (an empty string
/// passes: its `front` is `default`, `'A'`).
pub fn is_valid_cpp_id(id: &str) -> bool {
    let first = id.chars().next().unwrap_or('A');
    first.is_ascii_alphabetic()
        && id
            .chars()
            .skip(1)
            .all(|c| c.is_ascii_alphabetic() || c.is_ascii_digit() || c == '_')
}

/// `Lean.isValidCppName` (private).
pub fn is_valid_cpp_name(n: &Name) -> bool {
    match n.view() {
        NameView::Str { pre, str } => match pre.view() {
            NameView::Anonymous => is_valid_cpp_id(str.as_str()),
            _ => is_valid_cpp_id(str.as_str()) && is_valid_cpp_name(pre),
        },
        _ => false,
    }
}

/// `Lean.getExportNameFor?`: `exportAttr.getParam? env n`.
#[lean_obj::lean_export("Lean.getExportNameFor?", symbol = "lean_get_export_name_for")]
pub fn get_export_name_for_q(env: LeanEnvironment, n: Name) -> LOption<Name> {
    let attr = ParametricAttribute::<Obj>::cast_ref(
        crate::lean_globals::lean::compiler::export_attr::EXPORT_ATTR
            .get()
            .as_obj(),
    );
    let r =
        crate::env::attributes::get_param_q(crate::compiler_ir::unused_inhabited(), attr, env, n);
    LOption::from_obj(r.into_obj())
}

/// The names under which the imported module `m` exports functions, as far as `env` knows them.
pub fn exported_by(env: &LeanEnvironment, m: &lean_types::Nat) -> Vec<Name> {
    let attr = crate::lean_globals::lean::compiler::export_attr::EXPORT_ATTR.get();
    let attr = ParametricAttribute::<Name>::cast_ref(attr.as_obj());
    let of = slean_record::unrecorded(|| crate::env::attributes::params_in(attr, env, m));
    of.into_iter().map(|(_, exported)| exported).collect()
}

/// Whether the imported module `m` exports `n` under a name for C, as far as `env` knows it.
pub fn is_exported_in(env: &LeanEnvironment, m: &lean_types::Nat, n: &Name) -> bool {
    let attr = crate::lean_globals::lean::compiler::export_attr::EXPORT_ATTR.get();
    let attr = ParametricAttribute::<Name>::cast_ref(attr.as_obj());
    let of = slean_record::unrecorded(|| crate::env::attributes::params_in(attr, env, m));
    of.iter().any(|(f, _)| f == n)
}

/// `Lean.isExport`: `@[export]` definitions and `main`.
#[lean_obj::lean_export("Lean.isExport", boxed)]
pub fn is_export(env: LeanEnvironment, n: Name) -> bool {
    get_export_name_for_q(env, n.clone()).get().is_some() || is_main(&n)
}

/// `n == `main`.
fn is_main(n: &Name) -> bool {
    match n.view() {
        NameView::Str { pre, str } => {
            matches!(pre.view(), NameView::Anonymous) && str.as_str() == "main"
        }
        _ => false,
    }
}

names! {
    EXPORT = "export";
    LEAN_EXPORT_ATTR = "Lean.exportAttr";
}

// `builtin_initialize exportAttr : ParametricAttribute Name ← registerParametricAttribute {…}`:
// its `initFn`, the defaults spelled out (`ref := decl_name%`,
// `applicationTime := .afterTypeChecking`, `afterSet := fun _ _ _ => pure ()`,
// `preserveOrder := false`, `filterExport := fun env n _ => env.contains (skipRealize := false) n`).
// Its `@[builtin_doc]`: the doc string below and the declaration's ranges.
/// Exports a function under the provided unmangled symbol name. This can be used to refer to Lean
/// functions from other programming languages like C.
///
/// Example:
/// ```
/// @[export lean_color_from_map]
/// def colorValue (properties : @& Std.HashMap String String) : UInt32 :=
///   match properties["color"]? with
///   | some "red" => 0xff0000
///   | some "green" => 0x00ff00
///   | some "blue" => 0x0000ff
///   | _ => -1
/// ```
/// C code:
/// ```c
/// #include <lean/lean.h>
///
/// uint32_t lean_color_from_map(b_lean_obj_arg properties);
///
/// void fill_rectangle_from_map(b_lean_obj_arg properties) {
///     uint32_t color = lean_color_from_map(properties);
///     // ...
/// }
/// ```
///
/// The opposite of this is `@[extern]`, which allows Lean functions to refer to functions from other
/// programming languages.
#[lean_obj::builtin_doc(
    decl = "Lean.exportAttr",
    lean_src = "Lean/Compiler/ExportAttr.lean:24",
    doc,
    doc_end = "\n",
    range = "24:0-63:3",
    selection = "54:19-54:29"
)]
#[lean_obj::lean_export(
    "_private.Lean.Compiler.ExportAttr.0.Lean.initFn._@.Lean.Compiler.ExportAttr.1307678936._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn() -> Result<ParametricAttribute<Name>, IoError> {
    use lean_types::lean::attributes::{
        AttributeImplCoreApi as _, ParametricAttributeImplApi as _,
    };
    let core = AttributeImplCore::mk(
        LEAN_EXPORT_ATTR.get().clone(),
        EXPORT.get().clone(),
        LString::new("name to be used by code generators"),
        AttributeApplicationTime::AfterTypeChecking,
    );
    let r#impl = ParametricAttributeImpl::<lean_obj::Obj>::mk(
        core,
        init_fn_get_param().into_obj(),
        init_fn_after_set().into_obj(),
        false,
        init_fn_filter_export(0).into_obj(),
    );
    crate::env::attributes::register_parametric_attribute(crate::compiler_ir::shared(r#impl))
        .map(crate::compiler_ir::recast)
}

/// `initFn`'s `getParam`: the attribute's identifier, a valid C++ name.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.ExportAttr.0.Lean.initFn._lam_0._@.Lean.Compiler.ExportAttr.1307678936._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn init_fn_lam_0(m: &mut CoreM<'_>, _decl: &Obj, stx: Obj) -> Result<Obj, Exception> {
    let export_name =
        crate::env::attributes::get_id(m, lean_types::init::prelude::Syntax::from_obj(stx))?;
    if !is_valid_cpp_name(&export_name) {
        let msg = crate::m!(
            "Invalid `export` function name: `",
            export_name,
            "` is not a valid C++ identifier"
        );
        return crate::compiler_ir::throw_error(m, msg);
    }
    Ok(export_name.into_obj())
}

/// `initFn`'s `afterSet := fun _ _ _ => pure ()`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.ExportAttr.0.Lean.initFn._lam_1._@.Lean.Compiler.ExportAttr.1307678936._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn init_fn_lam_1(_m: &mut CoreM<'_>, _decl: &Obj, _param: &Obj) -> Result<Obj, Exception> {
    Ok(Obj::boxed(0))
}

/// `initFn`'s `filterExport := fun env n _ => env.contains (skipRealize := false) n`, its
/// `skipRealize` argument passed in.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.ExportAttr.0.Lean.initFn._lam_2._@.Lean.Compiler.ExportAttr.1307678936._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_lam_2(skip_realize: u8, env: Obj, n: Obj, _param: &Obj) -> u8 {
    crate::env::environment::contains(
        LeanEnvironment::from_obj(env),
        Name::from_obj(n),
        skip_realize != 0,
    ) as u8
}

lean_obj::import! {
    pap fn init_fn_get_param() -> lean_obj::closure::Closure = "l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__0_00___x40_Lean_Compiler_ExportAttr_1307678936____hygCtx___hyg_2____boxed" / 5;
    pap fn init_fn_after_set() -> lean_obj::closure::Closure = "l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__1_00___x40_Lean_Compiler_ExportAttr_1307678936____hygCtx___hyg_2____boxed" / 5;
    pap fn init_fn_filter_export(skip_realize: u8) -> lean_obj::closure::Closure = "l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__2_00___x40_Lean_Compiler_ExportAttr_1307678936____hygCtx___hyg_2____boxed" / 4;
}
