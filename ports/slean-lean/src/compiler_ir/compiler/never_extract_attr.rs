//! Port of `Lean.Compiler.NeverExtractAttr` (`src/Lean/Compiler/NeverExtractAttr.lean`). The
//! attribute's registration (its `initFn`) is Rust too.

use lean_obj::LString;
use lean_obj::Value as _;
use lean_types::init::prelude::{Name, NameView};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::attributes::{AttributeApplicationTime, TagAttribute};
use lean_types::lean::environment::{AsyncMode, AsyncModeApi, LeanEnvironment};
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;

/// `Lean.hasNeverExtractAttribute.visit`: the declaration or, for internal names, a prefix.
fn has_never_extract_attribute_visit(env: &LeanEnvironment, n: &Name) -> bool {
    let mut n = n;
    loop {
        if crate::env::attributes::has_tag(
            crate::lean_globals::lean::compiler::never_extract_attr::NEVER_EXTRACT_ATTR.get(),
            env.clone(),
            n.clone(),
        ) {
            return true;
        }
        if !crate::data::data::name::is_internal(n) {
            return false;
        }
        n = match n.view() {
            NameView::Str { pre, .. } | NameView::Num { pre, .. } => pre,
            _ => return false,
        };
    }
}

/// `Lean.hasNeverExtractAttribute`.
#[lean_obj::lean_export("Lean.hasNeverExtractAttribute", boxed)]
pub fn has_never_extract_attribute(env: LeanEnvironment, n: Name) -> bool {
    has_never_extract_attribute_visit(&env, &n)
}

crate::static_name! {
    NEVER_EXTRACT = "never_extract";
    LEAN_NEVER_EXTRACT_ATTR = "Lean.neverExtractAttr";
}

// `builtin_initialize neverExtractAttr : TagAttribute ← registerTagAttribute `never_extract "…"`:
// its `initFn`, the defaults spelled out (`validate := fun _ => pure ()`, `ref := decl_name%`,
// `applicationTime := .afterTypeChecking`, `asyncMode := .mainOnly`, `logWrites := false`), and
// its `@[builtin_doc]` (the doc string below, the declaration's ranges).
/// Instructs the compiler that function applications using the tagged declaration should not be
/// extracted when they are closed terms, and that common subexpression elimination should not be
/// performed.
///
/// Ordinarily, the Lean compiler identifies closed terms (without free variables) and extracts them
/// to top-level definitions. This optimization can prevent unnecessary recomputation of values.
///
/// Preventing the extraction of closed terms is useful for declarations that have implicit effects
/// that should be repeated.
#[lean_obj::builtin_doc(
    decl = "Lean.neverExtractAttr",
    lean_src = "Lean/Compiler/NeverExtractAttr.lean:15",
    doc,
    doc_end = "\n",
    range = "15:0-28:275",
    selection = "27:19-27:35"
)]
#[lean_obj::lean_export(
    "_private.Lean.Compiler.NeverExtractAttr.0.Lean.initFn._@.Lean.Compiler.NeverExtractAttr.1636298006._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn() -> Result<TagAttribute, IoError> {
    crate::env::attributes::register_tag_attribute(
        NEVER_EXTRACT.get().clone(),
        crate::compiler_ir::shared(LString::new(
            "instruct the compiler that function applications using the tagged declaration should not be extracted when they are closed terms, nor common subexpression should be performed. This is useful for declarations that have implicit effects.",
        )),
        crate::compiler_ir::shared(init_fn_validate().into_obj()),
        LEAN_NEVER_EXTRACT_ATTR.get().clone(),
        AttributeApplicationTime::AfterTypeChecking,
        AsyncMode::main_only(),
    )
}

/// `initFn`'s `validate := fun _ => pure ()`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.NeverExtractAttr.0.Lean.initFn._lam_0._@.Lean.Compiler.NeverExtractAttr.1636298006._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn init_fn_lam_0(
    _m: &mut CoreM<'_>,
    _decl: &lean_obj::Obj,
) -> Result<lean_obj::Obj, Exception> {
    Ok(lean_obj::Obj::boxed(0))
}

lean_obj::import! {
    pap fn init_fn_validate() -> lean_obj::closure::Closure = "l___private_Lean_Compiler_NeverExtractAttr_0__Lean_initFn___lam__0_00___x40_Lean_Compiler_NeverExtractAttr_1636298006____hygCtx___hyg_2____boxed" / 4;
}
