//! Port of `Lean.Compiler.IR.UnboxResult` (`src/Lean/Compiler/IR/UnboxResult.lean`). The
//! `[unbox]` attribute's registration (its `initFn`) is Rust too.

use lean_obj::{LString, Obj};
use lean_types::init::prelude::Name;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::declaration::{ConstantInfo, ConstantInfoView, InductiveValApi as _};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;

/// `Lean.IR.UnboxResult.hasUnboxAttr`: `unboxAttr.hasTag env n`.
#[lean_obj::lean_export("Lean.IR.UnboxResult.hasUnboxAttr", boxed)]
pub fn has_unbox_attr(env: LeanEnvironment, n: Name) -> bool {
    crate::env::attributes::has_tag(
        crate::lean_globals::lean::compiler::ir::unbox_result::UNBOX_ATTR.get(),
        env,
        n,
    )
}

crate::static_name! {
    UNBOX = "unbox";
    LEAN_IR_UNBOX_RESULT_UNBOX_ATTR = "Lean.IR.UnboxResult.unboxAttr";
}

// `builtin_initialize unboxAttr : TagAttribute ← registerTagAttribute `unbox "…" fun declName =>
// …`: its `initFn`, the defaults spelled out (`ref := decl_name%`,
// `applicationTime := .afterTypeChecking`, `asyncMode := .mainOnly`, `logWrites := false`).
// Its `@[builtin_doc]`: the doc string below and the declaration's ranges.
/// Tags types that the compiler should unbox if they occur in result values.
///
/// This attribute currently has no effect.
#[lean_obj::builtin_doc(
    decl = "Lean.IR.UnboxResult.unboxAttr",
    lean_src = "Lean/Compiler/IR/UnboxResult.lean:15",
    doc,
    doc_end = "\n",
    range = "15:0-28:131",
    selection = "21:19-21:28"
)]
#[lean_obj::lean_export(
    "_private.Lean.Compiler.IR.UnboxResult.0.Lean.IR.UnboxResult.initFn._@.Lean.Compiler.IR.UnboxResult.1925234477._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn() -> Result<lean_types::lean::attributes::TagAttribute, IoError> {
    use lean_obj::Value as _;
    use lean_types::lean::environment::AsyncModeApi as _;
    crate::env::attributes::register_tag_attribute(
        UNBOX.get().clone(),
        crate::compiler_ir::shared(LString::new(
            "compiler tries to unbox result values if their types are tagged with `[unbox]`",
        )),
        crate::compiler_ir::shared(init_fn_validate().into_obj()),
        LEAN_IR_UNBOX_RESULT_UNBOX_ATTR.get().clone(),
        lean_types::lean::attributes::AttributeApplicationTime::AfterTypeChecking,
        lean_types::lean::environment::AsyncMode::main_only(),
    )
}

/// `initFn`'s `validate`: `[unbox]` goes on non-recursive inductive types only.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.IR.UnboxResult.0.Lean.IR.UnboxResult.initFn._lam_0._@.Lean.Compiler.IR.UnboxResult.1925234477._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn init_fn_lam_0(m: &mut CoreM<'_>, decl_name: Obj) -> Result<Obj, Exception> {
    let decl_name = Name::from_obj(decl_name);
    let cinfo = get_const_info(m, decl_name.clone())?;
    match cinfo.view() {
        ConstantInfoView::InductInfo { val } => {
            if val.is_rec() {
                let msg = crate::m!(
                    "Cannot add attribute `[unbox]` to `",
                    crate::data::vocab::message_format::of_const_name_port(decl_name, false),
                    "`: Recursive inductive datatypes are not supported"
                );
                crate::compiler_ir::throw_error(m, msg)
            } else {
                Ok(Obj::boxed(0))
            }
        }
        _ => {
            let msg = crate::m!(
                "Cannot add attribute `[unbox]` to `",
                crate::data::vocab::message_format::of_const_name_port(decl_name, false),
                "`: `[unbox]` can only be added to inductive types"
            );
            crate::compiler_ir::throw_error(m, msg)
        }
    }
}

/// `getConstInfo declName` at `CoreM` (its unknown-constant error included).
fn get_const_info(m: &mut CoreM<'_>, c: Name) -> Result<ConstantInfo, Exception> {
    crate::core::rt::monad_env::get_const_info(m, c)
}

lean_obj::import! {
    pap fn init_fn_validate() -> lean_obj::closure::Closure = "l___private_Lean_Compiler_IR_UnboxResult_0__Lean_IR_UnboxResult_initFn___lam__0_00___x40_Lean_Compiler_IR_UnboxResult_1925234477____hygCtx___hyg_2____boxed" / 4;
}
