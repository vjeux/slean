//! Port of `Lean.Compiler.IR.UnboxResult` (`src/Lean/Compiler/IR/UnboxResult.lean`). The
//! `[unbox]` attribute's registration stays Lean's.

use lean_calls::lean::compiler::ir::unbox_result::UNBOX_ATTR;
use lean_types::init::prelude::Name;
use lean_types::lean::environment::LeanEnvironment;

/// `Lean.IR.UnboxResult.hasUnboxAttr`: `unboxAttr.hasTag env n`.
pub fn has_unbox_attr(env: LeanEnvironment, n: Name) -> bool {
    slean_env::attributes::has_tag(UNBOX_ATTR.get(), env, n)
}
