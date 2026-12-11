//! Startup code of `Lean.Compiler.LCNF.PhaseExt` and `Lean.Compiler.LCNF.PublicDeclsExt`
//! (`src/Lean/Compiler/LCNF/PhaseExt.lean`, `PublicDeclsExt.lean`): the `builtin_initialize`
//! blocks that create their extensions through `mkOrderedDeclSetExt`, `mkDeclExt` and
//! `mkSigDeclExt` (`name := decl_name%`). Ported by kernel for compiler-ir's startup work.

use lean_obj::{Obj, Shared};
use lean_types::init::system::io_error::Error as IoError;

slean_core::static_name! {
    BASE_EXT = "Lean.Compiler.LCNF.baseExt";
    MONO_EXT = "Lean.Compiler.LCNF.monoExt";
    IMPURE_SIG_EXT = "Lean.Compiler.LCNF.impureSigExt";
}

/// `Phase.base`, `Phase.mono` and `Phase.impure` (an enumeration passed unboxed).
const PHASE_BASE: u8 = 0;
const PHASE_MONO: u8 = 1;
const PHASE_IMPURE: u8 = 2;

/// `← mkOrderedDeclSetExt`: a replayable set of declaration names with their insertion order.
fn ordered_decl_set_ext() -> Result<Obj, IoError> {
    lean_calls::lean::compiler::lcnf::public_decls_ext::mk_ordered_decl_set_ext()
        .map(|e| e.into_obj())
}

/// `private builtin_initialize baseTransparentDeclsExt : EnvExtension (List Name × NameSet) ←
/// mkOrderedDeclSetExt`: its `initFn`.
pub fn init_fn_base_transparent_decls_ext() -> Result<Obj, IoError> {
    ordered_decl_set_ext()
}

/// `private builtin_initialize monoTransparentDeclsExt : EnvExtension (List Name × NameSet) ←
/// mkOrderedDeclSetExt`: its `initFn`.
pub fn init_fn_mono_transparent_decls_ext() -> Result<Obj, IoError> {
    ordered_decl_set_ext()
}

/// `private builtin_initialize impureTransparentDeclsExt : EnvExtension (List Name × NameSet) ←
/// mkOrderedDeclSetExt`: its `initFn`.
pub fn init_fn_impure_transparent_decls_ext() -> Result<Obj, IoError> {
    ordered_decl_set_ext()
}

/// `builtin_initialize declOrderExt : EnvExtension (List Name × NameSet) ← mkOrderedDeclSetExt`:
/// its `initFn`.
pub fn init_fn_decl_order_ext() -> Result<Obj, IoError> {
    ordered_decl_set_ext()
}

/// `builtin_initialize publicDeclsExt : EnvExtension (List Name × NameSet) ← mkOrderedDeclSetExt`
/// (`PublicDeclsExt.lean`): its `initFn`.
pub fn init_fn_public_decls_ext() -> Result<Obj, IoError> {
    ordered_decl_set_ext()
}

/// `builtin_initialize baseExt : DeclExt .pure ← mkDeclExt .base`: its `initFn`.
pub fn init_fn_base_ext() -> Result<Obj, IoError> {
    lean_calls::lean::compiler::lcnf::phase_ext::mk_decl_ext(
        PHASE_BASE,
        Shared::new(BASE_EXT.get().clone()).into_inner(),
    )
}

/// `builtin_initialize monoExt : DeclExt .pure ← mkDeclExt .mono`: its `initFn`.
pub fn init_fn_mono_ext() -> Result<Obj, IoError> {
    lean_calls::lean::compiler::lcnf::phase_ext::mk_decl_ext(
        PHASE_MONO,
        Shared::new(MONO_EXT.get().clone()).into_inner(),
    )
}

/// `builtin_initialize impureSigExt : SigExt .impure ← mkSigDeclExt .impure`: its `initFn`.
pub fn init_fn_impure_sig_ext() -> Result<Obj, IoError> {
    lean_calls::lean::compiler::lcnf::phase_ext::mk_sig_decl_ext(
        PHASE_IMPURE,
        Shared::new(IMPURE_SIG_EXT.get().clone()).into_inner(),
    )
}
