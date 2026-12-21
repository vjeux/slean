//! `Lean/Compiler/LCNF/Simp/Main.lean`'s `oneExitPointQuick`, for compiled callers: the same walk
//! as the Rust simplifier's (spec 023 FR71, FR86). The pass itself (`Decl.simp`) never goes
//! through here.

use super::*;

/// `oneExitPointQuick code`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Simp.Main.0.Lean.Compiler.LCNF.Simp.oneExitPointQuick",
    boxed
)]
pub fn one_exit_point_quick_entry(code: &Code) -> bool {
    super::main::one_exit_point_quick(code)
}

/// `oneExitPointQuick.go code`: the same walk (the wrapper only starts it).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Simp.Main.0.Lean.Compiler.LCNF.Simp.oneExitPointQuick.go",
    boxed
)]
pub fn one_exit_point_quick_go_entry(code: &Code) -> bool {
    super::main::one_exit_point_quick(code)
}
