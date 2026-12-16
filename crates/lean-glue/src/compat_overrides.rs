//! Version-specific computed-field `_override` constructors outside default v4.36.0 (spec 036 FR2):
//! checked in directly so `lean-glue` requires zero `target/lean-abi/<V>/lean-glue` generation at
//! build time across all 5 supported Lean versions (`v4.33`–`v4.37`).

slean_version::if_ge_4_37! {
    lean_obj::import! {
        /// `Std.Tactic.BVDecide.BVLogicalExpr.literal._override` (added in v4.37).
        pub fn l_Std_Tactic_BVDecide_BVLogicalExpr_literal___override(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Std_Tactic_BVDecide_BVLogicalExpr_literal___override";
        /// `Std.Tactic.BVDecide.BVLogicalExpr.const._override` (added in v4.37).
        pub fn l_Std_Tactic_BVDecide_BVLogicalExpr_const___override(a0: bool) -> lean_obj::Obj = "l_Std_Tactic_BVDecide_BVLogicalExpr_const___override";
        /// `Std.Tactic.BVDecide.BVLogicalExpr.not._override` (added in v4.37).
        pub fn l_Std_Tactic_BVDecide_BVLogicalExpr_not___override(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Std_Tactic_BVDecide_BVLogicalExpr_not___override";
        /// `Std.Tactic.BVDecide.BVLogicalExpr.gate._override` (added in v4.37).
        pub fn l_Std_Tactic_BVDecide_BVLogicalExpr_gate___override(a0: u8, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Std_Tactic_BVDecide_BVLogicalExpr_gate___override";
        /// `Std.Tactic.BVDecide.BVLogicalExpr.ite._override` (added in v4.37).
        pub fn l_Std_Tactic_BVDecide_BVLogicalExpr_ite___override(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Std_Tactic_BVDecide_BVLogicalExpr_ite___override";
    }
}
