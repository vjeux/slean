// Tier-2 glue lean-types calls (SAFETY.md), hand-maintained.
//! Constructors of computed-field types (`<ctor>._override`, which computes the cached data);
//! a nullary constructor's is a data global of the compiled code.

lean_obj::import! {
    /// `Std.Tactic.BVDecide.BVExpr.var._override`
    pub fn l_Std_Tactic_BVDecide_BVExpr_var___override(w: lean_obj::Obj, idx: lean_obj::Obj) -> lean_obj::Obj = "l_Std_Tactic_BVDecide_BVExpr_var___override";
    /// `Std.Tactic.BVDecide.BVExpr.const._override`
    pub fn l_Std_Tactic_BVDecide_BVExpr_const___override(w: lean_obj::Obj, val: lean_obj::Obj) -> lean_obj::Obj = "l_Std_Tactic_BVDecide_BVExpr_const___override";
    /// `Std.Tactic.BVDecide.BVExpr.extract._override`
    pub fn l_Std_Tactic_BVDecide_BVExpr_extract___override(w: lean_obj::Obj, start: lean_obj::Obj, len: lean_obj::Obj, expr: lean_obj::Obj) -> lean_obj::Obj = "l_Std_Tactic_BVDecide_BVExpr_extract___override";
    /// `Std.Tactic.BVDecide.BVExpr.bin._override`
    pub fn l_Std_Tactic_BVDecide_BVExpr_bin___override(w: lean_obj::Obj, lhs: lean_obj::Obj, op: u8, rhs: lean_obj::Obj) -> lean_obj::Obj = "l_Std_Tactic_BVDecide_BVExpr_bin___override";
    /// `Std.Tactic.BVDecide.BVExpr.un._override`
    pub fn l_Std_Tactic_BVDecide_BVExpr_un___override(w: lean_obj::Obj, op: lean_obj::Obj, operand: lean_obj::Obj) -> lean_obj::Obj = "l_Std_Tactic_BVDecide_BVExpr_un___override";
    /// `Std.Tactic.BVDecide.BVExpr.append._override`
    pub fn l_Std_Tactic_BVDecide_BVExpr_append___override(l: lean_obj::Obj, r: lean_obj::Obj, w: lean_obj::Obj, lhs: lean_obj::Obj, rhs: lean_obj::Obj) -> lean_obj::Obj = "l_Std_Tactic_BVDecide_BVExpr_append___override"(l, r, w, lhs, rhs, _);
    /// `Std.Tactic.BVDecide.BVExpr.replicate._override`
    pub fn l_Std_Tactic_BVDecide_BVExpr_replicate___override(w: lean_obj::Obj, w_prime: lean_obj::Obj, n: lean_obj::Obj, expr: lean_obj::Obj) -> lean_obj::Obj = "l_Std_Tactic_BVDecide_BVExpr_replicate___override"(w, w_prime, n, expr, _);
    /// `Std.Tactic.BVDecide.BVExpr.shiftLeft._override`
    pub fn l_Std_Tactic_BVDecide_BVExpr_shiftLeft___override(m: lean_obj::Obj, n: lean_obj::Obj, lhs: lean_obj::Obj, rhs: lean_obj::Obj) -> lean_obj::Obj = "l_Std_Tactic_BVDecide_BVExpr_shiftLeft___override";
    /// `Std.Tactic.BVDecide.BVExpr.shiftRight._override`
    pub fn l_Std_Tactic_BVDecide_BVExpr_shiftRight___override(m: lean_obj::Obj, n: lean_obj::Obj, lhs: lean_obj::Obj, rhs: lean_obj::Obj) -> lean_obj::Obj = "l_Std_Tactic_BVDecide_BVExpr_shiftRight___override";
    /// `Std.Tactic.BVDecide.BVExpr.arithShiftRight._override`
    pub fn l_Std_Tactic_BVDecide_BVExpr_arithShiftRight___override(m: lean_obj::Obj, n: lean_obj::Obj, lhs: lean_obj::Obj, rhs: lean_obj::Obj) -> lean_obj::Obj = "l_Std_Tactic_BVDecide_BVExpr_arithShiftRight___override";
    /// `Std.Tactic.BVDecide.BVLogicalExpr.literal._override`
    pub fn l_Std_Tactic_BVDecide_BVLogicalExpr_literal___override(a: lean_obj::Obj) -> lean_obj::Obj = "l_Std_Tactic_BVDecide_BVLogicalExpr_literal___override";
    /// `Std.Tactic.BVDecide.BVLogicalExpr.const._override`
    pub fn l_Std_Tactic_BVDecide_BVLogicalExpr_const___override(a: bool) -> lean_obj::Obj = "l_Std_Tactic_BVDecide_BVLogicalExpr_const___override";
    /// `Std.Tactic.BVDecide.BVLogicalExpr.not._override`
    pub fn l_Std_Tactic_BVDecide_BVLogicalExpr_not___override(a: lean_obj::Obj) -> lean_obj::Obj = "l_Std_Tactic_BVDecide_BVLogicalExpr_not___override";
    /// `Std.Tactic.BVDecide.BVLogicalExpr.gate._override`
    pub fn l_Std_Tactic_BVDecide_BVLogicalExpr_gate___override(g: u8, a: lean_obj::Obj, b: lean_obj::Obj) -> lean_obj::Obj = "l_Std_Tactic_BVDecide_BVLogicalExpr_gate___override";
    /// `Std.Tactic.BVDecide.BVLogicalExpr.ite._override`
    pub fn l_Std_Tactic_BVDecide_BVLogicalExpr_ite___override(c: lean_obj::Obj, t: lean_obj::Obj, e: lean_obj::Obj) -> lean_obj::Obj = "l_Std_Tactic_BVDecide_BVLogicalExpr_ite___override";
}

lean_obj::global! {}
