//! Lean module `Lean.Meta.Tactic.Grind.Arith.Cutsat.ToIntInfo`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.Cutsat.ToIntThms")]
pub struct ToIntThms {
    #[lean("c?")]
    c_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("c_ww?")]
    c_ww_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("c_wl?")]
    c_wl_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("c_wr?")]
    c_wr_q: crate::Option<crate::lean::expr::Expr>,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.Cutsat.SymbolicBound")]
#[derive(lean_obj::LeanInhabited)]
pub struct SymbolicBound {
    val: crate::lean::expr::Expr,
    #[lean("ival?")]
    ival_q: crate::Option<lean_obj::Int>,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.Arith.Cutsat.SymbolicIntInterval")]
#[derive(lean_obj::LeanInhabited)]
pub enum SymbolicIntInterval {
    Co {
        lo: crate::lean::meta::tactic::grind::arith::cutsat::to_int_info::SymbolicBound,
        hi: crate::lean::meta::tactic::grind::arith::cutsat::to_int_info::SymbolicBound,
    },
    Ci {
        lo: crate::lean::meta::tactic::grind::arith::cutsat::to_int_info::SymbolicBound,
    },
    Io {
        hi: crate::lean::meta::tactic::grind::arith::cutsat::to_int_info::SymbolicBound,
    },
    Ii,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.Cutsat.ToIntInfo")]
#[derive(lean_obj::LeanInhabited)]
pub struct ToIntInfo {
    id: lean_obj::Nat,
    r#type: crate::lean::expr::Expr,
    u: crate::lean::level::Level,
    to_int_inst: crate::lean::expr::Expr,
    range_expr: crate::lean::expr::Expr,
    range: crate::lean::meta::tactic::grind::arith::cutsat::to_int_info::SymbolicIntInterval,
    to_int: crate::lean::expr::Expr,
    wrap: crate::lean::expr::Expr,
    #[lean("ofWrap0?")]
    of_wrap0_q: crate::Option<crate::lean::expr::Expr>,
    of_eq: crate::lean::expr::Expr,
    of_diseq: crate::lean::expr::Expr,
    #[lean("lowerThm?")]
    lower_thm_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("upperThm?")]
    upper_thm_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("ofLE?")]
    of_le_q: crate::Option<crate::Option<crate::lean::expr::Expr>>,
    #[lean("ofNotLE?")]
    of_not_le_q: crate::Option<crate::Option<crate::lean::expr::Expr>>,
    #[lean("ofLT?")]
    of_lt_q: crate::Option<crate::Option<crate::lean::expr::Expr>>,
    #[lean("ofNotLT?")]
    of_not_lt_q: crate::Option<crate::Option<crate::lean::expr::Expr>>,
    #[lean("addThms?")]
    add_thms_q:
        crate::Option<crate::lean::meta::tactic::grind::arith::cutsat::to_int_info::ToIntThms>,
    #[lean("mulThms?")]
    mul_thms_q:
        crate::Option<crate::lean::meta::tactic::grind::arith::cutsat::to_int_info::ToIntThms>,
    #[lean("subThm?")]
    sub_thm_q: crate::Option<crate::Option<crate::lean::expr::Expr>>,
    #[lean("negThm?")]
    neg_thm_q: crate::Option<crate::Option<crate::lean::expr::Expr>>,
    #[lean("divThm?")]
    div_thm_q: crate::Option<crate::Option<crate::lean::expr::Expr>>,
    #[lean("modThm?")]
    mod_thm_q: crate::Option<crate::Option<crate::lean::expr::Expr>>,
    #[lean("powThm?")]
    pow_thm_q: crate::Option<crate::Option<crate::lean::expr::Expr>>,
    #[lean("zeroThm?")]
    zero_thm_q: crate::Option<crate::Option<crate::lean::expr::Expr>>,
    #[lean("ofNatThm?")]
    of_nat_thm_q: crate::Option<crate::Option<crate::lean::expr::Expr>>,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.Cutsat.ToIntTermInfo")]
pub struct ToIntTermInfo {
    e_to_int: crate::lean::expr::Expr,
    #[lean("α")]
    u3b1: crate::lean::expr::Expr,
    he: crate::lean::expr::Expr,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ToIntThms;
    pub struct SymbolicBound;
    pub struct SymbolicIntInterval;
    pub struct ToIntInfo;
    pub struct ToIntTermInfo;
}
