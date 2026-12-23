//! `Expr`'s cached data (`Expr.Data`, Lean/Expr.lean), decoded without a call: the hash,
//! approximate depth, loose bound-variable range and the has-free-variable/metavariable/level
//! flags, packed in the computed field `data` ([`slean_base::term_data`]).

use crate::lean::expr::{Expr, ExprApi};
use slean_base::term_data;

/// The fields of `Expr.Data` (`Expr.Data.hash`, `approxDepth`, ...).
pub trait ExprDataApi {
    /// `Expr.Data.hash`.
    fn hash(&self) -> u64;
    /// `Expr.Data.approxDepth`.
    fn approx_depth(&self) -> u8;
    /// `Expr.Data.looseBVarRange`.
    fn loose_bvar_range(&self) -> u32;
    /// `Expr.Data.hasFVar`.
    fn has_fvar(&self) -> bool;
    /// `Expr.Data.hasExprMVar`.
    fn has_expr_mvar(&self) -> bool;
    /// `Expr.Data.hasLevelMVar`.
    fn has_level_mvar(&self) -> bool;
    /// `Expr.Data.hasLevelParam`.
    fn has_level_param(&self) -> bool;
}

impl ExprDataApi for Expr {
    #[inline]
    fn hash(&self) -> u64 {
        term_data::hash(self.data())
    }
    #[inline]
    fn approx_depth(&self) -> u8 {
        term_data::expr_depth(self.data()) as u8
    }
    #[inline]
    fn loose_bvar_range(&self) -> u32 {
        term_data::expr_range(self.data()) as u32
    }
    #[inline]
    fn has_fvar(&self) -> bool {
        term_data::expr_has_fvar(self.data())
    }
    #[inline]
    fn has_expr_mvar(&self) -> bool {
        term_data::expr_has_expr_mvar(self.data())
    }
    #[inline]
    fn has_level_mvar(&self) -> bool {
        term_data::expr_has_level_mvar(self.data())
    }
    #[inline]
    fn has_level_param(&self) -> bool {
        term_data::expr_has_level_param(self.data())
    }
}
