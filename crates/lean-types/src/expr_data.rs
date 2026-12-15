//! `Expr`'s cached data (`Expr.Data`, Lean/Expr.lean), decoded without a call: the hash,
//! approximate depth, loose bound-variable range and the has-free-variable/metavariable/level
//! flags, packed in the computed field `data`.

use crate::lean::expr::{Expr, ExprApi};

/// The fields of `Expr.Data` (`Expr.Data.hash`, `approxDepth`, ...).
pub trait ExprDataApi {
    /// `Expr.Data.hash`: the low 32 bits.
    fn hash(&self) -> u64;
    /// `Expr.Data.approxDepth`: bits 32..40.
    fn approx_depth(&self) -> u8;
    /// `Expr.Data.looseBVarRange`: bits 44..64.
    fn loose_bvar_range(&self) -> u32;
    /// `Expr.Data.hasFVar`: bit 40.
    fn has_fvar(&self) -> bool;
    /// `Expr.Data.hasExprMVar`: bit 41.
    fn has_expr_mvar(&self) -> bool;
    /// `Expr.Data.hasLevelMVar`: bit 42.
    fn has_level_mvar(&self) -> bool;
    /// `Expr.Data.hasLevelParam`: bit 43.
    fn has_level_param(&self) -> bool;
}

impl ExprDataApi for Expr {
    #[inline]
    fn hash(&self) -> u64 {
        self.data() as u32 as u64
    }
    #[inline]
    fn approx_depth(&self) -> u8 {
        ((self.data() >> 32) & 255) as u8
    }
    #[inline]
    fn loose_bvar_range(&self) -> u32 {
        (self.data() >> 44) as u32
    }
    #[inline]
    fn has_fvar(&self) -> bool {
        (self.data() >> 40) & 1 == 1
    }
    #[inline]
    fn has_expr_mvar(&self) -> bool {
        (self.data() >> 41) & 1 == 1
    }
    #[inline]
    fn has_level_mvar(&self) -> bool {
        (self.data() >> 42) & 1 == 1
    }
    #[inline]
    fn has_level_param(&self) -> bool {
        (self.data() >> 43) & 1 == 1
    }
}
