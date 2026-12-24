//! What Lean v4.37.0's `src/Lean/Meta/KExprMap.lean` (Copyright Microsoft Corporation, Apache 2.0) derives. The map's own
//! functions are Lean's code; the engine's `simp +arith` has its atoms in one of its own.

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "k_expr_map/derived.rs"]
pub mod derived;
