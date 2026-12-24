//! Ports of `Lean.Meta.DiscrTree.*` (Lean v4.37.0 `src/Lean/Meta/DiscrTree/`) on the safe API;
//! their C entries are their functions' `#[lean_export]` attributes (spec 016).

pub mod basic;
pub mod lookup;
pub mod main;
pub mod types;
