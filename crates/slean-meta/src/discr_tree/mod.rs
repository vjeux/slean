//! Ports of `Lean.Meta.DiscrTree.*` (Lean v4.36.0 `src/Lean/Meta/DiscrTree/`).

pub mod types;

/// Every entry point of the DiscrTree ports.
pub fn entry_points() -> Vec<*const ()> {
    types::entry_points()
}
