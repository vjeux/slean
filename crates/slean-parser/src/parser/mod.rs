//! Ports of `src/Lean/Parser/*.lean`.

pub mod types;

/// Every entry point of the parser modules.
pub fn entry_points() -> Vec<*const ()> {
    types::entry_points()
}
