//! Ports of `Lean.Meta.DiscrTree.*` (Lean v4.36.0 `src/Lean/Meta/DiscrTree/`).

pub mod basic;
pub mod main;
pub mod types;

/// Every entry point of the DiscrTree ports.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = types::entry_points();
    v.extend(basic::entry_points());
    v.extend(main::entry_points());
    v
}
