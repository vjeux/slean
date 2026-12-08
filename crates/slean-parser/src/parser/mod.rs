//! Ports of `src/Lean/Parser/*.lean`.

pub mod basic;
pub mod term;
pub mod types;

/// Every entry point of the parser modules.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = types::entry_points();
    v.extend(basic::entry_points());
    v.extend(term::entry_points());
    v
}
