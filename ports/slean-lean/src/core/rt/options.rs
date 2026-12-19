//! Reading options (`src/Lean/Data/Options.lean`): `Options.getBool`, and a `Nat` option.

use super::imports as lean;
use super::views::*;

/// `Options.getBool opts name default`.
pub fn get_bool(opts: &Options, name: &Name, default: bool) -> bool {
    lean::options_get_bool(opts, name, default)
}

/// A `Nat` option's value, or `default` when it is unset or not a small number
/// (`opts.find? name` is `some (.ofNat n)`).
pub fn get_nat(opts: &Options, name: &Name, default: usize) -> usize {
    match lean::options_find(opts, name).get() {
        Some(v) => match v.view() {
            DataValueView::OfNat { v } => v.to_small().unwrap_or(default),
            _ => default,
        },
        None => default,
    }
}
