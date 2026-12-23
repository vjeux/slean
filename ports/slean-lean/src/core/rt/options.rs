//! Reading options (`src/Lean/Data/Options.lean`): `Options.getBool`, and a `Nat` option.

use super::imports as lean;
use super::views::*;

pub use crate::data::data::options::{get_nat, nat_of};

/// `Options.getBool opts name default`.
pub fn get_bool(opts: &Options, name: &Name, default: bool) -> bool {
    lean::options_get_bool(opts, name, default)
}

/// `maxRecDepth.get opts`: the limit of a context that has the options `opts`.
pub fn max_rec_depth(opts: &Options) -> Nat {
    nat_of(
        opts,
        crate::lean_globals::lean::util::rec_depth::MAX_REC_DEPTH.get(),
    )
}
