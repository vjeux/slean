//! Reading options (`src/Lean/Data/Options.lean`): the limits a context is made with.

use super::views::*;

/// `maxRecDepth.get opts`: the limit of a context that has the options `opts`.
pub fn max_rec_depth(opts: &Options) -> Nat {
    crate::data::data::options::get(
        opts,
        crate::lean_globals::lean::util::rec_depth::MAX_REC_DEPTH.get(),
    )
}
