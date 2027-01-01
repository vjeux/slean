//! Which terms of a constant are left to be made when somebody reads them, and which are made with it (spec 017 FR83).

#![forbid(unsafe_code)]

use crate::Region;
use slean_pack::format::Profile;
use slean_pack::raw::{Error, Pack};
use slean_pack::terms::TermTables;
use slean_term::ExprId;
use slean_term::decl::Valued;

/// How a constant comes to be made.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Asked {
    /// Somebody has asked for it by its name: he reads its type soon, and what a definition unfolds to, but hardly ever a proof.
    ByName,
    /// With the others of its module, or for a snapshot that has it: hardly any of these is read.
    WithOthers,
}

impl Asked {
    /// Whether a type is left, or what one of a recursor's rules gives.
    pub fn leaves_types(self) -> bool {
        self == Asked::WithOthers
    }

    /// Whether the value of what `of` says is left.
    pub fn leaves_value(self, of: Valued) -> bool {
        self == Asked::WithOthers || of != Valued::Definition
    }
}

/// How many expressions of `pack`, the first ones, are made with their constants all the same, in a process that `builds` one module after the other. Of a module's own file these are what everybody sees who
/// imports it: somebody there reads nearly all of them, and as objects of their own they take 35 bytes each on average, where a region has 56 for each and needs the file in memory for the pages that nobody
/// has read. (Dec 29, 2026, `lake build` of Mathlib, 9,117 modules on 176 processors: 24,108 MB in Lake's process at most, 26,405 with these late as well, 24,683 with every term made at the import.)
pub fn with_their_constants(pack: &Pack, terms: &TermTables<'_>, builds: bool) -> u32 {
    match pack.profile == Profile::Module as u8 && builds {
        true => terms.exprs_of_the_first_group(),
        false => 0,
    }
}

/// The term `e`, left to be made when somebody reads it, if it's to be `left` and isn't one of the first `with_constants`. `None`: it's to be made now.
pub fn left_for_later(
    e: ExprId,
    left: bool,
    with_constants: u32,
    region: impl FnOnce() -> Option<&'static Region>,
) -> Result<Option<lean_obj::Obj>, Error> {
    match left && e.0 >= with_constants {
        true => region().map_or(Ok(None), |region| region.term(e.0)),
        false => Ok(None),
    }
}
