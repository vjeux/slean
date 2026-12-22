//! spec 043 FR13: where main records what a run reads of its imports' state, for Lake's cut-off
//! across files. This branch never had that cut-off: nothing is recorded. The kernel's bridge, which
//! is main's file, asks here.

use crate::{ConstPart, Fp};

/// Whether a run records its reads of the imports' state: never.
#[inline(always)]
pub fn on() -> bool {
    false
}

/// A read of an imported constant's `part`: not recorded.
#[inline(always)]
pub fn record_imported(_name: Fp, _part: ConstPart) {}
