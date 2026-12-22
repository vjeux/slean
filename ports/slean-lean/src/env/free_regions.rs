//! Lean/Environment.lean's `Environment.freeRegions` (`@[export lean_environment_free_regions]`):
//! frees the compacted regions of an environment's imports.

use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::compacted_region::CompactedRegion;
use lean_types::lean::environment::{EnvironmentHeaderApi, LeanEnvironment};

lean_obj::import! {
    /// `CompactedRegion.free region` (slean-olean-abi's `lean_compacted_region_free`).
    fn compacted_region_free(region: CompactedRegion) -> core::result::Result<Obj, IoError> =
        "lean_compacted_region_free"(region);
}

/// `Environment.freeRegions env`: `env.header.regions.forM CompactedRegion.free`. `env` is
/// released before the first region is: its constant map may point into the regions, whose files
/// the program may write over from then on (spec 003 FR17).
#[lean_obj::lean_export(
    "Lean.Environment.freeRegions",
    symbol = "lean_environment_free_regions",
    io,
    boxed
)]
pub fn free_regions(env: LeanEnvironment) -> Result<(), IoError> {
    let regions = crate::env::environment::header(&env).regions().clone();
    drop(env);
    for r in regions.iter() {
        compacted_region_free(r.clone())?;
    }
    Ok(())
}
