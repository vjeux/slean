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

/// How many times regions were freed (slean-kernel-lean's, whose decoder's caches forget their
/// objects once it moves).
pub use slean_kernel_lean::nbe_bridge::REGIONS_FREED;

/// `Environment.freeRegions env`: `env.header.regions.forM CompactedRegion.free`. `env` is
/// released before the first region is: its constant map may point into the regions. The
/// unmapping is recorded first, so that the caches keeping objects past their call forget them
/// rather than release them (`lean_containers::regions`, spec 003 FR17).
#[lean_obj::lean_export(
    "Lean.Environment.freeRegions",
    symbol = "lean_environment_free_regions",
    io,
    boxed
)]
pub fn free_regions(env: LeanEnvironment) -> Result<(), IoError> {
    REGIONS_FREED.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    let regions = crate::env::environment::header(&env).regions().clone();
    drop(env);
    if !regions.is_empty() {
        lean_containers::regions::note_freed();
    }
    for r in regions.iter() {
        compacted_region_free(r.clone())?;
    }
    Ok(())
}
