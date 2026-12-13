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

/// How many times regions were freed: a cache that holds objects across declarations (the
/// fast kernel's decoder on `addDecl`, spec 014 FR15) must not touch them again once this
/// moves (it forgets them instead of releasing them).
pub static REGIONS_FREED: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// `Environment.freeRegions env`: `env.header.regions.forM CompactedRegion.free`. `env` is
/// released before the first region is: its constant map may point into the regions. The
/// unmapping is recorded first, so that the caches keeping objects past their call forget them
/// rather than release them (`lean_containers::regions`, spec 003 FR17).
pub fn free_regions(env: LeanEnvironment) -> Result<(), IoError> {
    REGIONS_FREED.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    let regions = crate::environment::header(&env).regions().clone();
    drop(env);
    if !regions.is_empty() {
        lean_containers::regions::note_freed();
    }
    for r in regions.iter() {
        compacted_region_free(r.clone())?;
    }
    Ok(())
}
