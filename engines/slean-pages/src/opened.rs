//! The process's one region for each pack, whoever asks for it first.

#![forbid(unsafe_code)]

use crate::{Beside, Region};
use slean_base::hash::table::FxHashMap;
use slean_base::mem::for_the_process;
use slean_base::sync::{Arc, Mutex, OnceLock};
use slean_pack::raw::{Key, Pack};
use std::path::Path;

/// The region of `pack`, whose file is at `path`, opened by the first who asks; or why there's none, and its terms are all made at the import, which the log says. `beside` makes what lies outside of it
/// ([`Region::open`]); `which` is what somebody calls the terms that are made late.
pub fn the_one_of(
    path: &Path,
    pack: &Arc<Pack>,
    which: &str,
    beside: impl FnOnce() -> Option<Beside>,
) -> Option<&'static Region> {
    type Opened = Arc<OnceLock<Option<&'static Region>>>;
    static ALL: Mutex<Option<FxHashMap<Key, Opened>>> = Mutex::new(None);
    let its = for_the_process(|| {
        let mut all = ALL.lock().unwrap_or_else(|e| e.into_inner());
        let its = all.get_or_insert_default().entry(pack.key());
        its.or_default().clone()
    });
    // (whoever wants another pack's waits for nobody: an import has thousands of modules)
    *its.get_or_init(|| {
        let region = for_the_process(|| open(path, pack, beside));
        let path = path.display();
        slean_base::logln!("env-loader", "{which} of {path}: {}", when(&region));
        region.ok()
    })
}

fn open(
    path: &Path,
    pack: &Arc<Pack>,
    beside: impl FnOnce() -> Option<Beside>,
) -> Result<&'static Region, &'static str> {
    match slean_base::debug("terms-now") {
        true => Err("SLEAN_DEBUG=terms-now says so"),
        false => Region::open(pack, path, beside),
    }
}

fn when(region: &Result<&'static Region, &'static str>) -> String {
    match region {
        Ok(_) => "made when they're read".to_string(),
        Err(why) => format!("made at the import: {why}"),
    }
}

/// When the terms of `pack` are made in this process, and why not later. (It's opened once more for that.)
pub fn says_when(path: &Path, pack: &Arc<Pack>, beside: impl FnOnce() -> Option<Beside>) -> String {
    when(&open(path, pack, beside))
}
