//! The crate on other systems than Linux: everything is made at the import.

#![forbid(unsafe_code)]

use crate::Beside;
use slean_base::sync::Arc;
use slean_pack::raw::{Error, Pack};

/// There's none.
pub enum Region {}

impl Region {
    /// The error says why there's none.
    pub fn open(
        _: &Arc<Pack>,
        _: &std::path::Path,
        _: impl FnOnce() -> Option<Beside>,
    ) -> Result<&'static Region, &'static str> {
        Err("it's done on Linux alone")
    }

    pub fn proof(&self, _: u32) -> Result<Option<lean_obj::Obj>, Error> {
        match *self {}
    }
}

/// How many bytes of proofs the process has made by now.
pub fn made() -> usize {
    0
}
