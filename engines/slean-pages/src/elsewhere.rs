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

    pub fn term(&self, _: u32) -> Result<Option<lean_obj::Obj>, Error> {
        match *self {}
    }

    pub fn reference(
        &self,
        _: slean_pack::format::Ref,
    ) -> Result<Option<lean_obj::Persistent<lean_obj::Obj>>, Error> {
        match *self {}
    }

    pub(crate) fn expr_at_address(_: usize) -> Option<(&'static Region, u32)> {
        None
    }

    pub(crate) fn expr_hash(_: usize, _: &mut Vec<u32>) -> Option<u32> {
        None
    }

    pub(crate) fn name_hash(_: usize, _: &mut Vec<u32>) -> Option<u64> {
        None
    }

    pub(crate) fn tables(&self) -> &slean_pack::terms::TermTables<'static> {
        match *self {}
    }

    pub(crate) fn address_of_expr(&self, _: u32) -> usize {
        match *self {}
    }

    pub(crate) fn address_of_level(&self, _: u32) -> usize {
        match *self {}
    }

    pub(crate) fn address_of_name(&self, _: u32) -> usize {
        match *self {}
    }

    pub(crate) fn name_object(&self, _: u32) -> lean_obj::Obj {
        match *self {}
    }

    pub(crate) fn mdata(&self, _: u32) -> Option<lean_obj::Obj> {
        match *self {}
    }

    pub fn row_at(_: usize) -> Option<(slean_pack::raw::Key, slean_pack::format::Ref)> {
        None
    }

    /// (It's asked of the object, which is there.)
    pub fn constant_at(
        _: usize,
    ) -> Option<Option<(&'static slean_pack::terms::TermTables<'static>, u32)>> {
        None
    }
}

/// How many bytes of terms the process has made by now.
pub fn made() -> usize {
    0
}

/// Whether two expressions of regions are the same, by their rows.
pub fn same(_: &lean_obj::Obj, _: &lean_obj::Obj) -> Option<bool> {
    None
}
