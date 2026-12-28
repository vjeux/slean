//! spec 015 FR101: slean-rt-core's watch on what a module's initializers write into (`slean_rt::init_watch`), over owned
//! objects.

use crate::Obj;

pub use slean_rt::init_watch::{at_each_import, did, one_initializer, unwatched, watching_writes};

/// The reference cell `cell` is a registry (`slean_rt::init_watch::exempt`).
pub fn exempt(cell: &Obj) {
    slean_rt::init_watch::exempt(cell.addr());
}
