//! spec 011 FR32: slean-rt-core's watch on the writes a module's initializers make to reference
//! cells (`slean_rt::init_watch`), over owned objects.

use crate::Obj;

pub use slean_rt::init_watch::{one_initializer, watching_writes};

/// spec 011 FR32: writes to the reference cell `cell` count in no watch
/// (`slean_rt::init_watch::exempt`): a registry slean scopes per import closure.
pub fn exempt(cell: &Obj) {
    slean_rt::init_watch::exempt(cell.addr());
}
