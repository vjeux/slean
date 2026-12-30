//! spec 017 FR69: a module's C (what `lean -c` writes) kept in its own file ([`crate::form::layout::Table::C`]).
//! Lake's `lean -o M.slean -c M.c` elaborates and compiles the module once and writes no `.c` file; Lake
//! writes that file from here for a target that asks for it (the module's `:c`). No other
//! file holds C: not a package's (a CDN install's), nor a toolchain's core.

use crate::format::SectionKind;
use crate::raw::Pack;
use std::path::Path;
use std::sync::Arc;

/// A module's C, `text`, to go into its file.
pub fn section(text: &[u8]) -> crate::write::Section {
    crate::write::Section::CText(text.to_vec())
}

/// The module's own file at `path`, if it has C.
fn with_c(path: &Path) -> Option<Arc<Pack>> {
    let pack = crate::install::open(path).ok()?;
    let has = pack.form().rows(SectionKind::CText) == 1;
    // (of a package's, which module's would it be?)
    let is_own = pack.profile == crate::format::Profile::Module as u8;
    (has && is_own).then_some(pack)
}

/// The C of the module whose own file is at `path`; `None` when that holds none.
pub fn of(path: &Path) -> Option<Vec<u8>> {
    in_pack(&*with_c(path)?)
}

/// The C that `pack` holds, a module's own.
pub fn in_pack(pack: &Pack) -> Option<Vec<u8>> {
    let c = pack.form().bytes_of(SectionKind::CText, 0).ok()?;
    Some(c.to_vec())
}

/// What stands for the C that [`of`] gives, none of it read.
pub fn id(path: &Path) -> Option<[u8; 16]> {
    with_c(path)?.form().sum_of(SectionKind::CText, 0).ok()
}
