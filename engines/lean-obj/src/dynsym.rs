//! The process's symbols by their names. Those of slean's own object (the executable, or the shared library slean runs from
//! when another program links it: reverse FFI, spec 035 FR10) are read in that object's own table (spec 002 FR22): what the
//! loader finds, without the scaffold that it sets up around each lookup (`_dlerror_run`, `_dl_catch_exception`). The ports'
//! initializers resolve their init functions by name (`port::resolve`), the image loader its slots and closures' functions;
//! asked of the loader, the start-up's lookups were about 1.6% of a no-image `import Lean`'s instructions (Dec 11).

use slean_os::objects::{self, Table};
use std::ffi::CStr;

/// Where the process has `name`, as the loader finds it (`dlsym(RTLD_DEFAULT, name)`); 0 where nothing has that name.
pub fn dlsym_addr(name: &CStr) -> usize {
    objects::symbol(name) as usize
}

/// Where slean's own object defines `name`, by its own table. `None` where it has none of that name, or the system has no
/// such table (macOS, Windows): then [`dlsym_addr`] is to be asked.
pub fn lookup(name: &[u8]) -> Option<usize> {
    Table::own()?.find(name)
}
