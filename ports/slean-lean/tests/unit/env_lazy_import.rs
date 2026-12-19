//! Unit tests of `slean_lean::env::lazy_import`, moved from `src/env/lazy_import.rs` (the crate's library has no unit-test
//! target: spec 004 FR34).

#![allow(unused_imports)]

use lean_obj::closure::{Closure, decode_est_out};
use lean_obj::{LArray, Obj, Value};
use lean_types::lean::environment::{PersistentEnvExtensionState, PersistentEnvExtensionStateApi};
use slean_lean::env::lazy_import::*;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};

mod tests {
    use super::{Mode, mode_of};

    /// spec 017 FR23: the lazy imported states are on for the default Lean version, checked with
    /// `SLEAN_DEBUG=lazy-import-check`, and off on another version.
    #[test]
    fn lazy_import_mode() {
        assert_eq!(mode_of(true, false), Mode::On);
        assert_eq!(mode_of(true, true), Mode::Check);
        assert_eq!(mode_of(false, true), Mode::Off);
    }
}
