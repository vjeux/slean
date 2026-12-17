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

mod participant_tests {
    use super::*;

    /// spec 011 FR19: the registry's saved state puts back what it held (bits and names), and
    /// bytes it did not write are refused, nothing changed.
    #[test]
    fn the_lazy_import_registry_round_trips_through_its_saved_state() {
        set_bit(&LAZY, 3);
        set_bit(&EXPORT_LOCAL, 70);
        set_bit(&LAZY_SCOPED, 4095);
        lazy_descrs()
            .lock()
            .unwrap()
            .insert("participantTest".to_owned());
        let saved = save_state();
        LAZY[0].fetch_and(!(1 << 3), Ordering::Relaxed);
        EXPORT_LOCAL[1].fetch_and(!(1 << 6), Ordering::Relaxed);
        LAZY_SCOPED[63].fetch_and(!(1 << 63), Ordering::Relaxed);
        lazy_descrs().lock().unwrap().remove("participantTest");
        assert!(!restore_state(&saved[..saved.len() - 1]), "a cut state");
        assert!(!bit(&LAZY, 3), "a refused state changes nothing");
        let mut longer = saved.clone();
        longer.push(0);
        assert!(!restore_state(&longer), "trailing bytes");
        assert!(restore_state(&saved));
        assert!(bit(&LAZY, 3) && bit(&EXPORT_LOCAL, 70) && bit(&LAZY_SCOPED, 4095));
        assert!(lazy_descrs().lock().unwrap().contains("participantTest"));
    }
}
