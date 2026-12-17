//! Unit tests of `slean_lean::env::parallel_import`, moved from `src/env/parallel_import.rs` (the crate's library has no unit-test
//! target: spec 004 FR34).

#![allow(unused_imports)]

use lean_obj::closure::{Closure, decode_est_out};
use lean_obj::graph::Walk;
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, Obj, Shared, Value};
use lean_types::init::system::io::{BufferApi, Stream, StreamApi};
use slean_lean::env::parallel_import::*;
use std::collections::{HashMap as FxHashMap, HashSet as FxHashSet};
use std::sync::{Mutex, OnceLock};

mod participant_tests {
    use super::*;

    /// spec 011 FR19: the pure extensions' indices round-trip through their saved state, and
    /// bytes it did not write are refused.
    #[test]
    fn the_pure_extension_indices_round_trip_through_their_saved_state() {
        pure_exts().lock().unwrap().insert(123_456);
        let saved = save_state();
        pure_exts().lock().unwrap().remove(&123_456);
        assert!(!restore_state(&saved[..saved.len() - 1]));
        assert!(!is_pure(123_456));
        assert!(restore_state(&saved));
        assert!(is_pure(123_456));
    }
}
