//! Unit tests of `slean_lean::elab::info_tree::batch`, moved from `src/elab/info_tree/batch.rs` (the crate's library has no unit-test
//! target: spec 004 FR34).

use slean_lean::elab::info_tree::batch::*;

mod tests {
    use super::*;

    /// The batch flags are the process's: the tests that set them run one at a time (the test
    /// harness runs a binary's tests on parallel threads).
    static SERIAL: std::sync::Mutex<()> = std::sync::Mutex::new(());

    /// spec 023 FR8: a run for no editor is one inside `run_frontend` only, knows whether it writes an
    /// `.ilean`, and code that reads info trees as it runs says so on every thread.
    #[test]
    fn a_run_for_no_editor_is_one_of_the_frontend_s() {
        let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
        assert!(!is_batch());
        {
            let _b = enter_batch(true, true);
            assert!(is_batch() && writes_ilean() && !in_full_info());
            {
                let _full = enter_full_info();
                assert!(std::thread::spawn(in_full_info).join().unwrap());
            }
            assert!(!in_full_info());
        }
        assert!(!is_batch() && !writes_ilean());
    }

    /// spec 023 FR8: a run that saves an incremental snapshot keeps every command's trees.
    #[test]
    fn a_run_that_saves_a_snapshot_keeps_the_trees() {
        let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
        let _b = enter_batch(false, false);
        assert!(!is_batch());
    }
}
