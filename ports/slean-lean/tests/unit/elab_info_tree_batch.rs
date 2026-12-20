//! Unit tests of `slean_lean::elab::info_tree::batch`, moved from `src/elab/info_tree/batch.rs` (the crate's library has no unit-test
//! target: spec 004 FR34).

#![allow(unused_imports)]

use lean_obj::{LArray, LeanLazy, Value as _};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::data::kv_map::DataValueView;
use lean_types::lean::data::options::Options;
use lean_types::lean::elab::command::{Linter, LinterApi as _};
use lean_types::lean::elab::info_tree::types::{Info, InfoView};
use lean_types::prelude::*;
use slean_lean::elab::info_tree::batch::*;
use std::cell::Cell;
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};

mod tests {
    use super::*;

    /// The batch flags are the process's: the tests that set them run one at a time (the test
    /// harness runs a binary's tests on parallel threads).
    static SERIAL: std::sync::Mutex<()> = std::sync::Mutex::new(());

    /// spec 023 FR8: batch InfoTree elision is off outside `run_frontend`, re-enabled by
    /// `FullInfoGuard`, and respects `-i` (`.ilean`) and per-command flags.
    #[test]
    fn batch_guards_and_full_info_override() {
        let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
        assert!(!is_batch());
        assert!(!elide_lsp_only_leaves());
        assert!(!elide_tactic_before_state());

        let _b = enter_batch(false, true);
        assert!(is_batch());
        assert!(!writes_ilean());

        let policy = CommandPolicy {
            needs_info_tree: true,
            elide_lsp_leaves: true,
            elide_tactic_before: true,
        };
        let _cp = apply_command_policy(policy, false);
        assert!(elide_lsp_only_leaves());
        assert!(elide_tactic_before_state());

        {
            let _full = enter_full_info();
            assert!(!elide_lsp_only_leaves());
            assert!(!elide_tactic_before_state());
        }
        assert!(elide_lsp_only_leaves());
        assert!(elide_tactic_before_state());
    }

    /// spec 023 FR8: `--save-incremental` (`allow_elision = false`) keeps batch elision inactive.
    #[test]
    fn incremental_save_disables_batch_elision() {
        let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
        let _b = enter_batch(false, false);
        assert!(!is_batch());
        assert!(!elide_lsp_only_leaves());
        assert!(!elide_tactic_before_state());
    }
}
