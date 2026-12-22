//! Unit tests of `slean_lean::elab::guard_msgs`, moved from `src/elab/guard_msgs.rs` (the crate's library has no unit-test
//! target: spec 004 FR34).

#![allow(unused_imports)]

use lean_obj::{LString, Nat};
use lean_types::lean::data::position::PositionApi;
use lean_types::lean::elab::guard_msgs::{MessageOrdering, WhitespaceMode};
use lean_types::lean::message::{BaseMessage, BaseMessageApi, MessageData, MessageSeverity};
use lean_types::{List, ListApi, Option as LOption, OptionApi};
use slean_lean::elab::guard_msgs::*;

mod docstring_tests {
    use super::docstring_matches;

    /// spec 001 DEC-9: `#guard_msgs` matches its docstring up to the generated IDs' numbers
    /// (tests/elab/info_trees.lean's docstring, written by stock Lean, against native
    /// `SynthInstance`'s `_uniq.15.3`), in both modes; two IDs merged, one split, or two swapped
    /// across kinds still fail (positive controls).
    #[test]
    fn guard_msgs_docstrings_match_up_to_generated_ids() {
        let stock = "• Nat : some Sort.{?_uniq.1}\n• Nat.zero_le : some LE.le.{0} Nat _uniq.47.3 @";
        let native =
            "• Nat : some Sort.{?_uniq.1}\n• Nat.zero_le : some LE.le.{0} Nat _uniq.15.3 @";
        assert!(docstring_matches(stock, native, false));
        assert!(docstring_matches("?m.5 =?= ?m.6", "?m.12 =?= ?m.13", false));
        assert!(
            !docstring_matches("?m.5 =?= ?m.6", "?m.12 =?= ?m.12", false),
            "merged"
        );
        assert!(
            !docstring_matches("?m.5 =?= ?m.5", "?m.12 =?= ?m.13", false),
            "split"
        );
        assert!(
            !docstring_matches("?m.5 ?u.6", "?u.5 ?m.6", false),
            "kinds swapped"
        );
        assert!(!docstring_matches("x", "y", false));
        assert!(docstring_matches(
            "?m.5 = ?m.6",
            "error: ?m.12 = ?m.13 here",
            true
        ));
        assert!(!docstring_matches(
            "?m.5 = ?m.6",
            "error: ?m.12 = ?m.12 here",
            true
        ));
    }
}
