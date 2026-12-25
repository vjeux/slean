//! Unit tests of `slean_lean::reuse::lean`, moved from `src/reuse/lean.rs` (the crate's library has no unit-test
//! target: spec 004 FR34).

#![allow(unused_imports)]

use lean_obj::graph::Walk;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::Boxed;
use lean_types::Option as LOption;
use lean_types::init::data::format::basic::Format;
use lean_types::init::prelude::Name;
use lean_types::lean::data::kv_map::DataValueView;
use lean_types::lean::data::options::Options;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::elab::command::State as CmdState;
use lean_types::lean::environment::{EnvExtension, LeanEnvironment};
use lean_types::lean::language::basic::SnapshotTree;
use lean_types::lean::language::lean::types::{CommandParsedSnapshot, HeaderParsedSnapshot};
use lean_types::lean::message::{MessageLog, MessageSeverity};
use lean_types::prelude::*;
use slean_lean::data::data::name_map::basic::name_map_find_q_as as name_map_find_q;
use slean_lean::reuse::fast::Changed;
use slean_lean::reuse::lean::*;
use slean_record::{ConstPart, Fp, Recording, keyed};
use slean_rt::containers::PersistentHashMapExt;
use std::collections::{HashMap, HashSet};

mod tests {
    use super::*;

    /// spec 031 FR99: a later message showing the file's number of lines (or one off) declines an
    /// edit that moves lines; other numbers do not.
    #[test]
    fn messages_counting_the_files_lines_are_seen() {
        let text = "a\nb\nc\nd\n";
        assert!(shows_line_count("This file is 4 lines long", text));
        assert!(shows_line_count("5 lines", text));
        assert!(shows_line_count("f.lean:9:0: info: 3", text));
        // `FileMap.positions.size`: the 4 line breaks, the start and the end.
        assert!(shows_line_count("6 lines", text));
        assert!(!shows_line_count("7 lines", text));
        assert!(!shows_line_count("This file is 40 lines long", text));
        assert!(!shows_line_count("x14 lines", text));
        assert!(!shows_line_count("no numbers here", text));
    }

    /// spec 043 FR24: a message's text that says where something stands, as Lean writes it, declines an edit that moves lines;
    /// other numbers don't.
    #[test]
    fn a_place_in_a_message_s_text_is_seen() {
        for s in [
            "Call from foo to bar at 19:2-21:",
            "7:2 Application type mismatch",
            "• [Term] n : Nat @ ⟨3, 17⟩-⟨3, 18⟩",
            "closing '```' for the code block opened on line 12",
            "{ line := 5, column := 2 }",
            "F.lean:18446744073709551616:0: error",
        ] {
            assert!(names_a_place(s), "{s}");
        }
        for s in [
            "Nat.succ 3 : Nat",
            "f 1 = 2, 3 or 4",
            "(5, 2)",
            "⟨5⟩",
            "at most 12: too many",
            "line1 and line2",
            "no numbers on this line",
            "_uniq.557:1000, Nat.add_comm._proof_1.2:7",
            "",
        ] {
            assert!(!names_a_place(s), "{s}");
        }
    }
}
