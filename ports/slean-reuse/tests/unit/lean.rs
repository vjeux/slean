//! Unit tests of `slean_reuse::lean`: what a later message's text shows (spec 031 FR99, spec 043 FR24).

use slean_reuse::lean::*;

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
