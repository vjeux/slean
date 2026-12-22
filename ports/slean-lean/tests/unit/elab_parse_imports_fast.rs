//! Unit tests of `slean_lean::elab::parse_imports_fast`, moved from `src/elab/parse_imports_fast.rs` (the crate's library has no unit-test
//! target: spec 004 FR34).

#![allow(unused_imports)]

use lean_obj::closure::{Closure, decode_est_out};
use lean_obj::{LArray, LString, LeanLazy, Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::{Name, PosRaw};
use lean_types::init::system::file_path::FilePath;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::elab::parse_imports_fast::{PrintImportResult, PrintImportsResult, State};
use lean_types::lean::setup::{Import, ModuleHeader};
use lean_types::prelude::*;
use slean_lean::elab::parse_imports_fast::*;
use slean_rt::string as rstr;

mod tests {
    use super::*;

    fn st(pos: usize, err: bool) -> State {
        let s = empty_state().with_pos(PosRaw::mk(Nat::small(pos)));
        if err {
            s.with_error_q(some_msg("earlier"))
        } else {
            s
        }
    }

    fn view(s: &State) -> (Option<usize>, Option<String>) {
        (
            pos_of(s).to_small(),
            s.error_q().get().map(|e| e.as_str().to_string()),
        )
    }

    fn ws(input: &str, pos: usize, err: bool) -> (Option<usize>, Option<String>) {
        view(&whitespace(&LString::new(input), st(pos, err)))
    }

    fn fcb(input: &str, nesting: usize, pos: usize) -> (Option<usize>, Option<String>) {
        view(&finish_comment_block(
            Nat::small(nesting),
            &LString::new(input),
            st(pos, false),
        ))
    }

    /// spec 031 FR85 step 2.1: the header's whitespace and block comments are read on native
    /// positions and end where Lean's `whitespace` and `finishCommentBlock` end: past spaces,
    /// line and nested block comments, before doc comments and other tokens, with Lean's errors
    /// (a tab, an unterminated comment at the position Lean leaves) and an earlier error ending
    /// the whitespace after its first comment.
    #[test]
    fn header_whitespace_reads_as_leans() {
        let unterminated = Some("unterminated comment".to_string());
        assert_eq!(ws("  \r\nimport A", 0, false), (Some(4), None));
        assert_eq!(ws("-- é\nimport", 0, false), (Some(6), None));
        assert_eq!(ws("--", 0, false), (Some(2), None));
        assert_eq!(ws("-x", 0, false), (Some(0), None));
        assert_eq!(ws("/x", 0, false), (Some(0), None));
        assert_eq!(ws("/- a /- b -/ ü -/ x", 0, false), (Some(19), None));
        assert_eq!(ws("/-- doc -/", 0, false), (Some(0), None));
        assert_eq!(ws(" /-! doc -/", 0, false), (Some(1), None));
        assert_eq!(ws("/- x", 0, false), (Some(4), unterminated.clone()));
        assert_eq!(ws("/- x -", 0, false), (Some(5), unterminated.clone()));
        assert_eq!(ws("/- x /", 0, false), (Some(5), unterminated.clone()));
        assert_eq!(
            ws(" \t", 0, false),
            (
                Some(1),
                Some("tabs are not allowed; please configure your editor to expand them".into())
            )
        );
        assert_eq!(
            ws("-- a\n-- b\nx", 0, true),
            (Some(4), Some("earlier".into()))
        );
        assert_eq!(
            ws("/- a -/ /- b -/x", 0, true),
            (Some(7), Some("earlier".into()))
        );
        assert_eq!(ws("x", 5, false), (Some(5), None));
        assert_eq!(fcb("a -/ b", 1, 0), (Some(4), None));
        assert_eq!(fcb("/- -/ -/ b", 1, 0), (Some(8), None));
        assert_eq!(fcb("-/ -/ x", 0, 0), (Some(7), unterminated.clone()));
        assert_eq!(fcb("-/ -/ x", 2, 0), (Some(5), None));
        assert_eq!(fcb("é", 1, 0), (Some(2), unterminated));
        let input = LString::new("ab\ncd");
        assert_eq!(
            view(&take_until_with(&input, st(0, false), |c| c == '\n')),
            (Some(2), None)
        );
        assert_eq!(
            view(&take_until_with(&input, st(3, false), |c| c == 'z')),
            (Some(5), None)
        );
    }

    /// A header's imports as `parseImports'` reads them: each import's module name, then its
    /// `importAll`, `isExported` and `isMeta` flags; or the error.
    fn header(input: &str) -> String {
        match parse_imports_prime(LString::new(input), LString::new("f")) {
            Ok(h) => {
                let mut w = String::from(if h.is_module() { "module" } else { "-" });
                for imp in h.imports().iter() {
                    let name = slean_init::core_data::init::data::to_string::name::name_to_string(
                        imp.module().clone(),
                        false,
                    );
                    w.push_str(&format!(
                        " {}:{}{}{}",
                        name.as_str(),
                        imp.import_all() as u8,
                        imp.is_exported() as u8,
                        imp.is_meta() as u8
                    ));
                }
                w
            }
            Err(e) => slean_init::system::init::system::io_error::to_string(e)
                .as_str()
                .to_string(),
        }
    }

    /// spec 031 FR85 step 2.1: the header's keywords and module names read on native positions
    /// as `parseImports'` reads them: modifiers in and out of the module system, dotted and
    /// escaped names (`«…»`, subscripts, letters beyond ASCII), a keyword prefix that is no
    /// keyword (Lean checks no keyword boundary), and the errors (an unterminated escape, a
    /// missing name, a modifier outside the module system, the end of the input).
    #[test]
    fn header_imports_read_as_leans() {
        let cases = [
            ("import A.B\nimport C", "- Init:010 Init:011 A.B:010 C:010"),
            ("prelude\nimport A", "- A:010"),
            (
                "module\npublic meta import all A.«b c».C₁\nimport α.β",
                "module Init:010 Init:011 A.b c.C₁:111 α.β:000",
            ),
            ("importA", "- Init:010 Init:011 A:010"),
            ("import A.\n", "- Init:010 Init:011 A:010"),
            ("import «A", "f:1:9: unterminated identifier escape"),
            ("import 1", "f:1:7: expected identifier"),
            ("import", "f:1:6: unexpected end of input"),
            (
                "public import A",
                "f:1:0: cannot use 'public', 'meta', or 'all' without 'module'",
            ),
            ("theorem t : True := trivial", "- Init:010 Init:011"),
            (
                "module\nmeta import A\nall import B",
                "module Init:010 Init:011 A:001",
            ),
            (
                "module\nimport all A\npublic import B.«»",
                "module Init:010 Init:011 A:100 B.:010",
            ),
        ];
        for (input, expected) in cases {
            assert_eq!(header(input), expected, "{input:?}");
        }
    }

    /// spec 044 FR23: a file's header ends where `parseImports'` stops (after the whitespace and
    /// comments that follow it), so that the file cut there imports what the file imports; a
    /// header that does not parse has no end.
    #[test]
    fn a_header_ends_where_its_imports_do() {
        use slean_lean::elab::parse_imports_fast::header_len;
        let cases = [
            (
                "import Lean\n\ntheorem t : True := trivial\n",
                Some("import Lean\n\n"),
            ),
            (
                "module\n-- c\npublic import A /- b -/\nimport all B\ndef x := 1",
                Some("module\n-- c\npublic import A /- b -/\nimport all B\n"),
            ),
            ("def x := 1", Some("")),
            ("import Lean", Some("import Lean")),
            ("import", None),
        ];
        for (input, expected) in cases {
            assert_eq!(
                header_len(input).map(|n| &input[..n]),
                expected,
                "{input:?}"
            );
        }
    }
}
