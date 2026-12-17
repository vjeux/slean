//! Unit tests of `slean_lean::compiler_ir::compiler::name_mangling`, moved from `src/compiler_ir/compiler/name_mangling.rs` (the crate's library has no unit-test
//! target: spec 004 FR34).

#![allow(unused_imports)]

use lean_obj::{LString, Nat};
use lean_types::init::prelude::{Name, NameApi, NameView};
use lean_types::lean::setup::IRPhases;
use lean_types::{Option as LOption, OptionApi};
use slean_lean::compiler_ir::compiler::name_mangling::*;
use std::fmt::Write as _;

mod tests {
    /// `String.mangleAux` as Lean writes it, a character at a time.
    fn reference(s: &str) -> String {
        let mut r = String::new();
        for c in s.chars() {
            if c.is_ascii_alphanumeric() {
                r.push(c);
            } else if c == '_' {
                r.push_str("__");
            } else if (c as u32) < 0x100 {
                r.push_str(&format!("_x{:02x}", c as u32));
            } else if (c as u32) < 0x10000 {
                r.push_str(&format!("_u{:04x}", c as u32));
            } else {
                r.push_str(&format!("_U{:08x}", c as u32));
            }
        }
        r
    }

    /// spec 015 FR34: mangling a string a run of letters and digits at a time gives what Lean's
    /// `String.mangleAux` gives a character at a time: underscores, escapes of every width, and
    /// runs at either end.
    #[test]
    fn mangling_by_runs_matches_lean() {
        for s in [
            "Lean",
            "_closed_3",
            "a_b__c_",
            "x\u{ab}y",
            "\u{3b1}\u{2081}",
            "a\u{271d}",
            "b'",
            "",
            "_",
            "\u{1f600}z",
            "\u{7f}\u{100}\u{ffff}\u{10000}",
            "a.b c",
        ] {
            let mut r = String::from("pre");
            super::mangle_aux(s, &mut r);
            assert_eq!(r, format!("pre{}", reference(s)), "{s:?}");
        }
    }
}
