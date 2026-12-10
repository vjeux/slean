//! Port of Lean v4.36.0's `src/Lean/Parser/Tactic/Doc.lean` (Copyright Lean FRO, Apache 2.0) on
//! lean-obj's safe API: `isTactic` and the docstring appendix of tactic extensions.

#![forbid(unsafe_code)]

use lean_obj::{LArray, LString};
use lean_types::init::prelude::Name;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::parser::basic::ParserCategoryApi as _;
use lean_types::prelude::*;

lean_obj::import! {
    /// `getTacticExtensions env tactic`.
    fn get_tactic_extensions(env: LeanEnvironment, tactic: Name) -> LArray<LString> = "l_Lean_Parser_Tactic_Doc_getTacticExtensions";
}

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

/// `isTactic env kind`: `kind` is a node kind of the `tactic` category.
pub fn is_tactic(env: &LeanEnvironment, kind: &Name) -> bool {
    use lean_containers::PersistentHashMapExt;
    match super::extension::get_parser_category_env(env, &name(&["tactic"])).get() {
        Some(cat) => cat.kinds().contains(kind),
        None => false,
    }
}

/// `Char.isWhitespace`: space, tab, carriage return or newline.
fn is_whitespace(c: char) -> bool {
    c == ' ' || c == '\t' || c == '\r' || c == '\n'
}

/// `getTacticExtensionString.indentLine str` (private).
fn indent_line(s: &str) -> String {
    let mut out = if s.chars().all(is_whitespace) {
        s.to_string()
    } else {
        format!("   {s}")
    };
    out.push('\n');
    out
}

/// `getTacticExtensionString.bullet str` (private).
fn bullet(s: &str) -> String {
    let lines: Vec<&str> = s.split('\n').collect();
    match lines.as_slice() {
        [] => String::new(),
        [l] => format!(" * {l}\n\n"),
        [l, ls @ ..] => {
            let body: String = ls.iter().map(|x| indent_line(x)).collect();
            format!(" * {l}\n{body}\n\n")
        }
    }
}

/// `getTacticExtensionString env tactic`: the docstring appendix listing the tactic's documented
/// extensions, or "".
pub fn get_tactic_extension_string(env: LeanEnvironment, tactic: Name) -> String {
    let exts = get_tactic_extensions(env, tactic);
    if exts.is_empty() {
        return String::new();
    }
    let mut s = String::from("\n\nExtensions:\n\n");
    for e in exts.iter() {
        s.push_str(&bullet(e.as_str()));
    }
    s.trim_end_matches(is_whitespace).to_string()
}

/// Port entries of `Lean.Parser.Tactic.Doc`.
pub mod entries {
    use super::*;

    /// `isTactic`.
    pub fn is_tactic(env: LeanEnvironment, kind: &Name) -> bool {
        super::is_tactic(&env, kind)
    }
    /// `getTacticExtensionString`.
    pub fn get_tactic_extension_string(env: LeanEnvironment, tactic: Name) -> LString {
        LString::new(&super::get_tactic_extension_string(env, tactic))
    }
}
