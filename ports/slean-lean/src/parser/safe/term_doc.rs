//! Port of Lean v4.37.0's `src/Lean/Parser/Term/Doc.lean` (Copyright Lean FRO, Apache 2.0) on
//! lean-obj's safe API: rendering a declaration's recommended spellings for its docstring.

#![forbid(unsafe_code)]

use lean_obj::LString;
use lean_types::init::prelude::Name;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::parser::term::doc::RecommendedSpelling;
use lean_types::prelude::*;

/// `Char.isWhitespace`: space, tab, carriage return or newline.
fn is_whitespace(c: char) -> bool {
    c == ' ' || c == '\t' || c == '\r' || c == '\n'
}

/// `String.trimAsciiEnd`.
fn trim_end(s: &str) -> &str {
    s.trim_end_matches(is_whitespace)
}

/// `getRecommendedSpellingString.indentLine str` (private).
pub fn indent_line(s: &str) -> String {
    let mut out = if s.chars().all(is_whitespace) {
        s.to_string()
    } else {
        format!("   {s}")
    };
    out.push('\n');
    out
}

/// `getRecommendedSpellingString.bullet spelling` (private): the spelling's markdown bullet.
pub fn bullet(spelling: &RecommendedSpelling) -> String {
    let first = format!(
        " * The recommended spelling of `{}` in identifiers is `{}`",
        spelling.notation().as_str(),
        spelling.recommended_spelling().as_str()
    );
    let lines: Option<Vec<&str>> = spelling
        .additional_information_q()
        .get()
        .map(|s| s.as_str().split('\n').collect());
    match lines.as_deref() {
        None | Some([]) => format!("{first}.\n\n"),
        Some([l]) => format!("{first} ({}).\n\n", trim_end(l)),
        Some(ls) => {
            let body: String = ls.iter().map(|l| indent_line(l)).collect();
            format!("{first}.\n\n{body}\n\n")
        }
    }
}

/// `getRecommendedSpellingString env declName`: the docstring appendix listing the declaration's
/// recommended spellings, or "".
pub fn get_recommended_spelling_string(env: LeanEnvironment, decl_name: Name) -> String {
    let spellings =
        lean_obj::retype::<
            _,
            lean_obj::LArray<lean_types::lean::parser::term::doc::RecommendedSpelling>,
        >(crate::parser::safe::term_doc::get_recommended_spellings_for_name(env, decl_name));
    if spellings.is_empty() {
        return String::new();
    }
    let mut s = String::from("\n\nConventions for notations in identifiers:\n\n");
    for sp in spellings.iter() {
        s.push_str(&bullet(sp));
    }
    trim_end(&s).to_string()
}

/// Port entries of `Lean.Parser.Term.Doc`.
pub mod entries {
    use super::*;

    /// `getRecommendedSpellingString`.
    #[lean_obj::lean_export("Lean.Parser.Term.Doc.getRecommendedSpellingString")]
    pub fn get_recommended_spelling_string(env: LeanEnvironment, decl_name: Name) -> LString {
        LString::new(&super::get_recommended_spelling_string(env, decl_name))
    }
    /// `getRecommendedSpellingString.bullet` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Parser.Term.Doc.0.Lean.Parser.Term.Doc.getRecommendedSpellingString.bullet"
    )]
    pub fn bullet(spelling: RecommendedSpelling) -> LString {
        LString::new(&super::bullet(&spelling))
    }
    /// `getRecommendedSpellingString.indentLine` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Parser.Term.Doc.0.Lean.Parser.Term.Doc.getRecommendedSpellingString.indentLine"
    )]
    pub fn indent_line(s: LString) -> LString {
        LString::new(&super::indent_line(s.as_str()))
    }
}

lean_obj::global! {
    /// `recommendedSpellingByNameExt : PersistentEnvExtension (Name × Array RecommendedSpelling)
    /// (RecommendedSpelling × Array Name) (NameMap (Array RecommendedSpelling))` (registered at
    /// startup).
    pub static RECOMMENDED_SPELLING_BY_NAME_EXT: lean_obj::Obj =
        "l_Lean_Parser_Term_Doc_recommendedSpellingByNameExt";
}

/// `getRecommendedSpellingsForName env declName` (src/Lean/Parser/Term/Doc.lean): the recommended
/// spellings of `declName` from every module (each sorted by `Name.quickLt`), then the current
/// module's.
#[lean_obj::lean_export("Lean.Parser.Term.Doc.getRecommendedSpellingsForName")]
pub fn get_recommended_spellings_for_name(
    env: lean_types::lean::environment::LeanEnvironment,
    decl_name: lean_types::init::prelude::Name,
) -> lean_obj::LArray<lean_obj::Obj> {
    super::tactic_doc::name_map_ext_lookup(RECOMMENDED_SPELLING_BY_NAME_EXT.get(), env, &decl_name)
}

/// `addRecommendedSpelling env rec names` (src/Lean/Parser/Term/Doc.lean): `rec` added to
/// `recommendedSpellingExt`, then `(rec, names)` to `recommendedSpellingByNameExt` (each
/// `PersistentEnvExtension.addEntry` with its defaults).
#[lean_obj::lean_export("Lean.Parser.Term.Doc.addRecommendedSpelling")]
pub fn add_recommended_spelling(
    env: LeanEnvironment,
    rec: RecommendedSpelling,
    names: lean_obj::LArray<Name>,
) -> LeanEnvironment {
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    let ext = crate::lean_globals::lean::parser::term::doc::RECOMMENDED_SPELLING_EXT
        .get()
        .clone();
    let mode = ext.to_env_extension().async_mode().clone();
    let env = crate::env::typed::persistent_ext_add_entry(
        ext,
        env,
        rec.clone(),
        &mode,
        Name::anonymous(),
        lean_types::lean::environment::WriteLog::missing(),
    );
    let ext = crate::lean_globals::lean::parser::term::doc::RECOMMENDED_SPELLING_BY_NAME_EXT
        .get()
        .clone();
    let mode = ext.to_env_extension().async_mode().clone();
    crate::env::typed::persistent_ext_add_entry(
        ext,
        env,
        lean_types::Prod::new(rec, names),
        &mode,
        Name::anonymous(),
        lean_types::lean::environment::WriteLog::missing(),
    )
}
