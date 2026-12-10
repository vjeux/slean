//! Port of Lean v4.36.0's `src/Lean/Elab/Syntax.lean` (Copyright Microsoft Corporation, Apache
//! 2.0) on lean-obj's safe API: the helpers of the `syntax` command family (precedences, string
//! patterns, rule kinds, node names from parser syntax).

#![forbid(unsafe_code)]

use crate::macro_m::{MResult, MacroM};
use crate::quot::{arg, is_none, is_of_kind, matches_null, name, num_args};
use lean_obj::{LString, Nat};
use lean_types::init::prelude::{
    Context, Exception as MacroException, Name, NameApi, NameView, Result as EResult, State,
    Syntax, SyntaxView,
};
use lean_types::prelude::*;

/// `expandOptPrecedence stx`: the precedence of an optional `:prec`.
pub fn expand_opt_precedence(m: &mut MacroM, stx: &Syntax) -> MResult<Option<Nat>> {
    if is_none(stx) {
        return Ok(None);
    }
    let p = arg(&arg(stx, 0), 1);
    m.call(|c, s| lean_calls::init::meta::defs::eval_prec(p, c, s))
        .map(Some)
}

/// `strLitToPattern stx`: a string literal's atom (at the literal), for a pattern.
pub fn str_lit_to_pattern(m: &mut MacroM, stx: &Syntax) -> MResult<Syntax> {
    match lean_calls::init::meta::defs::is_str_lit_q(stx).get() {
        Some(s) => Ok(lean_calls::init::prelude::mk_atom_from(
            stx,
            s.clone(),
            false,
        )),
        None => m.throw_unsupported(),
    }
}

/// `checkRuleKind actual expected`.
pub fn check_rule_kind(actual: &Name, expected: &Name) -> bool {
    *actual == *expected || *actual == Name::str(expected.clone(), LString::new("antiquot"))
}

/// `isLocalAttrKind attrKind`: `local`.
pub fn is_local_attr_kind(attr_kind: &Syntax) -> bool {
    let o = arg(attr_kind, 0);
    is_of_kind(attr_kind, &name(&["Lean", "Parser", "Term", "attrKind"]))
        && matches_null(&o, 1)
        && is_of_kind(&arg(&o, 0), &name(&["Lean", "Parser", "Term", "local"]))
}

/// `isAtomLikeSyntax stx` (private): starts and ends with an atom.
pub fn is_atom_like_syntax(stx: &Syntax) -> bool {
    let kind = lean_calls::init::prelude::get_kind(stx.clone());
    if kind == crate::quot::null_kind() {
        let n = num_args(stx);
        return is_atom_like_syntax(&arg(stx, 0))
            && is_atom_like_syntax(&arg(stx, n.wrapping_sub(1)));
    }
    if kind == name(&["choice"]) {
        return is_atom_like_syntax(&arg(stx, 0));
    }
    if kind == name(&["Lean", "Parser", "Syntax", "paren"]) {
        return is_atom_like_syntax(&arg(stx, 1));
    }
    kind == name(&["Lean", "Parser", "Syntax", "atom"])
}

/// `mkNameFromParserSyntax.visit stx acc`: the string literals capitalized (whitespace as `_`),
/// each category as `_`.
fn name_visit(stx: &Syntax, mut acc: String) -> String {
    if let Some(val) = lean_calls::init::meta::defs::is_str_lit_q(stx).get() {
        let mapped: String = val
            .as_str()
            .trim_matches(is_whitespace)
            .chars()
            .map(|c| if is_whitespace(c) { '_' } else { c })
            .collect();
        acc.push_str(&capitalize(&mapped));
        return acc;
    }
    match stx.view() {
        SyntaxView::Node { kind, args, .. } => {
            if *kind == name(&["Lean", "Parser", "Syntax", "cat"]) {
                acc.push('_');
                acc
            } else if *kind == name(&["Lean", "Parser", "Syntax", "unicodeAtom"]) && args.len() > 1
            {
                name_visit(args.iter().nth(1).unwrap(), acc)
            } else {
                args.iter().fold(acc, |acc, a| name_visit(a, acc))
            }
        }
        _ => acc,
    }
}

/// `Char.isWhitespace`: space, tab, carriage return, newline.
fn is_whitespace(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\r' | '\n')
}

/// `String.capitalize`: the first character upper-cased (`Char.toUpper`, ASCII only).
fn capitalize(s: &str) -> String {
    let mut cs = s.chars();
    match cs.next() {
        Some(c) => {
            let u = if c.is_ascii_lowercase() {
                c.to_ascii_uppercase()
            } else {
                c
            };
            std::iter::once(u).chain(cs).collect()
        }
        None => String::new(),
    }
}

/// `mkNameFromParserSyntax catName stx` (private): an unused simple name from the category and
/// the parser's tokens, e.g. `term_+_`.
pub fn mk_name_from_parser_syntax(m: &mut MacroM, cat_name: &Name, stx: &Syntax) -> MResult<Name> {
    let body = name_visit(stx, String::new());
    let full = match cat_name.view() {
        NameView::Str { str, .. } => format!("{}{}", str.as_str(), body),
        _ => body,
    };
    let base = Name::str(Name::anonymous(), LString::new(&full));
    m.call(|c, s| lean_calls::lean::elab::util::mk_unused_base_name(base, c, s))
}

/// Port entries of the `syntax` helpers.
pub mod entries {
    use super::*;

    /// `Term.expandOptPrecedence`.
    pub fn expand_opt_precedence(
        stx: &Syntax,
        ctx: &Context,
        st: State,
    ) -> EResult<MacroException, State, lean_types::Option<Nat>> {
        let mut m = MacroM::new(ctx, st);
        let r = super::expand_opt_precedence(&mut m, stx).map(lean_types::Option::from_option);
        m.finish(r)
    }
    /// `strLitToPattern`.
    pub fn str_lit_to_pattern(
        stx: &Syntax,
        ctx: &Context,
        st: State,
    ) -> EResult<MacroException, State, Syntax> {
        let mut m = MacroM::new(ctx, st);
        let r = super::str_lit_to_pattern(&mut m, stx);
        m.finish(r)
    }
    /// `checkRuleKind`.
    pub fn check_rule_kind(actual: &Name, expected: Name) -> bool {
        super::check_rule_kind(actual, &expected)
    }
    /// `isLocalAttrKind`.
    pub fn is_local_attr_kind(attr_kind: Syntax) -> bool {
        super::is_local_attr_kind(&attr_kind)
    }
    /// `isAtomLikeSyntax` (private).
    pub fn is_atom_like_syntax(stx: Syntax) -> bool {
        super::is_atom_like_syntax(&stx)
    }
    /// `mkNameFromParserSyntax` (private).
    pub fn mk_name_from_parser_syntax(
        cat_name: Name,
        stx: &Syntax,
        ctx: &Context,
        st: State,
    ) -> EResult<MacroException, State, Name> {
        let mut m = MacroM::new(ctx, st);
        let r = super::mk_name_from_parser_syntax(&mut m, &cat_name, stx);
        m.finish(r)
    }
}
