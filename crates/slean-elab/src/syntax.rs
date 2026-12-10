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

// ---------------------------------------------------------------------------------------------
// Rule kinds (Syntax.lean: inferMacroRulesAltKind, expandNoKindMacroRulesAux)

use lean_types::lean::exception::Exception;
use lean_types::monad::CommandM;

pub(crate) mod cmd_imports {
    lean_obj::import! {
        /// `throwErrorAt ref msg` at `CommandElabM`, as compiled `elabSyntax` specializes it.
        pub fn throw_error_at(m: &mut lean_types::monad::CommandM<'_>, r#ref: lean_types::init::prelude::Syntax, msg: lean_types::lean::message::MessageData) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> =
            "l_Lean_throwErrorAt___at___00Lean_Elab_Command_elabSyntax_spec__8___redArg"(r#ref, msg, m..2);
    }
}

/// `throwErrorAt ref msg` at `CommandElabM`.
pub fn throw_error_at_cmd<T>(
    m: &mut CommandM<'_>,
    r#ref: &Syntax,
    msg: lean_types::lean::message::MessageData,
) -> Result<T, Exception> {
    cmd_imports::throw_error_at(m, r#ref.clone(), msg)?;
    unreachable!("throwErrorAt returned")
}

/// `inferMacroRulesAltKind alt`: the kind of the alternative's quoted pattern.
pub fn infer_macro_rules_alt_kind(alt: &Syntax) -> Result<Name, Exception> {
    let pats = arg(alt, 1);
    let ok = is_of_kind(alt, &name(&["Lean", "Parser", "Term", "matchAlt"]))
        && matches_null(&pats, 1)
        && matches_null(&arg(&pats, 0), 1);
    if !ok {
        return Err(crate::exception::unsupported_syntax_exception());
    }
    let pat = arg(&arg(&pats, 0), 0);
    if !lean_calls::lean::syntax::is_quot(&pat) {
        return Err(crate::exception::unsupported_syntax_exception());
    }
    let quoted = lean_calls::lean::syntax::get_quot_content(pat.clone());
    Ok(lean_calls::init::prelude::get_kind(quoted))
}

/// `expandNoKindMacroRulesAux alts cmdName mkCmd`: the alternatives of the first one's kind in
/// `mkCmd (some k)`, the rest in `mkCmd none` after it.
pub fn expand_no_kind_macro_rules_aux(
    m: &mut CommandM<'_>,
    alts: &[Syntax],
    cmd_name: &str,
    mk_cmd: &mut dyn FnMut(
        &mut CommandM<'_>,
        Option<Name>,
        Vec<Syntax>,
    ) -> Result<Syntax, Exception>,
) -> Result<Syntax, Exception> {
    let first = alts.first().cloned().unwrap_or_else(Syntax::missing);
    let mut k = infer_macro_rules_alt_kind(&first)?;
    if let NameView::Str { pre, str } = k.view() {
        if str.as_str() == "antiquot" {
            k = pre.clone();
        }
    }
    if k == name(&["choice"]) {
        let s = |t: &str| lean_calls::lean::message::string_to_message_data(LString::new(t));
        let msg = [
            s("invalid "),
            s(cmd_name),
            s(" alternative, multiple interpretations for pattern (solution: specify node kind using `"),
            s(cmd_name),
            s(" (kind := ...) ...`)"),
        ]
        .into_iter()
        .reduce(lean_types::lean::message::MessageData::compose)
        .unwrap();
        return throw_error_at_cmd(m, &first, msg);
    }
    let mut alts_k = Vec::new();
    for alt in alts {
        if check_rule_kind(&infer_macro_rules_alt_kind(alt)?, &k) {
            alts_k.push(alt.clone());
        }
    }
    let mut alts_not_k = Vec::new();
    for alt in alts {
        if !check_rule_kind(&infer_macro_rules_alt_kind(alt)?, &k) {
            alts_not_k.push(alt.clone());
        }
    }
    if alts_not_k.is_empty() {
        return mk_cmd(m, Some(k), alts_k);
    }
    let c1 = mk_cmd(m, Some(k), alts_k)?;
    let c2 = mk_cmd(m, None, alts_not_k)?;
    let q = crate::macro_arg_util::command_quot(m);
    Ok(q.null(vec![c1, c2]))
}

/// `resolveSyntaxKind k`: `k` checked at the current namespaces, else an error.
pub fn resolve_syntax_kind(m: &mut CommandM<'_>, k: &Name) -> Result<Name, Exception> {
    resolve_imports::resolve_syntax_kind(m, k.clone())
}

mod resolve_imports {
    lean_obj::import! {
        /// `resolveSyntaxKind k` (CommandElabM; `checkSyntaxNodeKindAtNamespaces <|> throwError`).
        pub fn resolve_syntax_kind(m: &mut lean_types::monad::CommandM<'_>, k: lean_types::init::prelude::Name) -> Result<lean_types::init::prelude::Name, lean_types::lean::exception::Exception> =
            "l_Lean_Elab_Command_resolveSyntaxKind"(k, m..2);
    }
}

/// Port entries of the rule-kind helpers.
pub mod kind_entries {
    use super::*;
    use lean_obj::{LArray, Obj, Value};

    /// `inferMacroRulesAltKind`.
    pub fn infer_macro_rules_alt_kind(
        _m: &mut CommandM<'_>,
        alt: lean_types::init::prelude::TSyntax,
    ) -> Result<Name, Exception> {
        super::infer_macro_rules_alt_kind(alt.raw())
    }
    /// `expandNoKindMacroRulesAux`.
    pub fn expand_no_kind_macro_rules_aux(
        m: &mut CommandM<'_>,
        alts: &LArray<lean_types::init::prelude::TSyntax>,
        cmd_name: LString,
        mk_cmd: Obj,
    ) -> Result<lean_types::init::prelude::TSyntax, Exception> {
        let v: Vec<Syntax> = alts.iter().map(|a| a.raw().clone()).collect();
        let mut f = |m: &mut CommandM<'_>,
                     k: Option<Name>,
                     alts: Vec<Syntax>|
         -> Result<Syntax, Exception> {
            let a: Vec<Obj> = vec![
                lean_types::Option::from_option(k).into_obj(),
                LArray::from_vec(alts).into_obj(),
            ];
            lean_obj::closure::Closure::from_obj(mk_cmd.clone())
                .call(m, a)
                .map(Syntax::from_obj)
                .map_err(Exception::from_obj)
        };
        super::expand_no_kind_macro_rules_aux(m, &v, cmd_name.as_str(), &mut f)
            .map(|s| lean_types::init::prelude::TSyntax::from_obj(s.into_obj()))
    }
}
