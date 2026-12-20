//! Init/Meta/Defs.lean (Lean 4, Apache 2.0): name utilities (roots, prefixes, suffixes,
//! `appendAfter`/`appendBefore`, name generators), syntax position information (tail info,
//! trailing whitespace, head/tail info updates), syntax builders (separators, literals, holes)
//! and the literal decoders (`isNatLit?`, `isStrLit?`, `isCharLit?`, `isScientificLit?`, ...)
//! (spec 002 FR29).

use crate::core_data::init::data::repr::{char_quote, repr_add_app_paren, string_quote};
use crate::core_data::init::data::to_string::name::{escape_part, is_id_rest, name_to_string};
use crate::core_data::init::prelude::{
    add_macro_scope, char_lit_kind, extract_macro_scopes, field_idx_kind, group_kind, hexnum_kind,
    macro_expand_macro_q, macro_scopes_view_review, max_rec_depth_error_message, mk_atom,
    mk_atom_from, mk_node, mk_null_node, monad_bind, monad_pure, name_erase_macro_scopes,
    name_has_macro_scopes, name_lit_kind, null_kind, num_lit_kind, replace_ref,
    scientific_lit_kind, source_info_from_ref, source_info_get_pos_q, source_info_get_tail_pos_q,
    str_lit_kind, string_to_raw_substring, syntax_get_arg, syntax_get_args, syntax_get_head_info,
    syntax_get_id, syntax_is_of_kind,
};
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, LeanLazy, Nat, Value};
use lean_types::init::data::format::basic::{Format, FormatApi};
use lean_types::init::meta::defs::{MonadNameGenerator, MonadNameGeneratorApi};
use lean_types::init::meta_types::{NameGenerator, NameGeneratorApi};
use lean_types::init::prelude::{
    Context as MacroContext, ContextApi, Exception as MacroException, ExceptionApi,
    MacroScopesViewApi, Monad, Name, NameApi, NameView, PosRaw, PosRawApi, Preresolved,
    PreresolvedApi, PreresolvedView, Result as EStateResult, ResultApi, ResultView, SepArray,
    SepArrayApi, SourceInfo, SourceInfoApi, SourceInfoView, State as MacroState, SubstringRaw,
    SubstringRawApi, Syntax, SyntaxApi, SyntaxView, TSyntax, TSyntaxApi,
};
use lean_types::prelude::*;
use lean_types::{Boxed, BoxedApi, List, ListApi, Prod, ProdApi};
use slean_rt::string as rt_string;

type LOption<T> = lean_types::Option<T>;

static HOLE_KIND: LeanLazy<Name> = LeanLazy::new(|| {
    ["Lean", "Parser", "Term", "hole"]
        .iter()
        .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)))
});
static COMMENT_BODY_KIND: LeanLazy<Name> = LeanLazy::new(|| {
    ["Lean", "Parser", "Command", "commentBody"]
        .iter()
        .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)))
});
static S_UNDERSCORE: LeanLazy<LString> = LeanLazy::new(|| LString::new("_"));
static S_EMPTY: LeanLazy<LString> = LeanLazy::new(|| LString::new(""));

// ----- String.Internal, through the runtime's own functions (the externs compiled Lean calls) ----

/// `String.Internal.get s i` (`lean_string_utf8_get`): the default character `'A'` at an
/// invalid position.
fn get(s: &LString, i: usize) -> char {
    char::from_u32(rt_string::utf8_get(s, &Nat::small(i))).unwrap_or('A')
}

/// `String.Internal.next s i` (`lean_string_utf8_next`).
fn next(s: &LString, i: usize) -> usize {
    let b = s.as_bytes();
    if i < b.len() {
        i + rt_string::utf8_width(b[i])
    } else {
        i + 1
    }
}

/// `String.Internal.atEnd s i` (`lean_string_utf8_at_end`).
fn at_end(s: &LString, i: usize) -> bool {
    i >= s.as_bytes().len()
}

/// `String.Internal.extract s b e` (`lean_string_utf8_extract`).
fn extract(s: &LString, b: usize, e: usize) -> LString {
    rt_string::utf8_extract(s, &Nat::small(b), &Nat::small(e))
}

/// `String.push s c`.
fn push(s: LString, c: char) -> LString {
    s.push(c)
}

/// `Char.isDigit`: an ASCII digit.
fn is_digit(c: char) -> bool {
    c.is_ascii_digit()
}

/// `Char.isWhitespace`: space, tab, carriage return or newline.
fn is_whitespace(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\r' | '\n')
}

/// `c.toNat - '0'.toNat`.
fn digit(c: char, zero: char) -> u64 {
    (c as u64).saturating_sub(zero as u64)
}

// ----- Identifiers' characters -----

/// `Lean.isLetterLike`: the Greek, Coptic, letter-like and Latin-1/Extended-A letters an
/// identifier may contain.
#[lean_obj::lean_export("Lean.isLetterLike", boxed)]
pub fn is_letter_like(c: char) -> bool {
    let v = c as u32;
    (0x3b1..=0x3c9).contains(&v) && v != 0x3bb
        || (0x391..=0x3A9).contains(&v) && v != 0x3A0 && v != 0x3A3
        || (0x3ca..=0x3fb).contains(&v)
        || (0x1f00..=0x1ffe).contains(&v)
        || (0x2100..=0x214f).contains(&v)
        || (0x1d49c..=0x1d59f).contains(&v)
        || (0x00c0..=0x00ff).contains(&v) && v != 0x00d7 && v != 0x00f7
        || (0x0100..=0x017f).contains(&v)
}

/// `Lean.isSubScriptAlnum`.
#[lean_obj::lean_export("Lean.isSubScriptAlnum", boxed)]
pub fn is_sub_script_alnum(c: char) -> bool {
    let v = c as u32;
    (0x2080..=0x2089).contains(&v)
        || (0x2090..=0x209c).contains(&v)
        || (0x1d62..=0x1d6a).contains(&v)
        || v == 0x2c7c
}

/// `Lean.isIdFirst`: an ASCII letter, `_` or a letter-like character.
#[lean_obj::lean_export("Lean.isIdFirst", boxed)]
pub fn is_id_first(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_' || is_letter_like(c)
}

// ----- Names -----

/// `Lean.Name.getRoot`: the first component.
#[lean_obj::lean_export("Lean.Name.getRoot", boxed)]
pub fn name_get_root(n: &Name) -> Name {
    let mut n = n;
    loop {
        match n.view() {
            NameView::Str { pre, .. } | NameView::Num { pre, .. } => {
                if matches!(pre.view(), NameView::Anonymous) {
                    return n.clone();
                }
                n = pre;
            }
            _ => return Name::anonymous(),
        }
    }
}

/// `Lean.Name.isInaccessibleUserName`: a component containing `✝`, or `_inaccessible`.
#[lean_obj::lean_export("Lean.Name.isInaccessibleUserName", boxed)]
pub fn name_is_inaccessible_user_name(n: Name) -> bool {
    let mut n = &n;
    loop {
        match n.view() {
            NameView::Str { str, .. } => {
                let s = str.as_str();
                return s.contains('✝') || s == "_inaccessible";
            }
            NameView::Num { pre, .. } => n = pre,
            _ => return false,
        }
    }
}

/// `String.Internal.capitalize s`: the first character in ASCII upper case (`s.set 0`).
fn capitalize_string(s: LString) -> LString {
    let c = rt_string::utf8_get(&s, &Nat::small(0));
    let upper = if (b'a' as u32..=b'z' as u32).contains(&c) {
        c - 32
    } else {
        c
    };
    rt_string::utf8_set(s, &Nat::small(0), upper)
}

/// `Lean.Name.capitalize`: the last string component capitalized.
#[lean_obj::lean_export("Lean.Name.capitalize")]
pub fn name_capitalize(n: Name) -> Name {
    match n.view() {
        NameView::Str { pre, str } => Name::str(pre.clone(), capitalize_string(str.clone())),
        _ => n,
    }
}

/// `Lean.Name.replacePrefix n queryP newP`.
#[lean_obj::lean_export("Lean.Name.replacePrefix", boxed)]
pub fn name_replace_prefix(n: Name, query_p: &Name, new_p: &Name) -> Name {
    match n.view() {
        NameView::Str { pre, str } => {
            if n == *query_p {
                new_p.clone()
            } else {
                Name::str(
                    name_replace_prefix(pre.clone(), query_p, new_p),
                    str.clone(),
                )
            }
        }
        NameView::Num { pre, i } => {
            if n == *query_p {
                new_p.clone()
            } else {
                Name::num(name_replace_prefix(pre.clone(), query_p, new_p), i.clone())
            }
        }
        _ => {
            if matches!(query_p.view(), NameView::Anonymous) {
                new_p.clone()
            } else {
                Name::anonymous()
            }
        }
    }
}

/// `Lean.Name.eraseSuffix? n s`: `n'` when `n = n' ++ s`.
#[lean_obj::lean_export("Lean.Name.eraseSuffix?", boxed)]
pub fn name_erase_suffix_q(n: Name, s: &Name) -> LOption<Name> {
    let mut n = n;
    let mut s = s.clone();
    loop {
        let (np, sp) = match (n.view(), s.view()) {
            (_, NameView::Anonymous) => return LOption::some(n),
            (NameView::Str { pre: p, str: a }, NameView::Str { pre: p2, str: b })
                if a.as_str() == b.as_str() =>
            {
                (p.clone(), p2.clone())
            }
            (NameView::Num { pre: p, i: a }, NameView::Num { pre: p2, i: b }) if a == b => {
                (p.clone(), p2.clone())
            }
            _ => return LOption::none(),
        };
        n = np;
        s = sp;
    }
}

/// `Lean.Name.modifyBase n f`: `f` applied under the macro scopes.
fn modify_base(n: Name, f: impl FnOnce(Name) -> Name) -> Name {
    if name_has_macro_scopes(&n) {
        let view = extract_macro_scopes(n);
        let name = f(view.name().clone());
        macro_scopes_view_review(view.with_name(name))
    } else {
        f(n)
    }
}

/// `Lean.Name.appendAfter n suffix` (`@[export lean_name_append_after]`).
#[lean_obj::lean_export("Lean.Name.appendAfter", symbol = "lean_name_append_after")]
pub fn name_append_after(n: Name, suffix: LString) -> Name {
    modify_base(n, |n| match n.view() {
        NameView::Str { pre, str } => Name::str(pre.clone(), str.clone().append(suffix.as_str())),
        _ => Name::str(n, suffix),
    })
}

/// `appendIndexAfter`'s base function: `_digits` after the last string component, else a new one.
fn append_index_after_base(digits: &LString, n: Name) -> Name {
    match n.view() {
        NameView::Str { pre, str } => {
            let s = str.clone().append("_").append(digits.as_str());
            Name::str(pre.clone(), s)
        }
        _ => Name::str(n, LString::new("_").append(digits.as_str())),
    }
}

/// `Lean.Name.appendIndexAfter n idx` (`@[export lean_name_append_index_after]`).
#[lean_obj::lean_export("Lean.Name.appendIndexAfter", symbol = "lean_name_append_index_after")]
pub fn name_append_index_after(n: Name, idx: Nat) -> Name {
    let digits = nat_to_string(&idx);
    modify_base(n, |n| append_index_after_base(&digits, n))
}

/// `appendIndexAfter`'s base function as compiled (`_lam_0 idx n`, untyped).
#[lean_obj::lean_export("Lean.Name.appendIndexAfter._lam_0", boxed)]
pub fn name_append_index_after_lam(idx: &lean_obj::Obj, n: lean_obj::Obj) -> lean_obj::Obj {
    append_index_after_base(&nat_to_string(Nat::cast_ref(idx)), Name::from_obj(n)).into_obj()
}

/// `appendBefore`'s base function: `pre` before the last component.
fn append_before_base(pre: LString, n: Name) -> Name {
    match n.view() {
        NameView::Anonymous => Name::str(Name::anonymous(), pre),
        NameView::Str { pre: p, str } => Name::str(p.clone(), pre.append(str.as_str())),
        NameView::Num { pre: p, i } => Name::num(Name::str(p.clone(), pre), i.clone()),
        _ => n.clone(),
    }
}

/// `Lean.Name.appendBefore n pre`.
#[lean_obj::lean_export("Lean.Name.appendBefore")]
pub fn name_append_before(n: Name, pre: LString) -> Name {
    modify_base(n, |n| append_before_base(pre, n))
}

/// `appendBefore`'s base function as compiled (`_lam_0 pre n`, untyped).
#[lean_obj::lean_export("Lean.Name.appendBefore._lam_0")]
pub fn name_append_before_lam(pre: lean_obj::Obj, n: lean_obj::Obj) -> lean_obj::Obj {
    append_before_base(LString::from_obj(pre), Name::from_obj(n)).into_obj()
}

/// `toString n` of a natural number: its decimal digits (`Nat.repr`).
fn nat_to_string(n: &Nat) -> LString {
    LString::new(&n.to_string())
}

/// `Lean.NameGenerator.curr`.
#[lean_obj::lean_export("Lean.NameGenerator.curr")]
pub fn name_generator_curr(g: NameGenerator) -> Name {
    Name::num(g.name_prefix().clone(), g.idx().clone())
}

/// `Lean.NameGenerator.next`.
#[lean_obj::lean_export("Lean.NameGenerator.next")]
pub fn name_generator_next(g: NameGenerator) -> NameGenerator {
    let idx = g.idx().add(&Nat::small(1));
    g.with_idx(idx)
}

/// `Lean.NameGenerator.mkChild`: a generator below the current name, and the next generator.
#[lean_obj::lean_export("Lean.NameGenerator.mkChild")]
pub fn name_generator_mk_child(g: NameGenerator) -> Prod<NameGenerator, NameGenerator> {
    let child = NameGenerator::mk(
        Name::num(g.name_prefix().clone(), g.idx().clone()),
        Nat::small(1),
    );
    Prod::new(child, name_generator_next(g))
}

// ----- Syntax: equality and source information -----

/// `Substring.Raw.Internal.beq`: the same bytes.
fn substring_beq(a: &SubstringRaw, b: &SubstringRaw) -> bool {
    let range = |s: &SubstringRaw| -> Option<(usize, usize)> {
        Some((
            s.start_pos().byte_idx().to_small()?,
            s.stop_pos().byte_idx().to_small()?,
        ))
    };
    let (Some((sa, ea)), Some((sb, eb))) = (range(a), range(b)) else {
        return false;
    };
    let (la, lb) = (ea.saturating_sub(sa), eb.saturating_sub(sb));
    if la != lb {
        return false;
    }
    let (ba, bb) = (a.str().as_bytes(), b.str().as_bytes());
    sa + la <= ba.len() && sb + lb <= bb.len() && ba[sa..sa + la] == bb[sb..sb + lb]
}

/// `Preresolved`'s derived `BEq`.
fn preresolved_beq(a: &Preresolved, b: &Preresolved) -> bool {
    match (a.view(), b.view()) {
        (PreresolvedView::Namespace { ns: a }, PreresolvedView::Namespace { ns: b }) => a == b,
        (
            PreresolvedView::Decl { n: a, fields: fa },
            PreresolvedView::Decl { n: b, fields: fb },
        ) => {
            a == b
                && fa.len() == fb.len()
                && fa
                    .iter()
                    .zip(fb.iter())
                    .all(|(x, y)| x.as_str() == y.as_str())
        }
        _ => false,
    }
}

/// `Lean.Syntax.structEq`: equality ignoring source information.
#[lean_obj::lean_export("Lean.Syntax.structEq", boxed)]
pub fn syntax_struct_eq(a: &Syntax, b: &Syntax) -> bool {
    match (a.view(), b.view()) {
        (SyntaxView::Missing, SyntaxView::Missing) => true,
        (
            SyntaxView::Node { kind: k, args, .. },
            SyntaxView::Node {
                kind: k2,
                args: args2,
                ..
            },
        ) => {
            k == k2
                && args.len() == args2.len()
                && args
                    .iter()
                    .zip(args2.iter())
                    .all(|(x, y)| syntax_struct_eq(x, y))
        }
        (SyntaxView::Atom { val, .. }, SyntaxView::Atom { val: val2, .. }) => {
            val.as_str() == val2.as_str()
        }
        (
            SyntaxView::Ident {
                raw_val,
                val,
                preresolved,
                ..
            },
            SyntaxView::Ident {
                raw_val: raw_val2,
                val: val2,
                preresolved: pre2,
                ..
            },
        ) => {
            substring_beq(raw_val, raw_val2)
                && val == val2
                && preresolved.len() == pre2.len()
                && preresolved
                    .iter()
                    .zip(pre2.iter())
                    .all(|(x, y)| preresolved_beq(x, y))
        }
        _ => false,
    }
}

/// `Lean.Syntax.getTailInfo?`: the source information of the last token, or of the last node
/// that has some.
#[lean_obj::lean_export("Lean.Syntax.getTailInfo?", boxed)]
pub fn syntax_get_tail_info_q(stx: &Syntax) -> LOption<SourceInfo> {
    match stx.view() {
        SyntaxView::Atom { info, .. } | SyntaxView::Ident { info, .. } => {
            LOption::some(info.clone())
        }
        SyntaxView::Node { info, args, .. } => {
            if matches!(info.view(), SourceInfoView::None) {
                for a in args.as_slice().iter().rev() {
                    let r = syntax_get_tail_info_q(a);
                    if r.get().is_some() {
                        return r;
                    }
                }
                LOption::none()
            } else {
                LOption::some(info.clone())
            }
        }
        _ => LOption::none(),
    }
}

/// `Lean.Syntax.getTailInfo`.
#[lean_obj::lean_export("Lean.Syntax.getTailInfo", boxed)]
pub fn syntax_get_tail_info(stx: &Syntax) -> SourceInfo {
    syntax_get_tail_info_q(stx)
        .get()
        .cloned()
        .unwrap_or_else(SourceInfo::none)
}

/// `Lean.Syntax.getTrailingSize`: the byte size of the trailing whitespace.
#[lean_obj::lean_export("Lean.Syntax.getTrailingSize", boxed)]
pub fn syntax_get_trailing_size(stx: &Syntax) -> Nat {
    match syntax_get_tail_info_q(stx).get().map(|i| i.view()) {
        Some(SourceInfoView::Original { trailing, .. }) => {
            crate::core_data::init::prelude::substring_raw_bsize(trailing)
        }
        _ => Nat::small(0),
    }
}

/// `Lean.SourceInfo.getTrailing?`.
fn source_info_get_trailing_q(info: &SourceInfo) -> LOption<SubstringRaw> {
    match info.view() {
        SourceInfoView::Original { trailing, .. } => LOption::some(trailing.clone()),
        _ => LOption::none(),
    }
}

/// `Lean.Syntax.getTrailing?`.
#[lean_obj::lean_export("Lean.Syntax.getTrailing?", boxed)]
pub fn syntax_get_trailing_q(stx: &Syntax) -> LOption<SubstringRaw> {
    source_info_get_trailing_q(&syntax_get_tail_info(stx))
}

/// `Lean.Syntax.getTrailingTailPos? stx canonicalOnly`.
#[lean_obj::lean_export("Lean.Syntax.getTrailingTailPos?", boxed)]
pub fn syntax_get_trailing_tail_pos_q(stx: &Syntax, canonical_only: bool) -> LOption<PosRaw> {
    let info = syntax_get_tail_info(stx);
    match source_info_get_trailing_q(&info).get() {
        Some(trailing) => LOption::some(trailing.stop_pos().clone()),
        None => source_info_get_tail_pos_q(&info, canonical_only),
    }
}

/// `Lean.Syntax.getSubstring? stx withLeading withTrailing`: the source text of `stx`.
#[lean_obj::lean_export("Lean.Syntax.getSubstring?", boxed)]
pub fn syntax_get_substring_q(
    stx: &Syntax,
    with_leading: bool,
    with_trailing: bool,
) -> LOption<SubstringRaw> {
    let (head, tail) = (syntax_get_head_info(stx), syntax_get_tail_info(stx));
    match (head.view(), tail.view()) {
        (
            SourceInfoView::Original {
                leading,
                pos: start,
                ..
            },
            SourceInfoView::Original {
                trailing,
                end_pos: stop,
                ..
            },
        ) => LOption::some(SubstringRaw::mk(
            leading.str().clone(),
            if with_leading {
                leading.start_pos().clone()
            } else {
                start.clone()
            },
            if with_trailing {
                trailing.stop_pos().clone()
            } else {
                stop.clone()
            },
        )),
        _ => LOption::none(),
    }
}

/// `setTailInfoAux info stx`: the last token's source information replaced.
fn set_tail_info_aux(info: &SourceInfo, stx: &Syntax) -> Option<Syntax> {
    match stx.view() {
        SyntaxView::Atom { val, .. } => Some(Syntax::atom(info.clone(), val.clone())),
        SyntaxView::Ident {
            raw_val,
            val,
            preresolved,
            ..
        } => Some(Syntax::ident(
            info.clone(),
            raw_val.clone(),
            val.clone(),
            preresolved.clone(),
        )),
        SyntaxView::Node {
            info: info2,
            kind,
            args,
        } => {
            // `updateLast`: the last argument that takes the information
            for i in (0..args.len()).rev() {
                if let Some(v) = set_tail_info_aux(info, &args.as_slice()[i]) {
                    let args = args.clone().set(i, v);
                    return Some(Syntax::node(info2.clone(), kind.clone(), args));
                }
            }
            None
        }
        _ => None,
    }
}

/// `Lean.Syntax.setTailInfo`.
#[lean_obj::lean_export("Lean.Syntax.setTailInfo")]
pub fn syntax_set_tail_info(stx: Syntax, info: SourceInfo) -> Syntax {
    set_tail_info_aux(&info, &stx).unwrap_or(stx)
}

/// `Lean.Syntax.unsetTrailing`: the trailing whitespace made empty.
#[lean_obj::lean_export("Lean.Syntax.unsetTrailing")]
pub fn syntax_unset_trailing(stx: Syntax) -> Syntax {
    let info = syntax_get_tail_info(&stx);
    match info.view() {
        SourceInfoView::Original {
            leading,
            pos,
            trailing,
            end_pos,
        } => {
            let trailing = trailing.clone().with_stop_pos(trailing.start_pos().clone());
            let info =
                SourceInfo::original(leading.clone(), pos.clone(), trailing, end_pos.clone());
            syntax_set_tail_info(stx, info)
        }
        _ => stx,
    }
}

/// `setHeadInfoAux info stx`: the first token's source information replaced.
fn set_head_info_aux(info: &SourceInfo, stx: &Syntax) -> Option<Syntax> {
    match stx.view() {
        SyntaxView::Atom { val, .. } => Some(Syntax::atom(info.clone(), val.clone())),
        SyntaxView::Ident {
            raw_val,
            val,
            preresolved,
            ..
        } => Some(Syntax::ident(
            info.clone(),
            raw_val.clone(),
            val.clone(),
            preresolved.clone(),
        )),
        SyntaxView::Node {
            info: info2,
            kind,
            args,
        } => {
            // `updateFirst`: the first argument that takes the information
            for i in 0..args.len() {
                if let Some(v) = set_head_info_aux(info, &args.as_slice()[i]) {
                    let args = args.clone().set(i, v);
                    return Some(Syntax::node(info2.clone(), kind.clone(), args));
                }
            }
            None
        }
        _ => None,
    }
}

/// `Lean.Syntax.setHeadInfo`.
#[lean_obj::lean_export("Lean.Syntax.setHeadInfo")]
pub fn syntax_set_head_info(stx: Syntax, info: SourceInfo) -> Syntax {
    set_head_info_aux(&info, &stx).unwrap_or(stx)
}

/// `Lean.Syntax.setInfo info stx`: the outermost source information replaced.
#[lean_obj::lean_export("Lean.Syntax.setInfo")]
pub fn syntax_set_info(info: SourceInfo, stx: Syntax) -> Syntax {
    match stx.view() {
        SyntaxView::Atom { val, .. } => Syntax::atom(info, val.clone()),
        SyntaxView::Ident {
            raw_val,
            val,
            preresolved,
            ..
        } => Syntax::ident(info, raw_val.clone(), val.clone(), preresolved.clone()),
        SyntaxView::Node { kind, args, .. } => Syntax::node(info, kind.clone(), args.clone()),
        _ => stx,
    }
}

/// `Lean.Syntax.getHead?`: the first token with a position, or the first node with source
/// information.
#[lean_obj::lean_export("Lean.Syntax.getHead?")]
pub fn syntax_get_head_q(stx: Syntax) -> LOption<Syntax> {
    match stx.view() {
        SyntaxView::Atom { info, .. } | SyntaxView::Ident { info, .. } => {
            if source_info_get_pos_q(info, false).get().is_some() {
                LOption::some(stx.clone())
            } else {
                LOption::none()
            }
        }
        SyntaxView::Node { info, args, .. } => {
            if matches!(info.view(), SourceInfoView::None) {
                for a in args.iter() {
                    let r = syntax_get_head_q(a.clone());
                    if r.get().is_some() {
                        return r;
                    }
                }
                LOption::none()
            } else {
                LOption::some(stx.clone())
            }
        }
        _ => LOption::none(),
    }
}

/// `Lean.Syntax.copyHeadTailInfoFrom target source`.
#[lean_obj::lean_export("Lean.Syntax.copyHeadTailInfoFrom", boxed)]
pub fn syntax_copy_head_tail_info_from(target: Syntax, source: &Syntax) -> Syntax {
    let target = syntax_set_head_info(target, syntax_get_head_info(source));
    syntax_set_tail_info(target, syntax_get_tail_info(source))
}

/// `Lean.Syntax.mkSynthetic`: synthetic head information spanning `stx`.
#[lean_obj::lean_export("Lean.Syntax.mkSynthetic")]
pub fn syntax_mk_synthetic(stx: Syntax) -> Syntax {
    let info = source_info_from_ref(&stx, false);
    syntax_set_head_info(stx, info)
}

// ----- Syntax builders -----

/// `Lean.mkGroupNode args`.
#[lean_obj::lean_export("Lean.mkGroupNode")]
pub fn mk_group_node(args: LArray<Syntax>) -> Syntax {
    mk_node(group_kind(), args).raw().clone()
}

/// `Lean.mkSepArray as sep`: `sep` between the elements.
#[lean_obj::lean_export("Lean.mkSepArray", boxed)]
pub fn mk_sep_array(xs: &LArray<Syntax>, sep: Syntax) -> LArray<Syntax> {
    let mut r: LArray<Syntax> = LArray::new();
    for (i, a) in xs.iter().enumerate() {
        if i > 0 {
            r = r.push(sep.clone());
        }
        r = r.push(a.clone());
    }
    r
}

/// `Lean.mkOptionalNode arg`.
#[lean_obj::lean_export("Lean.mkOptionalNode")]
pub fn mk_optional_node(arg: LOption<Syntax>) -> Syntax {
    match arg.get() {
        Some(a) => mk_null_node(LArray::from_vec(vec![a.clone()])),
        None => mk_null_node(LArray::new()),
    }
}

/// `Lean.mkHole ref canonical`: `_`.
#[lean_obj::lean_export("Lean.mkHole", boxed)]
pub fn mk_hole(r: &Syntax, canonical: bool) -> TSyntax {
    let atom = mk_atom_from(r, S_UNDERSCORE.get().clone(), canonical);
    mk_node(HOLE_KIND.get().clone(), LArray::from_vec(vec![atom]))
}

/// `Lean.Syntax.mkSep a sep`.
#[lean_obj::lean_export("Lean.Syntax.mkSep", boxed)]
pub fn syntax_mk_sep(a: &LArray<Syntax>, sep: Syntax) -> Syntax {
    mk_null_node(mk_sep_array(a, sep))
}

/// `Lean.Syntax.SepArray.ofElems sep elems`.
#[lean_obj::lean_export("Lean.Syntax.SepArray.ofElems", boxed)]
pub fn sep_array_of_elems(sep: LString, elems: &LArray<Syntax>) -> SepArray {
    let sep = if sep.as_bytes().is_empty() {
        mk_null_node(LArray::new())
    } else {
        mk_atom(sep)
    };
    SepArray::mk(mk_sep_array(elems, sep))
}

/// `Lean.Syntax.mkLit kind val info`: a node of `kind` around the atom `val`.
#[lean_obj::lean_export("Lean.Syntax.mkLit")]
pub fn syntax_mk_lit(kind: Name, val: LString, info: SourceInfo) -> TSyntax {
    let atom = Syntax::atom(info, val);
    mk_node(kind, LArray::from_vec(vec![atom]))
}

/// `Lean.Syntax.mkNumLit`.
#[lean_obj::lean_export("Lean.Syntax.mkNumLit")]
pub fn syntax_mk_num_lit(val: LString, info: SourceInfo) -> TSyntax {
    syntax_mk_lit(num_lit_kind(), val, info)
}

/// `Lean.Syntax.mkNatLit`.
#[lean_obj::lean_export("Lean.Syntax.mkNatLit", boxed)]
pub fn syntax_mk_nat_lit(val: &Nat, info: SourceInfo) -> TSyntax {
    syntax_mk_lit(num_lit_kind(), nat_to_string(val), info)
}

/// `Lean.Syntax.mkScientificLit`.
#[lean_obj::lean_export("Lean.Syntax.mkScientificLit")]
pub fn syntax_mk_scientific_lit(val: LString, info: SourceInfo) -> TSyntax {
    syntax_mk_lit(scientific_lit_kind(), val, info)
}

/// `Lean.Syntax.mkNameLit`.
#[lean_obj::lean_export("Lean.Syntax.mkNameLit")]
pub fn syntax_mk_name_lit(val: LString, info: SourceInfo) -> TSyntax {
    syntax_mk_lit(name_lit_kind(), val, info)
}

// ----- Literal decoders -----

/// `decodeBinLitAux s i val`.
fn decode_bin_lit_aux(s: &LString, mut i: usize, mut val: Nat) -> Option<Nat> {
    loop {
        if at_end(s, i) {
            return Some(val);
        }
        let c = get(s, i);
        val = match c {
            '0' => val.mul(&Nat::small(2)),
            '1' => val.mul(&Nat::small(2)).add(&Nat::small(1)),
            '_' => val,
            _ => return None,
        };
        i = next(s, i);
    }
}

/// `decodeOctalLitAux s i val`.
fn decode_octal_lit_aux(s: &LString, mut i: usize, mut val: Nat) -> Option<Nat> {
    loop {
        if at_end(s, i) {
            return Some(val);
        }
        let c = get(s, i);
        if ('0'..='7').contains(&c) {
            val = val.mul(&Nat::small(8)).add(&Nat::from_u64(digit(c, '0')));
        } else if c != '_' {
            return None;
        }
        i = next(s, i);
    }
}

/// `decodeHexDigit s i`: the digit's value and the position after it.
fn decode_hex_digit(s: &LString, i: usize) -> Option<(u64, usize)> {
    let c = get(s, i);
    let i = next(s, i);
    if c.is_ascii_digit() {
        Some((digit(c, '0'), i))
    } else if ('a'..='f').contains(&c) {
        Some((10 + digit(c, 'a'), i))
    } else if ('A'..='F').contains(&c) {
        Some((10 + digit(c, 'A'), i))
    } else {
        None
    }
}

/// `Lean.Syntax.decodeHexLitAux s i val`.
fn decode_hex_lit_aux(s: &LString, mut i: usize, mut val: Nat) -> Option<Nat> {
    loop {
        if at_end(s, i) {
            return Some(val);
        }
        match decode_hex_digit(s, i) {
            Some((d, j)) => {
                val = val.mul(&Nat::small(16)).add(&Nat::from_u64(d));
                i = j;
            }
            None => {
                if get(s, i) == '_' {
                    i = next(s, i);
                } else {
                    return None;
                }
            }
        }
    }
}

/// `decodeDecimalLitAux s i val`.
fn decode_decimal_lit_aux(s: &LString, mut i: usize, mut val: Nat) -> Option<Nat> {
    loop {
        if at_end(s, i) {
            return Some(val);
        }
        let c = get(s, i);
        if c.is_ascii_digit() {
            val = val.mul(&Nat::small(10)).add(&Nat::from_u64(digit(c, '0')));
        } else if c != '_' {
            return None;
        }
        i = next(s, i);
    }
}

/// `Lean.Syntax.decodeNatLitVal? s`: a decimal, hexadecimal (`0x`), binary (`0b`) or octal
/// (`0o`) numeral, with `_` separators.
#[lean_obj::lean_export("Lean.Syntax.decodeNatLitVal?")]
pub fn decode_nat_lit_val_q(s: LString) -> LOption<Nat> {
    LOption::from_option(decode_nat_lit_val(&s))
}

fn decode_nat_lit_val(s: &LString) -> Option<Nat> {
    let len = s.utf8_len();
    if len == 0 {
        return None;
    }
    let c = get(s, 0);
    if c == '0' {
        if len == 1 {
            return Some(Nat::small(0));
        }
        let c = get(s, 1);
        if c == 'x' || c == 'X' {
            decode_hex_lit_aux(s, 2, Nat::small(0))
        } else if c == 'b' || c == 'B' {
            decode_bin_lit_aux(s, 2, Nat::small(0))
        } else if c == 'o' || c == 'O' {
            decode_octal_lit_aux(s, 2, Nat::small(0))
        } else if is_digit(c) {
            decode_decimal_lit_aux(s, 0, Nat::small(0))
        } else {
            None
        }
    } else if is_digit(c) {
        decode_decimal_lit_aux(s, 0, Nat::small(0))
    } else {
        None
    }
}

/// `Lean.Syntax.isLit? litKind stx`: the atom of a one-atom node of `litKind`.
#[lean_obj::lean_export("Lean.Syntax.isLit?", boxed)]
pub fn syntax_is_lit_q(lit_kind: &Name, stx: &Syntax) -> LOption<LString> {
    LOption::from_option(is_lit(lit_kind, stx))
}

fn is_lit(lit_kind: &Name, stx: &Syntax) -> Option<LString> {
    match stx.view() {
        SyntaxView::Node { kind, args, .. } if kind == lit_kind && args.len() == 1 => {
            match args.as_slice()[0].view() {
                SyntaxView::Atom { val, .. } => Some(val.clone()),
                _ => None,
            }
        }
        _ => None,
    }
}

/// `isNatLitAux litKind stx`.
fn is_nat_lit_aux(lit_kind: &Name, stx: &Syntax) -> Option<Nat> {
    decode_nat_lit_val(&is_lit(lit_kind, stx)?)
}

/// `Lean.Syntax.isNatLit?`.
#[lean_obj::lean_export("Lean.Syntax.isNatLit?", boxed)]
pub fn syntax_is_nat_lit_q(s: &Syntax) -> LOption<Nat> {
    LOption::from_option(is_nat_lit_aux(&num_lit_kind(), s))
}

/// `Lean.Syntax.isFieldIdx?`.
#[lean_obj::lean_export("Lean.Syntax.isFieldIdx?", boxed)]
pub fn syntax_is_field_idx_q(s: &Syntax) -> LOption<Nat> {
    LOption::from_option(is_nat_lit_aux(&field_idx_kind(), s))
}

/// `Lean.Syntax.toNat`: a numeral's value, else 0.
#[lean_obj::lean_export("Lean.Syntax.toNat", boxed)]
pub fn syntax_to_nat(stx: &Syntax) -> Nat {
    is_nat_lit_aux(&num_lit_kind(), stx).unwrap_or_else(|| Nat::small(0))
}

/// `Lean.Syntax.decodeScientificLitVal? s`: the mantissa, whether the exponent is negative,
/// and its magnitude.
#[lean_obj::lean_export("Lean.Syntax.decodeScientificLitVal?", boxed)]
pub fn decode_scientific_lit_val_q(s: &LString) -> LOption<Prod<Nat, Prod<Boxed<bool>, Nat>>> {
    let r = decode_scientific(s).map(|(m, sign, e)| Prod::new(m, Prod::new(Boxed::new(sign), e)));
    LOption::from_option(r)
}

fn decode_scientific(s: &LString) -> Option<(Nat, bool, Nat)> {
    if s.utf8_len() == 0 || !is_digit(get(s, 0)) {
        return None;
    }
    sci_decode(s, 0, Nat::small(0))
}

/// `10 * acc + (c - '0')`.
fn push_digit(acc: &Nat, c: char) -> Nat {
    Nat::small(10).mul(acc).add(&Nat::from_u64(digit(c, '0')))
}

/// `decodeScientificLitVal?.decode i val`: the integer part.
fn sci_decode(s: &LString, mut i: usize, mut val: Nat) -> Option<(Nat, bool, Nat)> {
    loop {
        if at_end(s, i) {
            return None;
        }
        let c = get(s, i);
        if c.is_ascii_digit() {
            val = push_digit(&val, c);
        } else if c == '.' {
            return sci_after_dot(s, next(s, i), val, Nat::small(0));
        } else if c == 'e' || c == 'E' {
            return sci_exp(s, next(s, i), val, Nat::small(0));
        } else if c != '_' {
            return None;
        }
        i = next(s, i);
    }
}

/// `decodeScientificLitVal?.decodeAfterDot i val e`: the fraction, counted in `e`.
fn sci_after_dot(s: &LString, mut i: usize, mut val: Nat, mut e: Nat) -> Option<(Nat, bool, Nat)> {
    loop {
        if at_end(s, i) {
            return Some((val, true, e));
        }
        let c = get(s, i);
        if c.is_ascii_digit() {
            val = push_digit(&val, c);
            e = e.add(&Nat::small(1));
        } else if c == 'e' || c == 'E' {
            return sci_exp(s, next(s, i), val, e);
        } else if c != '_' {
            return None;
        }
        i = next(s, i);
    }
}

/// `decodeScientificLitVal?.decodeExp i val e`: the exponent's sign.
fn sci_exp(s: &LString, i: usize, val: Nat, e: Nat) -> Option<(Nat, bool, Nat)> {
    if at_end(s, i) {
        return None;
    }
    match get(s, i) {
        '-' => sci_after_exp(s, next(s, i), val, e, true),
        '+' => sci_after_exp(s, next(s, i), val, e, false),
        _ => sci_after_exp(s, i, val, e, false),
    }
}

/// `decodeScientificLitVal?.decodeAfterExp i val e sign 0`: the exponent, net of `e`.
fn sci_after_exp(
    s: &LString,
    mut i: usize,
    val: Nat,
    e: Nat,
    sign: bool,
) -> Option<(Nat, bool, Nat)> {
    let mut exp = Nat::small(0);
    loop {
        if at_end(s, i) {
            return Some(if sign {
                (val, sign, exp.add(&e))
            } else if exp >= e {
                (val, sign, exp.sub(&e))
            } else {
                (val, true, e.sub(&exp))
            });
        }
        let c = get(s, i);
        if c.is_ascii_digit() {
            exp = push_digit(&exp, c);
        } else if c != '_' {
            return None;
        }
        i = next(s, i);
    }
}

/// `Lean.Syntax.isScientificLit?`.
#[lean_obj::lean_export("Lean.Syntax.isScientificLit?", boxed)]
pub fn syntax_is_scientific_lit_q(stx: &Syntax) -> LOption<Prod<Nat, Prod<Boxed<bool>, Nat>>> {
    match is_lit(&scientific_lit_kind(), stx) {
        Some(val) => decode_scientific_lit_val_q(&val),
        None => LOption::none(),
    }
}

/// `Lean.Syntax.isIdOrAtom?`: an atom's text or an identifier's source text.
#[lean_obj::lean_export("Lean.Syntax.isIdOrAtom?")]
pub fn syntax_is_id_or_atom_q(stx: Syntax) -> LOption<LString> {
    match stx.view() {
        SyntaxView::Atom { val, .. } => LOption::some(val.clone()),
        SyntaxView::Ident { raw_val, .. } => LOption::some(substring_to_string(raw_val)),
        _ => LOption::none(),
    }
}

/// `Substring.Raw.Internal.toString`: `str.extract startPos stopPos`.
fn substring_to_string(s: &SubstringRaw) -> LString {
    rt_string::utf8_extract(s.str(), s.start_pos().byte_idx(), s.stop_pos().byte_idx())
}

/// `Lean.Syntax.decodeQuotedChar s i`: an escape sequence after its `\`.
fn decode_quoted_char(s: &LString, i: usize) -> Option<(char, usize)> {
    let c = get(s, i);
    let i = next(s, i);
    let c = match c {
        '\\' => '\\',
        '"' => '"',
        '\'' => '\'',
        'r' => '\r',
        'n' => '\n',
        't' => '\t',
        'x' => {
            let (d1, i) = decode_hex_digit(s, i)?;
            let (d2, i) = decode_hex_digit(s, i)?;
            return Some((char_of_u64(16 * d1 + d2), i));
        }
        'u' => {
            let (d1, i) = decode_hex_digit(s, i)?;
            let (d2, i) = decode_hex_digit(s, i)?;
            let (d3, i) = decode_hex_digit(s, i)?;
            let (d4, i) = decode_hex_digit(s, i)?;
            return Some((char_of_u64(16 * (16 * (16 * d1 + d2) + d3) + d4), i));
        }
        _ => return None,
    };
    Some((c, i))
}

/// `Char.ofNat`: `'\0'` for a value that is no Unicode scalar value.
fn char_of_u64(v: u64) -> char {
    u32::try_from(v)
        .ok()
        .and_then(char::from_u32)
        .unwrap_or('\0')
}

/// `Lean.Syntax.decodeStringGap s i`: a `\` followed by whitespace.
fn decode_string_gap(s: &LString, i: usize) -> Option<usize> {
    if !is_whitespace(get(s, i)) {
        return None;
    }
    // `String.Internal.nextWhile s Char.isWhitespace (next s i)`
    let mut i = next(s, i);
    while !at_end(s, i) && is_whitespace(get(s, i)) {
        i = next(s, i);
    }
    Some(i)
}

/// `Lean.Syntax.decodeStrLitAux s i acc`.
fn decode_str_lit_aux(s: &LString, mut i: usize, mut acc: LString) -> Option<LString> {
    loop {
        let c = get(s, i);
        i = next(s, i);
        if c == '"' {
            return Some(acc);
        } else if at_end(s, i) {
            return None;
        } else if c == '\\' {
            if let Some((c, j)) = decode_quoted_char(s, i) {
                acc = push(acc, c);
                i = j;
            } else if let Some(j) = decode_string_gap(s, i) {
                i = j;
            } else {
                return None;
            }
        } else {
            acc = push(acc, c);
        }
    }
}

/// `Lean.Syntax.decodeRawStrLitAux s i num`: the contents of `r#…#"…"#…#`.
fn decode_raw_str_lit_aux(s: &LString, mut i: usize, mut num: usize) -> LString {
    loop {
        let c = get(s, i);
        i = next(s, i);
        if c == '#' {
            num += 1;
        } else {
            let end = s.as_bytes().len().saturating_sub(num + 1);
            return extract(s, i, end);
        }
    }
}

/// `Lean.Syntax.decodeStrLit s`: a string literal's value, escapes and gaps decoded.
#[lean_obj::lean_export("Lean.Syntax.decodeStrLit")]
pub fn decode_str_lit(s: LString) -> LOption<LString> {
    LOption::from_option(decode_str_lit_opt(&s))
}

fn decode_str_lit_opt(s: &LString) -> Option<LString> {
    if get(s, 0) == 'r' {
        Some(decode_raw_str_lit_aux(s, 1, 0))
    } else {
        decode_str_lit_aux(s, 1, S_EMPTY.get().clone())
    }
}

/// `Lean.Syntax.isStrLit?`.
#[lean_obj::lean_export("Lean.Syntax.isStrLit?", boxed)]
pub fn syntax_is_str_lit_q(stx: &Syntax) -> LOption<LString> {
    LOption::from_option(is_lit(&str_lit_kind(), stx).and_then(|v| decode_str_lit_opt(&v)))
}

/// `Lean.Syntax.decodeCharLit s`.
fn decode_char_lit(s: &LString) -> Option<char> {
    let c = get(s, 1);
    if c == '\\' {
        decode_quoted_char(s, 2).map(|(c, _)| c)
    } else {
        Some(c)
    }
}

/// `Lean.Syntax.isCharLit?`.
#[lean_obj::lean_export("Lean.Syntax.isCharLit?", boxed)]
pub fn syntax_is_char_lit_q(stx: &Syntax) -> LOption<Boxed<u32>> {
    let c = is_lit(&char_lit_kind(), stx).and_then(|v| decode_char_lit(&v));
    LOption::from_option(c.map(|c| Boxed::new(c as u32)))
}

fn byte_str_lit_kind() -> Name {
    Name::str(Name::anonymous(), LString::new("byteStr"))
}

fn decode_byte_str_lit_rs(s: &LString) -> Option<Vec<u8>> {
    let mut i = 2usize;
    let mut acc = Vec::new();
    let end = s.as_bytes().len();
    loop {
        if i >= end {
            return None;
        }
        let c = get(s, i);
        i = next(s, i);
        if c == '"' {
            return Some(acc);
        }
        if i >= end {
            return None;
        }
        if c == '\\' {
            if get(s, i) == 'u' {
                return None;
            }
            if let Some((qc, ni)) = decode_quoted_char(s, i) {
                acc.push((qc as u32) as u8);
                i = ni;
            } else if let Some(ni) = decode_string_gap(s, i) {
                i = ni;
            } else {
                return None;
            }
        } else if (c as u32) < 128 {
            acc.push((c as u32) as u8);
        } else {
            return None;
        }
    }
}

/// `Lean.Syntax.decodeByteStrLit`.
#[lean_obj::lean_export("Lean.Syntax.decodeByteStrLit", boxed)]
pub fn decode_byte_str_lit(s: &LString) -> LOption<lean_types::ByteArray> {
    LOption::from_option(decode_byte_str_lit_rs(s).map(|bs| {
        lean_types::ByteArray::from_obj(lean_obj::LByteArray::from_slice(&bs).into_obj())
    }))
}

/// `Lean.Syntax.isByteStrLit?`.
#[lean_obj::lean_export("Lean.Syntax.isByteStrLit?", boxed)]
pub fn syntax_is_byte_str_lit_q(stx: &Syntax) -> LOption<lean_types::ByteArray> {
    let b = is_lit(&byte_str_lit_kind(), stx).and_then(|v| decode_byte_str_lit_rs(&v));
    LOption::from_option(b.map(|bs| {
        lean_types::ByteArray::from_obj(lean_obj::LByteArray::from_slice(&bs).into_obj())
    }))
}

/// `Lean.Syntax.isAtom`.
#[lean_obj::lean_export("Lean.Syntax.isAtom", boxed)]
pub fn syntax_is_atom(stx: &Syntax) -> bool {
    matches!(stx.view(), SyntaxView::Atom { .. })
}

/// `Lean.Syntax.isNone`: an empty null node, or `missing`.
#[lean_obj::lean_export("Lean.Syntax.isNone", boxed)]
pub fn syntax_is_none(stx: &Syntax) -> bool {
    match stx.view() {
        SyntaxView::Node { kind, args, .. } => *kind == null_kind() && args.is_empty(),
        SyntaxView::Missing => true,
        _ => false,
    }
}

// ----- TSyntax accessors -----

/// `Lean.TSyntax.getNat`.
#[lean_obj::lean_export("Lean.TSyntax.getNat", boxed)]
pub fn tsyntax_get_nat(s: &TSyntax) -> Nat {
    syntax_to_nat(s.raw())
}

/// `Lean.TSyntax.getHexNumVal`.
#[lean_obj::lean_export("Lean.TSyntax.getHexNumVal", boxed)]
pub fn tsyntax_get_hex_num_val(s: &TSyntax) -> Nat {
    is_lit(&hexnum_kind(), s.raw())
        .and_then(|val| decode_hex_lit_aux(&val, 0, Nat::small(0)))
        .unwrap_or_else(|| Nat::small(0))
}

/// `Lean.TSyntax.getHexNumSize`: the number of hexadecimal digits.
#[lean_obj::lean_export("Lean.TSyntax.getHexNumSize", boxed)]
pub fn tsyntax_get_hex_num_size(s: &TSyntax) -> Nat {
    match is_lit(&hexnum_kind(), s.raw()) {
        Some(val) => {
            let (mut p, mut n) = (0, 0usize);
            while !at_end(&val, p) {
                if get(&val, p) != '_' {
                    n += 1;
                }
                p = next(&val, p);
            }
            Nat::small(n)
        }
        None => Nat::small(0),
    }
}

/// `Lean.TSyntax.getId`.
#[lean_obj::lean_export("Lean.TSyntax.getId", boxed)]
pub fn tsyntax_get_id(s: &TSyntax) -> Name {
    syntax_get_id(s.raw())
}

/// `Lean.TSyntax.getString`.
#[lean_obj::lean_export("Lean.TSyntax.getString", boxed)]
pub fn tsyntax_get_string(s: &TSyntax) -> LString {
    is_lit(&str_lit_kind(), s.raw())
        .and_then(|v| decode_str_lit_opt(&v))
        .unwrap_or_else(|| S_EMPTY.get().clone())
}

/// `Lean.TSyntax.getHygieneInfo`.
#[lean_obj::lean_export("Lean.TSyntax.getHygieneInfo", boxed)]
pub fn tsyntax_get_hygiene_info(s: &TSyntax) -> Name {
    syntax_get_id(&syntax_get_arg(s.raw(), &Nat::small(0)))
}

/// `Lean.Syntax.getSepArgs`: the arguments at even positions (`getSepElems`).
#[lean_obj::lean_export("Lean.Syntax.getSepArgs", boxed)]
pub fn syntax_get_sep_args(stx: &Syntax) -> LArray<Syntax> {
    let args = syntax_get_args(stx);
    let mut r: LArray<Syntax> = LArray::new();
    for (i, a) in args.iter().enumerate() {
        if i % 2 == 0 {
            r = r.push(a.clone());
        }
    }
    r
}

/// `Lean.TSyntax.getDocString`: the text of a doc comment.
/// On <= v4.35, `stx.raw[1]` is `Syntax.atom _ val` (with trailing `-/`, stripped by 2 bytes);
/// from v4.36, it is `.node _ Lean.Parser.Command.commentBody #[.atom _ text, _]`.
#[lean_obj::lean_export("Lean.TSyntax.getDocString", boxed)]
pub fn tsyntax_get_doc_string(stx: &TSyntax) -> LString {
    let body = syntax_get_arg(stx.raw(), &Nat::small(1));
    {
        if let SyntaxView::Node { kind, args, .. } = body.view()
            && *kind == *COMMENT_BODY_KIND.get()
            && args.len() == 2
            && let SyntaxView::Atom { val, .. } = args.as_slice()[0].view()
        {
            return val.clone();
        }
        S_EMPTY.get().clone()
    }
}

// ----- Identifiers and applications -----

static APP_KIND: LeanLazy<Name> = LeanLazy::new(|| {
    ["Lean", "Parser", "Term", "app"]
        .iter()
        .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)))
});
static INTERNAL: LeanLazy<Name> =
    LeanLazy::new(|| Name::str(Name::anonymous(), LString::new("_internal")));
static NAME_ANONYMOUS_C: LeanLazy<Name> =
    LeanLazy::new(|| lean_name(&["Lean", "Name", "anonymous"]));
static NAME_MK_STR_C: LeanLazy<Name> = LeanLazy::new(|| lean_name(&["Lean", "Name", "mkStr"]));
static NAME_MK_NUM_C: LeanLazy<Name> = LeanLazy::new(|| lean_name(&["Lean", "Name", "mkNum"]));

fn lean_name(cs: &[&str]) -> Name {
    cs.iter()
        .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)))
}

/// `Lean.Name.Internal.Meta.toString n escape` (Init.Meta's private copy of `Name.toString`).
#[lean_obj::lean_export("_private.Init.Meta.Defs.0.Lean.Name.Internal.Meta.toString", boxed)]
pub fn name_internal_meta_to_string(n: Name, escape: bool) -> LString {
    name_to_string(n, escape)
}

/// `⟨Syntax.ident info (toString val).toRawSubstring id pre⟩`.
fn ident(info: SourceInfo, text_of: Name, id: Name, pre: List<Preresolved>) -> TSyntax {
    let raw = string_to_raw_substring(name_to_string(text_of, true));
    TSyntax::mk(Syntax::ident(info, raw, id, pre))
}

/// `Lean.mkIdent val`.
#[lean_obj::lean_export("Lean.mkIdent")]
pub fn mk_ident(val: Name) -> TSyntax {
    ident(SourceInfo::none(), val.clone(), val, List::nil())
}

/// `Lean.mkIdentFrom src val canonical`.
#[lean_obj::lean_export("Lean.mkIdentFrom", boxed)]
pub fn mk_ident_from(src: &Syntax, val: Name, canonical: bool) -> TSyntax {
    ident(
        source_info_from_ref(src, canonical),
        val.clone(),
        val,
        List::nil(),
    )
}

/// `Lean.mkCIdentFrom src c canonical`: `c` under the reserved macro scope, preresolved to the
/// declaration `c`.
#[lean_obj::lean_export("Lean.mkCIdentFrom", boxed)]
pub fn mk_c_ident_from(src: &Syntax, c: Name, canonical: bool) -> TSyntax {
    let id = add_macro_scope(INTERNAL.get().clone(), c.clone(), Nat::small(0));
    let pre = List::cons(Preresolved::decl(c, List::nil()), List::nil());
    ident(source_info_from_ref(src, canonical), id.clone(), id, pre)
}

/// `Lean.mkCIdent c`.
#[lean_obj::lean_export("Lean.mkCIdent")]
pub fn mk_c_ident(c: Name) -> TSyntax {
    mk_c_ident_from(&Syntax::missing(), c, false)
}

/// `Lean.HygieneInfo.mkIdent s val canonical`: `val` with the macro scopes of the hygiene info.
#[lean_obj::lean_export("Lean.HygieneInfo.mkIdent", boxed)]
pub fn hygiene_info_mk_ident(s: &TSyntax, val: Name, canonical: bool) -> TSyntax {
    let src = syntax_get_arg(s.raw(), &Nat::small(0));
    let view = extract_macro_scopes(syntax_get_id(&src)).with_name(name_erase_macro_scopes(&val));
    let id = macro_scopes_view_review(view);
    ident(source_info_from_ref(&src, canonical), val, id, List::nil())
}

/// `Lean.Syntax.mkApp fn args`: `fn` itself without arguments.
#[lean_obj::lean_export("Lean.Syntax.mkApp")]
pub fn syntax_mk_app(f: TSyntax, args: lean_obj::Obj) -> TSyntax {
    let args = LArray::<Syntax>::from_obj(args);
    if args.is_empty() {
        return f;
    }
    let raw = f.raw().clone();
    mk_node(
        APP_KIND.get().clone(),
        LArray::from_vec(vec![raw, mk_null_node(args)]),
    )
}

/// `Lean.Syntax.mkCApp fn args`.
#[lean_obj::lean_export("Lean.Syntax.mkCApp")]
pub fn syntax_mk_c_app(f: Name, args: lean_obj::Obj) -> TSyntax {
    syntax_mk_app(mk_c_ident(f), args)
}

/// `Lean.Syntax.mkCharLit val info`.
#[lean_obj::lean_export("Lean.Syntax.mkCharLit", boxed)]
pub fn syntax_mk_char_lit(val: char, info: SourceInfo) -> TSyntax {
    syntax_mk_lit(char_lit_kind(), char_quote(val), info)
}

/// `Lean.Syntax.mkStrLit val info`.
#[lean_obj::lean_export("Lean.Syntax.mkStrLit")]
pub fn syntax_mk_str_lit(val: LString, info: SourceInfo) -> TSyntax {
    syntax_mk_lit(str_lit_kind(), string_quote(val), info)
}

/// `Lean.Syntax.isToken token stx`: an atom equal to `token` up to surrounding whitespace.
#[lean_obj::lean_export("Lean.Syntax.isToken", boxed)]
pub fn syntax_is_token(token: LString, stx: Syntax) -> bool {
    let trim = |s: &str| -> String { s.trim_matches(is_whitespace).to_string() };
    match stx.view() {
        SyntaxView::Atom { val, .. } => trim(val.as_str()) == trim(token.as_str()),
        _ => false,
    }
}

/// `Lean.quoteNameMk n`: the term `Name.mkStr (Name.mkNum ... Name.anonymous ...) "s"`.
#[lean_obj::lean_export("Lean.quoteNameMk")]
pub fn quote_name_mk(n: Name) -> TSyntax {
    match n.view() {
        NameView::Str { pre, str } => {
            let args = vec![
                quote_name_mk(pre.clone()).raw().clone(),
                syntax_mk_str_lit(str.clone(), SourceInfo::none())
                    .raw()
                    .clone(),
            ];
            syntax_mk_c_app(
                NAME_MK_STR_C.get().clone(),
                LArray::from_vec(args).into_obj(),
            )
        }
        NameView::Num { pre, i } => {
            let args = vec![
                quote_name_mk(pre.clone()).raw().clone(),
                syntax_mk_num_lit(nat_to_string(i), SourceInfo::none())
                    .raw()
                    .clone(),
            ];
            syntax_mk_c_app(
                NAME_MK_NUM_C.get().clone(),
                LArray::from_vec(args).into_obj(),
            )
        }
        _ => mk_c_ident(NAME_ANONYMOUS_C.get().clone()),
    }
}

/// `getEscapedNameParts? acc n`: the escaped string components of `n` before `acc`, or `none`
/// for a numeric component, an unescapable one or an empty result.
#[lean_obj::lean_export("_private.Init.Meta.Defs.0.Lean.getEscapedNameParts?")]
pub fn get_escaped_name_parts_q(acc: List<LString>, n: Name) -> LOption<List<LString>> {
    let mut acc = acc;
    let mut n = n;
    loop {
        let next = match n.view() {
            NameView::Str { pre, str } => match escape_part(str.clone(), false).get() {
                Some(s) => {
                    acc = List::cons(s.clone(), acc);
                    pre.clone()
                }
                None => return LOption::none(),
            },
            NameView::Num { .. } => return LOption::none(),
            _ => {
                return if acc.iter().next().is_none() {
                    LOption::none()
                } else {
                    LOption::some(acc)
                };
            }
        };
        n = next;
    }
}

// ----- Name literals -----

/// A `Substring.Raw` as Lean's `Substring.Raw.Internal` functions see it: its string and its
/// byte bounds (`front` and `get` read the string itself, past the bounds too).
#[derive(Clone)]
struct Sub {
    s: LString,
    b: usize,
    e: usize,
}

impl Sub {
    fn of(ss: &SubstringRaw) -> Sub {
        let pos = |p: &PosRaw| p.byte_idx().to_small().unwrap_or(usize::MAX);
        Sub {
            s: ss.str().clone(),
            b: pos(ss.start_pos()),
            e: pos(ss.stop_pos()),
        }
    }

    fn raw(&self) -> SubstringRaw {
        SubstringRaw::mk(
            self.s.clone(),
            PosRaw::mk(Nat::small(self.b)),
            PosRaw::mk(Nat::small(self.e)),
        )
    }

    fn bsize(&self) -> usize {
        self.e.saturating_sub(self.b)
    }

    fn is_empty(&self) -> bool {
        self.bsize() == 0
    }

    /// `get ss p`: the character at `b + p` of the string.
    fn get(&self, p: usize) -> char {
        get(&self.s, self.b.saturating_add(p))
    }

    /// `drop ss 1`.
    fn drop1(&self) -> Sub {
        let b = if self.b == self.e {
            self.b
        } else {
            next(&self.s, self.b)
        };
        Sub { b, ..self.clone() }
    }

    /// `takeWhile ss p`.
    fn take_while(&self, p: impl Fn(char) -> bool) -> Sub {
        let mut i = self.b;
        while i < self.e && p(get(&self.s, i)) {
            i = next(&self.s, i);
        }
        Sub {
            e: i,
            ..self.clone()
        }
    }

    /// `prev ss p` (relative positions).
    fn prev(&self, p: usize) -> usize {
        let abs = self.b + p;
        if abs == self.b {
            p
        } else {
            rt_string::utf8_prev(&self.s, &Nat::small(abs))
                .to_small()
                .unwrap_or(0)
                .saturating_sub(self.b)
        }
    }

    /// `extract ss b' e'` (relative positions): the empty substring of `""` when `b' ≥ e'`.
    fn extract(&self, b2: usize, e2: usize) -> Sub {
        if b2 >= e2 {
            return Sub {
                s: S_EMPTY.get().clone(),
                b: 0,
                e: 0,
            };
        }
        Sub {
            s: self.s.clone(),
            b: self.e.min(self.b + b2),
            e: self.e.min(self.b + e2),
        }
    }

    fn to_lstring(&self) -> LString {
        extract(&self.s, self.b, self.e)
    }
}

/// `splitNameLitAux ss acc`: the components of a name literal in order (Lean's list holds them
/// last first); empty when it is not one.
fn split_name_lit_aux(ss: Sub, acc: Vec<Sub>) -> Vec<Sub> {
    let mut ss = ss;
    let mut acc = acc;
    loop {
        if ss.is_empty() {
            return Vec::new();
        }
        let curr = ss.get(0);
        let part = if curr == '«' {
            let mut esc = ss.take_while(|c| c != '»');
            esc.e = ss.e.min(next(&esc.s, esc.e));
            if esc.get(esc.prev(esc.bsize())) != '»' {
                return Vec::new();
            }
            esc
        } else if is_id_first(curr) {
            ss.take_while(is_id_rest)
        } else if is_digit(curr) {
            ss.take_while(is_digit)
        } else {
            return Vec::new();
        };
        let rest = ss.extract(part.bsize(), ss.bsize());
        acc.push(part);
        // `splitRest`
        if rest.get(0) == '.' {
            ss = rest.drop1();
        } else if rest.is_empty() {
            return acc;
        } else {
            return Vec::new();
        }
    }
}

/// `Lean.Syntax.splitNameLit ss`: the components of a name literal, in order.
#[lean_obj::lean_export("Lean.Syntax.splitNameLit")]
pub fn syntax_split_name_lit(ss: SubstringRaw) -> List<SubstringRaw> {
    let parts = split_name_lit_aux(Sub::of(&ss), Vec::new());
    List::from_vec(parts.iter().map(Sub::raw).collect())
}

/// `Substring.Raw.toName`: a name literal's name, `anonymous` when it is not one.
fn substring_to_name(ss: Sub) -> Name {
    let parts = split_name_lit_aux(ss, Vec::new());
    let mut n = Name::anonymous();
    for comp in &parts {
        let comp = comp.to_lstring();
        let first = get(&comp, 0);
        n = if first == '«' {
            // `(comp.drop 1).dropRight 1`
            let t = comp.as_str();
            let mut cs = t.chars();
            cs.next();
            cs.next_back();
            Name::str(n, LString::new(cs.as_str()))
        } else if is_digit(first) {
            // A run of ASCII digits always decodes (Lean's `unreachable!` branch).
            match decode_nat_lit_val(&comp) {
                Some(k) => Name::num(n, k),
                None => Name::anonymous(),
            }
        } else {
            Name::str(n, comp)
        };
    }
    n
}

/// `String.toName s`.
#[lean_obj::lean_export("String.toName")]
pub fn string_to_name(s: LString) -> Name {
    let e = s.as_bytes().len();
    substring_to_name(Sub { s, b: 0, e })
}

/// `Lean.Syntax.decodeNameLit s`: the name of a literal `` `n ``.
#[lean_obj::lean_export("Lean.Syntax.decodeNameLit")]
pub fn syntax_decode_name_lit(s: LString) -> LOption<Name> {
    LOption::from_option(decode_name_lit(&s))
}

fn decode_name_lit(s: &LString) -> Option<Name> {
    if get(s, 0) != '`' {
        return None;
    }
    let e = s.as_bytes().len();
    let ss = Sub {
        s: s.clone(),
        b: 0,
        e,
    }
    .drop1();
    let n = substring_to_name(ss);
    if matches!(n.view(), NameView::Anonymous) {
        None
    } else {
        Some(n)
    }
}

/// `Lean.Syntax.isNameLit?`.
#[lean_obj::lean_export("Lean.Syntax.isNameLit?", boxed)]
pub fn syntax_is_name_lit_q(stx: &Syntax) -> LOption<Name> {
    LOption::from_option(is_lit(&name_lit_kind(), stx).and_then(|v| decode_name_lit(&v)))
}

// ----- Versions, `Repr Name`, `Quote Name` -----

/// `getGithash ()`: the commit of the Lean release the runtime is (`lean_get_githash`).
static GITHASH: LeanLazy<LString> = LeanLazy::new(|| LString::new(slean_rt::init::LEAN_GITHASH));
/// `versionString`: `versionStringCore`, then `-` and the special description when there is one,
/// or `, commit` and the commit when the version is not a release.
static VERSION_STRING: LeanLazy<LString> = LeanLazy::new(|| {
    let core = LString::from_obj(lean_consts::c_l_lean_versionstringcore());
    let desc = LString::from_obj(lean_consts::c_l_lean_version_specialdesc());
    if !desc.as_str().is_empty() {
        LString::new(&format!("{}-{}", core.as_str(), desc.as_str()))
    } else if lean_consts::c_l_lean_version_isrelease() != 0 {
        core
    } else {
        LString::new(&format!(
            "{}, commit {}",
            core.as_str(),
            GITHASH.get().as_str()
        ))
    }
});

/// `Lean.githash`: the commit of the Lean release.
#[lean_obj::lean_export("Lean.githash", module = "Init.Meta.Defs")]
pub fn githash() -> LString {
    GITHASH.get().clone()
}

/// `Lean.versionString`: `major.minor.patch`, with the special description after a `-`.
#[lean_obj::lean_export("Lean.versionString", module = "Init.Meta.Defs")]
pub fn version_string() -> LString {
    VERSION_STRING.get().clone()
}

/// `Lean.Name.hasNum n`: whether a component of `n` is a number (in `Init.Meta.Defs` since Lean
/// v4.37, before in `Lean.Data.Name`).
#[lean_obj::lean_export("Lean.Name.hasNum", boxed)]
pub fn name_has_num(n: &Name) -> bool {
    let mut n = n;
    loop {
        match n.view() {
            NameView::Num { .. } => return true,
            NameView::Str { pre, .. } => n = pre,
            _ => return false,
        }
    }
}

/// `Lean.Name.reprPrec n prec`: `` `a.b ``, or `Lean.Name.mkStr`/`mkNum` applications once a
/// numeric component is involved.
#[lean_obj::lean_export("Lean.Name.reprPrec", boxed)]
pub fn name_repr_prec(n: Name, prec: &Nat) -> Format {
    let text = |s: &str| Format::text(LString::new(s));
    let app = |head: &str, p: &Name, arg: Format| -> Format {
        let f = Format::append(
            Format::append(
                Format::append(text(head), name_repr_prec(p.clone(), &Nat::small(1024))),
                text(" "),
            ),
            arg,
        );
        repr_add_app_paren(f, prec)
    };
    match n.view() {
        NameView::Num { pre, i } => app("Lean.Name.mkNum ", pre, Format::text(nat_to_string(i))),
        NameView::Str { pre, str } => {
            if name_has_num(pre) {
                app(
                    "Lean.Name.mkStr ",
                    pre,
                    Format::text(string_quote(str.clone())),
                )
            } else {
                Format::append(text("`"), Format::text(name_to_string(n.clone(), true)))
            }
        }
        _ => text("Lean.Name.anonymous"),
    }
}

/// `Lean.mkFreshId`: the generator's current name, the generator advanced
/// (`let ngen ← getNGen; setNGen ngen.next; pure ngen.curr`).
#[lean_obj::lean_export("Lean.mkFreshId", erased = [0], red_arg(x1, x2))]
pub fn mk_fresh_id(
    inst: Monad<lean_obj::Obj>,
    inst_gen: MonadNameGenerator<lean_obj::Obj>,
) -> lean_obj::Obj {
    let get = inst_gen.get_n_gen().clone();
    let caps = vec![inst.clone().into_obj(), inst_gen.into_obj()];
    let k = Closure::from_fn_with(caps, 1, |c, mut args| {
        let ngen = NameGenerator::from_obj(args.remove(0));
        let r = name_generator_curr(ngen.clone());
        let set = MonadNameGenerator::<lean_obj::Obj>::cast_ref(&c[1]).set_n_gen();
        let x = Closure::cast_ref(set).apply1(name_generator_next(ngen).into_obj());
        let then = Closure::from_fn_with(vec![c[0].clone(), r.into_obj()], 1, |c, _| {
            monad_pure(Monad::cast_ref(&c[0]), c[1].clone())
        });
        monad_bind(Monad::cast_ref(&c[0]), x, then)
    });
    monad_bind(&inst, get, k)
}

// ----- Macro expansion and precedence evaluation (`MacroM`, explicit context and state) -----

pub(crate) type MacroResult<T> = EStateResult<MacroException, MacroState, T>;

static BY_TACTIC: LeanLazy<Name> =
    LeanLazy::new(|| lean_name(&["Lean", "Parser", "Term", "byTactic"]));

/// `expandMacros`' default predicate: every kind but `Lean.Parser.Term.byTactic`.
pub(crate) fn not_by_tactic(k: &Name) -> bool {
    k != BY_TACTIC.get()
}

/// The context with another reference.
fn ctx_with_ref(ctx: &MacroContext, r: Syntax) -> MacroContext {
    MacroContext::mk(
        ctx.methods().clone(),
        ctx.quot_context().clone(),
        ctx.curr_macro_scope().clone(),
        ctx.curr_rec_depth().clone(),
        ctx.max_rec_depth().clone(),
        r,
    )
}

/// `Macro.withIncRecDepth ref`'s check and context: the error at `ref` past the maximum depth.
fn inc_rec_depth(ctx: &MacroContext, r: &Syntax) -> Result<MacroContext, MacroException> {
    if ctx.curr_rec_depth() == ctx.max_rec_depth() {
        return Err(MacroException::error(
            r.clone(),
            max_rec_depth_error_message(),
        ));
    }
    let depth = ctx.curr_rec_depth().add(&Nat::small(1));
    Ok(ctx.clone().with_curr_rec_depth(depth))
}

/// `expandMacros stx p`: `stx` with every macro it holds expanded, the nodes whose kind `p`
/// rejects left as they are (the nested calls use the default predicate, as Lean's do).
pub(crate) fn expand_macros_with(
    stx: Syntax,
    p: &dyn Fn(&Name) -> bool,
    ctx: &MacroContext,
    s: MacroState,
) -> MacroResult<Syntax> {
    let SyntaxView::Node { info, kind, args } = stx.view() else {
        return MacroResult::ok(stx, s);
    };
    if !p(kind) {
        return MacroResult::ok(stx.clone(), s);
    }
    let (info, kind, args) = (info.clone(), kind.clone(), args.clone());
    // `withRef stx`
    let ctx = ctx_with_ref(ctx, replace_ref(&stx, ctx.r#ref()));
    let r = macro_expand_macro_q(stx.clone(), &ctx, s);
    let (expanded, s) = match r.view() {
        ResultView::Ok { a0, a1 } => (a0.get().cloned(), a1.clone()),
        _ => return r_cast(r),
    };
    if let Some(new) = expanded {
        return expand_macros_with(new, &not_by_tactic, &ctx, s);
    }
    let ctx = match inc_rec_depth(&ctx, &stx) {
        Ok(c) => c,
        Err(e) => return MacroResult::error(e, s),
    };
    let mut s = s;
    let mut out = Vec::with_capacity(args.len());
    for a in args.iter() {
        let r = expand_macros_with(a.clone(), &not_by_tactic, &ctx, s);
        match r.view() {
            ResultView::Ok { a0, a1 } => {
                out.push(a0.clone());
                s = a1.clone();
            }
            _ => return r,
        }
    }
    MacroResult::ok(Syntax::node(info, kind, LArray::from_vec(out)), s)
}

/// A `MacroM` error result at another value type.
fn r_cast<A: Value, B: Value>(r: MacroResult<A>) -> MacroResult<B> {
    MacroResult::from_obj(r.into_obj())
}

/// `Lean.expandMacros stx p`.
#[lean_obj::lean_export("Lean.expandMacros")]
pub fn expand_macros(
    stx: Syntax,
    p: lean_obj::Obj,
    ctx: MacroContext,
    s: MacroState,
) -> MacroResult<Syntax> {
    let pred = |k: &Name| Closure::cast_ref(&p).apply1(k.clone().into_obj()).unbox() == Some(1);
    expand_macros_with(stx, &pred, &ctx, s)
}

/// `evalPrec`/`evalPrio`: the numeral the expanded syntax is, else `msg` at it.
fn eval_num(stx: Syntax, msg: &str, ctx: &MacroContext, s: MacroState) -> MacroResult<Nat> {
    let ctx = match inc_rec_depth(ctx, &stx) {
        Ok(c) => c,
        Err(e) => return MacroResult::error(e, s),
    };
    let r = expand_macros_with(stx, &not_by_tactic, &ctx, s);
    let (stx, s) = match r.view() {
        ResultView::Ok { a0, a1 } => (a0.clone(), a1.clone()),
        _ => return r_cast(r),
    };
    if syntax_is_of_kind(stx.clone(), &num_lit_kind()) {
        return MacroResult::ok(syntax_to_nat(&stx), s);
    }
    // `Macro.throwErrorAt stx msg`
    let r = replace_ref(&stx, ctx.r#ref());
    MacroResult::error(MacroException::error(r, LString::new(msg)), s)
}

/// `Lean.evalPrec stx`.
#[lean_obj::lean_export("Lean.evalPrec", boxed)]
pub fn eval_prec(stx: Syntax, ctx: &MacroContext, s: MacroState) -> MacroResult<Nat> {
    eval_num(stx, "unexpected precedence", ctx, s)
}

/// `Lean.evalPrio stx`.
#[lean_obj::lean_export("Lean.evalPrio", boxed)]
pub fn eval_prio(stx: Syntax, ctx: &MacroContext, s: MacroState) -> MacroResult<Nat> {
    eval_num(stx, "unexpected priority", ctx, s)
}

// ----- Tactic configurations -----

static OPT_CONFIG: LeanLazy<Name> =
    LeanLazy::new(|| lean_name(&["Lean", "Parser", "Tactic", "optConfig"]));
static CONFIG: LeanLazy<Name> =
    LeanLazy::new(|| lean_name(&["Lean", "Parser", "Tactic", "config"]));

/// `Lean.Parser.Tactic.getConfigItems c`: the items of an `optConfig` (its first argument's
/// arguments), a `config` as its own item, the items of each argument of a null node; nothing
/// else (the quotation patterns compile to these kind checks).
fn get_config_items(c: &Syntax, out: &mut Vec<Syntax>) {
    if syntax_is_of_kind(c.clone(), &null_kind()) {
        for a in syntax_get_args(c).iter() {
            get_config_items(a, out);
        }
    } else if syntax_is_of_kind(c.clone(), OPT_CONFIG.get()) {
        let items = syntax_get_arg(c, &Nat::small(0));
        out.extend(syntax_get_args(&items).iter().cloned());
    } else if syntax_is_of_kind(c.clone(), CONFIG.get()) {
        out.push(c.clone());
    }
}

/// `Lean.Parser.Tactic.appendConfig cfg cfg'`: an `optConfig` of both configurations' items.
#[lean_obj::lean_export("Lean.Parser.Tactic.appendConfig")]
pub fn tactic_append_config(cfg: Syntax, cfg2: Syntax) -> TSyntax {
    let mut items = Vec::new();
    get_config_items(&cfg, &mut items);
    get_config_items(&cfg2, &mut items);
    // `mkOptConfig`: `Syntax.node1 .none ``optConfig (mkNullNode items)`
    TSyntax::mk(Syntax::node(
        SourceInfo::none(),
        OPT_CONFIG.get().clone(),
        LArray::from_vec(vec![mk_null_node(LArray::from_vec(items))]),
    ))
}

// ----- Compiled lambdas of Init.Meta.Defs' instances (untyped, as compiled lambdas are) -----

static QUOTED_NAME: LeanLazy<Name> =
    LeanLazy::new(|| lean_name(&["Lean", "Parser", "Term", "quotedName"]));
static DECL_ID: LeanLazy<Name> =
    LeanLazy::new(|| lean_name(&["Lean", "Parser", "Command", "declId"]));
static BOOL_FALSE: LeanLazy<Name> = LeanLazy::new(|| lean_name(&["Bool", "false"]));
static BOOL_TRUE: LeanLazy<Name> = LeanLazy::new(|| lean_name(&["Bool", "true"]));
static TO_RAW_SUBSTRING: LeanLazy<Name> =
    LeanLazy::new(|| lean_name(&["String", "toRawSubstring'"]));

/// `instQuoteNameMkStr1`'s `quote n` (`_lam_0`): the name literal `` `a.b `` when the name prints
/// with escapes (`getEscapedNameParts?`), in a `quotedName` node, else `quoteNameMk n`.
#[lean_obj::lean_export("Lean.instQuoteNameMkStr1._lam_0")]
pub fn inst_quote_name_lam(n: lean_obj::Obj) -> lean_obj::Obj {
    let n = Name::from_obj(n);
    match get_escaped_name_parts_q(List::nil(), n.clone()).get() {
        None => quote_name_mk(n).into_obj(),
        Some(parts) => {
            let parts: Vec<&str> = parts.iter().map(|p| p.as_str()).collect();
            let lit = syntax_mk_name_lit(
                LString::new(&format!("`{}", parts.join("."))),
                SourceInfo::none(),
            );
            Syntax::node(
                SourceInfo::none(),
                QUOTED_NAME.get().clone(),
                LArray::from_vec(vec![lit.raw().clone()]),
            )
            .into_obj()
        }
    }
}

/// `instQuoteNatNumLitKind`'s `quote n` (`_lam_0`): `Syntax.mkNumLit (Nat.reprFast n)`.
#[lean_obj::lean_export("Lean.instQuoteNatNumLitKind._lam_0", boxed)]
pub fn inst_quote_nat_lam(n: &lean_obj::Obj) -> lean_obj::Obj {
    let digits = crate::core_data::init::data::repr::nat_repr_fast(Nat::cast_ref(n));
    syntax_mk_num_lit(digits, SourceInfo::none()).into_obj()
}

/// `instQuoteCharCharLitKind`'s `quote c` (`_lam_0`): `Syntax.mkCharLit c`.
#[lean_obj::lean_export("Lean.instQuoteCharCharLitKind._lam_0", boxed)]
pub fn inst_quote_char_lam(c: u32) -> lean_obj::Obj {
    let c = char::from_u32(c).unwrap_or('\u{0}');
    syntax_mk_char_lit(c, SourceInfo::none()).into_obj()
}

/// `instQuoteBoolMkStr1`'s `quote b` (`_lam_0`): the identifier `Bool.false` or `Bool.true`.
#[lean_obj::lean_export("Lean.instQuoteBoolMkStr1._lam_0", boxed)]
pub fn inst_quote_bool_lam(b: u8) -> lean_obj::Obj {
    let c = if b != 0 {
        BOOL_TRUE.get()
    } else {
        BOOL_FALSE.get()
    };
    mk_c_ident(c.clone()).into_obj()
}

/// `instQuoteRawMkStr1`'s `quote s` (`_lam_0`): `String.toRawSubstring' "<s>"`.
#[lean_obj::lean_export("Lean.instQuoteRawMkStr1._lam_0")]
pub fn inst_quote_raw_lam(ss: lean_obj::Obj) -> lean_obj::Obj {
    let ss = SubstringRaw::from_obj(ss);
    let bytes = ss.str().as_bytes();
    let b = (ss.start_pos().byte_idx().to_small().unwrap_or(0)).min(bytes.len());
    let e = (ss.stop_pos().byte_idx().to_small().unwrap_or(0)).clamp(b, bytes.len());
    let s = LString::new(&String::from_utf8_lossy(&bytes[b..e]));
    let lit = syntax_mk_str_lit(s, SourceInfo::none());
    let args = LArray::from_vec(vec![lit.raw().clone()]);
    syntax_mk_c_app(TO_RAW_SUBSTRING.get().clone(), args.into_obj()).into_obj()
}

/// `TSyntax.instCoeConsSyntaxNodeKindNil`'s `coe` (`_lam_0`): the syntax itself.
#[lean_obj::lean_export("Lean.TSyntax.instCoeConsSyntaxNodeKindNil._redArg._lam_0", boxed)]
pub fn tsyntax_coe_lam(x: &lean_obj::Obj) -> lean_obj::Obj {
    x.clone()
}

/// `Syntax.instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil`'s `coe id` (`_lam_0`): the
/// `declId` node of the identifier without universe parameters.
#[lean_obj::lean_export("Lean.Syntax.instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil._lam_0")]
pub fn ident_to_decl_id_lam(id: lean_obj::Obj) -> lean_obj::Obj {
    let args = vec![
        Syntax::from_obj(id),
        mk_null_node(LArray::from_vec(Vec::new())),
    ];
    Syntax::node(
        SourceInfo::none(),
        DECL_ID.get().clone(),
        LArray::from_vec(args),
    )
    .into_obj()
}

/// `Lean.evalOptPrio p`: `evalPrio p`, or the default priority 1000 without one.
#[lean_obj::lean_export("Lean.evalOptPrio", boxed)]
pub fn eval_opt_prio(p: LOption<TSyntax>, ctx: &MacroContext, s: MacroState) -> MacroResult<Nat> {
    match p.get() {
        None => MacroResult::ok(Nat::small(1000), s),
        Some(stx) => eval_prio(stx.raw().clone(), ctx, s),
    }
}

// ----- Public forms of the literal decoders' and info setters' helpers -----

/// A byte position of a `String.Pos.Raw` (positions past `usize` are past every string).
fn pos_idx(p: &PosRaw) -> usize {
    p.byte_idx().to_small().unwrap_or(usize::MAX)
}

/// `Lean.Syntax.decodeQuotedChar s i`: the escape sequence at `i` (after the backslash) and the
/// position after it.
#[lean_obj::lean_export("Lean.Syntax.decodeQuotedChar", boxed)]
pub fn syntax_decode_quoted_char(
    s: &LString,
    i: &PosRaw,
) -> LOption<lean_types::Prod<lean_types::Boxed<u32>, PosRaw>> {
    match decode_quoted_char(s, pos_idx(i)) {
        Some((c, j)) => LOption::some(lean_types::Prod::new(
            lean_types::Boxed::new(c as u32),
            PosRaw::mk(Nat::small(j)),
        )),
        None => LOption::none(),
    }
}

/// `Lean.Syntax.decodeStringGap s i`: the position after a string gap at `i`.
#[lean_obj::lean_export("Lean.Syntax.decodeStringGap", boxed)]
pub fn syntax_decode_string_gap(s: LString, i: &PosRaw) -> LOption<PosRaw> {
    match decode_string_gap(&s, pos_idx(i)) {
        Some(j) => LOption::some(PosRaw::mk(Nat::small(j))),
        None => LOption::none(),
    }
}

/// `Lean.Syntax.decodeStrLitAux s i acc`: the rest of a string literal from `i`, after `acc`.
#[lean_obj::lean_export("Lean.Syntax.decodeStrLitAux")]
pub fn syntax_decode_str_lit_aux(s: LString, i: PosRaw, acc: LString) -> LOption<LString> {
    match decode_str_lit_aux(&s, pos_idx(&i), acc) {
        Some(r) => LOption::some(r),
        None => LOption::none(),
    }
}

/// `Lean.Syntax.decodeCharLit s`: the character of a character literal's source.
#[lean_obj::lean_export("Lean.Syntax.decodeCharLit", boxed)]
pub fn syntax_decode_char_lit(s: &LString) -> LOption<lean_types::Boxed<u32>> {
    match decode_char_lit(s) {
        Some(c) => LOption::some(lean_types::Boxed::new(c as u32)),
        None => LOption::none(),
    }
}

/// `Lean.Syntax.setHeadInfoAux info stx`: `stx` with its first token's info replaced, if any.
#[lean_obj::lean_export("Lean.Syntax.setHeadInfoAux")]
pub fn syntax_set_head_info_aux(info: SourceInfo, stx: Syntax) -> LOption<Syntax> {
    match set_head_info_aux(&info, &stx) {
        Some(s) => LOption::some(s),
        None => LOption::none(),
    }
}

/// `Lean.Syntax.setTailInfoAux info stx`: `stx` with its last token's info replaced, if any.
#[lean_obj::lean_export("Lean.Syntax.setTailInfoAux")]
pub fn syntax_set_tail_info_aux(info: SourceInfo, stx: Syntax) -> LOption<Syntax> {
    match set_tail_info_aux(&info, &stx) {
        Some(s) => LOption::some(s),
        None => LOption::none(),
    }
}

/// A position's byte index (an unrepresentable one is past every string's end).
fn byte_idx(p: &PosRaw) -> usize {
    p.byte_idx().to_u64().map_or(usize::MAX, |i| i as usize)
}

/// `decodeHexDigit s i` (private): the digit's value and the position after it.
#[lean_obj::lean_export("_private.Init.Meta.Defs.0.Lean.Syntax.decodeHexDigit", boxed)]
pub fn syntax_decode_hex_digit(s: &LString, i: &PosRaw) -> LOption<Prod<Nat, PosRaw>> {
    LOption::from_option(
        decode_hex_digit(s, byte_idx(i))
            .map(|(d, j)| Prod::new(Nat::from_u64(d), PosRaw::mk(Nat::small(j)))),
    )
}

/// `decodeHexLitAux s i val` (private).
#[lean_obj::lean_export("_private.Init.Meta.Defs.0.Lean.Syntax.decodeHexLitAux", boxed)]
pub fn syntax_decode_hex_lit_aux(s: &LString, i: PosRaw, val: Nat) -> LOption<Nat> {
    LOption::from_option(decode_hex_lit_aux(s, byte_idx(&i), val))
}

/// `decodeDecimalLitAux s i val` (private).
#[lean_obj::lean_export("_private.Init.Meta.Defs.0.Lean.Syntax.decodeDecimalLitAux")]
pub fn syntax_decode_decimal_lit_aux(s: LString, i: PosRaw, val: Nat) -> LOption<Nat> {
    LOption::from_option(decode_decimal_lit_aux(&s, byte_idx(&i), val))
}

/// `isNatLitAux litKind stx` (private).
#[lean_obj::lean_export("_private.Init.Meta.Defs.0.Lean.Syntax.isNatLitAux", boxed)]
pub fn syntax_is_nat_lit_aux(lit_kind: &Name, stx: &Syntax) -> LOption<Nat> {
    LOption::from_option(is_nat_lit_aux(lit_kind, stx))
}

/// `splitNameLitAux ss acc` (private): `acc` (the components so far, last first) with the rest of
/// the name literal's components on top, or `[]` when it is not one.
#[lean_obj::lean_export("_private.Init.Meta.Defs.0.Lean.Syntax.splitNameLitAux")]
pub fn syntax_split_name_lit_aux(ss: SubstringRaw, acc: List<SubstringRaw>) -> List<SubstringRaw> {
    let mut before: Vec<Sub> = acc.iter().map(Sub::of).collect();
    before.reverse();
    let parts = split_name_lit_aux(Sub::of(&ss), before);
    List::from_vec(parts.iter().rev().map(Sub::raw).collect())
}

// Init.Meta.Defs keeps its own copy of the name printer (`Name.Internal.Meta.*`, used before
// Init.Data.ToString.Name is imported): the same functions, under its names.

/// `needsNoEscapeAsciiRest s i` (Init.Meta.Defs' private copy).
#[lean_obj::lean_export("_private.Init.Meta.Defs.0.Lean.Name.needsNoEscapeAsciiRest", boxed)]
pub fn meta_name_needs_no_escape_ascii_rest(s: &LString, i: Nat) -> bool {
    crate::core_data::init::data::to_string::name::name_needs_no_escape_ascii_rest(s, i)
}

/// `Name.Internal.Meta.toStringWithSep.maybeEscape`.
#[lean_obj::lean_export(
    "_private.Init.Meta.Defs.0.Lean.Name.Internal.Meta.toStringWithSep.maybeEscape",
    boxed
)]
pub fn meta_name_maybe_escape(escape: bool, s: LString, force: bool) -> LString {
    crate::core_data::init::data::to_string::name::name_maybe_escape(escape, s, force)
}

/// `Name.Internal.Meta.toStringWithToken.maybePseudoSyntax`.
#[lean_obj::lean_export(
    "_private.Init.Meta.Defs.0.Lean.Name.Internal.Meta.toStringWithToken.maybePseudoSyntax",
    boxed
)]
pub fn meta_name_maybe_pseudo_syntax(n: &Name) -> bool {
    crate::core_data::init::data::to_string::name::name_maybe_pseudo_syntax(n)
}

/// `Name.Internal.Meta.toStringWithToken` specialized for `Name.Internal.Meta.toString` (untyped).
#[lean_obj::lean_export(
    "_private.Init.Meta.Defs.0.Lean.Name.Internal.Meta.toStringWithToken._at_._private.Init.Meta.Defs.0.Lean.Name.Internal.Meta.toString.spec_0",
    boxed
)]
pub fn meta_name_to_string_with_token_no_tokens(n: lean_obj::Obj, escape: u8) -> lean_obj::Obj {
    crate::core_data::init::data::to_string::name::name_to_string_with_token_no_tokens(n, escape)
}

/// `Name.Internal.Meta.toStringWithSep` specialized for `Name.Internal.Meta.toString` (untyped).
#[lean_obj::lean_export(
    "_private.Init.Meta.Defs.0.Lean.Name.Internal.Meta.toStringWithSep._at_._private.Init.Meta.Defs.0.Lean.Name.Internal.Meta.toStringWithToken._at_._private.Init.Meta.Defs.0.Lean.Name.Internal.Meta.toString.spec_0.spec_0",
    boxed
)]
pub fn meta_name_to_string_with_sep_no_tokens(
    sep: &lean_obj::Obj,
    escape: u8,
    n: lean_obj::Obj,
) -> lean_obj::Obj {
    crate::core_data::init::data::to_string::name::to_string_with_sep_no_tokens(sep, escape, n)
}

/// `Lean.Syntax.SepArray.getElems sa`: the elements, every other entry of `elemsAndSeps` from the
/// first (`Array.getSepElems`).
#[lean_obj::lean_export("Lean.Syntax.SepArray.getElems", boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn sep_array_get_elems(_sep: &LString, sa: &SepArray) -> LArray<Syntax> {
    let all = LArray::<Syntax>::cast_ref(sa.elems_and_seps().as_obj());
    LArray::from_vec(all.as_slice().iter().step_by(2).cloned().collect())
}

/// `Substring.Raw.toName s`: a name literal's name, `anonymous` when it is not one.
#[lean_obj::lean_export("Substring.Raw.toName")]
pub fn substring_raw_to_name(s: SubstringRaw) -> Name {
    substring_to_name(Sub::of(&s))
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_types::init::prelude::SourceInfo;

    /// spec 036 FR5: `Lean.TSyntax.getDocString` reads `.node _ commentBody #[.atom _ text, _]`
    /// from v4.36 and `Syntax.atom _ (text ++ "-/")` on <= v4.35, returning `""` on the other
    /// version's node shape.
    #[test]
    fn tsyntax_get_doc_string_matches_target_version() {
        let none_info = SourceInfo::none();
        let doc_kind = lean_name(&["Lean", "Parser", "Command", "docComment"]);
        let lead = Syntax::atom(none_info.clone(), LString::new("/--"));

        // v4.36+ shape: #[atom "/--", node commentBody #[atom "hello ", atom "-/"]]
        let body_436 = Syntax::node(
            none_info.clone(),
            COMMENT_BODY_KIND.get().clone(),
            LArray::from_vec(vec![
                Syntax::atom(none_info.clone(), LString::new("hello ")),
                Syntax::atom(none_info.clone(), LString::new("-/")),
            ]),
        );
        let stx_436 = TSyntax::mk(Syntax::node(
            none_info.clone(),
            doc_kind.clone(),
            LArray::from_vec(vec![lead.clone(), body_436]),
        ));

        // <= v4.35 shape: #[atom "/--", atom "hello -/"]
        let body_435 = Syntax::atom(none_info.clone(), LString::new("hello -/"));
        let stx_435 = TSyntax::mk(Syntax::node(
            none_info,
            doc_kind,
            LArray::from_vec(vec![lead, body_435]),
        ));

        {
            assert_eq!(tsyntax_get_doc_string(&stx_436).as_str(), "hello ");
            assert_eq!(tsyntax_get_doc_string(&stx_435).as_str(), "");
        };
    }
}

/// `instance [Quote α k] [CoeHTCT (TSyntax k) (TSyntax [k'])] : Quote α k'`: `⟨fun a => quote a⟩`,
/// the quotation coerced (`coe (quote a)`; a `Quote` is its `quote`, a `CoeHTCT` its `coe`).
#[lean_obj::lean_export("Lean.instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil", erased = [0], boxed, red_arg(x3, x4))]
pub fn inst_quote_of_coe_htct(
    _k: &Name,
    _k2: &Name,
    quote: lean_types::init::meta::defs::Quote<lean_obj::Obj>,
    coe: lean_types::init::coe::CoeHTCT<TSyntax, TSyntax>,
) -> lean_types::init::meta::defs::Quote<lean_obj::Obj> {
    let f = Closure::from_fn_with(vec![quote.into_obj(), coe.into_obj()], 1, |c, mut a| {
        let q = Closure::cast_ref(&c[0]).apply1(a.pop().expect("a"));
        Closure::cast_ref(&c[1]).apply1(q)
    });
    lean_types::init::meta::defs::Quote::from_obj(f.into_obj())
}

/// `Lean.TSyntax.instCoeIdentTerm`'s coercion (`_lam_0`): the identifier itself.
#[lean_obj::lean_export("Lean.TSyntax.instCoeIdentTerm._lam_0", boxed)]
pub fn tsyntax_inst_coe_ident_term_lam(s: &lean_obj::Obj) -> lean_obj::Obj {
    s.clone()
}

/// `Lean.instQuoteStringStrLitKind`'s `quote s` (`_lam_0`): `Syntax.mkStrLit s`.
#[lean_obj::lean_export("Lean.instQuoteStringStrLitKind._lam_0")]
pub fn inst_quote_string_lam(val: lean_obj::Obj) -> lean_obj::Obj {
    syntax_mk_str_lit(LString::from_obj(val), SourceInfo::none()).into_obj()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, obj, s};
    lean_obj::import! {
        fn f_l_nat_reprfast(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Nat_reprFast";
        fn f_lean_string_append(a0: lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "lean_string_append";
        fn f_lean_version_get_is_release(a0: lean_obj::Obj) -> u8 = "lean_version_get_is_release";
        fn f_lean_version_get_major(a0: lean_obj::Obj) -> lean_obj::Obj = "lean_version_get_major";
        fn f_lean_version_get_minor(a0: lean_obj::Obj) -> lean_obj::Obj = "lean_version_get_minor";
        fn f_lean_version_get_patch(a0: lean_obj::Obj) -> lean_obj::Obj = "lean_version_get_patch";
        fn f_lean_version_get_special_desc(a0: lean_obj::Obj) -> lean_obj::Obj = "lean_version_get_special_desc";
        pap fn p_l_id_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_id___boxed" / 2;
        pap fn p_l_lean_instquoteboolmkstr1_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instQuoteBoolMkStr1___lam__0___boxed" / 1;
        pap fn p_l_lean_instquotecharcharlitkind_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instQuoteCharCharLitKind___lam__0___boxed" / 1;
        pap fn p_l_lean_instquotenamemkstr1_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_instQuoteNameMkStr1___lam__0" / 1;
        pap fn p_l_lean_instquotenatnumlitkind_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_instQuoteNatNumLitKind___lam__0___boxed" / 1;
        pap fn p_l_lean_instquoterawmkstr1_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_instQuoteRawMkStr1___lam__0" / 1;
        pap fn p_l_lean_instquotestringstrlitkind_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_instQuoteStringStrLitKind___lam__0" / 1;
        pap fn p_l_lean_name_reprprec_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Name_reprPrec___boxed" / 2;
        pap fn p_l_lean_syntax_instcoeidenttsyntaxconssyntaxnodekindmkstr4nil_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_Syntax_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil___lam__0" / 1;
        pap fn p_l_lean_syntax_structeq_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Syntax_structEq___boxed" / 2;
        pap fn p_l_lean_tsyntax_instcoeconssyntaxnodekindnil_redarg_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___lam__0___boxed" / 1;
        pap fn p_l_lean_tsyntax_instcoeidentterm_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_TSyntax_instCoeIdentTerm___lam__0___boxed" / 1;
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
    }
    /// `Lean.idBeginEscape`
    #[lean_obj::lean_export("Lean.idBeginEscape", module = "Init.Meta.Defs")]
    pub fn c_l_lean_idbeginescape() -> u32 {
        171u32
    }
    /// `Lean.idEndEscape`
    #[lean_obj::lean_export("Lean.idEndEscape", module = "Init.Meta.Defs")]
    pub fn c_l_lean_idendescape() -> u32 {
        187u32
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instQuoteBoolMkStr1", module = "Init.Meta.Defs")] pub c_l_lean_instquoteboolmkstr1 "Lean.instQuoteBoolMkStr1" = { obj(p_l_lean_instquoteboolmkstr1_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instQuoteCharCharLitKind", module = "Init.Meta.Defs")] pub c_l_lean_instquotecharcharlitkind "Lean.instQuoteCharCharLitKind" = { obj(p_l_lean_instquotecharcharlitkind_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instQuoteNameMkStr1", module = "Init.Meta.Defs")] pub c_l_lean_instquotenamemkstr1 "Lean.instQuoteNameMkStr1" = { obj(p_l_lean_instquotenamemkstr1_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instQuoteNatNumLitKind", module = "Init.Meta.Defs")] pub c_l_lean_instquotenatnumlitkind "Lean.instQuoteNatNumLitKind" = { obj(p_l_lean_instquotenatnumlitkind_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instQuoteRawMkStr1", module = "Init.Meta.Defs")] pub c_l_lean_instquoterawmkstr1 "Lean.instQuoteRawMkStr1" = { obj(p_l_lean_instquoterawmkstr1_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instQuoteStringStrLitKind", module = "Init.Meta.Defs")] pub c_l_lean_instquotestringstrlitkind "Lean.instQuoteStringStrLitKind" = { obj(p_l_lean_instquotestringstrlitkind_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instQuoteTermMkStr1", module = "Init.Meta.Defs")] pub c_l_lean_instquotetermmkstr1 "Lean.instQuoteTermMkStr1" = { obj(p_l_id_boxed_1(boxed(0))) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Name.instRepr", module = "Init.Meta.Defs")] pub c_l_lean_name_instrepr "Lean.Name.instRepr" = { obj(p_l_lean_name_reprprec_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.origin", module = "Init.Meta.Defs")] pub c_l_lean_origin "Lean.origin" = { c_l_lean_origin_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_origin_closed_0 "Lean.origin._closed_0" = { s("leanprover/lean4") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Syntax.decodeQuotedChar._boxed_const_1", module = "Init.Meta.Defs")] pub c_l_lean_syntax_decodequotedchar_boxed_const_1 "Lean.Syntax.decodeQuotedChar._boxed_const_1" = { let x_1 = 9u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Syntax.decodeQuotedChar._boxed_const_2", module = "Init.Meta.Defs")] pub c_l_lean_syntax_decodequotedchar_boxed_const_2 "Lean.Syntax.decodeQuotedChar._boxed_const_2" = { let x_1 = 10u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Syntax.decodeQuotedChar._boxed_const_3", module = "Init.Meta.Defs")] pub c_l_lean_syntax_decodequotedchar_boxed_const_3 "Lean.Syntax.decodeQuotedChar._boxed_const_3" = { let x_1 = 13u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Syntax.decodeQuotedChar._boxed_const_4", module = "Init.Meta.Defs")] pub c_l_lean_syntax_decodequotedchar_boxed_const_4 "Lean.Syntax.decodeQuotedChar._boxed_const_4" = { let x_1 = 39u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Syntax.decodeQuotedChar._boxed_const_5", module = "Init.Meta.Defs")] pub c_l_lean_syntax_decodequotedchar_boxed_const_5 "Lean.Syntax.decodeQuotedChar._boxed_const_5" = { let x_1 = 34u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Syntax.decodeQuotedChar._boxed_const_6", module = "Init.Meta.Defs")] pub c_l_lean_syntax_decodequotedchar_boxed_const_6 "Lean.Syntax.decodeQuotedChar._boxed_const_6" = { let x_1 = 92u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Syntax.instBEq", module = "Init.Meta.Defs")] pub c_l_lean_syntax_instbeq "Lean.Syntax.instBEq" = { obj(p_l_lean_syntax_structeq_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Syntax.instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil", module = "Init.Meta.Defs")] pub c_l_lean_syntax_instcoeidenttsyntaxconssyntaxnodekindmkstr4nil "Lean.Syntax.instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil" = {
        obj(p_l_lean_syntax_instcoeidenttsyntaxconssyntaxnodekindmkstr4nil_lam_0_0())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Syntax.instCoeTermTSyntaxConsSyntaxNodeKindMkStr4Nil", module = "Init.Meta.Defs")] pub c_l_lean_syntax_instcoetermtsyntaxconssyntaxnodekindmkstr4nil "Lean.Syntax.instCoeTermTSyntaxConsSyntaxNodeKindMkStr4Nil" = {
        obj(p_l_lean_tsyntax_instcoeconssyntaxnodekindnil_redarg_lam_0_boxed_0())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.toolchain", module = "Init.Meta.Defs")] pub c_l_lean_toolchain "Lean.toolchain" = {
        let x_1 = c_l_lean_versionstring_closed_0();
        let x_2 = c_l_lean_versionstring_closed_1();
        match x_2 {
        0 => {
        let x_3 = c_l_lean_version_isrelease();
        match x_3 {
        0 => {
        c_l_lean_toolchain_closed_2()
        }
        1 => {
        c_l_lean_toolchain_closed_7()
        }
        _ => unreachable!("a case with no alternative for its value"),
        }
        }
        1 => {
        let x_6 = c_l_lean_version_isrelease();
        match x_6 {
        0 => {
        x_1
        }
        1 => {
        c_l_lean_toolchain_closed_5()
        }
        _ => unreachable!("a case with no alternative for its value"),
        }
        }
        _ => unreachable!("a case with no alternative for its value"),
        }
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_toolchain_closed_2 "Lean.toolchain._closed_2" = {
        let x_1 = c_l_lean_version_specialdesc();
        let v5227_x_1 = s(":");
        let v5227_x_2 = c_l_lean_origin_closed_0();
        let x_2 = f_lean_string_append(v5227_x_2.clone(), &v5227_x_1);
        f_lean_string_append(x_2.clone(), &x_1)
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_toolchain_closed_5 "Lean.toolchain._closed_5" = {
        let x_1 = c_l_lean_versionstringcore();
        let v5229_x_1 = s(":v");
        let v5229_x_2 = c_l_lean_origin_closed_0();
        let x_2 = f_lean_string_append(v5229_x_2.clone(), &v5229_x_1);
        f_lean_string_append(x_2.clone(), &x_1)
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_toolchain_closed_7 "Lean.toolchain._closed_7" = {
        let x_1 = c_l_lean_version_specialdesc();
        let v5230_x_1 = s("-");
        let v5230_x_2 = c_l_lean_toolchain_closed_5();
        let x_2 = f_lean_string_append(v5230_x_2.clone(), &v5230_x_1);
        f_lean_string_append(x_2.clone(), &x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.TSyntax.instCoeCharLitTerm", module = "Init.Meta.Defs")] pub c_l_lean_tsyntax_instcoecharlitterm "Lean.TSyntax.instCoeCharLitTerm" = { c_l_lean_tsyntax_instcoeidentterm_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.TSyntax.instCoeIdentLevel", module = "Init.Meta.Defs")] pub c_l_lean_tsyntax_instcoeidentlevel "Lean.TSyntax.instCoeIdentLevel" = { c_l_lean_tsyntax_instcoeidentterm_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.TSyntax.instCoeIdentTerm", module = "Init.Meta.Defs")] pub c_l_lean_tsyntax_instcoeidentterm "Lean.TSyntax.instCoeIdentTerm" = { c_l_lean_tsyntax_instcoeidentterm_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_tsyntax_instcoeidentterm_closed_0 "Lean.TSyntax.instCoeIdentTerm._closed_0" = { obj(p_l_lean_tsyntax_instcoeidentterm_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.TSyntax.instCoeNameLitTerm", module = "Init.Meta.Defs")] pub c_l_lean_tsyntax_instcoenamelitterm "Lean.TSyntax.instCoeNameLitTerm" = { c_l_lean_tsyntax_instcoeidentterm_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.TSyntax.instCoeNumLitPrec", module = "Init.Meta.Defs")] pub c_l_lean_tsyntax_instcoenumlitprec "Lean.TSyntax.instCoeNumLitPrec" = { c_l_lean_tsyntax_instcoeidentterm_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.TSyntax.instCoeNumLitPrio", module = "Init.Meta.Defs")] pub c_l_lean_tsyntax_instcoenumlitprio "Lean.TSyntax.instCoeNumLitPrio" = { c_l_lean_tsyntax_instcoeidentterm_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.TSyntax.instCoeNumLitTerm", module = "Init.Meta.Defs")] pub c_l_lean_tsyntax_instcoenumlitterm "Lean.TSyntax.instCoeNumLitTerm" = { c_l_lean_tsyntax_instcoeidentterm_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.TSyntax.instCoeScientificLitTerm", module = "Init.Meta.Defs")] pub c_l_lean_tsyntax_instcoescientificlitterm "Lean.TSyntax.instCoeScientificLitTerm" = { c_l_lean_tsyntax_instcoeidentterm_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.TSyntax.instCoeStrLitTerm", module = "Init.Meta.Defs")] pub c_l_lean_tsyntax_instcoestrlitterm "Lean.TSyntax.instCoeStrLitTerm" = { c_l_lean_tsyntax_instcoeidentterm_closed_0() } }
    /// `Lean.version.isRelease`
    #[lean_obj::lean_export("Lean.version.isRelease", module = "Init.Meta.Defs")]
    pub fn c_l_lean_version_isrelease() -> u8 {
        let v5266_x_1 = lean_obj::Obj::boxed(0);
        f_lean_version_get_is_release(v5266_x_1.clone())
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.version.major", module = "Init.Meta.Defs")] pub c_l_lean_version_major "Lean.version.major" = { let v5267_x_1 = boxed(0); f_lean_version_get_major(v5267_x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.version.minor", module = "Init.Meta.Defs")] pub c_l_lean_version_minor "Lean.version.minor" = { let v5268_x_1 = boxed(0); f_lean_version_get_minor(v5268_x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.version.patch", module = "Init.Meta.Defs")] pub c_l_lean_version_patch "Lean.version.patch" = { let v5269_x_1 = boxed(0); f_lean_version_get_patch(v5269_x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.version.specialDesc", module = "Init.Meta.Defs")] pub c_l_lean_version_specialdesc "Lean.version.specialDesc" = { let v5270_x_1 = boxed(0); f_lean_version_get_special_desc(v5270_x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_versionstring_closed_0 "Lean.versionString._closed_0" = { s("") } }
    /// `Lean.versionString._closed_1`
    pub(crate) fn c_l_lean_versionstring_closed_1() -> u8 {
        let x_1 = c_l_lean_versionstring_closed_0();
        let x_2 = c_l_lean_version_specialdesc();
        (<lean_obj::LString as lean_obj::Value>::cast_ref(&x_2).as_str()
            == <lean_obj::LString as lean_obj::Value>::cast_ref(&x_1).as_str()) as u8
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.versionStringCore", module = "Init.Meta.Defs")] pub c_l_lean_versionstringcore "Lean.versionStringCore" = {
        let v5277_x_1 = c_l_lean_version_patch();
        let v5278_x_1 = f_l_nat_reprfast(&v5277_x_1);
        let v5276_x_1 = c_l_lean_versionstringcore_closed_1();
        let v5274_x_1 = c_l_lean_version_minor();
        let v5275_x_1 = f_l_nat_reprfast(&v5274_x_1);
        let v5273_x_1 = c_l_lean_versionstringcore_closed_1();
        let v5272_x_1 = c_l_lean_version_major();
        let v5273_x_2 = f_l_nat_reprfast(&v5272_x_1);
        let v5275_x_2 = f_lean_string_append(v5273_x_2.clone(), &v5273_x_1);
        let v5276_x_2 = f_lean_string_append(v5275_x_2.clone(), &v5275_x_1);
        let v5278_x_2 = f_lean_string_append(v5276_x_2.clone(), &v5276_x_1);
        f_lean_string_append(v5278_x_2.clone(), &v5278_x_1)
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_versionstringcore_closed_1 "Lean.versionStringCore._closed_1" = { s(".") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Init.Meta.Defs.0.Lean.Syntax.decodeInterpStrQuotedChar._boxed_const_1", module = "Init.Meta.Defs")] pub c_l_private_init_meta_defs_0_lean_syntax_decodeinterpstrquotedchar_boxed_const_1 "_private.Init.Meta.Defs.0.Lean.Syntax.decodeInterpStrQuotedChar._boxed_const_1" = {
        let x_1 = 123u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Init.Meta.Defs.0.Lean.Syntax.splitNameLitAux._closed_1._boxed_const_1", module = "Init.Meta.Defs")] pub c_l_private_init_meta_defs_0_lean_syntax_splitnamelitaux_closed_1_boxed_const_1 "_private.Init.Meta.Defs.0.Lean.Syntax.splitNameLitAux._closed_1._boxed_const_1" = {
        let x_1 = 48u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Init.Meta.Defs.0.Lean.Syntax.splitNameLitAux._closed_1._boxed_const_2", module = "Init.Meta.Defs")] pub c_l_private_init_meta_defs_0_lean_syntax_splitnamelitaux_closed_1_boxed_const_2 "_private.Init.Meta.Defs.0.Lean.Syntax.splitNameLitAux._closed_1._boxed_const_2" = {
        let x_1 = 57u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.TSyntax.instCoeByteStrLitTerm", module = "Init.Meta.Defs")] pub c_l_lean_tsyntax_instcoebytestrlitterm "Lean.TSyntax.instCoeByteStrLitTerm" = {
        let x_1 = c_l_lean_tsyntax_instcoeidentterm_closed_0();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.byteStrLitKind", module = "Init.Meta.Defs")] pub c_l_lean_bytestrlitkind "Lean.byteStrLitKind" = {
        let x_1 = c_l_lean_bytestrlitkind_closed_1();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_bytestrlitkind_closed_0 "Lean.byteStrLitKind._closed_0" = {
        let x_1 = s("byteStr");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_bytestrlitkind_closed_1 "Lean.byteStrLitKind._closed_1" = {
        let x_1 = c_l_lean_bytestrlitkind_closed_0();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "defs/derived.rs"]
pub mod derived;
