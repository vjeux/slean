//! Port of Lean v4.36.0's `src/Lean/Elab/DocString/Builtin/Parsing.lean` (Copyright Lean FRO,
//! LLC; Apache 2.0) on the safe API: the module's non-generic helpers. The parsing functions
//! themselves are monad-generic and stay compiled.

use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::{
    PosRaw, PosRawApi, SourceInfo, SourceInfoApi, SourceInfoView, Syntax, SyntaxApi, SyntaxView,
    TSyntax, TSyntaxApi,
};
use lean_types::lean::data::position::{FileMap, FileMapApi};
use lean_types::lean::doc_string::view::InlineViewView;

/// `parseQuotedStrLit.reposition text posOfStr str posInStr`: the position in the file of a
/// position in the string literal's contents.
pub fn parse_quoted_str_lit_reposition(
    text: &FileMap,
    pos_of_str: PosRaw,
    str: &LString,
    pos_in_str: PosRaw,
) -> PosRaw {
    let n = parse_quoted_str_lit_pos_index(str, pos_in_str);
    parse_quoted_str_lit_nextn(text.source(), n, pos_of_str)
}

/// `parseQuotedStrLit.repositionSyntax text posOfStr str stx`: the syntax's positions moved from
/// the literal's contents into the file (as synthetic ones).
pub fn parse_quoted_str_lit_reposition_syntax(
    text: &FileMap,
    pos_of_str: PosRaw,
    str: &LString,
    stx: Syntax,
) -> Syntax {
    match stx.view() {
        SyntaxView::Node { info, kind, args } => {
            let info =
                parse_quoted_str_lit_reposition_info(text, pos_of_str.clone(), str, info.clone());
            let args: Vec<Syntax> = args
                .iter()
                .map(|a| {
                    parse_quoted_str_lit_reposition_syntax(text, pos_of_str.clone(), str, a.clone())
                })
                .collect();
            Syntax::node(info, kind.clone(), LArray::from_vec(args))
        }
        SyntaxView::Ident {
            info,
            raw_val,
            val,
            preresolved,
        } => {
            let info = parse_quoted_str_lit_reposition_info(text, pos_of_str, str, info.clone());
            Syntax::ident(info, raw_val.clone(), val.clone(), preresolved.clone())
        }
        SyntaxView::Atom { info, val } => {
            let info = parse_quoted_str_lit_reposition_info(text, pos_of_str, str, info.clone());
            Syntax::atom(info, val.clone())
        }
        SyntaxView::Missing => Syntax::missing(),
        SyntaxView::_Phantom(..) => unreachable!(),
    }
}

/// `parseQuotedStrLit.repositionInfo text posOfStr str info`.
pub fn parse_quoted_str_lit_reposition_info(
    text: &FileMap,
    pos_of_str: PosRaw,
    str: &LString,
    info: SourceInfo,
) -> SourceInfo {
    match info.view() {
        SourceInfoView::Original { pos, end_pos, .. } => SourceInfo::synthetic(
            parse_quoted_str_lit_reposition(text, pos_of_str.clone(), str, pos.clone()),
            parse_quoted_str_lit_reposition(text, pos_of_str, str, end_pos.clone()),
            true,
        ),
        SourceInfoView::Synthetic {
            pos,
            end_pos,
            canonical,
        } => SourceInfo::synthetic(
            parse_quoted_str_lit_reposition(text, pos_of_str.clone(), str, pos.clone()),
            parse_quoted_str_lit_reposition(text, pos_of_str, str, end_pos.clone()),
            canonical,
        ),
        SourceInfoView::None => SourceInfo::none(),
        SourceInfoView::_Phantom(..) => unreachable!(),
    }
}

/// `parseQuotedStrLit.nextn str n p`: `n.fold (init := p) fun _ _ _ => p.next str`, whose step
/// ignores the accumulator: `p` itself for `n = 0`, else the position after `p`.
pub fn parse_quoted_str_lit_nextn(str: &LString, n: Nat, p: PosRaw) -> PosRaw {
    if n == Nat::small(0) {
        p
    } else {
        PosRaw::mk(slean_rt_std::string::utf8_next(str, p.byte_idx()))
    }
}

/// `parseQuotedStrLit.posIndex str p`: the number of `prev` steps from `p` to the start.
pub fn parse_quoted_str_lit_pos_index(str: &LString, p: PosRaw) -> Nat {
    let mut p = p.byte_idx().clone();
    let mut n: usize = 0;
    while p > Nat::small(0) {
        p = slean_rt_std::string::utf8_prev(str, &p);
        n += 1;
    }
    Nat::small(n)
}

/// `argumentRange.isBlank x`: the inline element is text of whitespace only.
pub fn argument_range_is_blank(x: TSyntax) -> bool {
    match slean_parser::safe::view::inline_view_of(x.raw())
        .as_ref()
        .map(|v| v.view())
    {
        Some(InlineViewView::Text { view_ }) => {
            use lean_types::lean::doc_string::view::TextViewApi;
            slean_parser::safe::doc_syntax::entries::get_verso_text(view_.content())
                .as_str()
                .chars()
                .all(|c| matches!(c, ' ' | '\t' | '\r' | '\n'))
        }
        _ => false,
    }
}
