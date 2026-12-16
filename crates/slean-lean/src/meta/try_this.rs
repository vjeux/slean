//! Port of Lean v4.36.0's `src/Lean/Meta/TryThis.lean` (Copyright Mario Carneiro and Lean FRO,
//! Apache 2.0) on SAFETY.md's safe API: rendering a "Try this" suggestion
//! (`SuggestionText.pretty`, `prettyExtra`, `Suggestion.pretty`, `processEdit`,
//! `getIndentAndColumn`, `getInputWidth`) and the suggestions' `ToMessageData` instances. The
//! deprecated `SuggestionStyle` JSON values stay compiled.

#![forbid(unsafe_code)]

use crate::core::rt::core_m::{CoreM, CoreOps as _, CoreResult};
use crate::core::rt::views::*;
use lean_obj::{LString, Nat};
use lean_types::init::data::format::basic::Format;
use lean_types::lean::data::lsp::basic::{TextEdit, TextEditApi as _};
use lean_types::lean::data::position::{FileMap, FileMapApi as _};
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::try_this::{
    Suggestion, SuggestionApi as _, SuggestionText, SuggestionTextView,
};
use lean_types::lean::syntax::{Range, RangeApi as _};

crate::static_name! {
    O_INPUT_WIDTH = "format.inputWidth";
}

fn usize_of(n: &Nat) -> usize {
    n.to_u64().unwrap_or(u64::MAX) as usize
}

/// `getIndentAndColumn map range`: the indentation of the line `range` starts on and the
/// column it starts at, in bytes.
pub fn get_indent_and_column(map: &FileMap, range: &Range) -> (usize, usize) {
    use lean_types::init::prelude::PosRawApi as _;
    let src = map.source().as_str();
    let rs = usize_of(range.start().byte_idx()).min(src.len());
    let start = src[..rs].rfind('\n').map(|i| i + 1).unwrap_or(0);
    let body = src[start..rs]
        .find(|c: char| c != ' ')
        .map(|i| start + i)
        .unwrap_or(rs);
    (body - start, rs - start)
}

/// `getInputWidth o`.
pub fn get_input_width(o: &lean_types::lean::data::options::Options) -> usize {
    crate::core::rt::options::get_nat(o, O_INPUT_WIDTH.get(), 100)
}

/// `SuggestionText.pretty s`.
pub fn suggestion_text_pretty(m: &mut CoreM<'_>, s: &SuggestionText) -> CoreResult<Format> {
    match s.view() {
        SuggestionTextView::Tsyntax { kind, a1 } => {
            let (kind, stx) = (kind.clone(), a1.raw().clone());
            crate::pp::pretty_printer::entries2::pp_category(m, kind, stx)
        }
        SuggestionTextView::String { a0 } => Ok(Format::text(a0.clone())),
    }
}

/// `SuggestionText.prettyExtra s w indent column`.
pub fn pretty_extra(
    m: &mut CoreM<'_>,
    s: &SuggestionText,
    w: Option<Nat>,
    indent: Nat,
    column: Nat,
) -> CoreResult<LString> {
    match s.view() {
        SuggestionTextView::Tsyntax { kind, a1 } => {
            let (kind, stx) = (kind.clone(), a1.raw().clone());
            let w = match w {
                Some(n) => n,
                None => Nat::small(get_input_width(&m.options())),
            };
            let f = crate::pp::pretty_printer::entries2::pp_category(m, kind, stx)?;
            Ok(slean_init::core_data::init::data::format::basic::pretty(
                f, &w, indent, column,
            ))
        }
        SuggestionTextView::String { a0 } => Ok(a0.clone()),
    }
}

/// `Suggestion.processEdit s range`.
pub fn process_edit(m: &mut CoreM<'_>, s: &Suggestion, range: &Range) -> CoreResult<TextEdit> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let map = m.ctx().to_cold().file_map().clone();
    let (indent, column) = get_indent_and_column(&map, range);
    let new_text = pretty_extra(
        m,
        s.suggestion(),
        None,
        Nat::small(indent),
        Nat::small(column),
    )?;
    let lsp_range = crate::data::data::lsp_utf16::utf8_range_to_lsp_range(map, range.clone());
    Ok(TextEdit::mk(
        lsp_range,
        new_text,
        lean_types::Option::none(),
        lean_types::Option::none(),
    ))
}

/// `instToMessageDataSuggestionText`.
pub fn suggestion_text_to_message_data(s: &SuggestionText) -> MessageData {
    match s.view() {
        SuggestionTextView::Tsyntax { a1, .. } => {
            crate::data::vocab::message_format::of_syntax(a1.raw().clone())
        }
        SuggestionTextView::String { a0 } => {
            crate::data::vocab::message_format::string_to_message_data_port(a0.clone())
        }
    }
}

/// `instToMessageDataSuggestion`.
pub fn suggestion_to_message_data(s: &Suggestion) -> MessageData {
    match s.message_data_q().get() {
        Some(md) => md.clone(),
        None => suggestion_text_to_message_data(s.suggestion()),
    }
}

/// `json% { k₁: v₁, … }`: `Json.mkObj` over the fields in order.
fn json_obj(
    fields: Vec<(&str, lean_types::lean::data::json::basic::Json)>,
) -> lean_types::lean::data::json::basic::Json {
    let list = fields
        .into_iter()
        .rev()
        .fold(lean_types::List::nil(), |acc, (k, v)| {
            lean_types::List::cons(lean_types::Prod::new(lean_obj::LString::new(k), v), acc)
        });
    crate::data::data::json::mk_obj(&list)
}

fn json_str(s: &str) -> lean_types::lean::data::json::basic::Json {
    use lean_types::lean::data::json::basic::{Json, JsonApi as _};
    Json::str(lean_obj::LString::new(s))
}

/// `SuggestionStyle.error decorated`: the editor's error color, with a wavy underline when
/// decorated.
pub fn suggestion_style_error(decorated: bool) -> lean_types::lean::data::json::basic::Json {
    let style = if decorated {
        json_obj(vec![
            ("color", json_str("var(--vscode-errorForeground)")),
            (
                "textDecoration",
                json_str("underline wavy var(--vscode-editorError-foreground) 1pt"),
            ),
        ])
    } else {
        json_obj(vec![("color", json_str("var(--vscode-errorForeground)"))])
    };
    json_obj(vec![
        ("className", json_str("pointer dim")),
        ("style", style),
    ])
}

/// `SuggestionStyle.warning decorated`: the `gold` class, with a wavy underline when decorated.
pub fn suggestion_style_warning(decorated: bool) -> lean_types::lean::data::json::basic::Json {
    if decorated {
        json_obj(vec![
            ("className", json_str("gold pointer dim")),
            (
                "style",
                json_obj(vec![(
                    "textDecoration",
                    json_str("underline wavy var(--vscode-editorWarning-foreground) 1pt"),
                )]),
            ),
        ])
    } else {
        json_obj(vec![("className", json_str("gold pointer dim"))])
    }
}

/// The compiled entries.
pub mod exports {

    pub fn suggestion_style_error(decorated: bool) -> lean_types::lean::data::json::basic::Json {
        super::suggestion_style_error(decorated)
    }
    pub fn suggestion_style_warning(decorated: bool) -> lean_types::lean::data::json::basic::Json {
        super::suggestion_style_warning(decorated)
    }
    use super::*;
    use lean_types::Prod;

    pub fn get_indent_and_column(map: FileMap, range: Range) -> Prod<Nat, Nat> {
        let (i, c) = super::get_indent_and_column(&map, &range);
        Prod::new(Nat::small(i), Nat::small(c))
    }
    pub fn get_input_width(o: &lean_types::lean::data::options::Options) -> Nat {
        Nat::small(super::get_input_width(o))
    }
    pub fn suggestion_text_pretty(m: &mut CoreM<'_>, s: SuggestionText) -> CoreResult<Format> {
        super::suggestion_text_pretty(m, &s)
    }
    pub fn pretty_extra(
        m: &mut CoreM<'_>,
        s: SuggestionText,
        w: lean_types::Option<Nat>,
        indent: Nat,
        column: Nat,
    ) -> CoreResult<LString> {
        super::pretty_extra(m, &s, w.get().cloned(), indent, column)
    }
    pub fn suggestion_pretty(
        m: &mut CoreM<'_>,
        s: Suggestion,
        w: lean_types::Option<Nat>,
        indent: Nat,
        column: Nat,
    ) -> CoreResult<LString> {
        super::pretty_extra(m, s.suggestion(), w.get().cloned(), indent, column)
    }
    pub fn process_edit(m: &mut CoreM<'_>, s: Suggestion, range: Range) -> CoreResult<TextEdit> {
        super::process_edit(m, &s, &range)
    }
    pub fn inst_to_message_data_suggestion_text(s: SuggestionText) -> MessageData {
        super::suggestion_text_to_message_data(&s)
    }
    pub fn inst_to_message_data_suggestion(s: Suggestion) -> MessageData {
        super::suggestion_to_message_data(&s)
    }
}
