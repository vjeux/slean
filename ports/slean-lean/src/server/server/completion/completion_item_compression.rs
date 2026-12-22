//! Port of `Lean.Server.Completion.CompletionItemCompression`
//! (`src/Lean/Server/Completion/CompletionItemCompression.lean`): `(toJson l).compress` of a
//! completion list without the intermediate `Json`.
//!
//! The helpers append to a Rust `String`; the exported ones take and return Lean strings.
//! `Json.renderString` and `Json.escape` are those of `Lean.Data.Json.Printer` (`escapeAux`).

use crate::server::support;
use lean_obj::{LArray, LString, Nat};
use lean_types::lean::data::lsp::basic::{MarkupContent, MarkupKind};
use lean_types::lean::data::lsp::basic_aux::{Position, Range};
use lean_types::lean::data::lsp::language_features::{
    CompletionIdentifierView, CompletionItemTag, InsertReplaceEdit, ResolvableCompletionItem,
    ResolvableCompletionItemData, ResolvableCompletionList,
};
use lean_types::prelude::*;

/// `Json.escape s acc`: `s` with `"`, `\`, newline, carriage return and control characters
/// escaped (`escapeAux`).
fn escape(s: &str, acc: &mut String) {
    for c in s.chars() {
        match c {
            '"' => acc.push_str("\\\""),
            '\\' => acc.push_str("\\\\"),
            '\n' => acc.push_str("\\n"),
            '\r' => acc.push_str("\\r"),
            c if (c as u32) >= 0x20 => acc.push(c),
            c => {
                let n = c as u32;
                let digit = |d: u32| char::from_digit(d, 16).expect("a hex digit");
                acc.push_str("\\u");
                acc.push(digit(n / 4096));
                acc.push(digit(n % 4096 / 256));
                acc.push(digit(n % 256 / 16));
                acc.push(digit(n % 16));
            }
        }
    }
}

/// `Json.renderString s acc`: `s` quoted and escaped.
fn render_string(s: &str, acc: &mut String) {
    acc.push('"');
    escape(s, acc);
    acc.push('"');
}

fn repr(n: &Nat) -> String {
    n.to_string()
}

fn item_data(acc: &mut String, data: &ResolvableCompletionItemData) {
    acc.push('[');
    render_string(data.uri().as_str(), acc);
    acc.push(',');
    acc.push_str(&repr(data.pos().line()));
    acc.push(',');
    acc.push_str(&repr(data.pos().character()));
    if let Some(c_pos) = data.c_pos_q().get() {
        acc.push(',');
        acc.push_str(&repr(c_pos));
    }
    if let Some(id) = data.id_q().get() {
        acc.push(',');
        match id.view() {
            CompletionIdentifierView::Const { decl_name } => {
                acc.push_str("\"c");
                escape(support::name_to_string(decl_name).as_str(), acc);
                acc.push('"');
            }
            CompletionIdentifierView::Fvar { id } => {
                acc.push_str("\"f");
                escape(support::name_to_string(id.name()).as_str(), acc);
                acc.push('"');
            }
            _ => unreachable!(),
        }
    }
    acc.push(']');
}

fn markup_content(acc: &mut String, c: &MarkupContent) {
    let kind = match c.kind() {
        MarkupKind::Plaintext => "plaintext",
        MarkupKind::Markdown => "markdown",
    };
    acc.push_str("{\"kind\":\"");
    acc.push_str(kind);
    acc.push_str("\",\"value\":");
    render_string(c.value().as_str(), acc);
    acc.push('}');
}

fn position(acc: &mut String, p: &Position) {
    acc.push_str("{\"character\":");
    acc.push_str(&repr(p.character()));
    acc.push_str(",\"line\":");
    acc.push_str(&repr(p.line()));
    acc.push('}');
}

fn range(acc: &mut String, r: &Range) {
    acc.push_str("{\"end\":");
    position(acc, r.end());
    acc.push_str(",\"start\":");
    position(acc, r.start());
    acc.push('}');
}

fn edit(acc: &mut String, e: &InsertReplaceEdit) {
    acc.push_str("{\"insert\":");
    range(acc, e.insert());
    acc.push_str(",\"newText\":\"");
    acc.push_str(e.new_text().as_str());
    acc.push('"');
    acc.push_str(",\"replace\":");
    range(acc, e.replace());
    acc.push('}');
}

fn completion_tags(acc: &mut String, tags: &LArray<CompletionItemTag>, mut i: usize) {
    // `(tags[i].ctorIdx + 1).repr`: `deprecated` is the only tag.
    while i < tags.len() {
        acc.push('1');
        if i < tags.len() - 1 {
            acc.push(',');
        }
        i += 1;
    }
}

fn item(acc: &mut String, item: &ResolvableCompletionItem) {
    acc.push_str("{\"label\":");
    render_string(item.label().as_str(), acc);
    if let Some(detail) = item.detail_q().get() {
        acc.push_str(",\"detail\":");
        render_string(detail.as_str(), acc);
    }
    if let Some(documentation) = item.documentation_q().get() {
        acc.push_str(",\"documentation\":");
        markup_content(acc, documentation);
    }
    if let Some(kind) = item.kind_q().get() {
        acc.push_str(",\"kind\":");
        acc.push_str(&(kind.get() as u32 + 1).to_string());
    }
    if let Some(text_edit) = item.text_edit_q().get() {
        acc.push_str(",\"textEdit\":");
        edit(acc, text_edit);
    }
    if let Some(sort_text) = item.sort_text_q().get() {
        acc.push_str(",\"sortText\":");
        render_string(sort_text.as_str(), acc);
    }
    if let Some(data) = item.data_q().get() {
        acc.push_str(",\"data\":");
        item_data(acc, data);
    }
    if let Some(tags) = item.tags_q().get()
        && !tags.is_empty()
    {
        acc.push_str(",\"tags\":[");
        if tags.len() == 1 {
            acc.push('1');
        } else {
            completion_tags(acc, tags, 0);
        }
        acc.push(']');
    }
    acc.push('}');
}

fn items(acc: &mut String, its: &LArray<ResolvableCompletionItem>, mut i: usize) {
    while i < its.len() {
        item(acc, its.get(i).expect("in range"));
        if i < its.len() - 1 {
            acc.push(',');
        }
        i += 1;
    }
}

/// `Lean.Lsp.ResolvableCompletionList.compressFast l`: `(toJson l).compress`.
#[lean_obj::lean_export("Lean.Lsp.ResolvableCompletionList.compressFast", boxed)]
pub fn compress_fast(l: &ResolvableCompletionList) -> LString {
    let mut acc = String::from("{\"isIncomplete\":");
    acc.push_str(if l.is_incomplete() { "true" } else { "false" });
    acc.push_str(",\"items\":[");
    items(&mut acc, l.items(), 0);
    acc.push_str("]}");
    LString::new(&acc)
}
