//! Port of Lean v4.36.0's `src/Lean/Meta/TryThis.lean` (Copyright Mario Carneiro and Lean FRO,
//! Apache 2.0) on SAFETY.md's safe API: rendering a "Try this" suggestion
//! (`SuggestionText.pretty`, `prettyExtra`, `Suggestion.pretty`, `processEdit`,
//! `getIndentAndColumn`, `getInputWidth`) and the suggestions' `ToMessageData` instances. The
//! deprecated `SuggestionStyle` JSON values stay compiled.

#![forbid(unsafe_code)]

use crate::core::rt::core_m::{CoreM, CoreOps as _, CoreResult};
use crate::core::rt::views::*;
use lean_obj::{LString, Nat};
use lean_types::lean::data::lsp::basic::{TextEdit, TextEditApi};
use lean_types::lean::data::position::FileMap;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::try_this::{Suggestion, SuggestionText, SuggestionTextView};
use lean_types::lean::syntax::Range;

/// `getIndentAndColumn map range`: the indentation of the line `range` starts on and the column it starts at, in bytes.
/// `range` may be of another text than the file's, which a metaprogram has parsed: where it starts at no character of the file,
/// `pos!` says so and the line is the file's first, but the column is `range`'s own.
pub fn get_indent_and_column(map: &FileMap, range: &Range) -> (Nat, Nat) {
    use lean_types::init::prelude::PosRawApi as _;
    let src = map.source();
    let at = slean_init::core_data::init::data::string::basic::string_pos_bang(
        src.clone(),
        range.start(),
    );
    let src = src.as_str();
    let before = src.get(..at.offset().byte_idx().cut().min(src.len()));
    let before = before.expect("a position that `pos!` gave");
    let start = before.rfind('\n').map_or(0, |i| i + 1);
    let line = &before[start..];
    let indent = line.find(|c: char| c != ' ').unwrap_or(line.len());
    (
        Nat::small(indent),
        range.start().byte_idx().sub(&Nat::small(start)),
    )
}

/// `getInputWidth o`.
pub fn get_input_width(o: &lean_types::lean::data::options::Options) -> Nat {
    crate::data::data::options::get(
        o,
        crate::lean_globals::lean::meta::try_this::FORMAT_INPUT_WIDTH.get(),
    )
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
                None => get_input_width(&m.options()),
            };
            let f = crate::pp::pretty_printer::pp_category(m, kind, stx)?;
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
    let new_text = pretty_extra(m, s.suggestion(), None, indent, column)?;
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
            // `MessageData.ofFormat ∘ format`: one text, whatever line breaks are in it
            crate::core::rt::message::of_text_string(a0.clone())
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

/// The compiled entries.
pub mod exports {

    use super::*;

    pub fn process_edit(m: &mut CoreM<'_>, s: Suggestion, range: Range) -> CoreResult<TextEdit> {
        super::process_edit(m, &s, &range)
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr5(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr5";
        pap fn p_l_lean_meta_tactic_trythis_insttojsonsuggestionstyle_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Tactic_TryThis_instToJsonSuggestionStyle___lam__0___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.TryThis.instImpl._@.Lean.Meta.TryThis.3141183573._hygCtx._hyg.12", module = "Lean.Meta.TryThis")] pub c_l_lean_meta_tactic_trythis_instimpl_00_x40_lean_meta_trythis_3141183573_hygctx_hyg_12 "Lean.Meta.Tactic.TryThis.instImpl._@.Lean.Meta.TryThis.3141183573._hygCtx._hyg.12" = {
        let v1187_x_1 = s("TryThisInfo");
        let v1187_x_2 = s("TryThis");
        let v1187_x_3 = s("Tactic");
        let v1187_x_4 = s("Meta");
        let v1187_x_5 = s("Lean");
        f_l_lean_name_mkstr5(v1187_x_5.clone(), v1187_x_4.clone(), v1187_x_3.clone(), v1187_x_2.clone(), v1187_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.TryThis.instInhabitedSuggestionStyle", module = "Lean.Meta.TryThis")] pub c_l_lean_meta_tactic_trythis_instinhabitedsuggestionstyle "Lean.Meta.Tactic.TryThis.instInhabitedSuggestionStyle" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.TryThis.instInhabitedSuggestionStyle._aux_1", module = "Lean.Meta.TryThis")] pub c_l_lean_meta_tactic_trythis_instinhabitedsuggestionstyle_aux_1 "Lean.Meta.Tactic.TryThis.instInhabitedSuggestionStyle._aux_1" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.TryThis.instToJsonSuggestionStyle", module = "Lean.Meta.TryThis")] pub c_l_lean_meta_tactic_trythis_insttojsonsuggestionstyle "Lean.Meta.Tactic.TryThis.instToJsonSuggestionStyle" = {
        obj(p_l_lean_meta_tactic_trythis_insttojsonsuggestionstyle_lam_0_boxed_0())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.TryThis.instTypeNameTryThisInfo", module = "Lean.Meta.TryThis")] pub c_l_lean_meta_tactic_trythis_insttypenametrythisinfo "Lean.Meta.Tactic.TryThis.instTypeNameTryThisInfo" = {
        c_l_lean_meta_tactic_trythis_instimpl_00_x40_lean_meta_trythis_3141183573_hygctx_hyg_12()
    } }
}
