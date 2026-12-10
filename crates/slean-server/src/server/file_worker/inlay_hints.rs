//! Port of `Lean/Server/FileWorker/InlayHints.lean` (the conversions to LSP and hint edits).

use lean_obj::{Int, LArray, LString, Nat, Value};
use lean_types::init::prelude::{Name, PosRaw};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::lsp::basic::{Location, MarkupContent, MarkupKind, TextEdit};
use lean_types::lean::data::lsp::language_features as lf;
use lean_types::lean::data::position::FileMap;
use lean_types::lean::elab::info_tree::inlay_hints as ih;
use lean_types::lean::syntax::Range as SyntaxRange;
use lean_types::prelude::*;
use lean_types::{Boxed, Option as LOption};

/// `Lean.Elab.InlayHintLinkLocation.toLspLocation text l` (IO).
pub fn inlay_hint_link_location_to_lsp_location(
    text: FileMap,
    l: ih::InlayHintLinkLocation,
) -> Result<LOption<Location>, IoError> {
    let Some(uri) = crate::server::utils::document_uri_from_module_q(l.module().clone())?
        .get()
        .cloned()
    else {
        return Ok(LOption::none());
    };
    Ok(LOption::some(Location::mk(
        uri,
        lean_calls::lean::data::lsp::utf16::utf8_range_to_lsp_range(text, l.range().clone()),
    )))
}

fn markdown_tooltip(t: &LOption<LString>) -> LOption<lf::InlayHintTooltip> {
    match t.get() {
        Some(v) => LOption::some(lf::InlayHintTooltip::markdown(MarkupContent::mk(
            MarkupKind::Markdown,
            v.clone(),
        ))),
        None => LOption::none(),
    }
}

/// `Lean.Elab.InlayHintLabelPart.toLspInlayHintLabelPart text p` (IO).
pub fn inlay_hint_label_part_to_lsp_inlay_hint_label_part(
    text: FileMap,
    p: ih::InlayHintLabelPart,
) -> Result<lf::InlayHintLabelPart, IoError> {
    let location = match p.location_q().get() {
        Some(loc) => inlay_hint_link_location_to_lsp_location(text, loc.clone())?,
        None => LOption::none(),
    };
    Ok(lf::InlayHintLabelPart::mk(
        p.value().clone(),
        markdown_tooltip(p.tooltip_q()),
        location,
        LOption::none(),
    ))
}

/// `Lean.Elab.InlayHintLabel.toLspInlayHintLabel text label` (IO).
pub fn inlay_hint_label_to_lsp_inlay_hint_label(
    text: FileMap,
    label: ih::InlayHintLabel,
) -> Result<lf::InlayHintLabel, IoError> {
    match label.view() {
        ih::InlayHintLabelView::Name { n } => Ok(lf::InlayHintLabel::name(n.clone())),
        ih::InlayHintLabelView::Parts { p } => {
            let mut parts = Vec::new();
            for part in p.iter() {
                parts.push(inlay_hint_label_part_to_lsp_inlay_hint_label_part(
                    text.clone(),
                    part.clone(),
                )?);
            }
            Ok(lf::InlayHintLabel::parts(LArray::from_vec(parts)))
        }
        _ => unreachable!(),
    }
}

/// `Lean.Elab.InlayHintKind.toLspInlayHintKind k`.
pub fn inlay_hint_kind_to_lsp_inlay_hint_kind(k: ih::InlayHintKind) -> lf::InlayHintKind {
    match k {
        ih::InlayHintKind::Type => lf::InlayHintKind::Type,
        ih::InlayHintKind::Parameter => lf::InlayHintKind::Parameter,
    }
}

/// `Lean.Elab.InlayHintTextEdit.toLspTextEdit text e`.
pub fn inlay_hint_text_edit_to_lsp_text_edit(text: FileMap, e: ih::InlayHintTextEdit) -> TextEdit {
    TextEdit::mk(
        lean_calls::lean::data::lsp::utf16::utf8_range_to_lsp_range(text, e.range().clone()),
        e.new_text().clone(),
        LOption::none(),
        LOption::none(),
    )
}

/// `Lean.Elab.InlayHintInfo.toLspInlayHint text i` (IO).
pub fn inlay_hint_info_to_lsp_inlay_hint(
    text: FileMap,
    i: ih::InlayHintInfo,
) -> Result<lf::InlayHint, IoError> {
    let position =
        lean_calls::lean::data::lsp::utf16::utf8_pos_to_lsp_pos(text.clone(), i.position());
    let label = inlay_hint_label_to_lsp_inlay_hint_label(text.clone(), i.label().clone())?;
    let kind = match i.kind_q().get() {
        Some(k) => LOption::some(Boxed::new(inlay_hint_kind_to_lsp_inlay_hint_kind(k.get()))),
        None => LOption::none(),
    };
    let edits: Vec<TextEdit> = i
        .text_edits()
        .iter()
        .map(|e| inlay_hint_text_edit_to_lsp_text_edit(text.clone(), e.clone()))
        .collect();
    Ok(lf::InlayHint::mk(
        position,
        label,
        kind,
        LOption::some(LArray::from_vec(edits)),
        markdown_tooltip(i.tooltip_q()),
        LOption::some(Boxed::new(i.padding_left())),
        LOption::some(Boxed::new(i.padding_right())),
        LOption::none(),
    ))
}

/// `Lean.Server.FileWorker.applyEditToHint? hintMod ihi range newText`: the hint moved past the
/// edit (`none` if the edit touches it).
pub fn apply_edit_to_hint_q(
    hint_mod: &Name,
    ihi: ih::InlayHintInfo,
    range: SyntaxRange,
    new_text: &LString,
) -> LOption<ih::InlayHintInfo> {
    let overlaps = |r: &SyntaxRange| lean_calls::lean::syntax::overlaps(&range, r, true, false);
    let is_label_loc_affected = match ihi.label().view() {
        ih::InlayHintLabelView::Name { .. } => false,
        ih::InlayHintLabelView::Parts { p } => p.iter().any(|part| {
            part.location_q()
                .get()
                .is_some_and(|loc| loc.module() == hint_mod && overlaps(loc.range()))
        }),
        _ => unreachable!(),
    };
    // Insertion edit ranges may be empty: the stop is always included.
    let invalidated = lean_calls::lean::syntax::contains(&range, ihi.position(), true)
        || ihi.text_edits().iter().any(|e| overlaps(e.range()))
        || is_label_loc_affected;
    if invalidated {
        return LOption::none();
    }
    let new_size = lean_calls::init::prelude::bsize(&lean_calls::init::prelude::to_raw_substring(
        new_text.clone(),
    ));
    let byte_offset =
        Int::of_nat(&new_size).sub(&Int::of_nat(&lean_calls::lean::syntax::bsize(&range)));
    let shift = |p: &PosRaw| -> PosRaw {
        if range.stop().byte_idx() < p.byte_idx() {
            PosRaw::mk(Int::of_nat(p.byte_idx()).add(&byte_offset).to_nat())
        } else if p.byte_idx() < range.start().byte_idx() {
            p.clone()
        } else {
            let msg = format!(
                "Got position {} that should have been invalidated by edit at range {}-{}",
                p.byte_idx(),
                range.start().byte_idx(),
                range.stop().byte_idx()
            );
            let msg = lean_calls::init::util::mk_panic_message_with_decl(
                &LString::new("Lean.Server.FileWorker.InlayHints"),
                &LString::new("Lean.Server.FileWorker.applyEditToHint?"),
                Nat::small(87),
                Nat::small(6),
                &LString::new(&msg),
            );
            lean_calls::init::prelude::panic_core::<PosRaw>(
                &lean_types::init::prelude::Inhabited::from_obj(
                    PosRaw::mk(Nat::small(0)).into_obj(),
                ),
                msg,
            )
        }
    };
    let shift_range = |r: &SyntaxRange| SyntaxRange::mk(shift(r.start()), shift(r.stop()));
    let position = shift(ihi.position());
    let edits: Vec<ih::InlayHintTextEdit> = ihi
        .text_edits()
        .iter()
        .map(|e| {
            let r = shift_range(e.range());
            e.clone().with_range(r)
        })
        .collect();
    let label = match ihi.label().view() {
        ih::InlayHintLabelView::Name { n } => ih::InlayHintLabel::name(n.clone()),
        ih::InlayHintLabelView::Parts { p } => ih::InlayHintLabel::parts(LArray::from_vec(
            p.iter()
                .map(|part| {
                    let loc = match part.location_q().get() {
                        Some(loc) if loc.module() == hint_mod => {
                            let r = shift_range(loc.range());
                            LOption::some(loc.clone().with_range(r))
                        }
                        Some(loc) => LOption::some(loc.clone()),
                        None => LOption::none(),
                    };
                    part.clone().with_location_q(loc)
                })
                .collect(),
        )),
        _ => unreachable!(),
    };
    LOption::some(
        ihi.with_position(position)
            .with_text_edits(LArray::from_vec(edits))
            .with_label(label),
    )
}
