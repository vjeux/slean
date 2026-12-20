//! Port of `Lean/Server/FileWorker/InlayHints.lean` (the conversions to LSP and hint edits).

use lean_obj::{Int, LArray, LString, Nat};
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
#[lean_obj::lean_export("Lean.Elab.InlayHintLinkLocation.toLspLocation", io, boxed)]
pub fn inlay_hint_link_location_to_lsp_location(
    text: FileMap,
    l: ih::InlayHintLinkLocation,
) -> Result<LOption<Location>, IoError> {
    let Some(uri) = crate::server::server::utils::document_uri_from_module_q(l.module().clone())?
        .get()
        .cloned()
    else {
        return Ok(LOption::none());
    };
    Ok(LOption::some(Location::mk(
        uri,
        crate::data::data::lsp_utf16::utf8_range_to_lsp_range(text, l.range().clone()),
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
#[lean_obj::lean_export("Lean.Elab.InlayHintLabelPart.toLspInlayHintLabelPart", io, boxed)]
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
#[lean_obj::lean_export("Lean.Elab.InlayHintLabel.toLspInlayHintLabel", io, boxed)]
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
#[lean_obj::lean_export("Lean.Elab.InlayHintKind.toLspInlayHintKind", boxed, repr(x0 = u8), ret_repr = u8)]
pub fn inlay_hint_kind_to_lsp_inlay_hint_kind(k: ih::InlayHintKind) -> lf::InlayHintKind {
    match k {
        ih::InlayHintKind::Type => lf::InlayHintKind::Type,
        ih::InlayHintKind::Parameter => lf::InlayHintKind::Parameter,
    }
}

/// `Lean.Elab.InlayHintTextEdit.toLspTextEdit text e`.
#[lean_obj::lean_export("Lean.Elab.InlayHintTextEdit.toLspTextEdit")]
pub fn inlay_hint_text_edit_to_lsp_text_edit(text: FileMap, e: ih::InlayHintTextEdit) -> TextEdit {
    TextEdit::mk(
        crate::data::data::lsp_utf16::utf8_range_to_lsp_range(text, e.range().clone()),
        e.new_text().clone(),
        LOption::none(),
        LOption::none(),
    )
}

/// `Lean.Elab.InlayHintInfo.toLspInlayHint text i` (IO).
#[lean_obj::lean_export("Lean.Elab.InlayHintInfo.toLspInlayHint", io, boxed)]
pub fn inlay_hint_info_to_lsp_inlay_hint(
    text: FileMap,
    i: ih::InlayHintInfo,
) -> Result<lf::InlayHint, IoError> {
    let position = crate::data::data::lsp_utf16::utf8_pos_to_lsp_pos(text.clone(), i.position());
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
#[lean_obj::lean_export("Lean.Server.FileWorker.applyEditToHint?", boxed)]
pub fn apply_edit_to_hint_q(
    hint_mod: &Name,
    ihi: ih::InlayHintInfo,
    range: &SyntaxRange,
    new_text: &LString,
) -> LOption<ih::InlayHintInfo> {
    let range = range.clone();
    let overlaps =
        |r: &SyntaxRange| crate::data::vocab::syntax::range_overlaps(&range, r, true, false);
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
    let invalidated = crate::data::vocab::syntax::range_contains(&range, ihi.position(), true)
        || ihi.text_edits().iter().any(|e| overlaps(e.range()))
        || is_label_loc_affected;
    if invalidated {
        return LOption::none();
    }
    let new_size = slean_init::core_data::init::prelude::substring_raw_bsize(
        &slean_init::core_data::init::prelude::string_to_raw_substring(new_text.clone()),
    );
    let byte_offset = Int::of_nat(&new_size).sub(&Int::of_nat(
        &crate::data::vocab::syntax::range_bsize(&range),
    ));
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
            let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                &LString::new("Lean.Server.FileWorker.InlayHints"),
                &LString::new("Lean.Server.FileWorker.applyEditToHint?"),
                Nat::small(87),
                Nat::small(6),
                &LString::new(&msg),
            );
            lean_types::externs::init::prelude::panic_core::<PosRaw>(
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

// ---------------------------------------------------------------------------------------------
// The rest of InlayHints.lean (meta-match's share).

pub mod hints {
    //! `handleInlayHints` and `handleInlayHintsDidChange`.
    use crate::server::server::file_worker::request_handling::handlers::*;

    /// `handleInlayHints p s`: the inlay hints in `p.range`, reusing the hints of the snapshots
    /// finished before the last edit and waiting for consistent latency after an edit.
    #[lean_obj::lean_export("Lean.Server.FileWorker.handleInlayHints", io, boxed)]
    pub fn handle_inlay_hints(
        p: InlayHintParams,
        s: InlayHintState,
        rc: &RequestContext,
    ) -> Result<Prod<LspResponse<LArray<InlayHint>>, InlayHintState>, RequestError> {
        let text = rc.doc().to_editable_document_core().meta().text().clone();
        let range = utf16::lsp_range_to_utf8_range(&text, p.range().clone());
        if s.is_first_request_after_edit() {
            let lsp = to_lsp_inlay_hints(&text, &vec_of(s.old_inlay_hints()))?;
            let r = LspResponse::mk(lsp, false);
            let s = s.with_is_first_request_after_edit(false);
            return Ok(Prod::new(r, s));
        }
        let inlay_hint_edit_delay_ms = Nat::small(3000);
        let timestamp = lean_types::externs::init::system::io::mono_ms_now();
        let edit_delay_ms = match s.last_edit_timestamp_q().get() {
            None => Nat::small(0),
            Some(last) => {
                let since = timestamp.sub(last);
                inlay_hint_edit_delay_ms.sub(&since)
            }
        };
        // `editDelayMs.toUInt32`
        let delay = nat_to_u32_wrapping(&edit_delay_ms);
        let cmd_snaps = rc.doc().to_editable_document_core().cmd_snaps().clone();
        let cancel_tks =
            crate::server::server::request_cancellation::request_cancellation_token_cancellation_tasks(
                rc.cancel_tk(),
            );
        let r: Prod<List<Snapshot>, Prod<Obj, lean_types::Boxed<bool>>> = Value::from_obj(
            crate::server::server::async_list::get_finished_prefix_with_consistent_latency(
                Value::from_obj(cmd_snaps.into_obj()),
                delay,
                Value::from_obj(cancel_tks.into_obj()),
            ),
        );
        let (snaps, is_complete) = (r.fst().clone(), r.snd().snd().get());
        if crate::server::server::request_cancellation::request_cancellation_token_was_cancelled(
            rc.cancel_tk(),
        ) {
            let lsp = to_lsp_inlay_hints(&text, &vec_of(s.old_inlay_hints()))?;
            let r = LspResponse::mk(lsp, false);
            return Ok(Prod::new(r, s));
        }
        let snaps: Vec<Snapshot> = snaps.iter().cloned().collect();
        let finished_snaps = snaps.len();
        let old_finished_snaps = small_nat(s.old_finished_snaps());
        if finished_snaps < old_finished_snaps {
            assertion_violation();
        }
        let end_pos_at = |i: usize| -> PosRaw {
            snaps
                .get(i)
                .map(snapshot_end_pos)
                .unwrap_or_else(|| PosRaw::from_obj(Obj::boxed(0)))
        };
        // `snaps[oldFinishedSnaps - 1]?` with `Nat` subtraction (`0 - 1 = 0`).
        let invalid_range = SyntaxRange::mk(
            end_pos_at(old_finished_snaps.saturating_sub(1)),
            end_pos_at(finished_snaps.saturating_sub(1)),
        );
        let old_inlay_hints: Vec<InlayHintInfo> = vec_of(s.old_inlay_hints())
            .into_iter()
            .filter(|ihi| !range_contains(&invalid_range, ihi.position(), false))
            .collect();
        let new_inlay_hints =
            collect_new_inlay_hints(&snaps[old_finished_snaps.min(snaps.len())..])?;
        let mut all = new_inlay_hints;
        all.extend(old_inlay_hints);
        let in_range: Vec<InlayHintInfo> = all
            .iter()
            .filter(|ihi| range_contains(&range, ihi.position(), true))
            .cloned()
            .collect();
        let lsp = to_lsp_inlay_hints(&text, &in_range)?;
        let r = LspResponse::mk(lsp, is_complete);
        let s = s
            .with_old_inlay_hints(LArray::from_vec(all))
            .with_old_finished_snaps(Nat::small(finished_snaps));
        Ok(Prod::new(r, s))
    }

    /// The inlay hints of the snapshots' info trees (`visitM'` post-order), resolved.
    pub(crate) fn collect_new_inlay_hints(
        snaps: &[Snapshot],
    ) -> Result<Vec<InlayHintInfo>, RequestError> {
        use std::sync::{Arc, Mutex};
        // The post-visitor is a Lean closure, so its accumulator is `Send`.
        let acc: Arc<Mutex<Vec<Shared<InlayHintInfo>>>> = Arc::new(Mutex::new(Vec::new()));
        for s in snaps {
            let acc2 = acc.clone();
            let post = crate::server::support::closure_fn(4, move |args| {
                use lean_types::lean::elab::info_tree::types::InfoView;
                let mut a = args.into_iter();
                let (ci, i) = (
                    ContextInfo::from_obj(a.next().unwrap()),
                    Info::from_obj(a.next().unwrap()),
                );
                let InfoView::OfCustomInfo { i: ci_custom } = i.view() else {
                    return est_out(Ok(Obj::boxed(0)));
                };
                let Some(ih) = crate::elab::info_tree::inlay_hints::of_custom_info_q(ci_custom)
                    .get()
                    .cloned()
                else {
                    return est_out(Ok(Obj::boxed(0)));
                };
                let lctx = ih.lctx().clone();
                let ih2 = Shared::new(ih);
                let act = crate::server::support::closure_monadic_fn::<lean_types::monad::MetaFamily>(
                    0,
                    move |m, _| {
                        crate::elab::info_tree::inlay_hints::resolve_deferred(m, ih2.get().clone())
                            .map(Value::into_obj)
                            .map_err(Value::into_obj)
                    },
                );
                let r: Result<InlayHint0, IoError> =
                    info_tree_main::context_info_run_meta_m(ci, lctx, act.into_obj())
                        .map(lean_obj::retype);
                match r {
                    Ok(ih) => {
                        acc2.lock()
                            .expect("the inlay hints")
                            .push(Shared::new(ih.to_inlay_hint_info().clone()));
                        est_out(Ok(Obj::boxed(0)))
                    }
                    Err(e) => est_out(Err(e.into_obj())),
                }
            });
            let pre =
                crate::server::support::closure_fn(4, |_| est_out(Ok(support::of_bool(true))));
            let act: Obj = info_tree_util::visit_m_prime(
                slean_init::system::init::system::io::inst_monad_eio(),
                pre.into_obj(),
                post.into_obj(),
                LOption::none(),
                crate::server::server::snapshots::snapshot_info_tree_unforced(s.clone()),
            );
            lift_io(support::run_io(&act, vec![]).map_err(IoError::from_obj))?;
        }
        let v = acc
            .lock()
            .expect("the inlay hints")
            .iter()
            .map(|s| s.get().clone())
            .collect();
        Ok(v)
    }

    /// `xs.mapM (·.toLspInlayHint text)`.
    pub(crate) fn to_lsp_inlay_hints(
        text: &FileMap,
        xs: &[InlayHintInfo],
    ) -> Result<LArray<InlayHint>, RequestError> {
        let mut out = Vec::with_capacity(xs.len());
        for ihi in xs {
            out.push(lift_io(
                crate::server::server::file_worker::inlay_hints::inlay_hint_info_to_lsp_inlay_hint(
                    text.clone(),
                    ihi.clone(),
                ),
            )?);
        }
        Ok(LArray::from_vec(out))
    }

    /// `handleInlayHintsDidChange p` (`StateT InlayHintState RequestM Unit`).
    #[lean_obj::lean_export("Lean.Server.FileWorker.handleInlayHintsDidChange", io, boxed)]
    pub fn handle_inlay_hints_did_change(
        p: &DidChangeTextDocumentParams,
        s: InlayHintState,
        rc: &RequestContext,
    ) -> Result<Prod<Obj, InlayHintState>, RequestError> {
        let old = s.old_inlay_hints().clone();
        let updated = update_old_inlay_hints(p, &old, rc)?;
        let last_edit_timestamp_q = determine_last_edit_timestamp_q(p, &old, rc)?;
        let s = s
            .with_old_inlay_hints(updated)
            .with_old_finished_snaps(Nat::small(0))
            .with_last_edit_timestamp_q(last_edit_timestamp_q)
            .with_is_first_request_after_edit(true);
        Ok(Prod::new(Obj::boxed(0), s))
    }

    /// `handleInlayHintsDidChange.updateOldInlayHints p oldInlayHints`: the old hints moved by the
    /// edits, without the ones an edit touched.
    #[lean_obj::lean_export(
        "_private.Lean.Server.FileWorker.InlayHints.0.Lean.Server.FileWorker.handleInlayHintsDidChange.updateOldInlayHints",
        io,
        boxed
    )]
    pub fn update_old_inlay_hints(
        p: &DidChangeTextDocumentParams,
        old_inlay_hints: &LArray<InlayHintInfo>,
        rc: &RequestContext,
    ) -> Result<LArray<InlayHintInfo>, RequestError> {
        use lean_types::lean::data::lsp::text_sync::TextDocumentContentChangeEventView;
        let doc = rc.doc().to_editable_document_core().meta().clone();
        let text = doc.text().clone();
        let mut updated = Vec::new();
        for ihi in old_inlay_hints.iter() {
            let mut ihi = ihi.clone();
            let mut invalidated = false;
            for c in p.content_changes().iter() {
                let TextDocumentContentChangeEventView::RangeChange {
                    range: change_range,
                    text: new_text,
                } = c.view()
                else {
                    return Ok(LArray::new());
                };
                let change_range = utf16::lsp_range_to_utf8_range(&text, change_range.clone());
                match crate::server::server::file_worker::inlay_hints::apply_edit_to_hint_q(
                    doc.r#mod(),
                    ihi.clone(),
                    &change_range,
                    new_text,
                )
                .get()
                {
                    None => {
                        invalidated = true;
                        break;
                    }
                    Some(i2) => ihi = i2.clone(),
                }
            }
            if !invalidated {
                updated.push(ihi);
            }
        }
        Ok(LArray::from_vec(updated))
    }

    /// `handleInlayHintsDidChange.determineLastEditTimestamp? p oldInlayHints`: none when the edit
    /// only inserted inlay hints' texts.
    #[lean_obj::lean_export(
        "_private.Lean.Server.FileWorker.InlayHints.0.Lean.Server.FileWorker.handleInlayHintsDidChange.determineLastEditTimestamp?",
        io,
        boxed
    )]
    pub fn determine_last_edit_timestamp_q(
        p: &DidChangeTextDocumentParams,
        old_inlay_hints: &LArray<InlayHintInfo>,
        rc: &RequestContext,
    ) -> Result<LOption<Nat>, RequestError> {
        use lean_types::lean::data::lsp::text_sync::TextDocumentContentChangeEventView;
        let text = rc.doc().to_editable_document_core().meta().text().clone();
        let is_insertion = p.content_changes().iter().all(|c| {
            let TextDocumentContentChangeEventView::RangeChange {
                range: change_range,
                text: new_text,
            } = c.view()
            else {
                return false;
            };
            let change_range = utf16::lsp_range_to_utf8_range(&text, change_range.clone());
            old_inlay_hints.iter().any(|ihi| {
                ihi.text_edits().iter().any(|e| {
                    e.range().start().byte_idx() == change_range.start().byte_idx()
                        && e.range().stop().byte_idx() == change_range.stop().byte_idx()
                        && e.new_text().as_str() == new_text.as_str()
                })
            })
        });
        let timestamp = lean_types::externs::init::system::io::mono_ms_now();
        if is_insertion {
            Ok(LOption::none())
        } else {
            Ok(LOption::some(timestamp))
        }
    }

    /// `n.toUInt32` (modulo 2^32).
    pub(crate) fn nat_to_u32_wrapping(n: &Nat) -> u32 {
        // `editDelayMs` is at most 3000.
        n.to_u64().map(|v| v as u32).unwrap_or(0)
    }

    /// The machine number of a small `Nat`.
    pub(crate) fn small_nat(n: &Nat) -> usize {
        n.to_u64().map(|v| v as usize).unwrap_or(usize::MAX)
    }

    /// The elements of a Lean array.
    pub(crate) fn vec_of<T: Value + Clone>(a: &LArray<T>) -> Vec<T> {
        a.iter().cloned().collect()
    }

    /// `assert! finishedSnaps >= oldFinishedSnaps` failing: Lean's panic message.
    pub(crate) fn assertion_violation() {
        let inst: lean_types::init::prelude::Inhabited<Obj> = Value::from_obj(Obj::boxed(0));
        let _: Obj = slean_init::system::init::util::panic_with_pos_with_decl(
            &inst,
            &LString::new("Lean.Server.FileWorker.InlayHints"),
            &LString::new("Lean.Server.FileWorker.handleInlayHints"),
            Nat::small(162),
            Nat::small(2),
            &LString::new(ASSERT_MSG),
        );
    }

    /// The message of `handleInlayHints`'s `assert!` (the reprinted condition keeps its trailing
    /// comments).
    pub(crate) const ASSERT_MSG: &str = "assertion violation: finishedSnaps >= oldFinishedSnaps\n  -- VS Code emits inlay hint requests *every time the user scrolls*. This is reasonably expensive,\n  -- so in addition to re-using old inlay hints from parts of the file that haven't been processed\n  -- yet, we also re-use old inlay hints from parts of the file that have been processed already\n  -- with the current state of the document.\n  ";
}

/// The closed terms of `Lean.Server.FileWorker.InlayHints` (spec 002 FR16) that are not derived
/// instances (those are lean-derive's, spec 002 FR17).
pub mod consts {
    use lean_obj::{LArray, LeanLazy, Nat};
    use lean_types::Option as LOption;
    use lean_types::lean::server::file_worker::inlay_hints::{InlayHintState, InlayHintStateApi};
    use lean_types::prelude::*;

    static INIT: LeanLazy<InlayHintState> =
        LeanLazy::new(|| InlayHintState::mk(LArray::new(), Nat::small(0), LOption::none(), false));

    /// `InlayHintState.init`.
    #[lean_obj::lean_export(
        "Lean.Server.FileWorker.InlayHintState.init",
        module = "Lean.Server.FileWorker.InlayHints"
    )]
    pub fn inlay_hint_state_init() -> InlayHintState {
        INIT.get().clone()
    }
}

/// `instTypeNameInlayHintState` (Lean/Server/FileWorker/InlayHints.lean, `deriving TypeName`): the
/// type's name, `Lean.Server.FileWorker.InlayHintState`, built once (a `TypeName` is its name).
static TYPE_NAME_INLAY_HINT_STATE: lean_obj::LeanLazy<lean_types::init::prelude::Name> =
    lean_obj::LeanLazy::new(|| {
        slean_init::core_data::init::prelude::name_mk_str4(
            lean_obj::LString::new("Lean"),
            lean_obj::LString::new("Server"),
            lean_obj::LString::new("FileWorker"),
            lean_obj::LString::new("InlayHintState"),
        )
    });
/// `instTypeNameInlayHintState`.
#[lean_obj::lean_export(
    "Lean.Server.FileWorker.instTypeNameInlayHintState",
    module = "Lean.Server.FileWorker.InlayHints"
)]
pub fn inst_type_name_inlay_hint_state() -> lean_types::init::prelude::Name {
    TYPE_NAME_INLAY_HINT_STATE.get().clone()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Server.FileWorker.instImpl._@.Lean.Server.FileWorker.InlayHints.3310298766._hygCtx._hyg.16", module = "Lean.Server.FileWorker.InlayHints")] pub c_lean_server_fileworker_instimpl_lean_server_fileworker_inlayhints_3310298766_hygctx_hyg_16 "Lean.Server.FileWorker.instImpl._@.Lean.Server.FileWorker.InlayHints.3310298766._hygCtx._hyg.16" = { lean_obj::Value::into_obj(crate::data::names::printed_name("Lean.Server.FileWorker.InlayHintState")) } }
}
