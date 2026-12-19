//! Port of Lean v4.36.0's `src/Lean/Server/Completion.lean` (Copyright Lean FRO, Apache 2.0) on
//! SAFETY.md's safe API: `find?`, which runs the completion collectors on the prioritized
//! completion partitions at the cursor, and `filterDuplicateCompletionItems`.
//!
//! `CancellableM α` functions take the cancellation token last and return
//! `Result<Except<RequestCancellation, α>, IO.Error>`.

#![forbid(unsafe_code)]

pub mod completion_collectors;
pub mod synthetic_completion;

use lean_obj::{LArray, LString, Nat};
use lean_types::Prod;
use lean_types::init::prelude::{Except, ExceptApi as _, ExceptView, PosRaw, Syntax};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::lsp::basic_aux::{
    Position, PositionApi as _, Range as LspRange, RangeApi as _,
};
use lean_types::lean::data::lsp::capabilities::ClientCapabilities;
use lean_types::lean::data::lsp::language_features::{
    InsertReplaceEdit, InsertReplaceEditApi as _, ResolvableCompletionItem,
    ResolvableCompletionItemApi as _, ResolvableCompletionList, ResolvableCompletionListApi as _,
};
use lean_types::lean::data::position::FileMap;
use lean_types::lean::elab::info_tree::types::{CompletionInfoView, InfoTree};
use lean_types::lean::server::completion::completion_utils::{
    ContextualizedCompletionInfo, ContextualizedCompletionInfoApi as _,
};
use lean_types::lean::server::request_cancellation::{
    RequestCancellation, RequestCancellationToken,
};
use lean_types::prelude::*;

type CancellableResult<T> = Result<Except<RequestCancellation, T>, IoError>;

fn pos_eq(a: &Position, b: &Position) -> bool {
    a.line() == b.line() && a.character() == b.character()
}

fn range_eq(a: &LspRange, b: &LspRange) -> bool {
    pos_eq(a.start(), b.start()) && pos_eq(a.end(), b.end())
}

/// The derived `BEq` of `InsertReplaceEdit`.
fn edit_eq(a: &InsertReplaceEdit, b: &InsertReplaceEdit) -> bool {
    a.new_text().as_str() == b.new_text().as_str()
        && range_eq(a.insert(), b.insert())
        && range_eq(a.replace(), b.replace())
}

/// `filterDuplicateCompletionItems items`: the first item of each `(label, textEdit?)` key, in
/// order.
pub fn filter_duplicate_completion_items(
    items: &LArray<ResolvableCompletionItem>,
) -> LArray<ResolvableCompletionItem> {
    let mut seen: std::collections::HashMap<String, Vec<Option<InsertReplaceEdit>>> =
        std::collections::HashMap::new();
    let mut out = Vec::new();
    for i in items.iter() {
        let label = i.label().as_str().to_string();
        let edit = i.text_edit_q().get().cloned();
        let entry = seen.entry(label).or_default();
        let dup = entry.iter().any(|e| match (e, &edit) {
            (None, None) => true,
            (Some(a), Some(b)) => edit_eq(a, b),
            _ => false,
        });
        if !dup {
            entry.push(edit);
            out.push(i.clone());
        }
    }
    LArray::from_vec(out)
}

/// `Except.error` short-circuits `CancellableM`.
macro_rules! cancellable {
    ($e:expr) => {
        match $e?.view() {
            ExceptView::Ok { a0 } => a0.clone(),
            ExceptView::Error { a0 } => return Ok(Except::error(a0.clone())),
            _ => unreachable!(),
        }
    };
}

/// `find? uri pos fileMap hoverPos cmdStx infoTree caps` (`CancellableM`, the token last).
#[allow(clippy::too_many_arguments)]
pub fn find_q(
    uri: LString,
    pos: Position,
    file_map: FileMap,
    hover_pos: PosRaw,
    cmd_stx: Syntax,
    info_tree: InfoTree,
    caps: ClientCapabilities,
    tk: &RequestCancellationToken,
) -> CancellableResult<ResolvableCompletionList> {
    let r = crate::server::server::completion::completion_info_selection::find_prioritized_completion_partitions_at(
        file_map, hover_pos, cmd_stx, info_tree,
    );
    let partitions = r.fst().clone();
    let is_complete = r.snd().get();
    let mut all: Vec<ResolvableCompletionItem> = Vec::new();
    for partition in partitions.iter() {
        for p in partition.iter() {
            let p: &Prod<ContextualizedCompletionInfo, Nat> = p;
            let (i, completion_info_pos) = (p.fst(), p.snd().clone());
            let _: lean_obj::Obj = cancellable!(
                crate::server::server::request_cancellation::cancellable_m_check_cancelled(tk).map(
                    lean_types::init::prelude::Except::<
                        lean_types::lean::server::request_cancellation::RequestCancellation,
                        lean_obj::Obj,
                    >::from_obj
                )
            );
            let ctx = i.ctx().clone();
            let completions: LArray<ResolvableCompletionItem> = match i.info().view() {
                CompletionInfoView::Id {
                    stx,
                    id,
                    dangling_dot,
                    lctx,
                    ..
                } => cancellable!(crate::server::server::completion::completion_collectors::exports::id_completion(
                    uri.clone(),
                    pos.clone(),
                    completion_info_pos,
                    ctx,
                    lctx.clone(),
                    stx.clone(),
                    id.clone(),
                    i.hover_info().clone(),
                    dangling_dot,
                    tk
                )),
                CompletionInfoView::Dot { term_info, .. } => {
                    cancellable!(crate::server::server::completion::completion_collectors::exports::dot_completion(
                        uri.clone(),
                        pos.clone(),
                        completion_info_pos,
                        ctx,
                        term_info.clone(),
                        tk
                    ))
                }
                CompletionInfoView::DotId {
                    id,
                    lctx,
                    expected_type_q,
                    ..
                } => cancellable!(crate::server::server::completion::completion_collectors::exports::dot_id_completion(
                    uri.clone(),
                    pos.clone(),
                    completion_info_pos,
                    ctx,
                    lctx.clone(),
                    id.clone(),
                    expected_type_q.clone(),
                    tk
                )),
                CompletionInfoView::FieldId {
                    id,
                    lctx,
                    struct_name,
                    ..
                } => cancellable!(crate::server::server::completion::completion_collectors::exports::field_id_completion(
                    uri.clone(),
                    pos.clone(),
                    completion_info_pos,
                    ctx,
                    lctx.clone(),
                    id.clone(),
                    struct_name.clone(),
                    tk
                )),
                CompletionInfoView::Option { stx } => crate::server::server::completion::completion_collectors::exports::option_completion(
                    uri.clone(),
                    pos.clone(),
                    completion_info_pos,
                    ctx,
                    stx.clone(),
                    caps.clone(),
                )?,
                CompletionInfoView::ErrorName { partial_id, .. } => {
                    crate::server::server::completion::completion_collectors::exports::error_name_completion(
                        uri.clone(),
                        pos.clone(),
                        completion_info_pos,
                        ctx,
                        partial_id.clone(),
                        caps.clone(),
                    )?
                }
                CompletionInfoView::EndSection {
                    id_q,
                    dangling_dot,
                    scope_names,
                    ..
                } => crate::server::server::completion::completion_collectors::exports::end_section_completion(
                    uri.clone(),
                    pos.clone(),
                    completion_info_pos,
                    id_q.clone(),
                    dangling_dot,
                    scope_names.clone(),
                )?,
                CompletionInfoView::Tactic { .. } => crate::server::server::completion::completion_collectors::exports::tactic_completion(
                    uri.clone(),
                    pos.clone(),
                    completion_info_pos,
                    ctx,
                )?,
                _ => LArray::new(),
            };
            all.extend(completions.iter().cloned());
        }
        if !all.is_empty() {
            break;
        }
    }
    let items = filter_duplicate_completion_items(&LArray::from_vec(all));
    Ok(Except::ok(ResolvableCompletionList::mk(
        !is_complete,
        items,
    )))
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.0.Lean.Server.Completion.filterDuplicateCompletionItems",
        boxed
    )]
    pub fn filter_duplicate_completion_items(
        items: &LArray<ResolvableCompletionItem>,
    ) -> LArray<ResolvableCompletionItem> {
        super::filter_duplicate_completion_items(items)
    }
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Server.Completion.find?", io, boxed)]
    pub fn find_q(
        uri: LString,
        pos: Position,
        file_map: FileMap,
        hover_pos: PosRaw,
        cmd_stx: Syntax,
        info_tree: InfoTree,
        caps: ClientCapabilities,
        tk: &RequestCancellationToken,
    ) -> CancellableResult<ResolvableCompletionList> {
        super::find_q(uri, pos, file_map, hover_pos, cmd_stx, info_tree, caps, tk)
    }
}

// The ports of `Lean.Server.Completion.*` (`src/Lean/Server/Completion/`).
pub mod completion_info_selection;
pub mod completion_item_compression;
pub mod completion_resolution;
pub mod completion_utils;
pub mod eligible_header_decls;
pub mod import_completion;
