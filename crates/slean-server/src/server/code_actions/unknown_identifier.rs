//! Port of Lean v4.36.0's `src/Lean/Server/CodeActions/UnknownIdentifier.lean` (Copyright Lean
//! FRO, Apache 2.0) on SAFETY.md's safe API, first part: `compareRanges`,
//! `collectOpenNamespaces` and `computeIdQuery?`. The snapshot and request functions
//! (`waitUnknownIdentifierRanges`, `computeDotQuery?`, the code action handlers and providers)
//! stay compiled.

#![forbid(unsafe_code)]

use lean_calls::lean::data::lsp::utf16 as utf16_calls;
use lean_calls::lean::server::completion::completion_utils as completion_utils_calls;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Value};
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::data::lsp::basic::{TextEdit, TextEditApi as _};
use lean_types::lean::data::lsp::internal::{
    LeanModuleQuery, LeanModuleQueryApi as _, OpenNamespace, OpenNamespaceApi as _,
};
use lean_types::lean::data::open_decl::{OpenDecl, OpenDeclView};
use lean_types::lean::elab::info_tree::types::{
    CommandContextInfoApi as _, ContextInfo, ContextInfoApi as _,
};
use lean_types::lean::server::code_actions::unknown_identifier::{
    Insertion, InsertionApi as _, Query, QueryApi as _,
};
use lean_types::lean::server::file_worker::utils::{
    EditableDocument, EditableDocumentApi as _, EditableDocumentCoreApi as _,
};
use lean_types::lean::server::utils::DocumentMetaApi as _;
use lean_types::lean::syntax::{Range, RangeApi as _};
use lean_types::prelude::*;
use std::cmp::Ordering;

/// `compareRanges r1 r2`.
pub fn compare_ranges(r1: &Range, r2: &Range) -> Ordering {
    let (s1, s2) = (r1.start().byte_idx(), r2.start().byte_idx());
    if s1 < s2 {
        Ordering::Less
    } else if s1 > s2 {
        Ordering::Greater
    } else {
        let (e1, e2) = (r1.stop().byte_idx(), r2.stop().byte_idx());
        if e1 < e2 {
            Ordering::Less
        } else if e1 > e2 {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    }
}

/// `collectOpenNamespaces currentNamespace openDecls`.
pub fn collect_open_namespaces(
    current_namespace: &Name,
    open_decls: &List<OpenDecl>,
) -> Vec<OpenNamespace> {
    let mut out = Vec::new();
    let mut ns = current_namespace.clone();
    while !matches!(ns.view(), lean_types::init::prelude::NameView::Anonymous) {
        out.push(OpenNamespace::all_except(ns.clone(), LArray::new()));
        ns = lean_calls::lean::data::name::get_prefix(&ns);
    }
    for d in open_decls.iter() {
        out.push(match d.view() {
            OpenDeclView::Simple { ns, except } => OpenNamespace::all_except(
                ns.clone(),
                LArray::from_vec(except.iter().cloned().collect()),
            ),
            OpenDeclView::Explicit { id, decl_name } => {
                OpenNamespace::renamed(decl_name.clone(), id.clone())
            }
            _ => unreachable!(),
        });
    }
    out
}

/// `computeIdQuery? doc ctx stx id`.
pub fn compute_id_query_q(
    doc: &EditableDocument,
    ctx: &ContextInfo,
    stx: &Syntax,
    id: &Name,
) -> Option<Query> {
    let pos = lean_calls::init::prelude::syntax_get_pos_q(stx, true)
        .get()
        .cloned()?;
    let tail_pos = lean_calls::init::prelude::syntax_get_tail_pos_q(stx, true)
        .get()
        .cloned()?;
    let cctx = ctx.to_command_context_info();
    let curr_ns = cctx.curr_namespace().clone();
    let open_decls = cctx.open_decls().clone();
    let identifier = lean_calls::init::data::to_string::name::to_string(id.clone(), true);
    let open_namespaces = LArray::from_vec(collect_open_namespaces(&curr_ns, &open_decls));
    let text = doc.to_editable_document_core().meta().text().clone();
    // `determineInsertion decl`.
    let determine_insertion = Closure::from_fn(1, move |mut args| {
        let decl = Name::from_obj(args.remove(0));
        let minimized = completion_utils_calls::minimize_global_identifier_in_context(
            curr_ns.clone(),
            &open_decls,
            decl,
        );
        let range = utf16_calls::utf8_range_to_lsp_range(
            text.clone(),
            Range::mk(pos.clone(), tail_pos.clone()),
        );
        let new_text = lean_calls::init::data::to_string::name::to_string(minimized.clone(), true);
        let edit = TextEdit::mk(
            range,
            new_text,
            lean_types::Option::none(),
            lean_types::Option::none(),
        );
        Insertion::mk(minimized, edit).into_obj()
    });
    Some(Query::mk(
        LeanModuleQuery::mk(identifier, open_namespaces),
        ctx.clone(),
        determine_insertion.into_obj(),
    ))
}

/// The compiled entries.
pub mod exports {
    use super::*;

    pub fn compare_ranges(r1: &Range, r2: &Range) -> u8 {
        match super::compare_ranges(r1, r2) {
            Ordering::Less => 0,
            Ordering::Equal => 1,
            Ordering::Greater => 2,
        }
    }
    pub fn collect_open_namespaces(
        current_namespace: Name,
        open_decls: List<OpenDecl>,
    ) -> LArray<OpenNamespace> {
        LArray::from_vec(super::collect_open_namespaces(
            &current_namespace,
            &open_decls,
        ))
    }
    pub fn compute_id_query_q(
        doc: EditableDocument,
        ctx: ContextInfo,
        stx: &Syntax,
        id: Name,
    ) -> lean_types::Option<Query> {
        lean_types::Option::from_option(super::compute_id_query_q(&doc, &ctx, stx, &id))
    }
}
