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

/// `determineInsertion decl := { fullName := decl, edit := { range := text.utf8RangeToLspRange
/// ⟨pos, tailPos⟩, newText := decl.getString! } }` (the dot queries).
fn dot_insertion(
    text: lean_types::lean::data::position::FileMap,
    pos: lean_types::init::prelude::PosRaw,
    tail_pos: lean_types::init::prelude::PosRaw,
) -> lean_obj::Obj {
    Closure::from_fn(1, move |mut args| {
        let decl = Name::from_obj(args.remove(0));
        let range = utf16_calls::utf8_range_to_lsp_range(
            text.clone(),
            Range::mk(pos.clone(), tail_pos.clone()),
        );
        let new_text = lean_calls::lean::data::name::get_string_bang(&decl);
        let edit = TextEdit::mk(
            range,
            new_text,
            lean_types::Option::none(),
            lean_types::Option::none(),
        );
        Insertion::mk(decl, edit).into_obj()
    })
    .into_obj()
}

fn all_except(
    type_names: &LArray<Name>,
) -> LArray<lean_types::lean::data::lsp::internal::OpenNamespace> {
    use lean_types::lean::data::lsp::internal::OpenNamespace;
    LArray::from_vec(
        type_names
            .iter()
            .map(|n| OpenNamespace::all_except(n.clone(), LArray::new()))
            .collect(),
    )
}

/// `computeDotQuery? doc ctx ti` (IO).
pub fn compute_dot_query_q(
    doc: &EditableDocument,
    ctx: &ContextInfo,
    ti: &lean_types::lean::elab::info_tree::types::TermInfo,
) -> Result<Option<Query>, lean_types::init::system::io_error::Error> {
    use lean_types::lean::elab::info_tree::types::{ElabInfoApi as _, TermInfoApi as _};
    let text = doc.to_editable_document_core().meta().text().clone();
    let stx = ti.to_elab_info().stx();
    let Some(pos) = lean_calls::init::prelude::syntax_get_pos_q(stx, true)
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    let Some(tail_pos) = lean_calls::init::prelude::syntax_get_tail_pos_q(stx, true)
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    let e = ti.expr().clone();
    let act = Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(0, move |m, _| {
        // `try return some (← getDotCompletionTypeNames (← instantiateMVars (← inferType ti.expr)))
        // catch _ => return none`.
        let r: Result<lean_types::Option<LArray<Name>>, lean_types::lean::exception::Exception> =
            lean_obj::except::try_catch(
                m,
                |m| {
                    use slean_meta::prelude::MetaOps as _;
                    let ty = slean_meta::imports::infer_type(m, e.clone())?;
                    let ty = m.instantiate_mvars(ty);
                    let names = completion_utils_calls::get_dot_completion_type_names(m, ty)?;
                    Ok(lean_types::Option::some(names))
                },
                |_, _| Ok(lean_types::Option::none()),
            );
        r.map(Value::into_obj).map_err(Value::into_obj)
    });
    let type_names: lean_types::Option<LArray<Name>> =
        lean_calls::lean::elab::info_tree::main::context_info_run_meta_m(
            ctx.clone(),
            ti.lctx().clone(),
            act.into_obj(),
        )?;
    let Some(type_names) = type_names.get().cloned() else {
        return Ok(None);
    };
    if type_names.is_empty() {
        return Ok(None);
    }
    let identifier =
        lean_calls::init::data::string::basic::raw_extract(text.source(), &pos, &tail_pos);
    Ok(Some(Query::mk(
        LeanModuleQuery::mk(identifier, all_except(&type_names)),
        ctx.clone(),
        dot_insertion(text, pos, tail_pos),
    )))
}

/// `computeDotIdQuery? doc ctx stx id lctx expectedType?` (IO).
pub fn compute_dot_id_query_q(
    doc: &EditableDocument,
    ctx: &ContextInfo,
    stx: &Syntax,
    id: &Name,
    lctx: &lean_types::lean::local_context::LocalContext,
    expected_type_q: Option<lean_types::lean::expr::Expr>,
) -> Result<Option<Query>, lean_types::init::system::io_error::Error> {
    let Some(pos) = lean_calls::init::prelude::syntax_get_pos_q(stx, true)
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    let Some(tail_pos) = lean_calls::init::prelude::syntax_get_tail_pos_q(stx, true)
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    let Some(expected_type) = expected_type_q else {
        return Ok(None);
    };
    let act = Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(0, move |m, _| {
        completion_utils_calls::get_dot_id_completion_type_names(m, expected_type.clone())
            .map(Value::into_obj)
            .map_err(Value::into_obj)
    });
    let type_names: LArray<Name> =
        lean_calls::lean::elab::info_tree::main::context_info_run_meta_m(
            ctx.clone(),
            lctx.clone(),
            act.into_obj(),
        )?;
    if type_names.is_empty() {
        return Ok(None);
    }
    let text = doc.to_editable_document_core().meta().text().clone();
    let identifier = lean_calls::init::data::to_string::name::to_string(id.clone(), true);
    Ok(Some(Query::mk(
        LeanModuleQuery::mk(identifier, all_except(&type_names)),
        ctx.clone(),
        dot_insertion(text, pos, tail_pos),
    )))
}

/// `computeQueries doc requestedPos` (`RequestM`, the context last).
pub fn compute_queries(
    doc: &EditableDocument,
    requested_pos: &lean_types::init::prelude::PosRaw,
    _rc: &lean_types::lean::server::requests::RequestContext,
) -> Result<Vec<Query>, lean_types::lean::server::requests::RequestError> {
    use lean_types::lean::elab::info_tree::types::CompletionInfoView;
    use lean_types::lean::server::completion::completion_utils::ContextualizedCompletionInfoApi as _;
    let core = doc.to_editable_document_core();
    let text = core.meta().text().clone();
    let found = lean_calls::lean::language::lean::util::find_cmd_data_at_pos(
        core.init_snap().clone(),
        text.clone(),
        requested_pos.clone(),
        true,
    );
    let Some(found) = found.get().get().cloned() else {
        return Ok(Vec::new());
    };
    let (stx, info_tree) = (found.fst().clone(), found.snd().clone());
    let partitions = lean_calls::lean::server::completion::completion_info_selection::find_prioritized_completion_partitions_at(
        text,
        requested_pos.clone(),
        stx,
        info_tree,
    );
    let lift = |r: Result<Option<Query>, lean_types::init::system::io_error::Error>| {
        r.map_err(crate::server::requests::request_error_of_io_error)
    };
    let mut queries = Vec::new();
    for partition in partitions.fst().iter() {
        for p in partition.iter() {
            let i = p.fst();
            let query = match i.info().view() {
                CompletionInfoView::Id { stx, id, .. } => compute_id_query_q(doc, i.ctx(), stx, id),
                CompletionInfoView::Dot { term_info, .. } => {
                    lift(compute_dot_query_q(doc, i.ctx(), term_info))?
                }
                CompletionInfoView::DotId {
                    stx,
                    id,
                    lctx,
                    expected_type_q,
                } => lift(compute_dot_id_query_q(
                    doc,
                    i.ctx(),
                    stx,
                    id,
                    lctx,
                    expected_type_q.get().cloned(),
                ))?,
                _ => None,
            };
            if let Some(q) = query {
                queries.push(q);
            }
        }
        if !queries.is_empty() {
            break;
        }
    }
    Ok(queries)
}

/// `mkUnknownIdentifierCodeActionData params name`.
pub fn mk_unknown_identifier_code_action_data(
    params: lean_types::lean::data::lsp::code_actions::CodeActionParams,
    name: Name,
) -> lean_types::lean::server::code_actions::basic::CodeActionResolveData {
    use lean_types::lean::server::code_actions::basic::{
        CodeActionResolveData, CodeActionResolveDataApi as _,
    };
    CodeActionResolveData::mk(params, name, lean_obj::Nat::small(0))
}

/// `importAllUnknownIdentifiersCodeAction params kind`.
pub fn import_all_unknown_identifiers_code_action(
    params: lean_types::lean::data::lsp::code_actions::CodeActionParams,
    kind: lean_obj::LString,
) -> lean_types::lean::data::lsp::code_actions::CodeAction {
    use lean_types::lean::data::lsp::basic::{PartialResultParams, WorkDoneProgressParams};
    use lean_types::lean::data::lsp::code_actions::{CodeAction, CodeActionApi as _};
    let provider = Name::str(
        Name::anonymous(),
        lean_obj::LString::new("allUnknownIdentifiers"),
    );
    let data = crate::server::code_actions::handlers::code_action_resolve_data_to_json(
        &mk_unknown_identifier_code_action_data(params, provider),
    );
    CodeAction::mk(
        WorkDoneProgressParams::mk(lean_types::Option::none()),
        PartialResultParams::mk(lean_types::Option::none()),
        lean_obj::LString::new("Import all unambiguous unknown identifiers"),
        lean_types::Option::some(kind),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::some(data),
    )
}

/// The compiled entries.
pub mod exports {

    pub fn compute_dot_query_q(
        doc: EditableDocument,
        ctx: ContextInfo,
        ti: lean_types::lean::elab::info_tree::types::TermInfo,
    ) -> Result<lean_types::Option<Query>, lean_types::init::system::io_error::Error> {
        Ok(lean_types::Option::from_option(super::compute_dot_query_q(
            &doc, &ctx, &ti,
        )?))
    }
    pub fn compute_dot_id_query_q(
        doc: EditableDocument,
        ctx: ContextInfo,
        stx: &Syntax,
        id: Name,
        lctx: lean_types::lean::local_context::LocalContext,
        expected_type_q: lean_types::Option<lean_types::lean::expr::Expr>,
    ) -> Result<lean_types::Option<Query>, lean_types::init::system::io_error::Error> {
        Ok(lean_types::Option::from_option(
            super::compute_dot_id_query_q(
                &doc,
                &ctx,
                stx,
                &id,
                &lctx,
                expected_type_q.get().cloned(),
            )?,
        ))
    }
    pub fn compute_queries(
        doc: EditableDocument,
        requested_pos: lean_types::init::prelude::PosRaw,
        rc: &lean_types::lean::server::requests::RequestContext,
    ) -> Result<LArray<Query>, lean_types::lean::server::requests::RequestError> {
        Ok(LArray::from_vec(super::compute_queries(
            &doc,
            &requested_pos,
            rc,
        )?))
    }
    pub fn mk_unknown_identifier_code_action_data(
        params: lean_types::lean::data::lsp::code_actions::CodeActionParams,
        name: Name,
    ) -> lean_types::lean::server::code_actions::basic::CodeActionResolveData {
        super::mk_unknown_identifier_code_action_data(params, name)
    }
    pub fn import_all_unknown_identifiers_code_action(
        params: lean_types::lean::data::lsp::code_actions::CodeActionParams,
        kind: lean_obj::LString,
    ) -> lean_types::lean::data::lsp::code_actions::CodeAction {
        super::import_all_unknown_identifiers_code_action(params, kind)
    }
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
