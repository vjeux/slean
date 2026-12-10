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

// ---------------------------------------------------------------------------------------------
// The unknown identifier ranges (`BaseIO`: values returned directly)

lean_obj::import! {
    /// `toSnapshotTree parsedSnap.elabSnap` (`waitUnknownIdentifierRanges`' specialization).
    fn to_snapshot_tree_elab(s: lean_obj::Obj) -> lean_types::lean::language::basic::SnapshotTree = "l_Lean_Language_toSnapshotTree___at___00Lean_Server_FileWorker_waitUnknownIdentifierRanges_spec__0";
    /// `SnapshotTree.foldInfosInRange tree requestedRange init f`.
    fn fold_infos_in_range(tree: lean_types::lean::language::basic::SnapshotTree, requested_range: Range, init: lean_obj::Obj, f: lean_obj::Obj) -> lean_types::Task<lean_obj::Obj> = "l_Lean_Language_SnapshotTree_foldInfosInRange___redArg";
    /// `toSnapshotTree doc.initSnap` (`waitAllUnknownIdentifierMessageRanges`' specialization).
    fn to_snapshot_tree_header(s: lean_obj::Obj) -> lean_types::lean::language::basic::SnapshotTree = "l_Lean_Language_toSnapshotTree___at___00Lean_Server_FileWorker_waitAllUnknownIdentifierMessageRanges_spec__2";
}

type RangeSet = lean_types::lean_std::data::tree_set::basic::TreeSet<Range>;

/// The auto-bound implicit usages an info fold collects: `fun ctx i acc => …` (a term info whose
/// expression is one of the context's auto-bound implicits, by its canonical range).
fn add_auto_implicit_usage(
    ctx: &ContextInfo,
    i: &lean_types::lean::elab::info_tree::types::Info,
    acc: RangeSet,
) -> RangeSet {
    use lean_containers::TreeSetExt as _;
    use lean_types::lean::elab::info_tree::types::{ElabInfoApi as _, InfoView, TermInfoApi as _};
    let InfoView::OfTermInfo { i: ti } = i.view() else {
        return acc;
    };
    let Some(r) = lean_calls::lean::syntax::syntax_get_range_q(ti.to_elab_info().stx(), true)
        .get()
        .cloned()
    else {
        return acc;
    };
    if !lean_calls::lean::expr::is_f_var(ti.expr()) {
        return acc;
    }
    if !ctx
        .auto_implicits()
        .iter()
        .any(|e| lean_calls::lean::expr::eqv(e, ti.expr()))
    {
        return acc;
    }
    acc.insert(compare_ranges, r)
}

fn range_set_to_vec(s: &RangeSet) -> Vec<Range> {
    use lean_containers::TreeSetExt as _;
    s.foldl(Vec::new(), |mut v, r| {
        v.push(r.clone());
        v
    })
}

/// Whether `msg` carries `unknownIdentifierMessageTag`, and its range: `⟨text.ofPosition msg.pos,
/// text.ofPosition (msg.endPos.getD msg.pos)⟩`.
fn unknown_identifier_range(
    text: &lean_types::lean::data::position::FileMap,
    msg: &lean_types::lean::message::BaseMessage<lean_types::lean::message::MessageData>,
) -> Option<Range> {
    use lean_types::lean::message::BaseMessageApi as _;
    let tag = lean_calls::lean::exception::UNKNOWN_IDENTIFIER_MESSAGE_TAG
        .get()
        .clone();
    let p = Closure::from_fn(1, move |mut a| {
        let n = Name::from_obj(a.remove(0));
        lean_obj::Obj::boxed((n == tag) as usize)
    });
    if !lean_calls::lean::message::has_tag(p.into_obj(), msg.data().clone()) {
        return None;
    }
    let start = lean_calls::lean::data::position::of_position(text, msg.pos().clone());
    let end_pos = msg
        .end_pos()
        .get()
        .cloned()
        .unwrap_or_else(|| msg.pos().clone());
    Some(Range::mk(
        start,
        lean_calls::lean::data::position::of_position(text, end_pos),
    ))
}

/// `waitUnknownIdentifierRanges doc requestedRange`.
pub fn wait_unknown_identifier_ranges(
    doc: &EditableDocument,
    requested_range: &Range,
) -> (Vec<Range>, bool) {
    use lean_containers::PersistentArrayExt as _;
    use lean_types::lean::language::lean::types::CommandParsedSnapshotApi as _;
    use lean_types::lean::message::MessageLogApi as _;
    let core = doc.to_editable_document_core();
    let text = core.meta().text().clone();
    let found = lean_calls::lean::language::lean::util::find_cmd_parsed_snap(
        core.init_snap().clone(),
        text.clone(),
        requested_range.start().clone(),
    );
    let Some(parsed_snap) = found.get().get().cloned() else {
        return (Vec::new(), false);
    };
    let tree = to_snapshot_tree_elab(parsed_snap.elab_snap().clone().into_obj());
    let msg_log = lean_calls::lean::language::lean::util::collect_messages_in_range(
        tree.clone(),
        requested_range.clone(),
    )
    .get()
    .clone();
    let mut ranges = msg_log.unreported().foldl(Vec::new(), |mut v, msg| {
        if let Some(r) = unknown_identifier_range(&text, msg) {
            if lean_calls::lean::syntax::overlaps(&r, requested_range, true, true) {
                v.push(r);
            }
        }
        v
    });
    let any = !ranges.is_empty();
    let f = Closure::from_fn(3, |mut a| {
        let acc = RangeSet::from_obj(a.remove(2));
        let i = lean_types::lean::elab::info_tree::types::Info::from_obj(a.remove(1));
        let ctx = ContextInfo::from_obj(a.remove(0));
        add_auto_implicit_usage(&ctx, &i, acc).into_obj()
    });
    use lean_containers::TreeSetExt as _;
    let usages = fold_infos_in_range(
        tree,
        requested_range.clone(),
        RangeSet::empty().into_obj(),
        f.into_obj(),
    );
    ranges.extend(range_set_to_vec(&RangeSet::from_obj(usages.get().clone())));
    (ranges, any)
}

/// `waitAllUnknownIdentifierMessageRanges doc`.
pub fn wait_all_unknown_identifier_message_ranges(doc: &EditableDocument) -> Vec<Range> {
    use lean_containers::{PersistentArrayExt as _, TreeSetExt as _};
    use lean_types::lean::language::basic::SnapshotApi as _;
    use lean_types::lean::message::MessageLogApi as _;
    let core = doc.to_editable_document_core();
    let text = core.meta().text().clone();
    let tree = to_snapshot_tree_header(core.init_snap().clone().into_obj());
    let snaps = lean_calls::lean::language::basic::get_all(tree);
    // `snaps.map (·.diagnostics.msgLog) |>.foldl (· ++ ·) {}`.
    let mut ranges = Vec::new();
    for snap in snaps.iter() {
        use lean_types::lean::language::basic::DiagnosticsApi as _;
        let log = snap.diagnostics().msg_log().clone();
        log.unreported().foldl((), |(), msg| {
            if let Some(r) = unknown_identifier_range(&text, msg) {
                ranges.push(r);
            }
        });
    }
    let cmd_snaps = lean_calls::lean::server::async_list::wait_all(core.cmd_snaps().clone());
    let (cmd_snaps, _) = {
        let p =
            crate::server::server_task::get(lean_types::lean::server::server_task::ServerTask::<
                lean_obj::Obj,
            >::from_obj(cmd_snaps.into_obj()));
        let p: lean_types::Prod<
            lean_types::List<lean_types::lean::server::snapshots::Snapshot>,
            lean_obj::Obj,
        > = Value::from_obj(p);
        (p.fst().clone(), ())
    };
    for snap in cmd_snaps.iter() {
        let f = Closure::from_fn(3, |mut a| {
            let acc = RangeSet::from_obj(a.remove(2));
            let i = lean_types::lean::elab::info_tree::types::Info::from_obj(a.remove(1));
            let ctx = ContextInfo::from_obj(a.remove(0));
            add_auto_implicit_usage(&ctx, &i, acc).into_obj()
        });
        let tree = lean_calls::lean::server::snapshots::info_tree(snap.clone());
        let usages: RangeSet = lean_calls::lean::elab::info_tree::util::fold_info(
            f.into_obj(),
            RangeSet::empty(),
            tree,
        );
        ranges.extend(range_set_to_vec(&usages));
    }
    ranges
}

/// `mkImportText ctx mod`: `import mod`, made `meta` (and then `public` outside private
/// declarations) inside a `meta` declaration, or `public` from a public scope.
pub fn mk_import_text(ctx: &ContextInfo, module: &Name) -> String {
    use lean_types::lean::elab::info_tree::types::CommandContextInfoApi as _;
    use lean_types::lean::environment::LeanEnvironmentApi as _;
    let mut text = format!(
        "import {}\n",
        lean_calls::init::data::to_string::name::to_string(module.clone(), true).as_str()
    );
    if let Some(parent_decl) = ctx.parent_decl_q().get() {
        let env = ctx.to_command_context_info().env().clone();
        if lean_calls::lean::compiler::meta_attr::is_marked_meta(env, parent_decl.clone()) {
            text = format!("meta {text}");
            if !lean_calls::lean::private_name::is_private_name(parent_decl) {
                text = format!("public {text}");
            }
        } else if ctx.to_command_context_info().env().is_exporting() {
            text = format!("public {text}");
        }
    }
    text
}

/// The compiled entries.
pub mod exports {

    pub fn mk_import_text(ctx: ContextInfo, module: Name) -> lean_obj::LString {
        lean_obj::LString::new(&super::mk_import_text(&ctx, &module))
    }

    pub fn wait_unknown_identifier_ranges(
        doc: EditableDocument,
        requested_range: Range,
    ) -> lean_types::Prod<LArray<Range>, lean_types::Boxed<bool>> {
        let (r, any) = super::wait_unknown_identifier_ranges(&doc, &requested_range);
        lean_types::Prod::new(LArray::from_vec(r), lean_types::Boxed::new(any))
    }
    pub fn wait_all_unknown_identifier_message_ranges(doc: EditableDocument) -> LArray<Range> {
        LArray::from_vec(super::wait_all_unknown_identifier_message_ranges(&doc))
    }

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
