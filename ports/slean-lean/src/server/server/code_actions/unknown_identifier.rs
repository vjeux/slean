//! Port of Lean v4.36.0's `src/Lean/Server/CodeActions/UnknownIdentifier.lean` (Copyright Lean
//! FRO, Apache 2.0) on SAFETY.md's safe API, first part: `compareRanges`,
//! `collectOpenNamespaces` and `computeIdQuery?`. The snapshot and request functions
//! (`waitUnknownIdentifierRanges`, `computeDotQuery?`, the code action handlers and providers)
//! stay compiled.

#![forbid(unsafe_code)]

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
        ns = crate::data::data::name::get_prefix(&ns);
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
    let pos = slean_init::core_data::init::prelude::syntax_get_pos_q(stx, true)
        .get()
        .cloned()?;
    let tail_pos = slean_init::core_data::init::prelude::syntax_get_tail_pos_q(stx, true)
        .get()
        .cloned()?;
    let cctx = ctx.to_command_context_info();
    let curr_ns = cctx.curr_namespace().clone();
    let open_decls = cctx.open_decls().clone();
    let identifier =
        slean_init::core_data::init::data::to_string::name::name_to_string(id.clone(), true);
    let open_namespaces = LArray::from_vec(collect_open_namespaces(&curr_ns, &open_decls));
    let text = doc.to_editable_document_core().meta().text().clone();
    // `determineInsertion decl`: the namespace, open declarations, file map and positions are
    // the closure's captures (spec 003 FR13).
    let determine_insertion = Closure::from_fn_with(
        vec![
            curr_ns.into_obj(),
            open_decls.into_obj(),
            text.into_obj(),
            pos.into_obj(),
            tail_pos.into_obj(),
        ],
        1,
        |caps, mut args| {
            let decl = Name::from_obj(args.remove(0));
            let minimized =
                crate::server::server::completion::completion_utils::minimize_global_identifier_in_context(
                    Name::cast_ref(&caps[0]).clone(),
                    List::<OpenDecl>::cast_ref(&caps[1]),
                    decl,
                );
            let range = crate::data::data::lsp_utf16::utf8_range_to_lsp_range(
                lean_types::lean::data::position::FileMap::cast_ref(&caps[2]).clone(),
                Range::mk(
                    lean_types::init::prelude::PosRaw::cast_ref(&caps[3]).clone(),
                    lean_types::init::prelude::PosRaw::cast_ref(&caps[4]).clone(),
                ),
            );
            let new_text = slean_init::core_data::init::data::to_string::name::name_to_string(
                minimized.clone(),
                true,
            );
            let edit = TextEdit::mk(
                range,
                new_text,
                lean_types::Option::none(),
                lean_types::Option::none(),
            );
            Insertion::mk(minimized, edit).into_obj()
        },
    );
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
    // The file map and positions are the closure's captures (spec 003 FR13).
    let caps = vec![text.into_obj(), pos.into_obj(), tail_pos.into_obj()];
    Closure::from_fn_with(caps, 1, |caps, mut args| {
        let decl = Name::from_obj(args.remove(0));
        let range = crate::data::data::lsp_utf16::utf8_range_to_lsp_range(
            lean_types::lean::data::position::FileMap::cast_ref(&caps[0]).clone(),
            Range::mk(
                lean_types::init::prelude::PosRaw::cast_ref(&caps[1]).clone(),
                lean_types::init::prelude::PosRaw::cast_ref(&caps[2]).clone(),
            ),
        );
        let new_text = crate::data::data::name::get_string_bang(&decl);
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
    let Some(pos) = slean_init::core_data::init::prelude::syntax_get_pos_q(stx, true)
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    let Some(tail_pos) = slean_init::core_data::init::prelude::syntax_get_tail_pos_q(stx, true)
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    // The term is the closure's capture (spec 003 FR13).
    let act = Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        vec![ti.expr().clone().into_obj()],
        0,
        |m, caps, _| {
            let e = lean_types::lean::expr::Expr::cast_ref(&caps[0]);
            // `try return some (← getDotCompletionTypeNames (← instantiateMVars (← inferType ti.expr)))
            // catch _ => return none`.
            let r: Result<
                lean_types::Option<LArray<Name>>,
                lean_types::lean::exception::Exception,
            > = lean_obj::except::try_catch(
                m,
                |m| {
                    use crate::meta::prelude::MetaOps as _;
                    let ty = crate::meta::imports::infer_type(m, e.clone())?;
                    let ty = m.instantiate_mvars(ty);
                    let names =
                        crate::server::server::completion::completion_utils::get_dot_completion_type_names(
                            m, ty,
                        )?;
                    Ok(lean_types::Option::some(names))
                },
                |_, _| Ok(lean_types::Option::none()),
            );
            r.map(Value::into_obj).map_err(Value::into_obj)
        },
    );
    let type_names: lean_types::Option<LArray<Name>> =
        ::lean_obj::retype(crate::elab::info_tree::main::context_info_run_meta_m(
            ctx.clone(),
            ti.lctx().clone(),
            act.into_obj(),
        )?);
    let Some(type_names) = type_names.get().cloned() else {
        return Ok(None);
    };
    if type_names.is_empty() {
        return Ok(None);
    }
    let identifier = slean_rt::string::utf8_extract(
        text.source(),
        ::lean_obj::retype_ref(&pos),
        ::lean_obj::retype_ref(&tail_pos),
    );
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
    let Some(pos) = slean_init::core_data::init::prelude::syntax_get_pos_q(stx, true)
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    let Some(tail_pos) = slean_init::core_data::init::prelude::syntax_get_tail_pos_q(stx, true)
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    let Some(expected_type) = expected_type_q else {
        return Ok(None);
    };
    // The expected type is the closure's capture (spec 003 FR13).
    let act = Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        vec![expected_type.into_obj()],
        0,
        |m, caps, _| {
            crate::server::server::completion::completion_utils::get_dot_id_completion_type_names(
                m,
                lean_types::lean::expr::Expr::cast_ref(&caps[0]).clone(),
            )
            .map(Value::into_obj)
            .map_err(Value::into_obj)
        },
    );
    let type_names: LArray<Name> =
        ::lean_obj::retype(crate::elab::info_tree::main::context_info_run_meta_m(
            ctx.clone(),
            lctx.clone(),
            act.into_obj(),
        )?);
    if type_names.is_empty() {
        return Ok(None);
    }
    let text = doc.to_editable_document_core().meta().text().clone();
    let identifier =
        slean_init::core_data::init::data::to_string::name::name_to_string(id.clone(), true);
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
    let found = crate::server::server::requests::find::find_cmd_data_at_pos_task(
        core.init_snap().clone(),
        text.clone(),
        requested_pos.clone(),
        true,
    );
    let Some(found) = found.get().get().cloned() else {
        return Ok(Vec::new());
    };
    let (stx, info_tree) = (found.fst().clone(), found.snd().clone());
    let partitions = crate::server::server::completion::completion_info_selection::find_prioritized_completion_partitions_at(
        text,
        requested_pos.clone(),
        stx,
        info_tree,
    );
    let lift = |r: Result<Option<Query>, lean_types::init::system::io_error::Error>| {
        r.map_err(crate::server::server::requests::request_error_of_io_error)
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
    let data = crate::server::server::code_actions::handlers::code_action_resolve_data_to_json(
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

/// `toSnapshotTree parsedSnap.elabSnap` (a `CommandElaboratingSnapshot`).
fn to_snapshot_tree_elab(s: lean_obj::Obj) -> lean_types::lean::language::basic::SnapshotTree {
    crate::elab::language::basic::to_snapshot_tree(
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(crate::lean_globals::lean::language::lean::types::INST_TO_SNAPSHOT_TREE_COMMAND_ELABORATING_SNAPSHOT
            .get()
            .clone())),
        lean_obj::Value::from_obj(s),
    )
}

/// `SnapshotTree.foldInfosInRange tree requestedRange init f`.
fn fold_infos_in_range(
    tree: lean_types::lean::language::basic::SnapshotTree,
    requested_range: Range,
    init: lean_obj::Obj,
    f: lean_obj::Obj,
) -> lean_types::Task<lean_obj::Obj> {
    use lean_types::lean::server::server_task::ServerTaskApi;
    crate::server::server::requests::find::snapshot_tree_fold_infos_in_range(
        tree,
        requested_range,
        init,
        f,
    )
    .task()
    .clone()
}

/// `toSnapshotTree doc.initSnap` (a `HeaderParsedSnapshot`).
fn to_snapshot_tree_header(s: lean_obj::Obj) -> lean_types::lean::language::basic::SnapshotTree {
    crate::elab::language::basic::to_snapshot_tree(
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(
            crate::lean_globals::lean::language::lean::types::INST_TO_SNAPSHOT_TREE_HEADER_PARSED_SNAPSHOT
                .get()
                .clone(),
        )),
        lean_obj::Value::from_obj(s),
    )
}

type RangeSet = lean_types::lean_std::data::tree_set::basic::TreeSet<Range>;

/// The auto-bound implicit usages an info fold collects: `fun ctx i acc => …` (a term info whose
/// expression is one of the context's auto-bound implicits, by its canonical range).
fn add_auto_implicit_usage(
    ctx: &ContextInfo,
    i: &lean_types::lean::elab::info_tree::types::Info,
    acc: RangeSet,
) -> RangeSet {
    use lean_types::lean::elab::info_tree::types::{ElabInfoApi as _, InfoView, TermInfoApi as _};
    use slean_rt::containers::TreeSetExt as _;
    let InfoView::OfTermInfo { i: ti } = i.view() else {
        return acc;
    };
    let Some(r) = crate::data::vocab::syntax::get_range_q(ti.to_elab_info().stx(), true)
        .get()
        .cloned()
    else {
        return acc;
    };
    if !crate::data::vocab::expr::is_fvar(ti.expr()) {
        return acc;
    }
    if !ctx
        .auto_implicits()
        .iter()
        .any(|e| slean_leanobj::expr_eq::expr_eqv(e, ti.expr()))
    {
        return acc;
    }
    acc.insert(compare_ranges, r)
}

fn range_set_to_vec(s: &RangeSet) -> Vec<Range> {
    use slean_rt::containers::TreeSetExt as _;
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
    let tag = crate::lean_globals::lean::exception::UNKNOWN_IDENTIFIER_MESSAGE_TAG
        .get()
        .clone();
    // The tag is the closure's capture (spec 003 FR13).
    let p = Closure::from_fn_with(vec![tag.into_obj()], 1, |caps, mut a| {
        let n = Name::from_obj(a.remove(0));
        lean_obj::Obj::boxed((n == *Name::cast_ref(&caps[0])) as usize)
    });
    if !crate::data::vocab::message::has_tag(p.into_obj(), msg.data().clone()) {
        return None;
    }
    let start = crate::data::data::position::of_position(text, msg.pos().clone());
    let end_pos = msg
        .end_pos()
        .get()
        .cloned()
        .unwrap_or_else(|| msg.pos().clone());
    Some(Range::mk(
        start,
        crate::data::data::position::of_position(text, end_pos),
    ))
}

/// `waitUnknownIdentifierRanges doc requestedRange`.
pub fn wait_unknown_identifier_ranges(
    doc: &EditableDocument,
    requested_range: &Range,
) -> (Vec<Range>, bool) {
    use lean_types::lean::language::lean::types::CommandParsedSnapshotApi as _;
    use lean_types::lean::message::MessageLogApi as _;
    use slean_rt::containers::PersistentArrayExt as _;
    let core = doc.to_editable_document_core();
    let text = core.meta().text().clone();
    let found = crate::server::server::requests::find::find_cmd_parsed_snap_task(
        core.init_snap().clone(),
        text.clone(),
        requested_range.start().clone(),
    );
    let Some(parsed_snap) = found.get().get().cloned() else {
        return (Vec::new(), false);
    };
    let tree = to_snapshot_tree_elab(parsed_snap.elab_snap().clone().into_obj());
    let msg_log = {
        use lean_types::lean::server::server_task::ServerTaskApi;
        crate::server::server::requests::find::snapshot_tree_collect_messages_in_range(
            tree.clone(),
            requested_range.clone(),
        )
        .task()
        .get()
        .clone()
    };
    let mut ranges = msg_log.unreported().foldl(Vec::new(), |mut v, msg| {
        if let Some(r) = unknown_identifier_range(&text, msg)
            && crate::data::vocab::syntax::range_overlaps(&r, requested_range, true, true)
        {
            v.push(r);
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
    use slean_rt::containers::TreeSetExt as _;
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
    use lean_types::lean::language::basic::SnapshotApi as _;
    use lean_types::lean::message::MessageLogApi as _;
    use slean_rt::containers::{PersistentArrayExt as _, TreeSetExt as _};
    let core = doc.to_editable_document_core();
    let text = core.meta().text().clone();
    let tree = to_snapshot_tree_header(core.init_snap().clone().into_obj());
    let snaps = crate::elab::language::basic::get_all(tree);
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
    let cmd_snaps = crate::server::server::async_list::wait_all(::lean_obj::Value::from_obj(
        ::lean_obj::Value::into_obj(core.cmd_snaps().clone()),
    ));
    let (cmd_snaps, _) = {
        let p = crate::server::server::server_task::get(
            lean_types::lean::server::server_task::ServerTask::<lean_obj::Obj>::from_obj(
                cmd_snaps.into_obj(),
            ),
        );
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
        let tree = crate::server::server::snapshots::snapshot_info_tree(snap.clone());
        let usages: RangeSet = ::lean_obj::retype(crate::elab::info_tree::util::fold_info(
            f.into_obj(),
            ::lean_obj::retype(RangeSet::empty()),
            tree,
        ));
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
        slean_init::core_data::init::data::to_string::name::name_to_string(module.clone(), true)
            .as_str()
    );
    if let Some(parent_decl) = ctx.parent_decl_q().get() {
        let env = ctx.to_command_context_info().env().clone();
        if crate::compiler_ir::compiler::meta_attr::is_marked_meta(env, parent_decl.clone()) {
            text = format!("meta {text}");
            if !crate::core::private_name::is_private_name(parent_decl) {
                text = format!("public {text}");
            }
        } else if ctx.to_command_context_info().env().is_exporting() {
            text = format!("public {text}");
        }
    }
    text
}

// ---------------------------------------------------------------------------------------------
// The handlers

use lean_types::lean::data::lsp::code_actions::{CodeAction, CodeActionParams};
use lean_types::lean::data::lsp::internal::{
    LeanIdentifier, LeanQueryModuleParams, LeanQueryModuleResponse,
};
use lean_types::lean::server::requests::{RequestContext, RequestError};

/// `RequestM.sendServerRequest LeanQueryModuleParams LeanQueryModuleResponse "$/lean/queryModule"
/// { sourceRequestID := id, queries := queries.map (·.toLeanModuleQuery) }`.
fn send_query_module(
    id: &lean_types::lean::data::json_rpc::RequestID,
    queries: &[Query],
    rc: &RequestContext,
) -> Result<lean_types::lean::server::server_task::ServerTask<lean_obj::Obj>, RequestError> {
    let module_queries = LArray::from_vec(
        queries
            .iter()
            .map(|q| q.to_lean_module_query().clone())
            .collect(),
    );
    let params = LeanQueryModuleParams::mk(id.clone(), module_queries);
    crate::server::server::requests::request_m_send_server_request(
        Value::from_obj(
            crate::lean_globals::lean::data::lsp::internal::INST_TO_JSON_LEAN_QUERY_MODULE_PARAMS
                .get()
                .clone()
                .into_obj(),
        ),
        Value::from_obj(
            crate::lean_globals::lean::data::lsp::internal::INST_FROM_JSON_LEAN_QUERY_MODULE_RESPONSE
                .get()
                .clone()
                .into_obj(),
        ),
        &Value::from_obj(
            crate::lean_globals::lean::data::lsp::internal::INST_INHABITED_LEAN_QUERY_MODULE_RESPONSE
                .get()
                .clone()
                .into_obj(),
        ),
        lean_obj::LString::new("$/lean/queryModule"),
        params.into_obj(),
        rc,
    )
}

/// The response's results when it is `.success`.
fn query_module_results(r: lean_obj::Obj) -> Option<LArray<LArray<LeanIdentifier>>> {
    use lean_types::lean::data::lsp::internal::LeanQueryModuleResponseApi as _;
    use lean_types::lean::server::requests::{ServerRequestResponse, ServerRequestResponseView};
    match ServerRequestResponse::<LeanQueryModuleResponse>::from_obj(r).view() {
        ServerRequestResponseView::Success { response } => Some(response.query_results().clone()),
        _ => None,
    }
}

/// `importInsertionRange`: the line after the header, or the file's start.
fn import_insertion_range(doc: &EditableDocument) -> lean_types::lean::data::lsp::basic_aux::Range {
    use lean_types::lean::data::lsp::basic_aux::{Position, PositionApi as _, Range as LspRange};
    use lean_types::lean::language::lean::types::HeaderParsedSnapshotApi as _;
    let core = doc.to_editable_document_core();
    let text = core.meta().text().clone();
    let pos = match slean_init::core_data::init::prelude::syntax_get_tail_pos_q(
        core.init_snap().stx(),
        false,
    )
    .get()
    {
        Some(tail) => {
            let p = crate::data::data::lsp_utf16::utf8_pos_to_lsp_pos(text, tail);
            Position::mk(
                p.line().add(&lean_obj::Nat::small(1)),
                lean_obj::Nat::small(0),
            )
        }
        None => Position::mk(lean_obj::Nat::small(0), lean_obj::Nat::small(0)),
    };
    LspRange::mk(pos.clone(), pos)
}

fn text_edit(
    range: lean_types::lean::data::lsp::basic_aux::Range,
    new_text: lean_obj::LString,
) -> TextEdit {
    TextEdit::mk(
        range,
        new_text,
        lean_types::Option::none(),
        lean_types::Option::none(),
    )
}

fn workspace_edit(
    doc: &EditableDocument,
    edits: Vec<TextEdit>,
) -> lean_types::lean::data::lsp::basic::WorkspaceEdit {
    use lean_types::lean::data::lsp::basic::TextDocumentEdit;
    let tde = TextDocumentEdit::mk(
        crate::server::server::file_worker::utils::editable_document_versioned_identifier(
            doc.clone(),
        ),
        LArray::from_vec(edits),
    );
    crate::data::data::lsp::workspace_edit_of_text_document_edit(tde)
}

fn code_action(
    title: String,
    kind: &lean_obj::LString,
    edit: lean_types::lean::data::lsp::basic::WorkspaceEdit,
    data: lean_types::lean::data::json::basic::Json,
) -> CodeAction {
    use lean_types::lean::data::lsp::basic::{PartialResultParams, WorkDoneProgressParams};
    use lean_types::lean::data::lsp::code_actions::CodeActionApi as _;
    CodeAction::mk(
        WorkDoneProgressParams::mk(lean_types::Option::none()),
        PartialResultParams::mk(lean_types::Option::none()),
        lean_obj::LString::new(&title),
        lean_types::Option::some(kind.clone()),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::some(edit),
        lean_types::Option::none(),
        lean_types::Option::some(data),
    )
}

fn name_str(n: &Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
        .as_str()
        .to_string()
}

fn env_of(ctx: &ContextInfo) -> lean_types::lean::environment::LeanEnvironment {
    ctx.to_command_context_info().env().clone()
}

/// `handleUnknownIdentifierCodeAction id params requestedRange kind` (`RequestM`).
pub fn handle_unknown_identifier_code_action(
    id: &lean_types::lean::data::json_rpc::RequestID,
    params: &CodeActionParams,
    requested_range: &Range,
    kind: &lean_obj::LString,
    rc: &RequestContext,
) -> Result<Vec<CodeAction>, RequestError> {
    use lean_types::lean::server::code_actions::unknown_identifier::InsertionApi as _;
    use lean_types::lean::server::requests::RequestContextApi as _;
    let doc = rc.doc().clone();
    let queries = compute_queries(&doc, requested_range.stop(), rc)?;
    if queries.is_empty() {
        return Ok(Vec::new());
    }
    let response_task = send_query_module(id, &queries, rc)?;
    let inl = Closure::from_fn(1, |mut a| {
        lean_obj::Obj::new_ctor(0, [a.remove(0)], 0).finish()
    });
    let inr = Closure::from_fn(1, |mut a| {
        lean_obj::Obj::new_ctor(1, [a.remove(0)], 0).finish()
    });
    let cancel_task =
        crate::server::server::request_cancellation::request_cancellation_token_request_cancellation_task(
            rc.cancel_tk(),
        );
    let tasks = List::from_vec(vec![
        crate::server::server::server_task::map_cheap(inl.into_obj(), response_task),
        crate::server::server::server_task::map_cheap(inr.into_obj(), cancel_task),
    ]);
    let r = crate::server::server::server_task::wait_any(tasks);
    let response = match r.ctor() {
        Some(c) if c.tag() == 0 => query_module_results(c.field(0).clone()),
        _ => None,
    };
    let Some(query_results) = response else {
        crate::server::server::requests::request_m_check_cancelled(rc)?;
        return Ok(Vec::new());
    };
    let range = import_insertion_range(&doc);
    let mut actions = Vec::new();
    let mut has_unambiguous = false;
    if query_results.is_empty() {
        return Ok(Vec::new());
    }
    let data = || {
        crate::server::server::code_actions::handlers::code_action_resolve_data_to_json(
            &mk_unknown_identifier_code_action_data(
                params.clone(),
                Name::str(
                    Name::anonymous(),
                    lean_obj::LString::new("unknownIdentifiers"),
                ),
            ),
        )
    };
    for (query, result) in queries.iter().zip(query_results.iter()) {
        let env = env_of(query.ctx());
        for ident in result.iter() {
            let (module, decl) = (ident.module(), ident.decl());
            let in_env = crate::env::environment::contains(env.clone(), decl.clone(), true);
            if !in_env && *module == crate::env::environment::main_module(&env) {
                continue;
            }
            let insertion = Insertion::from_obj(
                Closure::from_obj(query.determine_insertion().clone())
                    .apply(vec![decl.clone().into_obj()]),
            );
            if !in_env {
                let import = text_edit(
                    range.clone(),
                    lean_obj::LString::new(&mk_import_text(query.ctx(), module)),
                );
                actions.push(code_action(
                    format!(
                        "Import {} from {}",
                        name_str(insertion.full_name()),
                        name_str(module)
                    ),
                    kind,
                    workspace_edit(&doc, vec![import, insertion.edit().clone()]),
                    data(),
                ));
                if ident.is_exact_match() {
                    has_unambiguous = true;
                }
            } else {
                actions.push(code_action(
                    format!("Change to {}", name_str(insertion.full_name())),
                    kind,
                    workspace_edit(&doc, vec![insertion.edit().clone()]),
                    data(),
                ));
            }
        }
    }
    if has_unambiguous {
        actions.push(import_all_unknown_identifiers_code_action(
            params.clone(),
            lean_obj::LString::new("quickfix"),
        ));
    }
    Ok(actions)
}

/// `handleResolveImportAllUnknownIdentifiersCodeAction? id action unknownIdentifierRanges`
/// (`RequestM`).
pub fn handle_resolve_import_all_unknown_identifiers_code_action_q(
    id: &lean_types::lean::data::json_rpc::RequestID,
    action: &CodeAction,
    unknown_identifier_ranges: &[Range],
    rc: &RequestContext,
) -> Result<Option<CodeAction>, RequestError> {
    use lean_types::lean::data::lsp::code_actions::CodeActionApi as _;
    use lean_types::lean::server::code_actions::unknown_identifier::InsertionApi as _;
    use lean_types::lean::server::requests::RequestContextApi as _;
    let doc = rc.doc().clone();
    let mut queries = Vec::new();
    for r in unknown_identifier_ranges {
        queries.extend(compute_queries(&doc, r.stop(), rc)?);
    }
    if queries.is_empty() {
        return Ok(None);
    }
    let response_task = send_query_module(id, &queries, rc)?;
    let Some(query_results) =
        query_module_results(crate::server::server::server_task::get(response_task))
    else {
        return Ok(None);
    };
    let range = import_insertion_range(&doc);
    let mut edits = Vec::new();
    let mut imports: Vec<Name> = Vec::new();
    for (q, result) in queries.iter().zip(query_results.iter()) {
        let env = env_of(q.ctx());
        let Some(ident) = result.iter().find(|i| {
            i.is_exact_match()
                && !crate::env::environment::contains(env.clone(), i.decl().clone(), true)
        }) else {
            continue;
        };
        let (module, decl) = (ident.module().clone(), ident.decl().clone());
        if module == crate::env::environment::main_module(&env) {
            continue;
        }
        let insertion = Insertion::from_obj(
            Closure::from_obj(q.determine_insertion().clone()).apply(vec![decl.into_obj()]),
        );
        if !imports.contains(&module) {
            edits.push(text_edit(
                range.clone(),
                lean_obj::LString::new(&mk_import_text(q.ctx(), &module)),
            ));
        }
        edits.push(insertion.edit().clone());
        imports.push(module);
    }
    Ok(Some(action.clone().with_edit_q(lean_types::Option::some(
        workspace_edit(&doc, edits),
    ))))
}

/// The compiled entries.
pub mod exports {

    #[lean_obj::lean_export("Lean.Server.FileWorker.handleUnknownIdentifierCodeAction", io, boxed)]
    pub fn handle_unknown_identifier_code_action(
        id: lean_types::lean::data::json_rpc::RequestID,
        params: CodeActionParams,
        requested_range: Range,
        kind: lean_obj::LString,
        rc: &RequestContext,
    ) -> Result<LArray<CodeAction>, RequestError> {
        Ok(LArray::from_vec(
            super::handle_unknown_identifier_code_action(
                &id,
                &params,
                &requested_range,
                &kind,
                rc,
            )?,
        ))
    }
    #[lean_obj::lean_export(
        "Lean.Server.FileWorker.handleResolveImportAllUnknownIdentifiersCodeAction?",
        io,
        boxed
    )]
    pub fn handle_resolve_import_all_unknown_identifiers_code_action_q(
        id: lean_types::lean::data::json_rpc::RequestID,
        action: CodeAction,
        unknown_identifier_ranges: &LArray<Range>,
        rc: &RequestContext,
    ) -> Result<lean_types::Option<CodeAction>, RequestError> {
        let ranges: Vec<Range> = unknown_identifier_ranges.iter().cloned().collect();
        Ok(lean_types::Option::from_option(
            super::handle_resolve_import_all_unknown_identifiers_code_action_q(
                &id, &action, &ranges, rc,
            )?,
        ))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Server.CodeActions.UnknownIdentifier.0.Lean.Server.FileWorker.mkImportText"
    )]
    pub fn mk_import_text(ctx: ContextInfo, module: Name) -> lean_obj::LString {
        lean_obj::LString::new(&super::mk_import_text(&ctx, &module))
    }

    #[lean_obj::lean_export("Lean.Server.FileWorker.waitUnknownIdentifierRanges", world, boxed)]
    pub fn wait_unknown_identifier_ranges(
        doc: EditableDocument,
        requested_range: Range,
    ) -> lean_types::Prod<LArray<Range>, lean_types::Boxed<bool>> {
        let (r, any) = super::wait_unknown_identifier_ranges(&doc, &requested_range);
        lean_types::Prod::new(LArray::from_vec(r), lean_types::Boxed::new(any))
    }
    #[lean_obj::lean_export(
        "Lean.Server.FileWorker.waitAllUnknownIdentifierMessageRanges",
        world,
        boxed
    )]
    pub fn wait_all_unknown_identifier_message_ranges(doc: EditableDocument) -> LArray<Range> {
        LArray::from_vec(super::wait_all_unknown_identifier_message_ranges(&doc))
    }

    #[lean_obj::lean_export("Lean.Server.FileWorker.computeDotQuery?", io, boxed)]
    pub fn compute_dot_query_q(
        doc: EditableDocument,
        ctx: ContextInfo,
        ti: lean_types::lean::elab::info_tree::types::TermInfo,
    ) -> Result<lean_types::Option<Query>, lean_types::init::system::io_error::Error> {
        Ok(lean_types::Option::from_option(super::compute_dot_query_q(
            &doc, &ctx, &ti,
        )?))
    }
    #[lean_obj::lean_export("Lean.Server.FileWorker.computeDotIdQuery?", io, boxed)]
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
    #[lean_obj::lean_export("Lean.Server.FileWorker.computeQueries", io, boxed)]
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
    #[lean_obj::lean_export("Lean.Server.FileWorker.mkUnknownIdentifierCodeActionData")]
    pub fn mk_unknown_identifier_code_action_data(
        params: lean_types::lean::data::lsp::code_actions::CodeActionParams,
        name: Name,
    ) -> lean_types::lean::server::code_actions::basic::CodeActionResolveData {
        super::mk_unknown_identifier_code_action_data(params, name)
    }
    #[lean_obj::lean_export("Lean.Server.FileWorker.importAllUnknownIdentifiersCodeAction")]
    pub fn import_all_unknown_identifiers_code_action(
        params: lean_types::lean::data::lsp::code_actions::CodeActionParams,
        kind: lean_obj::LString,
    ) -> lean_types::lean::data::lsp::code_actions::CodeAction {
        super::import_all_unknown_identifiers_code_action(params, kind)
    }
    use super::*;

    #[lean_obj::lean_export("_private.Lean.Server.CodeActions.UnknownIdentifier.0.Lean.Server.FileWorker.compareRanges", boxed, ret_repr = u8)]
    pub fn compare_ranges(r1: &Range, r2: &Range) -> u8 {
        match super::compare_ranges(r1, r2) {
            Ordering::Less => 0,
            Ordering::Equal => 1,
            Ordering::Greater => 2,
        }
    }
    #[lean_obj::lean_export("Lean.Server.FileWorker.collectOpenNamespaces")]
    pub fn collect_open_namespaces(
        current_namespace: Name,
        open_decls: List<OpenDecl>,
    ) -> LArray<OpenNamespace> {
        LArray::from_vec(super::collect_open_namespaces(
            &current_namespace,
            &open_decls,
        ))
    }
    #[lean_obj::lean_export("Lean.Server.FileWorker.computeIdQuery?", boxed)]
    pub fn compute_id_query_q(
        doc: EditableDocument,
        ctx: ContextInfo,
        stx: &Syntax,
        id: Name,
    ) -> lean_types::Option<Query> {
        lean_types::Option::from_option(super::compute_id_query_q(&doc, &ctx, stx, &id))
    }
}
