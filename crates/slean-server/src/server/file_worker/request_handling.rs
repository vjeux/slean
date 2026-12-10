//! Port of `Lean/Server/FileWorker/RequestHandling.lean` (folding ranges, document colors).

use crate::server::requests::{
    request_m_check_cancelled, request_m_map_task_costly, request_task_pure,
};
use crate::support;
use lean_calls::init::prelude as p;
use lean_obj::closure::{Closure, est_out};
use lean_obj::{LArray, Nat, Obj, Shared, Value};
use lean_types::init::prelude::{PosRaw, Syntax};
use lean_types::lean::data::lsp::language_features::{FoldingRange, FoldingRangeKind};
use lean_types::lean::data::position::FileMap;
use lean_types::lean::server::requests::{RequestContext, RequestError};
use lean_types::prelude::*;
use lean_types::{Boxed, List, Option as LOption, Prod};

type Ranges = LArray<FoldingRange>;
type StOut = Result<Prod<Obj, Ranges>, RequestError>;
type Section = Prod<Nat, LOption<PosRaw>>;

fn command(k: &str) -> lean_types::init::prelude::Name {
    support::name(&["Lean", "Parser", "Command", k])
}

fn arg(s: &Syntax, i: usize) -> Syntax {
    p::get_arg(s, &Nat::small(i))
}

fn num_parts(id: &Syntax) -> Nat {
    lean_calls::lean::data::name::get_num_parts(&p::get_id(id))
}

/// `handleFoldingRange.isImport stx`: a module header or an `open`.
pub fn handle_folding_range_is_import(stx: Syntax) -> bool {
    p::is_of_kind(
        stx.clone(),
        &support::name(&["Lean", "Parser", "Module", "header"]),
    ) || p::is_of_kind(stx, &command("open"))
}

fn add_range_rs(
    text: &FileMap,
    kind: FoldingRangeKind,
    start: &LOption<PosRaw>,
    stop: &LOption<PosRaw>,
    st: &mut Vec<FoldingRange>,
) {
    if let (Some(start), Some(stop)) = (start.get(), stop.get()) {
        let start = lean_calls::lean::data::lsp::utf16::utf8_pos_to_lsp_pos(text.clone(), start);
        let stop = lean_calls::lean::data::lsp::utf16::utf8_pos_to_lsp_pos(text.clone(), stop);
        if start.line() != stop.line() {
            st.push(FoldingRange::mk(
                start.line().clone(),
                stop.line().clone(),
                LOption::some(Boxed::new(kind)),
            ));
        }
    }
}

fn add_range_from_syntax_rs(
    text: &FileMap,
    kind: FoldingRangeKind,
    stx: &Syntax,
    st: &mut Vec<FoldingRange>,
) {
    add_range_rs(
        text,
        kind,
        &p::syntax_get_pos_q(stx, false),
        &p::syntax_get_tail_pos_q(stx, false),
        st,
    );
}

fn add_command_range_rs(text: &FileMap, stx: &Syntax, st: &mut Vec<FoldingRange>) {
    let kind = p::get_kind(stx.clone());
    if kind == command("moduleDoc") {
        add_range_from_syntax_rs(text, FoldingRangeKind::Comment, stx, st);
    } else if kind == command("declaration") {
        // A declaration's doc comment folds separately from the definition; other modifiers
        // never fold.
        let dm = arg(stx, 0);
        if p::is_of_kind(stx.clone(), &command("declaration"))
            && p::is_of_kind(dm.clone(), &command("declModifiers"))
        {
            if let Some(comment) = p::get_optional_q(&arg(&dm, 0)).get() {
                add_range_from_syntax_rs(text, FoldingRangeKind::Comment, comment, st);
            }
            add_range_from_syntax_rs(text, FoldingRangeKind::Region, &arg(stx, 1), st);
        } else {
            add_range_from_syntax_rs(text, FoldingRangeKind::Region, stx, st);
        }
    } else {
        add_range_from_syntax_rs(text, FoldingRangeKind::Region, stx, st);
    }
}

/// `end $[$id $[.$_]?]?`: the number of name parts the `end` closes.
fn end_parts(stx: &Syntax) -> Option<Nat> {
    if !p::is_of_kind(stx.clone(), &command("end")) {
        return None;
    }
    let a = arg(stx, 1);
    if lean_calls::init::meta::defs::is_none(&a) {
        return Some(Nat::small(1));
    }
    if !p::matches_null(a.clone(), &Nat::small(2)) {
        return None;
    }
    let tail = arg(&a, 1);
    if !lean_calls::init::meta::defs::is_none(&tail) && !p::matches_null(tail, &Nat::small(2)) {
        return None;
    }
    Some(num_parts(&arg(&a, 0)))
}

/// `popRanges n sections` (the stack's top last).
fn pop_ranges_rs(
    text: &FileMap,
    stx: &Syntax,
    mut n: Nat,
    sections: &mut Vec<Section>,
    st: &mut Vec<FoldingRange>,
) {
    while let Some(top) = sections.last().cloned() {
        let (size, start) = top.view();
        if *size == n {
            add_range_rs(
                text,
                FoldingRangeKind::Region,
                start,
                &p::syntax_get_tail_pos_q(stx, false),
                st,
            );
            sections.pop();
            return;
        } else if *size > n {
            // No range here: VS Code dislikes several folding regions starting on one line.
            let top = Prod::new(size.clone().sub(&n), start.clone());
            *sections.last_mut().unwrap() = top;
            return;
        } else {
            add_range_rs(
                text,
                FoldingRangeKind::Region,
                start,
                &p::syntax_get_tail_pos_q(stx, false),
                st,
            );
            n = n.sub(size);
            sections.pop();
        }
    }
}

/// `handleFoldingRange.addRanges text sections stxs` with the section stack's top last.
fn add_ranges_rs(
    text: &FileMap,
    mut sections: Vec<Section>,
    stxs: &[Syntax],
    st: &mut Vec<FoldingRange>,
    rc: &RequestContext,
) -> Result<(), RequestError> {
    let mut i = 0;
    loop {
        if i == stxs.len() {
            let Some(top) = sections.pop() else {
                return Ok(());
            };
            let end = PosRaw::mk(Nat::small(text.source().as_bytes().len()));
            add_range_rs(
                text,
                FoldingRangeKind::Region,
                top.view().1,
                &LOption::some(end),
                st,
            );
            continue;
        }
        let stx = &stxs[i];
        i += 1;
        request_m_check_cancelled(rc)?;
        if p::is_of_kind(stx.clone(), &command("namespace")) {
            sections.push(Prod::new(
                num_parts(&arg(stx, 1)),
                p::syntax_get_pos_q(stx, false),
            ));
            continue;
        }
        if p::is_of_kind(stx.clone(), &command("section"))
            && p::is_of_kind(arg(stx, 0), &command("sectionHeader"))
        {
            let n = match p::get_optional_q(&arg(stx, 2)).get() {
                Some(id) => num_parts(id),
                None => Nat::small(1),
            };
            sections.push(Prod::new(n, p::syntax_get_pos_q(stx, false)));
            continue;
        }
        if let Some(n) = end_parts(stx) {
            pop_ranges_rs(text, stx, n, &mut sections, st);
            continue;
        }
        if p::is_of_kind(stx.clone(), &command("mutual")) {
            add_range_from_syntax_rs(text, FoldingRangeKind::Region, stx, st);
            let body: Vec<Syntax> = p::get_args(&arg(stx, 1)).iter().cloned().collect();
            add_ranges_rs(text, Vec::new(), &body, st, rc)?;
            continue;
        }
        if handle_folding_range_is_import(stx.clone()) {
            let n = stxs[i..]
                .iter()
                .take_while(|s| handle_folding_range_is_import((*s).clone()))
                .count();
            let last = if n == 0 { stx } else { &stxs[i + n - 1] };
            add_range_rs(
                text,
                FoldingRangeKind::Imports,
                &p::syntax_get_pos_q(stx, false),
                &p::syntax_get_tail_pos_q(last, false),
                st,
            );
            i += n;
        } else {
            add_command_range_rs(text, stx, st);
        }
    }
}

fn st_out(st: Vec<FoldingRange>) -> StOut {
    Ok(Prod::new(Obj::boxed(0), LArray::from_vec(st)))
}

fn sections_of(l: &List<Section>) -> Vec<Section> {
    // A Lean list's head is the stack's top.
    let mut v: Vec<Section> = l.iter().cloned().collect();
    v.reverse();
    v
}

/// `handleFoldingRange.addRange text kind start? stop?` (`StateT (Array FoldingRange) RequestM`).
pub fn handle_folding_range_add_range(
    text: FileMap,
    kind: FoldingRangeKind,
    start_q: LOption<PosRaw>,
    stop_q: LOption<PosRaw>,
    st: Ranges,
    _rc: &RequestContext,
) -> StOut {
    let mut v: Vec<FoldingRange> = st.iter().cloned().collect();
    add_range_rs(&text, kind, &start_q, &stop_q, &mut v);
    st_out(v)
}

/// `handleFoldingRange.addRangeFromSyntax text kind stx`.
pub fn handle_folding_range_add_range_from_syntax(
    text: FileMap,
    kind: FoldingRangeKind,
    stx: &Syntax,
    st: Ranges,
    _rc: &RequestContext,
) -> StOut {
    let mut v: Vec<FoldingRange> = st.iter().cloned().collect();
    add_range_from_syntax_rs(&text, kind, stx, &mut v);
    st_out(v)
}

/// `handleFoldingRange.addCommandRange text stx`.
pub fn handle_folding_range_add_command_range(
    text: FileMap,
    stx: Syntax,
    st: Ranges,
    _rc: &RequestContext,
) -> StOut {
    let mut v: Vec<FoldingRange> = st.iter().cloned().collect();
    add_command_range_rs(&text, &stx, &mut v);
    st_out(v)
}

/// `handleFoldingRange.addRanges text sections stxs`: the folding ranges of the commands.
pub fn handle_folding_range_add_ranges(
    text: FileMap,
    sections: List<Section>,
    stxs: List<Syntax>,
    st: Ranges,
    rc: &RequestContext,
) -> StOut {
    let mut v: Vec<FoldingRange> = st.iter().cloned().collect();
    let stxs: Vec<Syntax> = stxs.iter().cloned().collect();
    add_ranges_rs(&text, sections_of(&sections), &stxs, &mut v, rc)?;
    st_out(v)
}

/// `handleFoldingRange.addRanges.popRanges n sections` (then the remaining commands).
#[allow(clippy::too_many_arguments)]
pub fn handle_folding_range_add_ranges_pop_ranges(
    text: FileMap,
    _outer_sections: &List<Section>,
    stx: &Syntax,
    stxs: List<Syntax>,
    n: Nat,
    sections: List<Section>,
    st: Ranges,
    rc: &RequestContext,
) -> StOut {
    let mut v: Vec<FoldingRange> = st.iter().cloned().collect();
    let mut secs = sections_of(&sections);
    pop_ranges_rs(&text, stx, n, &mut secs, &mut v);
    let stxs: Vec<Syntax> = stxs.iter().cloned().collect();
    add_ranges_rs(&text, secs, &stxs, &mut v, rc)?;
    st_out(v)
}

/// `Lean.Server.FileWorker.handleFoldingRange _` (RequestM): the folding ranges of the whole
/// file, once it is elaborated.
pub fn handle_folding_range(
    _p: &lean_types::lean::data::lsp::language_features::FoldingRangeParams,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    let doc = rc.doc().clone();
    let t = crate::server::async_list::wait_all(lean_types::lean::server::async_list::AsyncList::<
        Obj,
        Obj,
    >::from_obj(
        doc.to_editable_document_core()
            .cmd_snaps()
            .clone()
            .into_obj(),
    ));
    let text = Shared::new(doc.to_editable_document_core().meta().text().clone());
    let f = Closure::from_fn(3, move |args| {
        let mut a = args.into_iter();
        let pair = Prod::<List<lean_types::lean::server::snapshots::Snapshot>, Obj>::from_obj(
            a.next().unwrap(),
        );
        let rc = RequestContext::from_obj(a.next().unwrap());
        let stxs: Vec<Syntax> = pair.view().0.iter().map(|s| s.stx().clone()).collect();
        let mut v = Vec::new();
        let r = add_ranges_rs(text.get(), Vec::new(), &stxs, &mut v, &rc)
            .map(|()| LArray::from_vec(v).into_obj());
        est_out(r.map_err(Value::into_obj))
    });
    request_m_map_task_costly(t, f.into_obj(), rc)
}

/// `Lean.Server.FileWorker.handleDocumentColor _`: no colors (overriding VS Code's own picker).
pub fn handle_document_color(
    _p: &lean_types::lean::data::lsp::language_features::DocumentColorParams,
    _rc: &RequestContext,
) -> Result<Obj, RequestError> {
    Ok(request_task_pure(LArray::<Obj>::new().into_obj()))
}

use lean_types::lean::data::lsp::extra::WaitForDiagnosticsParams;
use lean_types::lean::server::file_worker::utils::EditableDocument;
use lean_types::lean::server::server_task::ServerTask;

/// `handleWaitForDiagnostics.waitLoop` (RequestM): the document once its version reaches the
/// requested one (polled every 50 ms).
pub fn handle_wait_for_diagnostics_wait_loop(
    p: &WaitForDiagnosticsParams,
    rc: &RequestContext,
) -> Result<EditableDocument, RequestError> {
    loop {
        let doc = rc.doc().clone();
        if p.version() <= doc.to_editable_document_core().meta().version() {
            return Ok(doc);
        }
        let _ = lean_calls::init::system::io::sleep(50);
    }
}

/// `Lean.Server.FileWorker.handleWaitForDiagnostics p` (RequestM): done once the document has
/// the version and its diagnostics are all reported.
pub fn handle_wait_for_diagnostics(
    p: WaitForDiagnosticsParams,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    let p = Shared::new(p);
    let wait_loop = Closure::from_fn(2, move |args| {
        let rc = RequestContext::from_obj(args.into_iter().next().unwrap());
        est_out(
            handle_wait_for_diagnostics_wait_loop(p.get(), &rc)
                .map(Value::into_obj)
                .map_err(Value::into_obj),
        )
    });
    let t = crate::server::requests::request_m_as_task(wait_loop.into_obj(), rc)?;
    let f = Closure::from_fn(3, |args| {
        let doc_q = lean_types::init::prelude::Except::<RequestError, EditableDocument>::from_obj(
            args.into_iter().next().unwrap(),
        );
        let doc = match doc_q.view() {
            lean_types::init::prelude::ExceptView::Ok { a0 } => a0.clone(),
            lean_types::init::prelude::ExceptView::Error { a0 } => {
                return est_out(Err(a0.clone().into_obj()));
            }
            _ => unreachable!(),
        };
        // Waits on the reporter and the command snapshots, so that handlers using
        // `IO.hasFinished` on `cmdSnaps` have finished when this returns.
        let snaps = Shared::new(
            doc.to_editable_document_core()
                .cmd_snaps()
                .clone()
                .into_obj(),
        );
        let wait_all = Closure::from_fn(1, move |_| {
            crate::server::async_list::wait_all(
                lean_types::lean::server::async_list::AsyncList::from_obj(snaps.get().clone()),
            )
            .into_obj()
        });
        let t = crate::server::server_task::bind_cheap(
            ServerTask::from_obj(doc.reporter().clone().into_obj()),
            wait_all.into_obj(),
        );
        let done = Closure::from_fn(1, |_| {
            lean_types::init::prelude::Except::<RequestError, Obj>::ok(Obj::boxed(0)).into_obj()
        });
        est_out(Ok(crate::server::server_task::map_cheap(
            done.into_obj(),
            t,
        )
        .into_obj()))
    });
    crate::server::requests::request_m_bind_task_cheap(ServerTask::from_obj(t), f.into_obj(), rc)
}
