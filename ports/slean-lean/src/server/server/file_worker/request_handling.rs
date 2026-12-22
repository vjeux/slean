//! Port of `Lean/Server/FileWorker/RequestHandling.lean` (folding ranges, document colors).

use crate::server::server::requests::{
    request_m_check_cancelled, request_m_map_task_costly, request_task_pure,
};
use crate::server::support;
use lean_obj::closure::est_out;
use lean_obj::{LArray, Nat, Obj, Shared, Value};
use lean_types::init::prelude::{PosRaw, Syntax};
use lean_types::lean::data::lsp::language_features::{FoldingRange, FoldingRangeKind};
use lean_types::lean::data::position::FileMap;
use lean_types::lean::language::lean::types::{
    CommandParsedSnapshot, CommandResultSnapshot, HeaderParsedSnapshot, HeaderProcessedSnapshot,
};
use lean_types::lean::server::requests::{RequestContext, RequestError};
use lean_types::prelude::*;
use lean_types::{Boxed, List, Option as LOption, Prod, Task};

type Section = Prod<Nat, LOption<PosRaw>>;

fn command(k: &str) -> lean_types::init::prelude::Name {
    support::name(&["Lean", "Parser", "Command", k])
}

fn arg(s: &Syntax, i: usize) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(s, &Nat::small(i))
}

fn num_parts(id: &Syntax) -> Nat {
    crate::data::data::name::get_num_parts(&slean_init::core_data::init::prelude::syntax_get_id(id))
}

/// `handleFoldingRange.isImport stx`: a module header or an `open`.
pub fn handle_folding_range_is_import(stx: Syntax) -> bool {
    slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        &support::name(&["Lean", "Parser", "Module", "header"]),
    ) || slean_init::core_data::init::prelude::syntax_is_of_kind(stx, &command("open"))
}

fn add_range_rs(
    text: &FileMap,
    kind: FoldingRangeKind,
    start: &LOption<PosRaw>,
    stop: &LOption<PosRaw>,
    st: &mut Vec<FoldingRange>,
) {
    if let (Some(start), Some(stop)) = (start.get(), stop.get()) {
        let start = crate::data::data::lsp_utf16::utf8_pos_to_lsp_pos(text.clone(), start);
        let stop = crate::data::data::lsp_utf16::utf8_pos_to_lsp_pos(text.clone(), stop);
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
        &slean_init::core_data::init::prelude::syntax_get_pos_q(stx, false),
        &slean_init::core_data::init::prelude::syntax_get_tail_pos_q(stx, false),
        st,
    );
}

fn add_command_range_rs(text: &FileMap, stx: &Syntax, st: &mut Vec<FoldingRange>) {
    let kind = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    if kind == command("moduleDoc") {
        add_range_from_syntax_rs(text, FoldingRangeKind::Comment, stx, st);
    } else if kind == command("declaration") {
        // A declaration's doc comment folds separately from the definition; other modifiers
        // never fold.
        let dm = arg(stx, 0);
        if slean_init::core_data::init::prelude::syntax_is_of_kind(
            stx.clone(),
            &command("declaration"),
        ) && slean_init::core_data::init::prelude::syntax_is_of_kind(
            dm.clone(),
            &command("declModifiers"),
        ) {
            if let Some(comment) =
                slean_init::core_data::init::prelude::syntax_get_optional_q(&arg(&dm, 0)).get()
            {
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
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), &command("end")) {
        return None;
    }
    let a = arg(stx, 1);
    if slean_init::core_data::init::meta::defs::syntax_is_none(&a) {
        return Some(Nat::small(1));
    }
    if !slean_init::core_data::init::prelude::syntax_matches_null(a.clone(), &Nat::small(2)) {
        return None;
    }
    let tail = arg(&a, 1);
    if !slean_init::core_data::init::meta::defs::syntax_is_none(&tail)
        && !slean_init::core_data::init::prelude::syntax_matches_null(tail, &Nat::small(2))
    {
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
                &slean_init::core_data::init::prelude::syntax_get_tail_pos_q(stx, false),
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
                &slean_init::core_data::init::prelude::syntax_get_tail_pos_q(stx, false),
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
        if slean_init::core_data::init::prelude::syntax_is_of_kind(
            stx.clone(),
            &command("namespace"),
        ) {
            sections.push(Prod::new(
                num_parts(&arg(stx, 1)),
                slean_init::core_data::init::prelude::syntax_get_pos_q(stx, false),
            ));
            continue;
        }
        if slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), &command("section"))
            && slean_init::core_data::init::prelude::syntax_is_of_kind(
                arg(stx, 0),
                &command("sectionHeader"),
            )
        {
            let n = match slean_init::core_data::init::prelude::syntax_get_optional_q(&arg(stx, 2))
                .get()
            {
                Some(id) => num_parts(id),
                None => Nat::small(1),
            };
            sections.push(Prod::new(
                n,
                slean_init::core_data::init::prelude::syntax_get_pos_q(stx, false),
            ));
            continue;
        }
        if let Some(n) = end_parts(stx) {
            pop_ranges_rs(text, stx, n, &mut sections, st);
            continue;
        }
        if slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), &command("mutual"))
        {
            add_range_from_syntax_rs(text, FoldingRangeKind::Region, stx, st);
            let body: Vec<Syntax> =
                slean_init::core_data::init::prelude::syntax_get_args(&arg(stx, 1))
                    .iter()
                    .cloned()
                    .collect();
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
                &slean_init::core_data::init::prelude::syntax_get_pos_q(stx, false),
                &slean_init::core_data::init::prelude::syntax_get_tail_pos_q(last, false),
                st,
            );
            i += n;
        } else {
            add_command_range_rs(text, stx, st);
        }
    }
}

<<<<<<< branch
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
#[lean_obj::lean_export("_private.Lean.Server.FileWorker.RequestHandling.0.Lean.Server.FileWorker.handleFoldingRange.addRange", io, boxed, red_arg(x0, x1, x2, x3, x4, void), red_arg_boxed, repr(x1 = u8))]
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
#[lean_obj::lean_export("_private.Lean.Server.FileWorker.RequestHandling.0.Lean.Server.FileWorker.handleFoldingRange.addRangeFromSyntax", io, boxed, red_arg(x0, x1, x2 borrowed, x3, void), red_arg_boxed, repr(x1 = u8))]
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
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.RequestHandling.0.Lean.Server.FileWorker.handleFoldingRange.addCommandRange",
    io,
    boxed,
    red_arg(x0, x1, x2, void),
    red_arg_boxed
)]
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
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.RequestHandling.0.Lean.Server.FileWorker.handleFoldingRange.addRanges",
    io,
    boxed
)]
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
#[lean_obj::lean_export("_private.Lean.Server.FileWorker.RequestHandling.0.Lean.Server.FileWorker.handleFoldingRange.addRanges.popRanges", io, boxed, red_arg(x0, x2 borrowed, x3, x4, x5, x6, x7 borrowed, void), red_arg_boxed)]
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

/// `handleFoldingRange.mapCmdSnapsFrom f acc cmdParsed`: `acc` with `f` on `cmdParsed` and on every
/// later command's snapshot, waiting for each (`Task.bind (sync := true)`).
fn map_cmd_snaps_from(
    f: fn(&CommandParsedSnapshot) -> Task<Obj>,
    acc: LArray<Obj>,
    cmd: CommandParsedSnapshot,
) -> Task<Obj> {
    use crate::server::server::server_task::{PRIO_DEFAULT, task_bind};
    let (acc, next) = (Shared::new(acc), Shared::new(cmd.next_cmd_snap_q().clone()));
    let k = support::closure_fn(1, move |args| {
        let acc = acc.get().clone().push(args[0].clone());
        match next.get().get() {
            Some(next) => {
                let acc = Shared::new(acc);
                let k = support::closure_fn(1, move |args| {
                    map_cmd_snaps_from(
                        f,
                        acc.get().clone(),
                        CommandParsedSnapshot::from_obj(args[0].clone()),
                    )
                    .into_obj()
                });
                task_bind(
                    Task::from_obj(next.task().clone().into_obj()),
                    k.into_obj(),
                    PRIO_DEFAULT,
                    true,
                )
                .into_obj()
            }
            None => Task::pure(acc.into_obj()).into_obj(),
        }
    });
    task_bind(f(&cmd), k.into_obj(), PRIO_DEFAULT, true)
}

/// `handleFoldingRange.mapCmdSnaps initSnap f`: `f` on the snapshot of every command, once the
/// header is processed (no commands without a successful header).
fn map_cmd_snaps(
    init_snap: &HeaderParsedSnapshot,
    f: fn(&CommandParsedSnapshot) -> Task<Obj>,
) -> Task<Obj> {
    use crate::server::server::server_task::{PRIO_DEFAULT, task_bind};
    let Some(header_parsed) = init_snap.result_q().get() else {
        return Task::pure(LArray::<Obj>::new().into_obj());
    };
    let k = support::closure_fn(1, move |args| {
        let header_processed = HeaderProcessedSnapshot::from_obj(args[0].clone());
        let Some(header_success) = header_processed.result_q().get() else {
            return Task::pure(LArray::<Obj>::new().into_obj()).into_obj();
        };
        let k = support::closure_fn(1, move |args| {
            map_cmd_snaps_from(
                f,
                LArray::new(),
                CommandParsedSnapshot::from_obj(args[0].clone()),
            )
            .into_obj()
        });
        task_bind(
            Task::from_obj(header_success.first_cmd_snap().task().clone().into_obj()),
            k.into_obj(),
            PRIO_DEFAULT,
            true,
        )
        .into_obj()
    });
    task_bind(
        Task::from_obj(header_parsed.processed_snap().task().clone().into_obj()),
        k.into_obj(),
        PRIO_DEFAULT,
        true,
    )
}

/// `handleFoldingRange.waitCmdStxs initSnap`: the syntax of the header and of all commands.
fn wait_cmd_stxs(init_snap: &HeaderParsedSnapshot) -> Task<Obj> {
    use crate::server::server::server_task::{PRIO_DEFAULT, task_map};
    let header = Shared::new(init_snap.stx().clone());
    let prepend = support::closure_fn(1, move |args| {
        let mut v = vec![header.get().clone()];
        v.extend(LArray::<Syntax>::cast_ref(&args[0]).iter().cloned());
        LArray::from_vec(v).into_obj()
    });
    task_map(
        prepend.into_obj(),
        map_cmd_snaps(init_snap, |cmd| Task::pure(cmd.stx().clone().into_obj())),
        PRIO_DEFAULT,
        true,
    )
}

/// `handleFoldingRange.waitPartialInfoTrees initSnap`: the info trees of all commands, partial:
/// their holes for asynchronous elaboration (of proofs, say) are not waited for, and the
/// `DeclValueInfo` nodes are outside them.
fn wait_partial_info_trees(init_snap: &HeaderParsedSnapshot) -> Task<Obj> {
    map_cmd_snaps(init_snap, |cmd| {
        use crate::server::server::server_task::{PRIO_DEFAULT, task_map};
        use lean_types::lean::elab::command::StateApi as _;
        use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
        let trees = support::closure_fn(1, |args| {
            CommandResultSnapshot::from_obj(args[0].clone())
                .cmd_state()
                .info_state()
                .trees()
                .clone()
                .into_obj()
        });
        task_map(
            trees.into_obj(),
            Task::from_obj(cmd.elab_snap().result_snap().task().clone().into_obj()),
            PRIO_DEFAULT,
            true,
        )
    })
}

/// `handleFoldingRange.addProofRanges text tree`: a `proof` range from the end of each proved
/// declaration's header to the end of its value (a `DeclValueInfo` with `isProof`), so that folding
/// hides the whole proof, even one starting on a new line.
fn add_proof_ranges(
    text: &FileMap,
    tree: &lean_types::lean::elab::info_tree::types::InfoTree,
    st: &mut Vec<FoldingRange>,
) {
    use lean_types::lean::elab::info_tree::types::{CustomInfoApi as _, InfoView};
    use lean_types::lean::elab::term::term_elab_m::{DeclValueInfo, DeclValueInfoApi as _};
    let type_name = slean_init::system::init::dynamic::type_name_mk(&support::name(&[
        "Lean",
        "Elab",
        "Term",
        "DeclValueInfo",
    ]));
    crate::elab::info_tree::util::fold_info_with(
        &mut |_, _, info, ()| {
            let InfoView::OfCustomInfo { i } = info.view() else {
                return;
            };
            let Some(v) = slean_init::system::init::dynamic::get_q_impl(i.value(), &type_name)
                .get()
                .cloned()
            else {
                return;
            };
            let v = DeclValueInfo::from_obj(v);
            if v.is_proof() {
                add_range_rs(
                    text,
                    FoldingRangeKind::Proof,
                    &slean_init::core_data::init::prelude::syntax_get_tail_pos_q(
                        v.header_ref(),
                        true,
                    ),
                    &slean_init::core_data::init::prelude::syntax_get_tail_pos_q(i.stx(), true),
                    st,
                );
            }
        },
        LOption::none(),
        (),
        tree,
    );
}

||||||| base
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
#[lean_obj::lean_export("_private.Lean.Server.FileWorker.RequestHandling.0.Lean.Server.FileWorker.handleFoldingRange.addRange", io, boxed, red_arg(x0, x1, x2, x3, x4, void), red_arg_boxed, repr(x1 = u8))]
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
#[lean_obj::lean_export("_private.Lean.Server.FileWorker.RequestHandling.0.Lean.Server.FileWorker.handleFoldingRange.addRangeFromSyntax", io, boxed, red_arg(x0, x1, x2 borrowed, x3, void), red_arg_boxed, repr(x1 = u8))]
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
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.RequestHandling.0.Lean.Server.FileWorker.handleFoldingRange.addCommandRange",
    io,
    boxed,
    red_arg(x0, x1, x2, void),
    red_arg_boxed
)]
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
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.RequestHandling.0.Lean.Server.FileWorker.handleFoldingRange.addRanges",
    io,
    boxed
)]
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
#[lean_obj::lean_export("_private.Lean.Server.FileWorker.RequestHandling.0.Lean.Server.FileWorker.handleFoldingRange.addRanges.popRanges", io, boxed, red_arg(x0, x2 borrowed, x3, x4, x5, x6, x7 borrowed, void), red_arg_boxed)]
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

=======
>>>>>>> main
/// `Lean.Server.FileWorker.handleFoldingRange _` (RequestM): the folding ranges of the whole
/// file, once the syntax of every command is known: regions, comments and imports from the syntax,
/// and `proof` ranges from the commands' partial info trees. VS Code keeps one of several folding
/// ranges with the same start line, so a proof's range replaces its declaration's region.
#[lean_obj::lean_export("Lean.Server.FileWorker.handleFoldingRange", io, boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn handle_folding_range(
    _p: &lean_types::lean::data::lsp::language_features::FoldingRangeParams,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    use lean_types::lean::server::server_task::{ServerTask, ServerTaskApi as _};
    let doc = rc.doc().clone();
    let core = doc.to_editable_document_core();
    let init_snap = Shared::new(core.init_snap().clone());
    let text = Shared::new(core.meta().text().clone());
    let stxs = ServerTask::mk(wait_cmd_stxs(init_snap.get()));
    let f = support::closure_fn(3, move |args| {
        let mut a = args.into_iter();
        let stxs: Vec<Syntax> = LArray::<Syntax>::from_obj(a.next().unwrap())
            .iter()
            .cloned()
            .collect();
        let rc = RequestContext::from_obj(a.next().unwrap());
        let text = text.get();
        let r = (|| -> Result<Obj, RequestError> {
            let mut ranges = Vec::new();
            add_ranges_rs(text, Vec::new(), &stxs, &mut ranges, &rc)?;
            let trees =
                LArray::<
                    lean_types::lean::data::persistent_array::PersistentArray<
                        lean_types::lean::elab::info_tree::types::InfoTree,
                    >,
                >::from_obj(wait_partial_info_trees(init_snap.get()).get().clone());
            let mut proof_ranges = Vec::new();
            for cmd_trees in trees.iter() {
                use slean_rt::containers::persistent_array::PersistentArrayExt as _;
                request_m_check_cancelled(&rc)?;
                cmd_trees.foldl((), |(), tree| {
                    add_proof_ranges(text, tree, &mut proof_ranges)
                });
            }
            let proof_start_lines: Vec<Nat> = proof_ranges
                .iter()
                .map(|r| r.start_line().clone())
                .collect();
            ranges.retain(|r| !proof_start_lines.contains(r.start_line()));
            ranges.extend(proof_ranges);
            Ok(LArray::from_vec(ranges).into_obj())
        })();
        est_out(r.map_err(Value::into_obj))
    });
    request_m_map_task_costly(stxs, f.into_obj(), rc)
}

/// `Lean.Server.FileWorker.handleDocumentColor _`: no colors (overriding VS Code's own picker).
#[lean_obj::lean_export(
    "Lean.Server.FileWorker.handleDocumentColor",
    io,
    boxed,
    red_arg(void),
    red_arg_boxed
)]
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
        let _ = slean_init::system::init::system::io::sleep(50);
    }
}

/// `Lean.Server.FileWorker.handleWaitForDiagnostics p` (RequestM): done once the document has
/// the version and its diagnostics are all reported.
#[lean_obj::lean_export("Lean.Server.FileWorker.handleWaitForDiagnostics", io, boxed)]
pub fn handle_wait_for_diagnostics(
    p: WaitForDiagnosticsParams,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    let p = Shared::new(p);
    let wait_loop = crate::server::support::closure_fn(2, move |args| {
        let rc = RequestContext::from_obj(args.into_iter().next().unwrap());
        est_out(
            handle_wait_for_diagnostics_wait_loop(p.get(), &rc)
                .map(Value::into_obj)
                .map_err(Value::into_obj),
        )
    });
    let t = crate::server::server::requests::request_m_as_task(wait_loop.into_obj(), rc)?;
    let f = crate::server::support::closure_fn(3, |args| {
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
        let wait_all = crate::server::support::closure_fn(1, move |_| {
            crate::server::server::async_list::wait_all(
                lean_types::lean::server::async_list::AsyncList::from_obj(snaps.get().clone()),
            )
            .into_obj()
        });
        let t = crate::server::server::server_task::bind_cheap(
            ServerTask::from_obj(doc.reporter().clone().into_obj()),
            wait_all.into_obj(),
        );
        let done = crate::server::support::closure_fn(1, |_| {
            lean_types::init::prelude::Except::<RequestError, Obj>::ok(Obj::boxed(0)).into_obj()
        });
        est_out(Ok(crate::server::server::server_task::map_cheap(
            done.into_obj(),
            t,
        )
        .into_obj()))
    });
    crate::server::server::requests::request_m_bind_task_cheap(
        ServerTask::from_obj(t),
        f.into_obj(),
        rc,
    )
}

// ---------------------------------------------------------------------------------------------
// The rest of RequestHandling.lean (meta-match's share): completion, hover, definitions, goals,
// signature help, document highlights and document symbols, with the helpers the other
// meta-match parts of the server share.

pub mod handlers {
    //! Completion, hover, definition, goal, signature help, highlight and symbol requests.
    use crate::server::server::file_worker::signature_help::search::find_signature_help_q;

    pub(crate) use crate::data::data::lsp_utf16 as utf16;
    pub(crate) use crate::server::server::requests;
    pub(crate) use crate::server::server::snapshots::{
        self, snapshot_end_pos, snapshot_env, snapshot_info_tree,
    };
    pub(crate) use crate::server::support;
    pub(crate) use lean_obj::closure::{Closure, est_out};
    pub(crate) use lean_obj::{LArray, LString, Nat, Obj, Shared, Value};
    pub(crate) use lean_types::init::prelude::{
        Except, ExceptApi, ExceptView, Name, PosRaw, PosRawApi, Syntax, SyntaxApi,
    };
    pub(crate) use lean_types::init::system::io_error::Error as IoError;
    pub(crate) use lean_types::lean::data::lsp::basic::{
        MarkupContent, MarkupContentApi, MarkupKind,
    };
    pub(crate) use lean_types::lean::data::lsp::basic_aux::Position as LspPosition;
    pub(crate) use lean_types::lean::data::position::FileMap;
    pub(crate) use lean_types::lean::elab::info_tree::types::{ContextInfo, Info, InfoTree};
    pub(crate) use lean_types::lean::elab::info_tree::util::{InfoWithCtx, InfoWithCtxApi};
    pub(crate) use lean_types::lean::environment::LeanEnvironment;
    pub(crate) use lean_types::lean::exception::Exception;
    pub(crate) use lean_types::lean::server::file_worker::utils::{
        EditableDocument, EditableDocumentApi, EditableDocumentCoreApi,
    };
    pub(crate) use lean_types::lean::server::requests::{
        RequestContext, RequestContextApi, RequestError,
    };
    pub(crate) use lean_types::lean::server::server_task::ServerTask;
    pub(crate) use lean_types::lean::server::snapshots::{Snapshot, SnapshotApi};
    pub(crate) use lean_types::lean::server::utils::DocumentMetaApi;
    pub(crate) use lean_types::lean::syntax::{Range as SyntaxRange, RangeApi};
    pub(crate) use lean_types::prelude::*;
    pub(crate) use lean_types::{List, Option as LOption, Prod};

    /// `Syntax.Range.contains r pos includeStop`.
    pub(crate) fn range_contains(r: &SyntaxRange, pos: &PosRaw, include_stop: bool) -> bool {
        let (s, e, p) = (r.start().byte_idx(), r.stop().byte_idx(), pos.byte_idx());
        s <= p && if include_stop { p <= e } else { p < e }
    }

    pub(crate) fn snapshot_stx(s: &Snapshot) -> Syntax {
        s.stx().clone()
    }
    pub(crate) use lean_types::init::data::format::basic::Format;
    pub(crate) use lean_types::lean::data::lsp::basic::{
        TextDocumentPositionParams, TextDocumentPositionParamsApi,
    };
    pub(crate) use lean_types::lean::data::lsp::language_features::{
        CompletionItem, CompletionItemApi, CompletionParams, CompletionParamsApi, Hover, HoverApi,
        HoverParams, HoverParamsApi, ResolvableCompletionItemData, ResolvableCompletionItemDataApi,
        ResolvableCompletionList, ResolvableCompletionListApi,
    };
    pub(crate) use lean_types::lean::util::pp_ext::FormatWithInfosApi;

    /// `findDocString? env declName includeBuiltin` (other arguments at their defaults).
    pub(crate) fn find_doc_string_q(
        env: LeanEnvironment,
        decl_name: Name,
        include_builtin: bool,
    ) -> Result<LOption<LString>, IoError> {
        crate::doc::doc_string::find_doc_string_q(
            env,
            decl_name,
            include_builtin,
            crate::lean_globals::lean::data::options::EMPTY
                .get()
                .clone(),
            Name::from_obj(Obj::boxed(0)),
            List::nil(),
        )
    }

    /// `toString f` for a `Format` (`f.pretty` at the default width 120).
    pub(crate) fn format_to_string(f: Format) -> LString {
        slean_init::core_data::init::data::format::basic::pretty(
            f,
            &Nat::small(120),
            Nat::small(0),
            Nat::small(0),
        )
    }

    /// `o.get!` on `none`: Lean's panic message, then the default value.
    pub(crate) fn option_get_panic<T: Value>(default: T) -> T {
        let inst: lean_types::init::prelude::Inhabited<T> = Value::from_obj(default.into_obj());
        T::from_obj(slean_init::system::init::util::panic_with_pos_with_decl(
            lean_obj::retype_ref(&inst),
            &LString::new("Init.Data.Option.BasicAux"),
            &LString::new("Option.get!"),
            Nat::small(22),
            Nat::small(14),
            &LString::new("value is none"),
        ))
    }

    /// `fromJson? j : Except String ResolvableCompletionItemData` as an `Option`.
    pub(crate) fn from_json_resolvable_completion_item_data(
        j: lean_types::lean::data::json::basic::Json,
    ) -> Option<ResolvableCompletionItemData> {
        let inst = crate::lean_globals::lean::data::lsp::language_features::INST_FROM_JSON_RESOLVABLE_COMPLETION_ITEM_DATA.get().clone();
        let r: Except<LString, ResolvableCompletionItemData> =
            Value::from_obj(Closure::from_obj(inst.into_obj()).apply1(j.into_obj()));
        match r.view() {
            ExceptView::Ok { a0 } => Some(a0.clone()),
            _ => None,
        }
    }

    /// `Id`'s `Monad` instance.
    pub(crate) fn id_monad() -> lean_types::init::prelude::Monad<Obj> {
        slean_init::lean_globals::init::control::id::INST_MONAD
            .get()
            .clone()
    }

    /// `hoverableInfoAtM?`'s default filter at `Id`: `fun _ _ _ results => pure results`.
    pub(crate) fn default_hover_filter_id() -> Obj {
        crate::server::support::closure_fn(4, |args| args.into_iter().nth(3).unwrap()).into_obj()
    }

    /// `t.hoverableInfoAtM? (m := IO) hoverPos includeStop filter`.
    pub(crate) fn io_hoverable_info_at(
        t: InfoTree,
        hover_pos: PosRaw,
        include_stop: bool,
        filter: Obj,
    ) -> Result<LOption<InfoWithCtx>, IoError> {
        let act: Obj = crate::elab::info_tree::util::hoverable_info_at_m_q(
            slean_init::system::init::system::io::inst_monad_eio(),
            t,
            hover_pos,
            include_stop,
            filter,
        );
        support::run_io(&act, vec![])
            .map(Value::from_obj)
            .map_err(IoError::from_obj)
    }

    /// `handleDefinition`'s filter: drops the instance-projection infos below a term info.
    pub(crate) fn definition_filter(kind: u8) -> Obj {
        use lean_types::lean::elab::info_tree::types::InfoView;
        crate::server::support::closure_fn(5, move |args| {
            let mut a = args.into_iter();
            let (ctx, info, _cs, results) = (
                a.next().unwrap(),
                a.next().unwrap(),
                a.next().unwrap(),
                a.next().unwrap(),
            );
            let ctx = ContextInfo::from_obj(ctx);
            let info = Info::from_obj(info);
            let InfoView::OfTermInfo { i: ti } = info.view() else {
                return est_out(Ok(results));
            };
            let ti = Shared::new(ti.clone());
            let results = Shared::new(results);
            let act = crate::server::support::closure_monadic_fn::<lean_types::monad::MetaFamily>(
                0,
                move |m, _| {
                    // `results : List (HoverableInfoPrio × InfoWithCtx)`; `List.filterM` keeps the order.
                    let rs: List<Prod<Obj, InfoWithCtx>> = Value::from_obj(results.get().clone());
                    let mut out = Vec::new();
                    for r in rs.iter() {
                        let keep = match r.snd().info().view() {
                            InfoView::OfTermInfo { i: child_ti } => {
                                match crate::server::server::go_to::is_instance_projection_info_for(
                                    m,
                                    lean_types::lean::server::go_to::GoToKind::from_repr(kind),
                                    ti.get().clone(),
                                    child_ti.clone(),
                                ) {
                                    Ok(b) => !b,
                                    Err(e) => return Err(e.into_obj()),
                                }
                            }
                            _ => true,
                        };
                        if keep {
                            out.push(r.clone());
                        }
                    }
                    Ok(List::from_vec(out).into_obj())
                },
            );
            let lctx = crate::elab::info_tree::util::lctx(&info);
            let r: Result<Obj, IoError> =
                crate::elab::info_tree::main::context_info_run_meta_m(ctx, lctx, act.into_obj());
            est_out(r.map_err(Value::into_obj))
        })
        .into_obj()
    }
    pub(crate) use crate::elab::info_tree::main as info_tree_main;
    pub(crate) use crate::elab::info_tree::util as info_tree_util;
    pub(crate) use lean_types::ProdApi;
    pub(crate) use lean_types::lean::data::lsp::basic_aux::{
        Range as LspRange, RangeApi as LspRangeApi,
    };
    pub(crate) use lean_types::lean::data::lsp::extra::{
        PlainGoal, PlainGoalApi, PlainGoalParams, PlainGoalParamsApi,
    };
    pub(crate) use lean_types::lean::data::lsp::extra::{
        PlainTermGoal, PlainTermGoalApi, PlainTermGoalParams, PlainTermGoalParamsApi,
    };
    pub(crate) use lean_types::lean::data::lsp::language_features::{
        SignatureHelp, SignatureHelpContext, SignatureHelpParams, SignatureHelpParamsApi,
        SignatureInformation,
    };
    pub(crate) use lean_types::lean::elab::info_tree::types::{
        CommandContextInfoApi, ContextInfoApi,
    };
    pub(crate) use lean_types::lean::elab::info_tree::util::{GoalsAtResult, GoalsAtResultApi};
    pub(crate) use lean_types::lean::expr::Expr;
    pub(crate) use lean_types::lean::language::basic::{
        SnapshotApi as LangSnapshotApi, SnapshotTask, SnapshotTaskApi, SnapshotTree,
        SnapshotTreeApi,
    };
    pub(crate) use lean_types::lean::language::lean::types::{
        CommandParsedSnapshot, CommandParsedSnapshotApi,
    };
    pub(crate) use lean_types::lean::language::lean::util::{
        Control as FoldControl, ControlApi as FoldControlApi,
    };
    pub(crate) use lean_types::lean::server::file_worker::signature_help::{
        CandidateKind, SearchControl,
    };
    pub(crate) use lean_types::lean::server::server_task::ServerTaskApi;
    pub(crate) use lean_types::lean::widget::interactive_goal::{
        InteractiveGoal, InteractiveGoalApi, InteractiveTermGoal, InteractiveTermGoalApi,
    };
    pub(crate) use lean_types::lean::widget::interactive_goal::{
        InteractiveGoals, InteractiveGoalsApi,
    };
    pub(crate) use lean_types::{ListApi, Task};

    /// `{ ci with mctx }`.
    pub(crate) fn ci_with_mctx(
        ci: ContextInfo,
        mctx: lean_types::lean::metavar_context::MetavarContext,
    ) -> ContextInfo {
        let cci = ci.to_command_context_info().clone().with_mctx(mctx);
        ci.with_to_command_context_info(cci)
    }
    pub(crate) use lean_types::lean::data::lsp::internal::LocationApi;
    pub(crate) use lean_types::lean::data::lsp::internal::{RefIdent, RefInfoApi};
    pub(crate) use lean_types::lean::data::lsp::language_features::{
        DocumentHighlight, DocumentHighlightApi, DocumentHighlightKind, DocumentHighlightParams,
        DocumentHighlightParamsApi,
    };
    pub(crate) use lean_types::lean::data::lsp::language_features::{InlayHint, InlayHintParams};
    pub(crate) use lean_types::lean::data::lsp::text_sync::DidChangeTextDocumentParams;
    pub(crate) use lean_types::lean::elab::info_tree::inlay_hints::{
        InlayHint as InlayHint0, InlayHintInfo,
    };
    pub(crate) use lean_types::lean::server::file_worker::inlay_hints::InlayHintState;
    pub(crate) use lean_types::lean::server::file_worker::widget_requests::InfoPopup;
    pub(crate) use lean_types::lean::server::requests::LspResponse;
    pub(crate) type CodeWithInfos =
        TaggedText<lean_types::lean::widget::interactive_code::SubexprInfo>;
    pub(crate) use crate::meta::basic::MetaM;
    pub(crate) use crate::server::widget::interactive_code;
    pub(crate) use lean_types::init::prelude::TSyntax;
    pub(crate) use lean_types::lean::widget::tagged_text::TaggedText;

    /// `ppExprTagged`'s default delaborator, `Delaborator.delab`.
    pub(crate) fn default_delab() -> Obj {
        crate::server::support::closure_monadic_fn::<lean_types::monad::DelabFamily>(0, |m, _| {
            crate::pp::delab_basic::entries4::delab(m)
                .map(Value::into_obj)
                .map_err(Value::into_obj)
        })
        .into_obj()
    }

    /// `getExprMVarAssignment? mvarId` at `MetaM`.
    pub(crate) fn meta_get_expr_mvar_assignment_q(
        m: &mut MetaM<'_>,
        mvar_id: &lean_types::lean::expr::MVarId,
    ) -> Option<Expr> {
        use crate::meta::basic::MetaOps;
        m.get_expr_mvar_assignment(mvar_id)
    }

    pub(crate) static PP_TAG_APP_FNS: lean_obj::LeanLazy<Name> =
        lean_obj::LeanLazy::new(|| support::name(&["pp", "tagAppFns"]));
    pub(crate) static PP_EXPLICIT: lean_obj::LeanLazy<Name> =
        lean_obj::LeanLazy::new(|| support::name(&["pp", "explicit"]));
    pub(crate) static PP_MVARS_ANONYMOUS: lean_obj::LeanLazy<Name> =
        lean_obj::LeanLazy::new(|| support::name(&["pp", "mvars", "anonymous"]));
    pub(crate) static PP_PROOFS: lean_obj::LeanLazy<Name> =
        lean_obj::LeanLazy::new(|| support::name(&["pp", "proofs"]));
    pub(crate) static PP_SORRY_SOURCE: lean_obj::LeanLazy<Name> =
        lean_obj::LeanLazy::new(|| support::name(&["pp", "sorrySource"]));
    pub(crate) use lean_types::lean::data::lsp::language_features::{
        DocumentSymbol, DocumentSymbolApi, DocumentSymbolAux, DocumentSymbolAuxApi,
        DocumentSymbolResult, DocumentSymbolResultApi, SymbolKind,
    };

    /// A `RequestM` continuation `α → RequestM β` from a Rust body: the closure takes the argument,
    /// the request context and the world.
    pub(crate) fn request_cont1(
        f: impl Fn(Obj, &RequestContext) -> Result<Obj, RequestError> + Send + Sync + 'static,
    ) -> Obj {
        crate::server::support::closure_fn(3, move |args| {
            let mut a = args.into_iter();
            let (x, rc) = (a.next().unwrap(), a.next().unwrap());
            let rc = RequestContext::from_obj(rc);
            est_out(f(x, &rc).map_err(Value::into_obj))
        })
        .into_obj()
    }

    /// A `RequestM β` action from a Rust body (the closure takes the request context and the world).
    pub(crate) fn request_act(
        f: impl Fn(&RequestContext) -> Result<Obj, RequestError> + Send + Sync + 'static,
    ) -> Obj {
        crate::server::support::closure_fn(2, move |args| {
            let mut a = args.into_iter();
            let rc = RequestContext::from_obj(a.next().unwrap());
            est_out(f(&rc).map_err(Value::into_obj))
        })
        .into_obj()
    }

    /// `liftM (x : IO α) : RequestM α`: an `IO.Error` becomes `RequestError.ofIoError`.
    pub(crate) fn lift_io<T>(r: Result<T, IoError>) -> Result<T, RequestError> {
        r.map_err(requests::request_error_of_io_error)
    }

    /// `liftM (x : CancellableM α) : RequestM α`: runs `x` with the request's cancellation token; a
    /// cancellation becomes `RequestError.requestCancelled`.
    pub(crate) fn lift_cancellable(
        r: Result<Except<Obj, Obj>, IoError>,
    ) -> Result<Obj, RequestError> {
        match lift_io(r)?.view() {
            ExceptView::Ok { a0 } => Ok(a0.clone()),
            ExceptView::Error { .. } => Err(
                crate::lean_globals::lean::server::requests::REQUEST_CANCELLED
                    .get()
                    .clone(),
            ),
            _ => unreachable!(),
        }
    }

    /// `findCompletionCmdDataAtPos doc pos`: the command syntax and info tree at `pos` (whitespace
    /// after a command counts as part of it).
    pub fn find_completion_cmd_data_at_pos(doc: EditableDocument, pos: PosRaw) -> Obj {
        let core = doc.to_editable_document_core();
        crate::elab::language::lean::util::find_cmd_data_at_pos(
            core.init_snap().clone(),
            core.meta().text().clone(),
            pos,
            true,
        )
        .into_obj()
    }

    /// `handleCompletion p`.
    #[lean_obj::lean_export("Lean.Server.FileWorker.handleCompletion", io, boxed)]
    pub fn handle_completion(
        p: CompletionParams,
        rc: &RequestContext,
    ) -> Result<Obj, RequestError> {
        let doc = rc.doc().clone();
        let core = doc.to_editable_document_core();
        let text = core.meta().text().clone();
        let pos = crate::data::data::lsp_utf16::lsp_pos_to_utf8_pos(
            &text,
            p.to_text_document_position_params().position().clone(),
        );
        let caps = rc.init_params().capabilities().clone();
        let task =
            ServerTask::<Obj>::from_obj(find_completion_cmd_data_at_pos(doc.clone(), pos.clone()));
        let (doc, p, caps, pos) = (
            Shared::new(doc),
            Shared::new(p),
            Shared::new(caps),
            Shared::new(pos),
        );
        let cont = request_cont1(move |cmd_data, rc| {
            let cmd_data: LOption<Prod<Syntax, InfoTree>> = Value::from_obj(cmd_data);
            let Some(cd) = cmd_data.get() else {
                return Ok(ResolvableCompletionList::mk(true, LArray::new()).into_obj());
            };
            let meta = doc.get().to_editable_document_core().meta().clone();
            let r = crate::server::server::completion::exports::find_q(
                meta.uri().clone(),
                p.get()
                    .to_text_document_position_params()
                    .position()
                    .clone(),
                meta.text().clone(),
                pos.get().clone(),
                cd.fst().clone(),
                cd.snd().clone(),
                caps.get().clone(),
                rc.cancel_tk(),
            );
            lift_cancellable(r.map(|e| Value::from_obj(e.into_obj())))
        });
        requests::request_m_map_task_costly(task, cont, rc)
    }

    /// `handleCompletionItemResolve item`: fills in the item's pretty-printed type.
    #[lean_obj::lean_export("Lean.Server.FileWorker.handleCompletionItemResolve", io, boxed)]
    pub fn handle_completion_item_resolve(
        item: CompletionItem,
        rc: &RequestContext,
    ) -> Result<Obj, RequestError> {
        let doc = rc.doc().clone();
        let text = doc.to_editable_document_core().meta().text().clone();
        let pure_item = || requests::request_task_pure(item.clone().into_obj());
        // `item.data?.bind fun data => (fromJson? data).toOption`
        let Some(data) = item.data_q().get() else {
            return Ok(pure_item());
        };
        let data = match from_json_resolvable_completion_item_data(data.clone()) {
            Some(d) => d,
            None => return Ok(pure_item()),
        };
        let Some(id) = data.id_q().get().cloned() else {
            return Ok(pure_item());
        };
        let Some(c_pos) = data.c_pos_q().get().cloned() else {
            return Ok(pure_item());
        };
        let pos = crate::data::data::lsp_utf16::lsp_pos_to_utf8_pos(&text, data.pos().clone());
        let task = ServerTask::<Obj>::from_obj(find_completion_cmd_data_at_pos(doc, pos.clone()));
        let (text, pos, item, id, c_pos) = (
            Shared::new(text),
            Shared::new(pos),
            Shared::new(item),
            Shared::new(id),
            Shared::new(c_pos),
        );
        let cont = request_cont1(move |cmd_data, _rc| {
            let cmd_data: LOption<Prod<Syntax, InfoTree>> = Value::from_obj(cmd_data);
            let Some(cd) = cmd_data.get() else {
                return Ok(item.get().clone().into_obj());
            };
            let r =
                crate::server::server::completion::completion_resolution::resolve_completion_item_q(
                    text.get().clone(),
                    pos.get().clone(),
                    cd.fst().clone(),
                    cd.snd().clone(),
                    item.get().clone(),
                    id.get().clone(),
                    c_pos.get(),
                );
            lift_io(r).map(Value::into_obj)
        });
        requests::request_m_map_task_costly(task, cont, rc)
    }

    /// `handleHover p`: the docstring or the elaboration info under the cursor.
    #[lean_obj::lean_export("Lean.Server.FileWorker.handleHover", io, boxed)]
    pub fn handle_hover(p: HoverParams, rc: &RequestContext) -> Result<Obj, RequestError> {
        let doc = rc.doc().clone();
        let text = doc.to_editable_document_core().meta().text().clone();
        let hover_pos = crate::data::data::lsp_utf16::lsp_pos_to_utf8_pos(
            &text,
            p.to_text_document_position_params().position().clone(),
        );
        let hp = Shared::new(hover_pos.clone());
        let pred = crate::server::support::closure_fn(1, move |args| {
            let s = Snapshot::from_obj(support::arg1(args));
            support::of_bool(snapshots::snapshot_end_pos(&s).byte_idx() > hp.get().byte_idx())
        });
        let not_found = request_act(|_| Ok(LOption::<Hover>::none().into_obj()));
        let (text, hover_pos) = (Shared::new(text), Shared::new(hover_pos));
        let x = request_cont1(move |snap, _rc| {
            let snap = Snapshot::from_obj(snap);
            hover_at(&snap, text.get(), hover_pos.get()).map(Value::into_obj)
        });
        requests::request_m_with_wait_find_snap(doc, pred.into_obj(), not_found, x, rc)
    }

    /// `handleHover.mkHover s r`.
    pub(crate) fn mk_hover(text: &FileMap, s: &LString, r: SyntaxRange) -> Hover {
        let s = crate::server::server::file_worker::example_hover::hover_rewrite_examples(s);
        Hover::mk(
            MarkupContent::mk(MarkupKind::Markdown, s),
            LOption::some(crate::server::server::utils::syntax_range_to_lsp_range(
                text.clone(),
                r,
            )),
        )
    }

    /// The `withWaitFindSnap` body of `handleHover` on the found snapshot.
    pub(crate) fn hover_at(
        snap: &Snapshot,
        text: &FileMap,
        hover_pos: &PosRaw,
    ) -> Result<LOption<Hover>, RequestError> {
        use lean_types::init::prelude::SyntaxView;
        let hp = Shared::new(hover_pos.clone());
        // `snap.stx.findStack? (·.getRange?.any (·.contains hoverPos))`
        let visit = crate::server::support::closure_fn(1, move |args| {
            let stx = Syntax::from_obj(support::arg1(args));
            let r = match crate::data::vocab::syntax::get_range_q(&stx, false).get() {
                Some(range) => range_contains(range, hp.get(), false),
                None => false,
            };
            support::of_bool(r)
        })
        .into_obj();
        // `accept` defaults to `fun stx => !stx.hasArgs`.
        let accept = crate::server::support::closure_fn(1, |args| {
            let stx = Syntax::from_obj(support::arg1(args));
            let has_args = match stx.view() {
                SyntaxView::Node { args, .. } => !args.is_empty(),
                _ => false,
            };
            support::of_bool(!has_args)
        })
        .into_obj();
        let stack = crate::data::vocab::syntax::find_stack_q(snapshot_stx(snap), visit, accept);
        let env = snapshot_env(snap);
        let mut stx_doc: Option<(LString, SyntaxRange)> = None;
        if let Some(stack) = stack.get() {
            // `stack.findSomeM? fun (stx, _) => …`
            for entry in stack.iter() {
                let stx = entry.fst();
                let SyntaxView::Node { kind, .. } = stx.view() else {
                    continue;
                };
                let doc_str = lift_io(find_doc_string_q(env.clone(), kind.clone(), true))?;
                if let Some(d) = doc_str.get() {
                    let range = crate::data::vocab::syntax::get_range_q(stx, false)
                        .get()
                        .cloned()
                        .unwrap_or_else(|| {
                            option_get_panic(lean_types::lean::syntax::RangeApi::mk(
                                PosRaw::from_obj(Obj::boxed(0)),
                                PosRaw::from_obj(Obj::boxed(0)),
                            ))
                        });
                    stx_doc = Some((d.clone(), range));
                    break;
                }
            }
        }
        // `snap.infoTree.hoverableInfoAtM? (m := Id) hoverPos`
        let result: LOption<InfoWithCtx> =
            ::lean_obj::retype(crate::elab::info_tree::util::hoverable_info_at_m_q(
                Value::from_obj(id_monad().into_obj()),
                snapshot_info_tree(snap.clone()),
                hover_pos.clone(),
                false,
                default_hover_filter_id(),
            ));
        if let Some(result) = result.get() {
            let ctx = result.ctx().clone();
            let info = result.info().clone();
            if let Some(range) = crate::elab::info_tree::util::range_q(&info).get() {
                let more_specific = match &stx_doc {
                    None => true,
                    Some((_, stx_range)) => {
                        crate::data::vocab::syntax::range_includes(stx_range, range, false, false)
                    }
                };
                if more_specific {
                    let fmt = lift_io(crate::elab::info_tree::util::fmt_hover_q(ctx, info))?;
                    if let Some(hover_fmt) = fmt.get() {
                        let s = format_to_string(hover_fmt.fmt_().clone());
                        return Ok(LOption::some(mk_hover(text, &s, range.clone())));
                    }
                }
            }
        }
        if let Some((d, range)) = stx_doc {
            return Ok(LOption::some(mk_hover(text, &d, range)));
        }
        Ok(LOption::none())
    }

    /// `handleDefinition kind p`: the location links of the info under the cursor.
    #[lean_obj::lean_export("Lean.Server.FileWorker.handleDefinition", io, boxed, repr(x0 = u8))]
    pub fn handle_definition(
        kind: lean_types::lean::server::go_to::GoToKind,
        p: TextDocumentPositionParams,
        rc: &RequestContext,
    ) -> Result<Obj, RequestError> {
        let kind = kind as u8;
        let doc = rc.doc().clone();
        let text = doc.to_editable_document_core().meta().text().clone();
        let hover_pos =
            crate::data::data::lsp_utf16::lsp_pos_to_utf8_pos(&text, p.position().clone());
        let hp = Shared::new(hover_pos.clone());
        let pred = crate::server::support::closure_fn(1, move |args| {
            let s = Snapshot::from_obj(support::arg1(args));
            support::of_bool(snapshots::snapshot_end_pos(&s).byte_idx() >= hp.get().byte_idx())
        });
        let not_found = request_act(|_| Ok(LArray::<Obj>::new().into_obj()));
        let (doc2, hover_pos) = (Shared::new(doc.clone()), Shared::new(hover_pos));
        let x = request_cont1(move |snap, _rc| {
            let snap = Snapshot::from_obj(snap);
            let filter = definition_filter(kind);
            let info: LOption<InfoWithCtx> = lift_io(io_hoverable_info_at(
                snapshot_info_tree(snap.clone()),
                hover_pos.get().clone(),
                true,
                filter,
            ))?;
            let Some(info) = info.get() else {
                return Ok(LArray::<Obj>::new().into_obj());
            };
            let meta = doc2.get().to_editable_document_core().meta().clone();
            let r = crate::server::server::go_to::location_links_of_info(
                meta,
                lean_types::lean::server::go_to::GoToKind::from_repr(kind),
                info.clone(),
                LOption::some(snapshot_info_tree(snap.clone())),
            );
            lift_io(r).map(Value::into_obj)
        });
        requests::request_m_with_wait_find_snap(doc, pred.into_obj(), not_found, x, rc)
    }

    /// `getInteractiveTermGoal p`: the expected type at the cursor as an interactive goal.
    #[lean_obj::lean_export("Lean.Server.FileWorker.getInteractiveTermGoal", io, boxed)]
    pub fn get_interactive_term_goal(
        p: PlainTermGoalParams,
        rc: &RequestContext,
    ) -> Result<Obj, RequestError> {
        let doc = rc.doc().clone();
        let core = doc.to_editable_document_core();
        let text = core.meta().text().clone();
        let position = p.to_text_document_position_params().position().clone();
        let hover_pos = crate::data::data::lsp_utf16::lsp_pos_to_utf8_pos(&text, position.clone());
        let task = crate::elab::language::lean::util::find_info_tree_at_pos(
            core.init_snap().clone(),
            text.clone(),
            hover_pos.clone(),
            true,
        );
        let task = ServerTask::<Obj>::from_obj(task.into_obj());
        let (text, hover_pos, position) = (
            Shared::new(text),
            Shared::new(hover_pos),
            Shared::new(position),
        );
        // `Option.bindM fun infoTree => …`
        let cont = request_cont1(move |info_tree, _rc| {
            let info_tree: LOption<InfoTree> = Value::from_obj(info_tree);
            let Some(info_tree) = info_tree.get() else {
                return Ok(LOption::<Obj>::none().into_obj());
            };
            term_goal_at(
                info_tree.clone(),
                text.get(),
                hover_pos.get(),
                position.get(),
            )
            .map(Value::into_obj)
        });
        requests::request_m_map_task_costly(task, cont, rc)
    }

    /// The body of `getInteractiveTermGoal` on the found info tree.
    pub(crate) fn term_goal_at(
        info_tree: InfoTree,
        text: &FileMap,
        hover_pos: &PosRaw,
        position: &LspPosition,
    ) -> Result<LOption<InteractiveTermGoal>, RequestError> {
        use lean_types::lean::elab::info_tree::types::{InfoView, TermInfoApi};
        let r = crate::elab::info_tree::util::term_goal_at_q(info_tree, hover_pos.clone());
        let Some(r) = r.get() else {
            return Ok(LOption::none());
        };
        let (ci, i) = (r.ctx().clone(), r.info().clone());
        let InfoView::OfTermInfo { i: ti } = i.view() else {
            return Ok(LOption::none());
        };
        let ti = ti.clone();
        let lctx = crate::elab::info_tree::util::lctx(&i);
        let ti2 = Shared::new(ti.clone());
        let ty_act = crate::server::support::closure_monadic_fn::<lean_types::monad::MetaFamily>(
            0,
            move |m, _| {
                let ti = ti2.get();
                // `ti.expectedType?.getD (← Meta.inferType ti.expr)`: the `inferType` runs first, always.
                let r = (|| -> Result<Expr, Exception> {
                    use crate::meta::basic::MetaOps;
                    let inferred = m.infer_type(ti.expr().clone())?;
                    let t = ti.expected_type_q().get().cloned().unwrap_or(inferred);
                    Ok(m.instantiate_mvars(t))
                })();
                r.map(Value::into_obj).map_err(Value::into_obj)
            },
        );
        let ty: Expr = ::lean_obj::retype(lift_io(
            crate::elab::info_tree::main::context_info_run_meta_m(
                ci.clone(),
                lctx.clone(),
                ty_act.into_obj(),
            ),
        )?);
        let lctx2 = if ti.is_binder() {
            crate::data::vocab::local_context::pop(lctx)
        } else {
            lctx
        };
        let ty = Shared::new(ty);
        let goal_act = crate::server::support::closure_monadic_fn::<lean_types::monad::MetaFamily>(
            0,
            move |m, _| {
                let r = (|| -> Result<InteractiveGoal, Exception> {
                    let mv = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
                        m,
                        LOption::some(ty.get().clone()),
                        lean_types::lean::metavar_context::MetavarKind::from_repr(0),
                        Name::from_obj(Obj::boxed(0)),
                    )?;
                    crate::server::widget::interactive_goal::goal_to_interactive(
                        m,
                        mvar_id_bang(&mv),
                    )
                })();
                r.map(Value::into_obj).map_err(Value::into_obj)
            },
        );
        let goal: InteractiveGoal = ::lean_obj::retype(lift_io(
            crate::elab::info_tree::main::context_info_run_meta_m(ci, lctx2, goal_act.into_obj()),
        )?);
        let range = match crate::elab::info_tree::util::range_q(&i).get() {
            Some(r) => {
                crate::server::server::utils::syntax_range_to_lsp_range(text.clone(), r.clone())
            }
            None => LspRange::mk(position.clone(), position.clone()),
        };
        let term = crate::server::server::rpc::basic::with_rpc_ref_mk(::lean_obj::Value::from_obj(
            ::lean_obj::Value::into_obj(ti),
        ));
        Ok(LOption::some(InteractiveTermGoal::mk(
            goal.to_interactive_goal_core().clone(),
            range,
            Value::from_obj(term.into_obj()),
        )))
    }

    /// `e.mvarId!`.
    pub(crate) fn mvar_id_bang(e: &Expr) -> lean_types::lean::expr::MVarId {
        match e.view() {
            lean_types::lean::expr::ExprView::Mvar { mvar_id } => mvar_id.clone(),
            _ => unreachable!("mkFreshExprMVar returns a metavariable"),
        }
    }

    /// `handlePlainTermGoal p`: `getInteractiveTermGoal` rendered as text.
    #[lean_obj::lean_export("Lean.Server.FileWorker.handlePlainTermGoal", io, boxed)]
    pub fn handle_plain_term_goal(
        p: PlainTermGoalParams,
        rc: &RequestContext,
    ) -> Result<Obj, RequestError> {
        let t = ServerTask::<Obj>::from_obj(get_interactive_term_goal(p, rc)?);
        // `t.mapCheap <| Except.map <| Option.map fun goal => …`
        let f = crate::server::support::closure_fn(1, |args| {
            let r: Except<RequestError, LOption<InteractiveTermGoal>> =
                Value::from_obj(support::arg1(args));
            let r = match r.view() {
                ExceptView::Ok { a0 } => {
                    let v = match a0.get() {
                        None => LOption::<PlainTermGoal>::none(),
                        Some(goal) => {
                            let s = format_to_string(
                                crate::server::widget::interactive_goal::interactive_term_goal_pretty(
                                    goal.clone(),
                                ),
                            );
                            LOption::some(PlainTermGoal::mk(s, goal.range().clone()))
                        }
                    };
                    Except::<RequestError, LOption<PlainTermGoal>>::ok(v)
                }
                ExceptView::Error { a0 } => Except::error(a0.clone()),
                _ => unreachable!(),
            };
            r.into_obj()
        });
        Ok(crate::server::server::server_task::map_cheap(f.into_obj(), t).into_obj())
    }

    /// `handleSignatureHelp p`.
    #[lean_obj::lean_export("Lean.Server.FileWorker.handleSignatureHelp", io, boxed)]
    pub fn handle_signature_help(
        p: SignatureHelpParams,
        rc: &RequestContext,
    ) -> Result<Obj, RequestError> {
        let doc = rc.doc().clone();
        let core = doc.to_editable_document_core();
        let text = core.meta().text().clone();
        let requested_pos = crate::data::data::lsp_utf16::lsp_pos_to_utf8_pos(
            &text,
            p.to_text_document_position_params().position().clone(),
        );
        let task = crate::elab::language::lean::util::find_cmd_data_at_pos(
            core.init_snap().clone(),
            text.clone(),
            requested_pos.clone(),
            false,
        );
        let task = ServerTask::<Obj>::from_obj(task.into_obj());
        let (text, ctx_q, requested_pos) = (
            Shared::new(text),
            Shared::new(p.context_q().clone()),
            Shared::new(requested_pos),
        );
        let cont = request_cont1(move |cmd_data, _rc| {
            let cmd_data: LOption<Prod<Syntax, InfoTree>> = Value::from_obj(cmd_data);
            let Some(cd) = cmd_data.get() else {
                return Ok(LOption::<SignatureHelp>::none().into_obj());
            };
            let r = find_signature_help_q(
                text.get().clone(),
                ctx_q.get(),
                cd.fst().clone(),
                cd.snd().clone(),
                requested_pos.get().clone(),
            );
            lift_io(r).map(Value::into_obj)
        });
        requests::request_m_map_task_costly(task, cont, rc)
    }

    /// `findGoalsAt? doc hoverPos`: the goals of the innermost tactic snapshots around `hoverPos`.
    pub fn find_goals_at_q(doc: EditableDocument, hover_pos: PosRaw) -> Obj {
        use crate::server::server::server_task as st;
        let core = doc.to_editable_document_core();
        let text = core.meta().text().clone();
        let parsed = crate::elab::language::lean::util::find_cmd_parsed_snap(
            core.init_snap().clone(),
            text.clone(),
            hover_pos.clone(),
        );
        let (text, hover_pos) = (Shared::new(text), Shared::new(hover_pos));
        let f = crate::server::support::closure_fn(1, move |args| {
            let cmd_parsed: LOption<CommandParsedSnapshot> = Value::from_obj(support::arg1(args));
            let Some(cmd_parsed) = cmd_parsed.get() else {
                return st::pure(LOption::<Obj>::none().into_obj()).into_obj();
            };
            // `toSnapshotTree cmdParsed.elabSnap` (the instance gives a `ToSnapshotTreeM` action, run
            // with the identity transformation).
            let tree: SnapshotTree = crate::elab::language::basic::to_snapshot_tree(
                ::lean_obj::retype(crate::lean_globals::lean::language::lean::types::INST_TO_SNAPSHOT_TREE_COMMAND_ELABORATING_SNAPSHOT.get().clone()),
                ::lean_obj::retype(cmd_parsed.elab_snap().clone()),
            );
            let (text, hover_pos) = (text.clone(), hover_pos.clone());
            let fold = crate::server::support::closure_fn(2, move |args| {
                let mut a = args.into_iter();
                let (snap, old_goals) = (a.next().unwrap(), a.next().unwrap());
                let snap: SnapshotTask<SnapshotTree> = Value::from_obj(snap);
                find_goals_fold_step(snap, old_goals, text.get(), hover_pos.get()).into_obj()
            });
            let t: Task<Obj> = crate::elab::language::lean::util::snapshot_tree_fold_snaps(
                tree,
                List::<Obj>::nil().into_obj(),
                fold.into_obj(),
            );
            // `t.asServerTask.mapCheap fun | [] => none | goals => goals`
            let g = crate::server::support::closure_fn(1, |args| {
                let goals: List<Obj> = Value::from_obj(support::arg1(args));
                if goals.is_nil() {
                    LOption::<Obj>::none().into_obj()
                } else {
                    LOption::some(goals.into_obj()).into_obj()
                }
            });
            st::map_cheap(g.into_obj(), ServerTask::mk(t)).into_obj()
        });
        st::bind_costly(
            ServerTask::mk(Value::from_obj(parsed.into_obj())),
            f.into_obj(),
        )
        .into_obj()
    }

    /// One step of `findGoalsAt?`'s `foldSnaps`.
    pub(crate) fn find_goals_fold_step(
        snap: SnapshotTask<SnapshotTree>,
        old_goals: Obj,
        text: &FileMap,
        hover_pos: &PosRaw,
    ) -> Task<Obj> {
        let pure = |goals: Obj, c: FoldControl| {
            Task::pure(Prod::<Obj, FoldControl>::new(goals, c).into_obj())
        };
        let Some(stx) = snap.stx_q().get() else {
            return pure(old_goals, FoldControl::proceed(false));
        };
        let Some((pos, tail_pos, trailing_pos)) = find_goals_get_positions(stx) else {
            return pure(old_goals, FoldControl::proceed(true));
        };
        let snap_range = SyntaxRange::mk(pos.clone(), trailing_pos.clone());
        let has_no_trailing_whitespace = tail_pos.byte_idx() == trailing_pos.byte_idx();
        if !crate::elab::language::lean::util::file_map_range_contains_hover_pos(
            text,
            &snap_range,
            hover_pos,
            has_no_trailing_whitespace,
        ) {
            return pure(old_goals, FoldControl::proceed(false));
        }
        let (text, hover_pos, old_goals) = (
            Shared::new(text.clone()),
            Shared::new(hover_pos.clone()),
            Shared::new(old_goals),
        );
        let (pos, tail_pos) = (Shared::new(pos), Shared::new(tail_pos));
        let k = crate::server::support::closure_fn(1, move |args| {
            let tree = SnapshotTree::from_obj(support::arg1(args));
            let Some(info_tree) = tree.element().info_tree_q().get() else {
                return Prod::<Obj, FoldControl>::new(
                    old_goals.get().clone(),
                    FoldControl::proceed(true),
                )
                .into_obj();
            };
            // spec 017 FR48: a body served from the proof-term cache, elaborated for its goals.
            let goals = crate::elab::info_tree::util::goals_at_q(
                text.get().clone(),
                crate::elab::proof_cache::force_deferred(info_tree),
                hover_pos.get().clone(),
            );
            let optimal_snap_range = SyntaxRange::mk(pos.get().clone(), tail_pos.get().clone());
            let is_optimal_goal_set =
                crate::elab::language::lean::util::file_map_range_contains_hover_pos(
                    text.get(),
                    &optimal_snap_range,
                    hover_pos.get(),
                    has_no_trailing_whitespace,
                ) || goals.iter().any(|g| !g.indented());
            let c = if is_optimal_goal_set {
                FoldControl::done()
            } else {
                FoldControl::proceed(true)
            };
            Prod::<Obj, FoldControl>::new(goals.into_obj(), c).into_obj()
        });
        crate::server::server::server_task::task_map(
            k.into_obj(),
            Value::from_obj(snap.task().clone().into_obj()),
            crate::server::server::server_task::PRIO_DEFAULT,
            true,
        )
    }

    /// `getInteractiveGoals p`: the interactive goals at the cursor, before or after the tactic.
    #[lean_obj::lean_export("Lean.Server.FileWorker.getInteractiveGoals", io, boxed)]
    pub fn get_interactive_goals(
        p: PlainGoalParams,
        rc: &RequestContext,
    ) -> Result<Obj, RequestError> {
        let doc = rc.doc().clone();
        let text = doc.to_editable_document_core().meta().text().clone();
        let hover_pos = crate::data::data::lsp_utf16::lsp_pos_to_utf8_pos(
            &text,
            p.to_text_document_position_params().position().clone(),
        );
        let task = ServerTask::<Obj>::from_obj(find_goals_at_q(doc, hover_pos));
        // `Option.mapM fun rs => …`
        let cont = request_cont1(|rs, _rc| {
            let rs: LOption<List<GoalsAtResult>> = Value::from_obj(rs);
            let Some(rs) = rs.get() else {
                return Ok(LOption::<Obj>::none().into_obj());
            };
            let mut all: Vec<InteractiveGoal> = Vec::new();
            for r in rs.iter() {
                let goals = goals_of_result(r)?;
                all.extend(goals.goals().iter().cloned());
            }
            Ok(LOption::some(InteractiveGoals::mk(LArray::from_vec(all))).into_obj())
        });
        requests::request_m_map_task_costly(task, cont, rc)
    }

    /// The interactive goals of one `GoalsAtResult` (with the diff against the other side).
    pub(crate) fn goals_of_result(r: &GoalsAtResult) -> Result<InteractiveGoals, RequestError> {
        use lean_types::lean::elab::info_tree::types::TacticInfoApi;
        let (ci, ti, use_after) = (r.ctx_info().clone(), r.tactic_info().clone(), r.use_after());
        let ci_after = ci_with_mctx(ci.clone(), ti.mctx_after().clone());
        let ci = if use_after {
            ci_after.clone()
        } else {
            ci_with_mctx(ci, ti.mctx_before().clone())
        };
        let empty_lctx = crate::lean_globals::lean::local_context::EMPTY
            .get()
            .clone();
        let ti2 = Shared::new(ti.clone());
        let act = crate::server::support::closure_monadic_fn::<lean_types::monad::MetaFamily>(
            0,
            move |m, _| {
                let ti = ti2.get();
                let mvars = if use_after {
                    ti.goals_after().clone()
                } else {
                    ti.goals_before().clone()
                };
                let mut out = Vec::new();
                for g in mvars.iter() {
                    match crate::server::widget::interactive_goal::goal_to_interactive(m, g.clone())
                    {
                        Ok(ig) => out.push(ig),
                        Err(e) => return Err(e.into_obj()),
                    }
                }
                Ok(InteractiveGoals::mk(LArray::from_vec(out)).into_obj())
            },
        );
        let goals: InteractiveGoals = ::lean_obj::retype(lift_io(
            crate::elab::info_tree::main::context_info_run_meta_m(
                ci,
                empty_lctx.clone(),
                act.into_obj(),
            ),
        )?);
        let (ti3, goals2) = (Shared::new(ti), Shared::new(goals));
        let diff = crate::server::support::closure_monadic_fn::<lean_types::monad::MetaFamily>(
            0,
            move |m, _| {
                // `try Widget.diffInteractiveGoals useAfter ti goals catch _ => return goals`
                let r = lean_obj::except::try_catch(
                    m,
                    |m| {
                        crate::server::widget::diff::diff_interactive_goals(
                            m,
                            use_after,
                            ti3.get().clone(),
                            goals2.get().clone(),
                        )
                    },
                    |_, _| Ok(goals2.get().clone()),
                );
                r.map(Value::into_obj).map_err(Value::into_obj)
            },
        );
        lift_io(::lean_obj::retype_result(
            crate::elab::info_tree::main::context_info_run_meta_m(
                ci_after,
                empty_lctx,
                diff.into_obj(),
            ),
        ))
    }

    /// `handlePlainGoal p`: the goals at the cursor as text.
    #[lean_obj::lean_export("Lean.Server.FileWorker.handlePlainGoal", io, boxed)]
    pub fn handle_plain_goal(p: PlainGoalParams, rc: &RequestContext) -> Result<Obj, RequestError> {
        let t = ServerTask::<Obj>::from_obj(get_interactive_goals(p, rc)?);
        let f = crate::server::support::closure_fn(1, |args| {
            let r: Except<RequestError, LOption<InteractiveGoals>> =
                Value::from_obj(support::arg1(args));
            let r = match r.view() {
                ExceptView::Ok { a0 } => {
                    let v = match a0.get() {
                        None => LOption::<PlainGoal>::none(),
                        Some(gs) => LOption::some(plain_goal_of(gs)),
                    };
                    Except::<RequestError, LOption<PlainGoal>>::ok(v)
                }
                ExceptView::Error { a0 } => Except::error(a0.clone()),
                _ => unreachable!(),
            };
            r.into_obj()
        });
        Ok(crate::server::server::server_task::map_cheap(f.into_obj(), t).into_obj())
    }

    /// `handlePlainGoal`'s rendering of the goals.
    pub(crate) fn plain_goal_of(gs: &InteractiveGoals) -> PlainGoal {
        let goals = gs.goals();
        if goals.is_empty() {
            return PlainGoal::mk(LString::new("no goals"), LArray::new());
        }
        let goal_strs: Vec<LString> = goals
            .iter()
            .map(|g| {
                format_to_string(
                    crate::server::widget::interactive_goal::interactive_goal_pretty(g.clone()),
                )
            })
            .collect();
        let blocks: Vec<String> = goal_strs
            .iter()
            .map(|g| format!("```lean\n{}\n```", g.as_str()))
            .collect();
        let md = blocks.join("\n---\n");
        PlainGoal::mk(LString::new(&md), LArray::from_vec(goal_strs))
    }

    /// `handleDocumentHighlight p`: the references of the identifier under the cursor, or the
    /// `return` under the cursor and its enclosing `do`.
    #[lean_obj::lean_export("Lean.Server.FileWorker.handleDocumentHighlight", io, boxed)]
    pub fn handle_document_highlight(
        p: DocumentHighlightParams,
        rc: &RequestContext,
    ) -> Result<Obj, RequestError> {
        let doc = rc.doc().clone();
        let text = doc.to_editable_document_core().meta().text().clone();
        let position = p.to_text_document_position_params().position().clone();
        let pos = crate::data::data::lsp_utf16::lsp_pos_to_utf8_pos(&text, position.clone());
        let pp = Shared::new(pos.clone());
        let pred = crate::server::support::closure_fn(1, move |args| {
            let s = Snapshot::from_obj(support::arg1(args));
            support::of_bool(snapshot_end_pos(&s).byte_idx() >= pp.get().byte_idx())
        });
        let not_found = request_act(|_| Ok(LArray::<Obj>::new().into_obj()));
        let (doc2, text, pos, position) = (
            Shared::new(doc.clone()),
            Shared::new(text),
            Shared::new(pos),
            Shared::new(position),
        );
        let x = request_cont1(move |snap, _rc| {
            let snap = Snapshot::from_obj(snap);
            let cmd_snaps = doc2.get().to_editable_document_core().cmd_snaps().clone();
            let (snaps, _err): (List<Snapshot>, Obj) = {
                let r: Prod<List<Snapshot>, Obj> =
                    Value::from_obj(crate::server::server::async_list::get_finished_prefix(
                        Value::from_obj(cmd_snaps.into_obj()),
                    ));
                (r.fst().clone(), r.snd().clone())
            };
            let snaps: Vec<Snapshot> = snaps.iter().cloned().collect();
            if let Some(his) = lift_io(highlight_refs_q(text.get(), position.get(), &snaps))? {
                return Ok(his.into_obj());
            }
            if let Some(hi) = highlight_return_q(text.get(), pos.get(), None, &snapshot_stx(&snap))
            {
                return Ok(LArray::from_vec(vec![hi]).into_obj());
            }
            Ok(LArray::<DocumentHighlight>::new().into_obj())
        });
        requests::request_m_with_wait_find_snap(doc, pred.into_obj(), not_found, x, rc)
    }

    /// `handleDocumentHighlight.highlightReturn? doRange? stx`.
    pub(crate) fn highlight_return_q(
        text: &FileMap,
        pos: &PosRaw,
        do_range: Option<LspRange>,
        stx: &Syntax,
    ) -> Option<DocumentHighlight> {
        let kind_text = || LOption::some(lean_types::Boxed::new(DocumentHighlightKind::Text));
        if slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), DO_RETURN.get()) {
            // `` `(doElem|return%$i $e) ``
            let arg1 = slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(1));
            if slean_init::core_data::init::prelude::syntax_matches_null(
                arg1.clone(),
                &Nat::small(1),
            ) {
                let i = slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(0));
                let e = slean_init::core_data::init::prelude::syntax_get_arg(&arg1, &Nat::small(0));
                if let Some(range) = crate::data::vocab::syntax::get_range_q(&i, false).get()
                    && range_contains(range, pos, false)
                {
                    let r = match do_range {
                        Some(r) => r,
                        None => crate::server::server::utils::syntax_range_to_lsp_range(
                            text.clone(),
                            range.clone(),
                        ),
                    };
                    return Some(DocumentHighlight::mk(r, kind_text()));
                }
                return highlight_return_q(text, pos, do_range, &e);
            }
        } else if slean_init::core_data::init::prelude::syntax_is_of_kind(
            stx.clone(),
            DO_KIND.get(),
        ) {
            // `` `(do%$i $elems) ``
            let i = slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(0));
            let elems = slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(1));
            let range = match crate::data::vocab::syntax::get_range_q(&i, false).get() {
                Some(r) => r.clone(),
                None => option_get_panic(default_range()),
            };
            let r = crate::server::server::utils::syntax_range_to_lsp_range(text.clone(), range);
            return highlight_return_q(text, pos, Some(r), &elems);
        }
        // `stx.getArgs.findSome? (highlightReturn? doRange?)`
        let args = slean_init::core_data::init::prelude::syntax_get_args(stx);
        args.iter()
            .find_map(|a| highlight_return_q(text, pos, do_range.clone(), a))
    }

    /// `handleDocumentHighlight.highlightRefs? snaps`.
    pub(crate) fn highlight_refs_q(
        text: &FileMap,
        position: &LspPosition,
        snaps: &[Snapshot],
    ) -> Result<Option<LArray<DocumentHighlight>>, IoError> {
        let trees: Vec<InfoTree> = snaps
            .iter()
            .map(|s| snapshot_info_tree(s.clone()))
            .collect();
        let refs0 = crate::server::server::references::find_module_refs(
            text.clone(),
            &LArray::from_vec(trees),
            true,
            false,
        );
        let r = crate::server::server::references::module_refs_to_lsp_module_refs(refs0);
        let refs = r.fst().clone();
        let mut ranges: Vec<LspRange> = Vec::new();
        let idents = crate::server::server::references::lsp_module_refs_find_at(
            refs.clone(),
            position,
            true,
        );
        let ord = crate::lean_globals::lean::data::lsp::internal::INST_ORD_REF_IDENT
            .get()
            .clone()
            .into_obj();
        let cmp = |a: &RefIdent, b: &RefIdent| -> std::cmp::Ordering {
            let o = Closure::from_obj(ord.clone())
                .apply(vec![a.clone().into_obj(), b.clone().into_obj()]);
            match o.unbox() {
                Some(0) => std::cmp::Ordering::Less,
                Some(1) => std::cmp::Ordering::Equal,
                _ => std::cmp::Ordering::Greater,
            }
        };
        use slean_rt::containers::tree_map::TreeMapExt;
        for ident in idents.iter() {
            if let Some(info) = refs.get(cmp, ident) {
                if let Some(loc) = info.definition_q().get() {
                    ranges.push(ref_location_range(loc));
                }
                ranges.extend(info.usages().iter().map(ref_location_range));
            }
        }
        if ranges.is_empty() {
            return Ok(None);
        }
        let kind_text = || LOption::some(lean_types::Boxed::new(DocumentHighlightKind::Text));
        Ok(Some(LArray::from_vec(
            ranges
                .into_iter()
                .map(|r| DocumentHighlight::mk(r, kind_text()))
                .collect(),
        )))
    }

    /// `default : Syntax.Range` (`⟨0, 0⟩`).
    pub(crate) fn default_range() -> SyntaxRange {
        let zero = PosRaw::from_obj(Obj::boxed(0));
        SyntaxRange::mk(zero.clone(), zero)
    }

    pub(crate) static DO_RETURN: lean_obj::LeanLazy<Name> =
        lean_obj::LeanLazy::new(|| support::name(&["Lean", "Parser", "Term", "doReturn"]));
    pub(crate) static DO_KIND: lean_obj::LeanLazy<Name> =
        lean_obj::LeanLazy::new(|| support::name(&["Lean", "Parser", "Term", "do"]));

    /// `RefInfo.Location.range l`.
    pub(crate) fn ref_location_range(
        l: &lean_types::lean::data::lsp::internal::Location,
    ) -> LspRange {
        use lean_types::lean::data::lsp::basic_aux::PositionApi;
        LspRange::mk(
            LspPosition::mk(l.start_pos_line().clone(), l.start_pos_character().clone()),
            LspPosition::mk(l.end_pos_line().clone(), l.end_pos_character().clone()),
        )
    }

    /// `NamespaceEntry` (a namespace or section command awaiting its `end`).
    #[derive(Clone)]
    pub(crate) struct NamespaceEntry {
        name: Vec<Name>,
        stx: Syntax,
        selection: Syntax,
        prev_siblings: Vec<DocumentSymbol>,
    }

    /// `NamespaceEntry.finish text syms endStx entry`: the entry's symbol, with `syms` as children,
    /// pushed onto its previous siblings.
    pub(crate) fn namespace_entry_finish(
        text: &FileMap,
        syms: Vec<DocumentSymbol>,
        end_stx: Option<&Syntax>,
        entry: &NamespaceEntry,
    ) -> Vec<DocumentSymbol> {
        let get_bang = |r: LOption<SyntaxRange>| match r.get() {
            Some(r) => r.clone(),
            None => option_get_panic(default_range()),
        };
        let range = match end_stx {
            Some(end_stx) => {
                let n = slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(vec![
                    entry.stx.clone(),
                    end_stx.clone(),
                ]));
                get_bang(crate::data::vocab::syntax::get_range_q(&n, false))
            }
            None => {
                let r = get_bang(crate::data::vocab::syntax::get_range_q(&entry.stx, false));
                // `text.source.rawEndPos`: the byte size.
                let end = PosRaw::from_obj(Nat::small(text.source().as_bytes().len()).into_obj());
                r.with_stop(end)
            }
        };
        // `name.foldr (fun x y => y ++ x) Name.anonymous`
        let mut name = Name::from_obj(Obj::boxed(0));
        for x in entry.name.iter().rev() {
            name = slean_init::core_data::init::prelude::name_append(name, x.clone());
        }
        let is_section = matches!(name.view(), lean_types::init::prelude::NameView::Str { pre, str } if matches!(pre.view(), lean_types::init::prelude::NameView::Anonymous) && str.as_str().is_empty());
        let label = if is_section {
            LString::new("<section>")
        } else {
            slean_init::core_data::init::data::to_string::name::name_to_string(name, true)
        };
        let selection_range = crate::data::vocab::syntax::get_range_q(&entry.selection, false)
            .get()
            .cloned()
            .unwrap_or_else(|| range.clone());
        let sym = DocumentSymbol::mk(DocumentSymbolAux::mk(
            label,
            LOption::none(),
            SymbolKind::Namespace,
            crate::server::server::utils::syntax_range_to_lsp_range(text.clone(), range),
            crate::server::server::utils::syntax_range_to_lsp_range(text.clone(), selection_range),
            LOption::some(LArray::from_vec(syms)),
        ));
        let mut out = entry.prev_siblings.clone();
        out.push(sym);
        out
    }

    /// `handleDocumentSymbol _`: the namespaces, sections and declarations of the document.
    #[lean_obj::lean_export("Lean.Server.FileWorker.handleDocumentSymbol", io, boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn handle_document_symbol(
        _p: &lean_types::lean::data::lsp::language_features::DocumentSymbolParams,
        rc: &RequestContext,
    ) -> Result<Obj, RequestError> {
        let doc = rc.doc().clone();
        let cmd_snaps = doc.to_editable_document_core().cmd_snaps().clone();
        let t = crate::server::server::async_list::wait_all(Value::from_obj(cmd_snaps.into_obj()));
        let text = Shared::new(doc.to_editable_document_core().meta().text().clone());
        let cont = request_cont1(move |r, rc| {
            let r: Prod<List<Snapshot>, Obj> = Value::from_obj(r);
            let stxs: Vec<Syntax> = r.fst().iter().map(snapshot_stx).collect();
            let syms = to_document_symbols(text.get(), &stxs, Vec::new(), Vec::new(), rc)?;
            Ok(DocumentSymbolResult::mk(LArray::from_vec(syms)).into_obj())
        });
        requests::request_m_map_task_costly(t, cont, rc)
    }

    /// `handleDocumentSymbol.toDocumentSymbols text stxs syms stack`, its tail calls as a loop.
    pub(crate) fn to_document_symbols(
        text: &FileMap,
        stxs: &[Syntax],
        syms: Vec<DocumentSymbol>,
        stack: Vec<NamespaceEntry>,
        rc: &RequestContext,
    ) -> Result<Vec<DocumentSymbol>, RequestError> {
        let arg = |s: &Syntax, i: usize| {
            slean_init::core_data::init::prelude::syntax_get_arg(s, &Nat::small(i))
        };
        let is_none = |s: &Syntax| {
            slean_init::core_data::init::prelude::syntax_matches_null(s.clone(), &Nat::small(0))
        };
        let (mut stxs, mut syms, mut stack) = (stxs, syms, stack);
        loop {
            requests::request_m_check_cancelled(rc)?;
            let Some((stx, rest)) = stxs.split_first() else {
                // `stack.foldl (fun syms entry => entry.finish text syms none) syms`
                for entry in &stack {
                    syms = namespace_entry_finish(text, syms, None, entry);
                }
                return Ok(syms);
            };
            stxs = rest;
            // `` `(namespace $id) ``
            if slean_init::core_data::init::prelude::syntax_is_of_kind(
                stx.clone(),
                DS_NAMESPACE.get(),
            ) {
                let id = arg(stx, 1);
                let name =
                    components_rev(&slean_init::core_data::init::prelude::syntax_get_id(&id));
                let prev = std::mem::take(&mut syms);
                stack.insert(
                    0,
                    NamespaceEntry {
                        name,
                        stx: stx.clone(),
                        selection: id,
                        prev_siblings: prev,
                    },
                );
                continue;
            }
            // `` `($_:sectionHeader section $(id)?) ``
            if slean_init::core_data::init::prelude::syntax_is_of_kind(
                stx.clone(),
                DS_SECTION.get(),
            ) && slean_init::core_data::init::prelude::syntax_is_of_kind(
                arg(stx, 0),
                DS_SECTION_HEADER.get(),
            ) {
                // `$(id)?` splices `stx[2].getOptional?`: this alternative always matches.
                let id = slean_init::core_data::init::prelude::syntax_get_optional_q(&arg(stx, 2))
                    .get()
                    .cloned();
                let name = match &id {
                    Some(id) => {
                        components_rev(&slean_init::core_data::init::prelude::syntax_get_id(id))
                    }
                    None => vec![anonymous_section_name()],
                };
                let selection = id.clone().unwrap_or_else(|| stx.clone());
                let prev = std::mem::take(&mut syms);
                stack.insert(
                    0,
                    NamespaceEntry {
                        name,
                        stx: stx.clone(),
                        selection,
                        prev_siblings: prev,
                    },
                );
                continue;
            }
            // `` `(end $[$id $[.$_]?]?) ``
            if slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), DS_END.get()) {
                let a1 = arg(stx, 1);
                let n = if is_none(&a1) {
                    Some(1)
                } else if slean_init::core_data::init::prelude::syntax_matches_null(
                    a1.clone(),
                    &Nat::small(2),
                ) {
                    let inner = arg(&a1, 1);
                    if is_none(&inner)
                        || slean_init::core_data::init::prelude::syntax_matches_null(
                            inner,
                            &Nat::small(2),
                        )
                    {
                        let id = arg(&a1, 0);
                        Some(
                            crate::data::data::name::get_num_parts(
                                &slean_init::core_data::init::prelude::syntax_get_id(&id),
                            )
                            .to_u64()
                            .unwrap_or(0) as usize,
                        )
                    } else {
                        None
                    }
                } else {
                    None
                };
                if let Some(n) = n {
                    (syms, stack) = pop_stack(text, stx, n, syms, stack);
                    continue;
                }
            }
            // `| _ =>`
            if !slean_init::core_data::init::prelude::syntax_is_of_kind(
                stx.clone(),
                DS_DECLARATION.get(),
            ) {
                continue;
            }
            if let Some(stx_range) = crate::data::vocab::syntax::get_range_q(stx, false).get() {
                let (name, selection) = decl_name_and_selection(stx);
                if let Some(sel_range) =
                    crate::data::vocab::syntax::get_range_q(&selection, false).get()
                {
                    syms.push(DocumentSymbol::mk(DocumentSymbolAux::mk(
                        name,
                        LOption::none(),
                        SymbolKind::Method,
                        crate::server::server::utils::syntax_range_to_lsp_range(
                            text.clone(),
                            stx_range.clone(),
                        ),
                        crate::server::server::utils::syntax_range_to_lsp_range(
                            text.clone(),
                            sel_range.clone(),
                        ),
                        LOption::none(),
                    )));
                }
            }
        }
    }

    /// `toDocumentSymbols.popStack n syms stack` at the `end` command `stx`: the symbols and the
    /// stack `toDocumentSymbols` continues with.
    pub(crate) fn pop_stack(
        text: &FileMap,
        stx: &Syntax,
        n: usize,
        syms: Vec<DocumentSymbol>,
        stack: Vec<NamespaceEntry>,
    ) -> (Vec<DocumentSymbol>, Vec<NamespaceEntry>) {
        let (mut n, mut syms, mut stack) = (n, syms, stack);
        loop {
            if stack.is_empty() {
                return (syms, stack);
            }
            let entry = stack.remove(0);
            let len = entry.name.len();
            if len == n {
                syms = namespace_entry_finish(text, syms, Some(stx), &entry);
                return (syms, stack);
            } else if len > n {
                let taken = NamespaceEntry {
                    name: entry.name[..n].to_vec(),
                    prev_siblings: Vec::new(),
                    ..entry.clone()
                };
                syms = namespace_entry_finish(text, syms, Some(stx), &taken);
                let dropped = NamespaceEntry {
                    name: entry.name[n..].to_vec(),
                    ..entry
                };
                stack.insert(0, dropped);
                return (syms, stack);
            } else {
                syms = namespace_entry_finish(text, syms, Some(stx), &entry);
                n -= len;
            }
        }
    }

    /// The name and selection of a declaration command (the `instance` pattern, else its `declId`,
    /// else `stx[1][0]`).
    pub(crate) fn decl_name_and_selection(stx: &Syntax) -> (LString, Syntax) {
        let arg = |s: &Syntax, i: usize| {
            slean_init::core_data::init::prelude::syntax_get_arg(s, &Nat::small(i))
        };
        let is_none = |s: &Syntax| {
            slean_init::core_data::init::prelude::syntax_matches_null(s.clone(), &Nat::small(0))
        };
        let id_to_string = |id: &Syntax| {
            slean_init::core_data::init::data::to_string::name::name_to_string(
                slean_init::core_data::init::prelude::syntax_get_id(id),
                true,
            )
        };
        // `$[$id$[.{$ls,*}]?]?` contents (or a `declId`): `(id, levels)` when well-formed.
        let decl_id_like = |d: &Syntax| -> Option<Syntax> {
            let ls = arg(d, 1);
            if is_none(&ls)
                || slean_init::core_data::init::prelude::syntax_matches_null(ls, &Nat::small(3))
            {
                Some(arg(d, 0))
            } else {
                None
            }
        };
        // `` `($_:declModifiers $_:attrKind instance $[$np:namedPrio]? $[$id$[.{$ls,*}]?]? $sig:declSig $_) ``
        let instance = (|| -> Option<(LString, Syntax)> {
            if !slean_init::core_data::init::prelude::syntax_is_of_kind(
                arg(stx, 0),
                DS_DECL_MODIFIERS.get(),
            ) {
                return None;
            }
            let inst = arg(stx, 1);
            if !slean_init::core_data::init::prelude::syntax_is_of_kind(
                inst.clone(),
                DS_INSTANCE.get(),
            ) || !slean_init::core_data::init::prelude::syntax_is_of_kind(
                arg(&inst, 0),
                DS_ATTR_KIND.get(),
            ) {
                return None;
            }
            let np = arg(&inst, 2);
            if !(is_none(&np)
                || (slean_init::core_data::init::prelude::syntax_matches_null(
                    np.clone(),
                    &Nat::small(1),
                ) && slean_init::core_data::init::prelude::syntax_is_of_kind(
                    arg(&np, 0),
                    DS_NAMED_PRIO.get(),
                )))
            {
                return None;
            }
            let opt_id = arg(&inst, 3);
            let id = if is_none(&opt_id) {
                None
            } else if slean_init::core_data::init::prelude::syntax_matches_null(
                opt_id.clone(),
                &Nat::small(1),
            ) {
                // The optional holds one `declId` node.
                let d = arg(&opt_id, 0);
                if !slean_init::core_data::init::prelude::syntax_is_of_kind(
                    d.clone(),
                    DS_DECL_ID.get(),
                ) {
                    return None;
                }
                Some(decl_id_like(&d)?)
            } else {
                return None;
            };
            let sig = arg(&inst, 4);
            if !slean_init::core_data::init::prelude::syntax_is_of_kind(
                sig.clone(),
                DS_DECL_SIG.get(),
            ) {
                return None;
            }
            Some(match id {
                Some(id) => (id_to_string(&id), id),
                None => {
                    let r = crate::data::vocab::syntax::reprint(sig.clone());
                    let s = r.get().map(|s| s.as_str().to_string()).unwrap_or_default();
                    (LString::new(&format!("instance {}", s)), sig)
                }
            })
        })();
        if let Some(r) = instance {
            return r;
        }
        let a11 = arg(&arg(stx, 1), 1);
        // `` `(declId|$id$[.{$ls,*}]?) ``
        if slean_init::core_data::init::prelude::syntax_is_of_kind(a11.clone(), DS_DECL_ID.get())
            && let Some(id) = decl_id_like(&a11)
        {
            return (id_to_string(&id), id);
        }
        let stx10 = arg(&arg(stx, 1), 0);
        let name = slean_init::core_data::init::meta::defs::syntax_is_id_or_atom_q(stx10.clone())
            .get()
            .cloned()
            .unwrap_or_else(|| LString::new("<unknown>"));
        (name, stx10)
    }

    /// `n.componentsRev`.
    pub(crate) fn components_rev(n: &Name) -> Vec<Name> {
        crate::data::data::name::components_rev(n.clone())
            .iter()
            .cloned()
            .collect()
    }

    /// `` `«» `` (the name of an anonymous section).
    pub(crate) fn anonymous_section_name() -> Name {
        Name::str(Name::from_obj(Obj::boxed(0)), LString::new(""))
    }

    pub(crate) static DS_NAMESPACE: lean_obj::LeanLazy<Name> =
        lean_obj::LeanLazy::new(|| support::name(&["Lean", "Parser", "Command", "namespace"]));
    pub(crate) static DS_SECTION: lean_obj::LeanLazy<Name> =
        lean_obj::LeanLazy::new(|| support::name(&["Lean", "Parser", "Command", "section"]));
    pub(crate) static DS_SECTION_HEADER: lean_obj::LeanLazy<Name> =
        lean_obj::LeanLazy::new(|| support::name(&["Lean", "Parser", "Command", "sectionHeader"]));
    pub(crate) static DS_END: lean_obj::LeanLazy<Name> =
        lean_obj::LeanLazy::new(|| support::name(&["Lean", "Parser", "Command", "end"]));
    pub(crate) static DS_DECLARATION: lean_obj::LeanLazy<Name> =
        lean_obj::LeanLazy::new(|| support::name(&["Lean", "Parser", "Command", "declaration"]));
    pub(crate) static DS_DECL_MODIFIERS: lean_obj::LeanLazy<Name> =
        lean_obj::LeanLazy::new(|| support::name(&["Lean", "Parser", "Command", "declModifiers"]));
    pub(crate) static DS_DECL_ID: lean_obj::LeanLazy<Name> =
        lean_obj::LeanLazy::new(|| support::name(&["Lean", "Parser", "Command", "declId"]));
    pub(crate) static DS_INSTANCE: lean_obj::LeanLazy<Name> =
        lean_obj::LeanLazy::new(|| support::name(&["Lean", "Parser", "Command", "instance"]));
    pub(crate) static DS_ATTR_KIND: lean_obj::LeanLazy<Name> =
        lean_obj::LeanLazy::new(|| support::name(&["Lean", "Parser", "Term", "attrKind"]));
    pub(crate) static DS_NAMED_PRIO: lean_obj::LeanLazy<Name> =
        lean_obj::LeanLazy::new(|| support::name(&["Lean", "Parser", "Command", "namedPrio"]));
    pub(crate) static DS_DECL_SIG: lean_obj::LeanLazy<Name> =
        lean_obj::LeanLazy::new(|| support::name(&["Lean", "Parser", "Command", "declSig"]));

    /// `findGoalsAt?.getPositions stx`: the canonical start, tail and trailing-tail positions.
    pub(crate) fn find_goals_get_positions(stx: &Syntax) -> Option<(PosRaw, PosRaw, PosRaw)> {
        let pos = slean_init::core_data::init::prelude::syntax_get_pos_q(stx, true)
            .get()
            .cloned()?;
        let tail_pos = slean_init::core_data::init::prelude::syntax_get_tail_pos_q(stx, true)
            .get()
            .cloned()?;
        let trailing_pos =
            slean_init::core_data::init::meta::defs::syntax_get_trailing_tail_pos_q(stx, true)
                .get()
                .cloned()?;
        Some((pos, tail_pos, trailing_pos))
    }

    // The compiled entries of `handleDocumentSymbol`'s helpers (`NamespaceEntry` as Lean's structure).

    pub(crate) use lean_types::lean::server::file_worker::request_handling::{
        NamespaceEntry as LeanNamespaceEntry, NamespaceEntryApi,
    };

    pub(crate) fn namespace_entry_of_lean(e: &LeanNamespaceEntry) -> NamespaceEntry {
        NamespaceEntry {
            name: e.name().iter().cloned().collect(),
            stx: e.stx().clone(),
            selection: e.selection().clone(),
            prev_siblings: e.prev_siblings().iter().cloned().collect(),
        }
    }

    /// `NamespaceEntry.finish text syms endStx entry`.
    pub fn finish(
        text: FileMap,
        syms: LArray<DocumentSymbol>,
        end_stx: LOption<Syntax>,
        entry: LeanNamespaceEntry,
    ) -> LArray<DocumentSymbol> {
        let syms = namespace_entry_finish(
            &text,
            syms.iter().cloned().collect(),
            end_stx.get(),
            &namespace_entry_of_lean(&entry),
        );
        LArray::from_vec(syms)
    }
}
