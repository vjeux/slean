//! Port of Lean v4.35.0's `src/Lean/Language/Basic.lean` (Copyright Lean FRO, Apache 2.0): the
//! generic snapshot interface of language processors, in safe Rust over lean-types (SAFETY.md
//! tier 3). Snapshot tasks are Lean tasks: finished ones through `LTask`, spawned and bound ones
//! through the runtime's `BaseIO.asTask`/`bindTask`, with the closures compiled Lean builds
//! (import!'s `pap` form); `SnapshotTask.map` through `lean_task_map_core` (lean.h's inline
//! `lean_task_map` has no symbol). Still compiled: the `[ToSnapshotTree α]`-generic `cancelRec`, the
//! `[Monad m]`-generic `forM`/`foldM`, `DynamicSnapshot.toTyped?` (`TypeName`), the generic instances, the
//! options and `Snapshot.desc`'s auto-param syntax.

use crate::data::data::name_map::basic::name_map_find_q_as as name_map_find_q;
use lean_obj::closure::{Closure, decode_est_out};
use lean_obj::{LArray, LString, LTask, LeanLazy, Nat, Obj, Value};
use lean_types::containers::ListView;
use lean_types::init::data::format::basic::Format;
use lean_types::init::prelude::{Name, PosRaw, SubstringRaw, Syntax};
use lean_types::init::system::cancel_token::CancelToken;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::options::Options;
use lean_types::lean::data::position::Position;
use lean_types::lean::elab::info_tree::types::InfoTree;
use lean_types::lean::language::basic::{
    Diagnostics, ProcessingContext, ReportingRange, Snapshot, SnapshotTask, SnapshotTree,
    SnapshotTreeTransform, SnapshotTreeTransformApi, ToSnapshotTree, TransformedSnap,
    TransformedSnapApi,
};
use lean_types::lean::message::{BaseMessage, MessageData, MessageLog, MessageSeverity};
use lean_types::lean::parser::types::InputContext;
use lean_types::lean::syntax::Range;
use lean_types::lean::util::trace::TraceState;
use lean_types::prelude::*;
use lean_types::{Boxed, List, Option as LOption};
use slean_rt::reporting::Reporting;

lean_obj::import! {
    /// `SnapshotTask.bindIO`'s `fun a => (·.task) <$> act a`, over `act`.
    pap fn bind_io_lam_0_pap(act: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Language_SnapshotTask_bindIO___redArg___lam__0___boxed" / 3;
    /// `mkIncrementalProcessor`'s processor `fun ictx => ...`, over the old snapshot's cell and
    /// `process`.
    pap fn mk_incremental_processor_lam_0_pap(old_ref: lean_obj::Obj, process: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Language_mkIncrementalProcessor___redArg___lam__0___boxed" / 4;
}

/// `Task.Priority.default`
fn default_priority() -> Nat {
    Nat::small(0)
}

/// `Snapshot.Diagnostics.empty := { msgLog := .empty, interactiveDiagsRef? := none }`
#[lean_obj::lean_export(
    "Lean.Language.Snapshot.Diagnostics.empty",
    module = "Lean.Language.Basic"
)]
pub fn diagnostics_empty() -> Diagnostics {
    Diagnostics::mk(
        crate::lean_globals::lean::message::EMPTY.get().clone(),
        LOption::none(),
    )
}

/// `SnapshotTask.ReportingRange.ofOptionInheriting`: `some range` as `.some range`, `none` as
/// `.inherit`.
#[lean_obj::lean_export("Lean.Language.SnapshotTask.ReportingRange.ofOptionInheriting")]
pub fn of_option_inheriting(range: LOption<Range>) -> ReportingRange {
    match range.get() {
        Some(r) => ReportingRange::some(r.clone()),
        None => ReportingRange::inherit(),
    }
}

/// `SnapshotTask.defaultReportingRange stx? := .ofOptionInheriting <| stx?.bind
/// (·.getRange? (canonicalOnly := true))`
#[lean_obj::lean_export("Lean.Language.SnapshotTask.defaultReportingRange", boxed, reads = place)]
pub fn default_reporting_range(stx: &LOption<Syntax>) -> ReportingRange {
    match stx.get() {
        Some(stx) => of_option_inheriting(crate::data::vocab::syntax::get_range_q(stx, true)),
        None => ReportingRange::inherit(),
    }
}

/// `SnapshotTask.ofIO stx? cancelTk? reportingRange act`: `act` as a task.
#[lean_obj::lean_export("Lean.Language.SnapshotTask.ofIO", erased = [0], world, boxed, reads = threads, red_arg(x1, x2, x3, x4, void), red_arg_boxed)]
pub fn of_io(
    stx: LOption<Syntax>,
    cancel_tk: LOption<CancelToken>,
    reporting_range: ReportingRange,
    act: Obj,
) -> SnapshotTask<Obj> {
    let task =
        lean_types::externs::init::system::io::base_io_as_task::<Obj>(act, default_priority());
    SnapshotTask::mk(stx, reporting_range, cancel_tk, task)
}

/// `SnapshotTask.finished stx? a`: a finished task, reported nowhere.
#[lean_obj::lean_export("Lean.Language.SnapshotTask.finished", erased = [0], red_arg(x1, x2))]
pub fn finished(stx: LOption<Syntax>, a: Obj) -> SnapshotTask<Obj> {
    SnapshotTask::mk(stx, ReportingRange::skip(), LOption::none(), LTask::pure(a))
}

/// `SnapshotTask.bindIO t act stx? reportingRange cancelTk? sync`: `act` on `t`'s result, as a
/// task.
#[lean_obj::lean_export("Lean.Language.SnapshotTask.bindIO", erased = [0, 1], world, boxed, reads = threads, red_arg(x2, x3, x4, x5, x6, x7, void), red_arg_boxed)]
pub fn bind_io(
    t: SnapshotTask<Obj>,
    act: Obj,
    stx: LOption<Syntax>,
    reporting_range: ReportingRange,
    cancel_tk: LOption<CancelToken>,
    sync: bool,
) -> SnapshotTask<Obj> {
    let task = lean_types::externs::init::system::io::base_io_bind_task::<Obj, Obj>(
        t.task().clone(),
        bind_io_lam_0_pap(act).into_obj(),
        default_priority(),
        sync,
    );
    SnapshotTask::mk(stx, reporting_range, cancel_tk, task)
}

/// `SnapshotTask.get t := t.task.get`
#[lean_obj::lean_export("Lean.Language.SnapshotTask.get", erased = [0], red_arg(x1))]
pub fn get(t: SnapshotTask<Obj>) -> Obj {
    t.task().get().clone()
}

/// `IO.TaskState.finished`
const TASK_FINISHED: u8 = 2;

/// `SnapshotTask.get? t`: the result if the task has finished.
#[lean_obj::lean_export("Lean.Language.SnapshotTask.get?", erased = [0], world, boxed, reads = ended, red_arg(x1, void), red_arg_boxed)]
pub fn get_q(t: SnapshotTask<Obj>) -> LOption<Obj> {
    let task = t.task();
    if lean_types::externs::init::system::io::get_task_state(task) == TASK_FINISHED {
        LOption::some(task.get().clone())
    } else {
        LOption::none()
    }
}

/// `SnapshotTreeTransform.isIdentity trans := trans.addTrailing.isEmpty`
#[lean_obj::lean_export("Lean.Language.SnapshotTreeTransform.isIdentity", boxed)]
pub fn is_identity(trans: &SnapshotTreeTransform) -> bool {
    let t = trans.add_trailing();
    t.stop_pos()
        .byte_idx()
        .sub(t.start_pos().byte_idx())
        .is_zero()
}

/// `SnapshotTreeTransform.transformSyntax trans stx := stx.addTrailing trans.addTrailing`
#[lean_obj::lean_export("Lean.Language.SnapshotTreeTransform.transformSyntax")]
pub fn transform_syntax(trans: SnapshotTreeTransform, stx: Syntax) -> Syntax {
    crate::data::vocab::syntax::add_trailing(stx, trans.add_trailing().clone())
}

/// `SnapshotTreeTransform.transformInfoTree trans t := t.addTrailing trans.addTrailing`
#[lean_obj::lean_export("Lean.Language.SnapshotTreeTransform.transformInfoTree")]
pub fn transform_info_tree(trans: SnapshotTreeTransform, t: InfoTree) -> InfoTree {
    crate::elab::info_tree::basic::add_trailing_entry(trans.add_trailing().clone(), t)
}

/// `SnapshotTreeTransform.transformInfoTree? trans t := t.addTrailing? trans.addTrailing`
#[lean_obj::lean_export("Lean.Language.SnapshotTreeTransform.transformInfoTree?")]
pub fn transform_info_tree_q(trans: SnapshotTreeTransform, t: InfoTree) -> LOption<InfoTree> {
    crate::elab::info_tree::basic::add_trailing_q(trans.add_trailing().clone(), t)
}

/// `SnapshotTreeTransform.compose outer inner`: `inner` first, then `outer`; the trailing
/// whitespace joins when `inner`'s ends where `outer`'s starts.
#[lean_obj::lean_export("Lean.Language.SnapshotTreeTransform.compose", boxed)]
pub fn compose(
    outer: SnapshotTreeTransform,
    inner: &SnapshotTreeTransform,
) -> SnapshotTreeTransform {
    let (o, i) = (outer.add_trailing(), inner.add_trailing());
    if i.stop_pos().byte_idx() == o.start_pos().byte_idx() {
        SnapshotTreeTransform::mk(SubstringRaw::mk(
            i.str().clone(),
            i.start_pos().clone(),
            o.stop_pos().clone(),
        ))
    } else {
        inner.clone()
    }
}

/// `Snapshot.transform s` (in `ToSnapshotTreeM`, a reader of the transformation): the info tree
/// transformed, unless the transformation is the identity or leaves it unchanged.
#[lean_obj::lean_export("Lean.Language.Snapshot.transform", boxed)]
pub fn snapshot_transform(s: Snapshot, trans: &SnapshotTreeTransform) -> Obj {
    snapshot_transform_core(s, trans).into_obj()
}

/// `Snapshot.transform`, typed.
fn snapshot_transform_core(s: Snapshot, trans: &SnapshotTreeTransform) -> Snapshot {
    if is_identity(trans) {
        return s;
    }
    let Some(t) = s.info_tree_q().get().cloned() else {
        return s;
    };
    match crate::elab::info_tree::basic::add_trailing_q(trans.add_trailing().clone(), t).get() {
        Some(t) => s.with_info_tree_q(LOption::some(t.clone())),
        None => s,
    }
}

/// `TransformedSnap.compose outer s := { s with transform := outer.compose s.transform }`
#[lean_obj::lean_export("Lean.Language.TransformedSnap.compose", erased = [0], red_arg(x1, x2))]
pub fn transformed_snap_compose(
    outer: SnapshotTreeTransform,
    s: TransformedSnap<Obj>,
) -> TransformedSnap<Obj> {
    let transform = compose(outer, s.transform());
    s.with_transform(transform)
}

/// `default : SnapshotTreeTransform`: no trailing whitespace (`"".toRawSubstring`).
static DEFAULT_TRANSFORM: LeanLazy<SnapshotTreeTransform> = LeanLazy::new(|| {
    SnapshotTreeTransform::mk(SubstringRaw::mk(
        LString::new(""),
        PosRaw::mk(Nat::small(0)),
        PosRaw::mk(Nat::small(0)),
    ))
});

/// `default : SnapshotTreeTransform`.
pub fn default_transform() -> SnapshotTreeTransform {
    DEFAULT_TRANSFORM.get().clone()
}

/// `toSnapshotTree a := toSnapshotTreeM a |>.run default`, through the instance's function.
#[lean_obj::lean_export("Lean.Language.toSnapshotTree", erased = [0], red_arg(x1, x2))]
pub fn to_snapshot_tree(inst: ToSnapshotTree<Obj>, a: Obj) -> SnapshotTree {
    SnapshotTree::from_obj(
        Closure::cast_ref(inst.as_obj()).apply2(a, DEFAULT_TRANSFORM.get().clone().into_obj()),
    )
}

/// `SnapshotTree.getAll s`: every snapshot of the tree in preorder, waiting on the children.
#[lean_obj::lean_export("Lean.Language.SnapshotTree.getAll")]
pub fn get_all(s: SnapshotTree) -> LArray<Snapshot> {
    fn go(s: &SnapshotTree, acc: LArray<Snapshot>) -> LArray<Snapshot> {
        let mut acc = acc.push(s.element().clone());
        for c in s.children().iter() {
            acc = go(c.task().get(), acc);
        }
        acc
    }
    go(&s, LArray::new())
}

/// `IO.print s` at `IO`, through the standard output's `putStr`.
fn print(s: LString) -> Result<Obj, IoError> {
    let stdout = lean_types::externs::init::system::io::get_stdout();
    let r = Closure::cast_ref(stdout.put_str()).apply2(s.into_obj(), Obj::boxed(0));
    decode_est_out(r).map_err(IoError::from_obj)
}

/// `IO.println s` specialized in `reportMessages` (`IO.println._at_…reportMessages.spec_3`, which
/// compiled code calls): `s` and a newline through the standard output's `putStr`.
#[lean_obj::lean_export(
    "IO.println._at_._private.Lean.Language.Basic.0.Lean.Language.reportMessages.spec_3",
    world,
    boxed
)]
pub fn report_messages_println(s: Obj) -> Obj {
    let s = LString::from_obj(s).push('\n');
    let stdout = lean_types::externs::init::system::io::get_stdout();
    // The `IO` result of `putStr`, as compiled code returns it.
    Closure::cast_ref(stdout.put_str()).apply2(s.into_obj(), Obj::boxed(0))
}

/// What `reportMessages` says of `log`, `each` message by itself, where there have been `num_errors` errors before it: none that's silent, and each as severe as its kind's override has it. How many
/// errors there are now, and whether that's more than `maxErrors`: then the last message says so, and nothing comes behind it.
pub fn to_report(
    log: &MessageLog,
    opts: &Options,
    severity_overrides: &Obj,
    num_errors: Nat,
    each: &mut dyn FnMut(BaseMessage<MessageData>) -> Result<(), IoError>,
) -> Result<(Nat, bool), IoError> {
    let max_errors = crate::lean_globals::lean::language::basic::MAX_ERRORS.get();
    let max_errors = crate::data::data::options::get(opts, max_errors);
    let mut num_errors = num_errors;
    for msg in crate::data::data::persistent_array::to_array(log.unreported()).iter() {
        let is_silent = msg.is_silent();
        let kind = crate::data::vocab::message::kind(msg.data());
        let mut msg = match name_map_find_q::<Boxed<u8>>(severity_overrides, &kind).get() {
            Some(severity) => msg
                .clone()
                .with_severity(MessageSeverity::from_repr(severity.view())),
            None => msg.clone(),
        };
        if msg.severity() == MessageSeverity::Error {
            num_errors = num_errors.add(&Nat::small(1));
        }
        let max_errors_reached = !max_errors.is_zero() && num_errors > max_errors;
        if max_errors_reached {
            let text = format!(
                "maximum number of errors ({max_errors}; from option `maxErrors`) reached, exiting"
            );
            msg = msg
                .with_data(crate::data::vocab::message::of_format(Format::text(
                    LString::new(&text),
                )))
                .with_severity(MessageSeverity::Error);
        }
        if !is_silent {
            each(msg)?;
        }
        if max_errors_reached {
            return Ok((num_errors, true));
        }
    }
    Ok((num_errors, false))
}

/// `reportMessages msgLog opts json severityOverrides numErrors` (private in Lean): prints what [`to_report`] says (as JSON lines when `json`), and returns the new error count; the process exits
/// where there are too many.
#[lean_obj::lean_export(
    "_private.Lean.Language.Basic.0.Lean.Language.reportMessages",
    io,
    boxed
)]
pub fn report_messages(
    msg_log: MessageLog,
    opts: &Options,
    json: bool,
    severity_overrides: &Obj,
    num_errors: Nat,
) -> Result<Nat, IoError> {
    let end_pos_opt = crate::lean_globals::lean::language::basic::PRINT_MESSAGE_END_POS.get();
    let include_end_pos = crate::data::data::options::get(opts, end_pos_opt);
    let mut says = |msg: BaseMessage<MessageData>| {
        if json {
            let j = crate::data::vocab::message_inline::to_json::message_to_json(msg);
            let line = crate::data::data::json::compress(j);
            return crate::elab::parse_imports_fast::println(line).map(drop);
        }
        let text = crate::data::vocab::message_format::message_to_string_full(msg, include_end_pos);
        print(text).map(drop)
    };
    let (num_errors, too_many) =
        to_report(&msg_log, opts, severity_overrides, num_errors, &mut says)?;
    if too_many {
        lean_types::externs::init::system::io::exit::<Obj>(1)?;
    }
    Ok(num_errors)
}

/// What `runAndReport` says of a tree of snapshots, in its order.
struct Report<'a, 'e> {
    tree: &'a SnapshotTree,
    /// Who else wants to see each snapshot, once it has been reported.
    each: &'e mut dyn FnMut(&'a Snapshot),
    opts: &'a Options,
    json: bool,
    severity_overrides: &'a Obj,
    num_errors: Nat,
    reporting: Reporting,
    /// Where in the tree it is: which child, and of that one which.
    place: Vec<usize>,
    /// Once the process, or its session, is to end: the last place in the tree with something there. What stands before it is still
    /// said, and nothing behind it (spec 010 FR101).
    last: Option<Vec<usize>>,
}

impl<'a> Report<'a, '_> {
    /// Says what `s` has to say, and those below it: whether it goes on behind them.
    fn say(&mut self, s: &'a SnapshotTree) -> Result<bool, IoError> {
        let msg_log = s.element().diagnostics().msg_log().clone();
        let before = std::mem::replace(&mut self.num_errors, Nat::small(0));
        self.num_errors = report_messages(
            msg_log,
            self.opts,
            self.json,
            self.severity_overrides,
            before,
        )?;
        (self.each)(s.element());
        for (i, child) in s.children().iter().enumerate() {
            self.place.push(i);
            let Some(child) = self.waits_for(child.task()) else {
                return Ok(false);
            };
            if !self.say(child)? {
                return Ok(false);
            }
            self.place.pop();
        }
        Ok(true)
    }

    /// The snapshot at this place: none where the end comes before.
    fn waits_for(&mut self, task: &'a LTask<SnapshotTree>) -> Option<&'a SnapshotTree> {
        if self.last.is_none() {
            // (spec 043 FR39: a run that keeps its commands has their linters wait for each other, and one of them may do what a proof further up waits for)
            if crate::reuse::commands::is_kept() {
                let mut asked = task.get_to_report_while_somebody_goes_on(&self.reporting);
                while asked.is_none() {
                    asked = match crate::reuse::commands::nobody_goes_on() {
                        true => task.get_to_report_while_somebody_goes_on(&self.reporting),
                        // (who asks in vain may still come to his end, and others to where they wait)
                        false => task.get_to_report_at_the_next_rest(&self.reporting),
                    };
                }
            }
            if let Some(there) = task.get_to_report(&self.reporting) {
                return Some(there);
            }
            self.last = Some(last_there(self.tree));
        }
        let is_before_it = self.last.as_ref().is_some_and(|last| self.place <= *last);
        is_before_it.then(|| task.get_before_the_end(&self.reporting))?
    }
}

/// The place of the last snapshot of `tree`, in its order, that is there.
fn last_there(tree: &SnapshotTree) -> Vec<usize> {
    let (mut place, mut s) = (Vec::new(), tree);
    while let Some((i, child)) = last_child_there(s) {
        place.push(i);
        s = child;
    }
    place
}

fn last_child_there(s: &SnapshotTree) -> Option<(usize, &SnapshotTree)> {
    let children = s.children().iter().enumerate();
    children
        .filter_map(|(i, c)| Some((i, c.task().try_get()?)))
        .last()
}

/// `SnapshotTree.runAndReport s opts json severityOverrides`: reports every snapshot's messages in
/// preorder, waiting on the children; whether any error was reported.
#[lean_obj::lean_export("Lean.Language.SnapshotTree.runAndReport", io, boxed)]
pub fn run_and_report(
    s: SnapshotTree,
    opts: &Options,
    json: bool,
    severity_overrides: &Obj,
) -> Result<bool, IoError> {
    run_and_report_to(&s, opts, json, severity_overrides, &mut |_| {})
}

/// [`run_and_report`], and `each` sees every snapshot that has been reported: who has something to do with all of them does it while the next one
/// is waited for.
pub fn run_and_report_to<'a>(
    s: &'a SnapshotTree,
    opts: &'a Options,
    json: bool,
    severity_overrides: &'a Obj,
    each: &mut dyn FnMut(&'a Snapshot),
) -> Result<bool, IoError> {
    let mut report = Report {
        tree: s,
        each,
        opts,
        json,
        severity_overrides,
        num_errors: Nat::small(0),
        reporting: Reporting::begins(),
        place: Vec::new(),
        last: None,
    };
    if report.say(s)? {
        return Ok(!report.num_errors.is_zero());
    }
    report.reporting.the_end_comes();
    Err(slean_init::system::init::system::io_error::user_error(
        LString::new("the session exited"),
    ))
}

/// `Snapshot.Diagnostics.ofMessageLog msgLog`: with a fresh cell for the server's interactive
/// diagnostics.
#[lean_obj::lean_export("Lean.Language.Snapshot.Diagnostics.ofMessageLog", world, boxed)]
pub fn of_message_log(msg_log: MessageLog) -> Diagnostics {
    let r =
        slean_init::system::init::system::io::mk_ref(::lean_obj::retype(LOption::<Obj>::none()));
    Diagnostics::mk(msg_log, LOption::some(r))
}

/// `diagnosticsOfHeaderError msg`: one error spanning the whole file.
#[lean_obj::lean_export("Lean.Language.diagnosticsOfHeaderError", world, boxed)]
pub fn diagnostics_of_header_error(msg: LString, ctx: &ProcessingContext) -> Diagnostics {
    let input_ctx: &InputContext = ctx.to_input_context();
    let file_map = input_ctx.file_map();
    let source_end = Nat::from_u64(file_map.source().as_bytes().len() as u64);
    let end_pos =
        crate::data::data::position::to_position(file_map.clone(), &PosRaw::mk(source_end));
    let msg = BaseMessage::mk(
        LString::new("<input>"),
        Position::mk(Nat::small(1), Nat::small(0)),
        LOption::some(end_pos),
        false,
        MessageSeverity::Error,
        false,
        LString::new(""),
        crate::data::vocab::message::of_format(Format::text(msg)),
    );
    of_message_log(crate::data::vocab::message::add(
        msg,
        crate::lean_globals::lean::message::EMPTY.get().clone(),
    ))
}

/// `Snapshot.desc`'s default where `withHeaderExceptions` builds a snapshot: its name.
static WITH_HEADER_EXCEPTIONS_DESC: LeanLazy<LString> = LeanLazy::new(|| {
    let n = Name::str(Name::anonymous(), LString::new("Lean"));
    let n = Name::str(n, LString::new("Language"));
    slean_init::core_data::init::data::to_string::name::name_to_string(
        Name::str(n, LString::new("withHeaderExceptions")),
        true,
    )
});

/// `withHeaderExceptions ex act`: `act`, or `ex` of a snapshot with its exception as a header
/// error.
#[lean_obj::lean_export("Lean.Language.withHeaderExceptions", erased = [0], world, boxed, red_arg(x1, x2, x3 borrowed, void), red_arg_boxed)]
pub fn with_header_exceptions(ex: Obj, act: Obj, ctx: &ProcessingContext) -> Obj {
    let r = Closure::from_obj(act).into_apply2(ctx.clone().into_obj(), Obj::boxed(0));
    // not a Lean exception: the action's `IO` error (`(act ctx).toBaseIO`).
    match decode_est_out(r) {
        Ok(a) => a,
        Err(e) => {
            let msg = slean_init::system::init::system::io_error::to_string(IoError::from_obj(e));
            let diagnostics = diagnostics_of_header_error(msg, ctx);
            let snap = Snapshot::mk(
                WITH_HEADER_EXCEPTIONS_DESC.get().clone(),
                diagnostics,
                LOption::none(),
                TraceState::mk(
                    0,
                    ::lean_obj::retype(crate::data::data::persistent_array::empty()),
                ),
                false,
            );
            Closure::from_obj(ex).into_apply1(snap.into_obj())
        }
    }
}

/// `Language.mkIncrementalProcessor process`: a processor that passes each call the previous
/// call's snapshot.
#[lean_obj::lean_export("Lean.Language.mkIncrementalProcessor", erased = [0], world, boxed, red_arg(x1, void), red_arg_boxed)]
pub fn mk_incremental_processor(process: Obj) -> Obj {
    let old_ref =
        slean_init::system::init::system::io::mk_ref(::lean_obj::retype(LOption::<Obj>::none()));
    mk_incremental_processor_lam_0_pap(old_ref, process).into_obj()
}

lean_obj::import! {
    /// `SnapshotTask.transformWith`'s `(f · |>.run trans)`, over `f` and `trans`.
    pap fn transform_with_lam_0_pap(f: lean_obj::Obj, trans: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Language_SnapshotTask_transformWith___redArg___lam__0___boxed" / 3;
    /// `SnapshotTree.transform`'s `(·.transform trans)` for a child, over `trans`.
    pap fn tree_transform_lam_0_pap(trans: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Language_SnapshotTree_transform_spec__0___lam__0___boxed" / 2;
    /// `SnapshotTree.waitAll.go`'s `fun t => go (t.children.toList ++ ts)`, over `ts`.
    pap fn wait_all_go_lam_0_pap(ts: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Language_Basic_0__Lean_Language_SnapshotTree_waitAll_go___lam__0___boxed" / 3;
}

/// `SnapshotTask.transformWith t f`: `t`'s snapshot as a tree through `f`, under the current
/// transformation `trans`, mapped synchronously.
#[lean_obj::lean_export("Lean.Language.SnapshotTask.transformWith", erased = [0], boxed, red_arg(x1, x2, x3 borrowed), red_arg_boxed)]
pub fn transform_with(t: SnapshotTask<Obj>, f: Obj, trans: &SnapshotTreeTransform) -> Obj {
    let g = transform_with_lam_0_pap(f, trans.clone().into_obj()).into_obj();
    let (stx, range) = (t.stx_q().clone(), t.reporting_range().clone());
    crate::elab::language::basic::snapshot_task_map(t, g, stx, range, true).into_obj()
}

/// `SnapshotTask.transform t := t.transformWith toSnapshotTreeM`, the instance's function.
#[lean_obj::lean_export("Lean.Language.SnapshotTask.transform", erased = [0], boxed)]
pub fn task_transform(
    inst: ToSnapshotTree<Obj>,
    t: SnapshotTask<Obj>,
    trans: &SnapshotTreeTransform,
) -> Obj {
    transform_with(t, inst.into_obj(), trans)
}

/// `SnapshotTree.transform t`: the transformation applied to the node and, as each child's
/// snapshot arrives, to the child.
#[lean_obj::lean_export("Lean.Language.SnapshotTree.transform", boxed)]
pub fn tree_transform(t: SnapshotTree, trans: &SnapshotTreeTransform) -> Obj {
    if is_identity(trans) {
        return t.into_obj();
    }
    let element = snapshot_transform_core(t.element().clone(), trans);
    let mut children = Vec::with_capacity(t.children().len());
    for c in t.children().iter() {
        let g = tree_transform_lam_0_pap(trans.clone().into_obj()).into_obj();
        let (stx, range) = (c.stx_q().clone(), c.reporting_range().clone());
        children.push(crate::elab::language::basic::snapshot_task_map_as::<
            SnapshotTree,
            SnapshotTree,
        >(c.clone(), g, stx, range, true));
    }
    SnapshotTree::mk(element, LArray::from_vec(children)).into_obj()
}

/// `SnapshotTree.waitAll.go ts` (private in Lean): a task that waits on the tasks `ts` and, as
/// each finishes, its children.
#[lean_obj::lean_export(
    "_private.Lean.Language.Basic.0.Lean.Language.SnapshotTree.waitAll.go",
    world,
    boxed
)]
pub fn wait_all_go(ts: List<SnapshotTask<SnapshotTree>>) -> LTask<Obj> {
    match ts.view() {
        ListView::Nil => LTask::pure(Obj::boxed(0)),
        ListView::Cons { head, tail } => {
            let k = wait_all_go_lam_0_pap(tail.clone().into_obj()).into_obj();
            lean_types::externs::init::system::io::base_io_bind_task::<SnapshotTree, Obj>(
                head.task().clone(),
                k,
                default_priority(),
                true,
            )
        }
    }
}

/// `SnapshotTree.waitAll s`: a task that waits on every snapshot of the tree.
#[lean_obj::lean_export("Lean.Language.SnapshotTree.waitAll", world, boxed)]
pub fn wait_all(s: SnapshotTree) -> LTask<Obj> {
    wait_all_go(List::from_vec(s.children().iter().cloned().collect()))
}

/// `SnapshotTask.transform._redArg` (its arguments as the compiled `_redArg` passes them).
#[lean_obj::lean_export("Lean.Language.SnapshotTask.transform._redArg", boxed)]
pub fn task_transform_red_arg(inst: Obj, t: Obj, trans: &Obj) -> Obj {
    task_transform(
        Value::from_obj(inst),
        Value::from_obj(t),
        &SnapshotTreeTransform::from_obj(trans.clone()),
    )
}

mod task_map_imports {
    lean_obj::import! {
        /// `Task.map f t prio sync` (lean.h's inline `lean_task_map`: not kept alive).
        pub fn task_map_core(f: lean_obj::Obj, t: lean_obj::Obj, prio: u32, sync: u8, keep_alive: u8) -> lean_obj::Obj = "lean_task_map_core";
    }
}

/// `SnapshotTask.map t f stx? reportingRange sync`: the task's value mapped by `f` (`Task.map`, at
/// the default priority), with the given syntax and reporting range and `t`'s cancellation token.
#[lean_obj::lean_export("Lean.Language.SnapshotTask.map", erased = [0, 1], boxed, red_arg(x2, x3, x4, x5, x6), red_arg_boxed)]
pub fn snapshot_task_map(
    t: lean_types::lean::language::basic::SnapshotTask<Obj>,
    f: Obj,
    stx_q: lean_types::Option<Syntax>,
    reporting_range: lean_types::lean::language::basic::ReportingRange,
    sync: bool,
) -> lean_types::lean::language::basic::SnapshotTask<Obj> {
    use lean_types::lean::language::basic::{SnapshotTask, SnapshotTaskApi as _};
    let task = task_map_imports::task_map_core(f, t.task().clone().into_obj(), 0, sync as u8, 0);
    SnapshotTask::mk(
        stx_q,
        reporting_range,
        t.cancel_tk_q().clone(),
        lean_types::Task::from_obj(task),
    )
}

/// `DynamicSnapshot.ofTyped val`: `val` as a `Dynamic` (paired with its `TypeName`) with its
/// snapshot tree.
#[lean_obj::lean_export("Lean.Language.DynamicSnapshot.ofTyped", erased = [0], red_arg(x1, x2, x3))]
pub fn dynamic_snapshot_of_typed(
    inst_type_name: lean_types::init::dynamic::TypeName<Obj>,
    inst_to_tree: lean_types::lean::language::basic::ToSnapshotTree<Obj>,
    val: Obj,
) -> lean_types::lean::language::basic::DynamicSnapshot {
    use lean_types::lean::language::basic::{DynamicSnapshot, DynamicSnapshotApi as _};
    // `Dynamic.mk val`: the type name (the `TypeName` instance's one field) paired with the value.
    let dynamic = lean_types::Prod::<Obj, Obj>::new(inst_type_name.into_obj(), val.clone());
    let tree = Closure::cast_ref(inst_to_tree.as_obj()).apply1(val);
    DynamicSnapshot::mk(dynamic.into_obj(), Value::from_obj(tree))
}

/// The `toSnapshotTreeM` of `instToSnapshotTreeSnapshotLeaf` (its `_lam_0`): the leaf's snapshot
/// transformed, without children.
#[lean_obj::lean_export("Lean.Language.instToSnapshotTreeSnapshotLeaf._lam_0", boxed)]
pub fn inst_to_snapshot_tree_snapshot_leaf_fn(s: Obj, trans: &Obj) -> Obj {
    use lean_types::lean::language::basic::{
        SnapshotLeaf, SnapshotLeafApi as _, SnapshotTree, SnapshotTreeApi as _,
    };
    let leaf = SnapshotLeaf::from_obj(s);
    let snap = snapshot_transform(
        leaf.to_snapshot().clone(),
        SnapshotTreeTransform::cast_ref(trans),
    );
    SnapshotTree::mk(Value::from_obj(snap), LArray::new()).into_obj()
}

/// The `toSnapshotTreeM` of `instToSnapshotTreeDynamicSnapshot` (its `_lam_0`): the snapshot's own
/// tree function applied to the transformation.
#[lean_obj::lean_export("Lean.Language.instToSnapshotTreeDynamicSnapshot._lam_0", boxed)]
pub fn inst_to_snapshot_tree_dynamic_snapshot_fn(s: Obj, trans: &Obj) -> Obj {
    use lean_types::lean::language::basic::{DynamicSnapshot, DynamicSnapshotApi as _};
    let d = DynamicSnapshot::from_obj(s);
    Closure::cast_ref(d.to_snapshot_tree_m()).apply1(trans.clone())
}

/// The `monadLift` of `instMonadLiftProcessingMProcessingTIO` (its `_lam_0`): the `BaseIO` action
/// run under the context, its value as `IO`'s result.
#[lean_obj::lean_export("Lean.Language.instMonadLiftProcessingMProcessingTIO._lam_0", erased = [0], world, boxed)]
pub fn inst_monad_lift_processing_m_fn(act: Obj, ctx: Obj) -> Obj {
    let v = Closure::from_obj(act).into_apply2(ctx, Obj::boxed(0));
    lean_obj::closure::est_out(Ok(v))
}

mod snapshot_tree_paps {
    lean_obj::import! {
        pub pap fn leaf() -> lean_obj::closure::Closure = "l_Lean_Language_instToSnapshotTreeSnapshotLeaf___lam__0___boxed" / 2;
        pub pap fn dynamic() -> lean_obj::closure::Closure = "l_Lean_Language_instToSnapshotTreeDynamicSnapshot___lam__0___boxed" / 2;
        pub pap fn tree() -> lean_obj::closure::Closure = "l_Lean_Language_SnapshotTree_transform___boxed" / 2;
        pub pap fn monad_lift() -> lean_obj::closure::Closure = "l_Lean_Language_instMonadLiftProcessingMProcessingTIO___lam__0___boxed" / 4;
    }
}

/// `instToSnapshotTreeSnapshotLeaf`.
#[lean_obj::lean_export(
    "Lean.Language.instToSnapshotTreeSnapshotLeaf",
    module = "Lean.Language.Basic"
)]
pub fn inst_to_snapshot_tree_snapshot_leaf() -> Obj {
    snapshot_tree_paps::leaf().into_obj()
}

/// `instToSnapshotTreeDynamicSnapshot`.
#[lean_obj::lean_export(
    "Lean.Language.instToSnapshotTreeDynamicSnapshot",
    module = "Lean.Language.Basic"
)]
pub fn inst_to_snapshot_tree_dynamic_snapshot() -> Obj {
    snapshot_tree_paps::dynamic().into_obj()
}

/// `instToSnapshotTreeSnapshotTree`: `SnapshotTree.transform`.
#[lean_obj::lean_export(
    "Lean.Language.instToSnapshotTreeSnapshotTree",
    module = "Lean.Language.Basic"
)]
pub fn inst_to_snapshot_tree_snapshot_tree() -> Obj {
    snapshot_tree_paps::tree().into_obj()
}

/// `instMonadLiftProcessingMProcessingTIO`.
#[lean_obj::lean_export(
    "Lean.Language.instMonadLiftProcessingMProcessingTIO",
    module = "Lean.Language.Basic"
)]
pub fn inst_monad_lift_processing_m_processing_t_io() -> Obj {
    snapshot_tree_paps::monad_lift().into_obj()
}

// ---------------------------------------------------------------------------------------------
// The generic leftovers (docstring track, handed over by frontend): the `Inhabited` and
// `ToSnapshotTree` instances, `cancelRec`, `toTyped?`, and the `[Monad m]`-generic `forM`/`foldM`
// on their callers' `Monad m` dictionaries (crate::data::monad::Dict, the compiled bind structure).

lean_obj::global! {
    /// `Snapshot.instInhabitedDiagnostics.default`.
    pub static DIAGNOSTICS_DEFAULT: lean_obj::Obj = "l_Lean_Language_Snapshot_instInhabitedDiagnostics_default";
    /// `instInhabitedSnapshotTree.default`.
    pub static SNAPSHOT_TREE_DEFAULT: lean_obj::Obj = "l_Lean_Language_instInhabitedSnapshotTree_default";
}

mod leftover_paps {
    lean_obj::import! {
        /// `instToSnapshotTreeTransformedSnap._redArg._lam_0 inst`.
        pub pap fn transformed_snap(inst: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l_Lean_Language_instToSnapshotTreeTransformedSnap___redArg___lam__0___boxed" / 3;
        /// `instToSnapshotTreeOption._redArg._lam_0 inst`.
        pub pap fn option(inst: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l_Lean_Language_instToSnapshotTreeOption___redArg___lam__0___boxed" / 3;
        /// `SnapshotTask.cancelRec._redArg._lam_0 inst` (the recursion at `SnapshotTree`).
        pub pap fn cancel_rec_lam_0(inst: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l_Lean_Language_SnapshotTask_cancelRec___redArg___lam__0___boxed" / 4;
        /// `SnapshotTask.cancelRec._redArg._lam_1 inst instMonadBaseIO rec`: the children's
        /// cancellation once the task's snapshot is there.
        pub pap fn cancel_rec_lam_1(inst: lean_obj::Obj, monad: lean_obj::Obj, rec: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l_Lean_Language_SnapshotTask_cancelRec___redArg___lam__1___boxed" / 5;
    }
}

/// The empty trace state (`{}`).
pub fn trace_state_default() -> TraceState {
    use lean_types::lean::util::trace::TraceStateApi;
    TraceState::mk(
        0,
        ::lean_obj::retype(crate::data::data::persistent_array::empty()),
    )
}

/// `instance : Inhabited Snapshot`: no description, the default diagnostics.
#[lean_obj::lean_export("Lean.Language.instInhabitedSnapshot", module = "Lean.Language.Basic")]
pub fn inst_inhabited_snapshot() -> Snapshot {
    Snapshot::mk(
        LString::new(""),
        Diagnostics::from_obj(DIAGNOSTICS_DEFAULT.get().clone()),
        LOption::none(),
        trace_state_default(),
        false,
    )
}

/// `instance : Inhabited SnapshotLeaf` (a leaf is its snapshot).
#[lean_obj::lean_export(
    "Lean.Language.instInhabitedSnapshotLeaf",
    module = "Lean.Language.Basic"
)]
pub fn inst_inhabited_snapshot_leaf() -> Snapshot {
    inst_inhabited_snapshot()
}

/// `instance : Inhabited DynamicSnapshot`: an empty leaf, described by the instance's name (the
/// `desc` auto-param).
#[lean_obj::lean_export(
    "Lean.Language.instInhabitedDynamicSnapshot",
    module = "Lean.Language.Basic"
)]
pub fn inst_inhabited_dynamic_snapshot() -> lean_types::lean::language::basic::DynamicSnapshot {
    let n = ["Lean", "Language", "instInhabitedDynamicSnapshot"]
        .iter()
        .fold(
            <Name as lean_types::init::prelude::NameApi>::anonymous(),
            |n, s| <Name as lean_types::init::prelude::NameApi>::str(n, LString::new(s)),
        );
    let leaf = Snapshot::mk(
        slean_init::core_data::init::data::to_string::name::name_to_string(n, true),
        diagnostics_empty(),
        LOption::none(),
        trace_state_default(),
        false,
    );
    let leaf_type = ["Lean", "Language", "SnapshotLeaf"].iter().fold(
        <Name as lean_types::init::prelude::NameApi>::anonymous(),
        |n, s| <Name as lean_types::init::prelude::NameApi>::str(n, LString::new(s)),
    );
    dynamic_snapshot_of_typed(
        lean_types::init::dynamic::TypeName::from_obj(leaf_type.into_obj()),
        ToSnapshotTree::from_obj(inst_to_snapshot_tree_snapshot_leaf()),
        leaf.into_obj(),
    )
}

/// `instance [Inhabited α] : Inhabited (TransformedSnap α)`: the default value, untransformed.
#[lean_obj::lean_export("Lean.Language.instInhabitedTransformedSnap._redArg")]
pub fn inst_inhabited_transformed_snap(inst: Obj) -> Obj {
    use lean_types::lean::language::basic::{TransformedSnap, TransformedSnapApi};
    TransformedSnap::<Obj>::mk(inst, DEFAULT_TRANSFORM.get().clone()).into_obj()
}

/// `instance [ToSnapshotTree α] : ToSnapshotTree (TransformedSnap α)`.
pub fn inst_to_snapshot_tree_transformed_snap(inst: Obj) -> Obj {
    leftover_paps::transformed_snap(inst).into_obj()
}

/// `instToSnapshotTreeTransformedSnap._lam_0 inst s r`: `s.raw`'s tree under `r` composed with
/// `s`'s transform.
#[lean_obj::lean_export(
    "Lean.Language.instToSnapshotTreeTransformedSnap._redArg._lam_0",
    boxed
)]
pub fn inst_to_snapshot_tree_transformed_snap_lam_0(inst: Obj, s: Obj, r: &Obj) -> Obj {
    use lean_types::lean::language::basic::{TransformedSnap, TransformedSnapApi};
    let s = TransformedSnap::<Obj>::from_obj(s);
    let r = compose(SnapshotTreeTransform::cast_ref(r).clone(), s.transform());
    let raw = s.raw().clone();
    drop(s);
    Closure::from_obj(inst).into_apply2(raw, r.into_obj())
}

/// `instance [ToSnapshotTree α] : ToSnapshotTree (Option α)`.
pub fn inst_to_snapshot_tree_option(inst: Obj) -> Obj {
    leftover_paps::option(inst).into_obj()
}

/// `instToSnapshotTreeOption._lam_0 inst a? r`: `a`'s tree, or the default one.
#[lean_obj::lean_export("Lean.Language.instToSnapshotTreeOption._redArg._lam_0", boxed)]
pub fn inst_to_snapshot_tree_option_lam_0(inst: Obj, a: Obj, r: &Obj) -> Obj {
    match LOption::<Obj>::from_obj(a).get() {
        Some(a) => Closure::from_obj(inst).into_apply2(a.clone(), r.clone()),
        None => SNAPSHOT_TREE_DEFAULT.get().clone(),
    }
}

/// `SnapshotTask.cancelRec t`: `t`'s cancellation token set, and its children's once its
/// snapshot is there (asynchronously).
pub fn cancel_rec(inst: Obj, t: SnapshotTask<Obj>) {
    if let Some(tk) = t.cancel_tk_q().get() {
        let _ = slean_init::system::init::system::cancel_token::set(tk);
    }
    let rec = leftover_paps::cancel_rec_lam_0(inst_to_snapshot_tree_snapshot_tree());
    let k = leftover_paps::cancel_rec_lam_1(
        inst,
        slean_init::lean_globals::init::system::io::INST_MONAD_BASE_IO
            .get()
            .clone()
            .into_obj(),
        rec.into_obj(),
    );
    let _ = slean_init::system::init::system::io::base_io_chain_task(
        t.task().clone(),
        k.into_obj(),
        Nat::small(0),
        true,
    );
}

/// `DynamicSnapshot.toTyped? α snap`: the value when it is of type `α` (by its `TypeName`).
pub fn to_typed_q(
    inst: &Obj,
    snap: &lean_types::lean::language::basic::DynamicSnapshot,
) -> LOption<Obj> {
    use lean_types::lean::language::basic::DynamicSnapshotApi;
    slean_init::system::init::dynamic::get_q_impl(
        snap.val().as_obj(),
        lean_types::init::dynamic::TypeName::<Obj>::cast_ref(inst),
    )
}

/// `SnapshotTree.forM s f` at the `Monad m` instance `inst`, and with `FOLDS` `SnapshotTree.foldM s f acc`: `f` on each snapshot, or folded over each,
/// in preorder, each child task waited for.
fn over_a_tree<const FOLDS: bool>(inst: Obj, s: SnapshotTree, f: Obj, acc: Obj) -> Obj {
    use crate::data::monad::Dict;
    let its = [
        s.element().clone().into_obj(),
        s.children().clone().into_obj(),
    ];
    drop(s);
    let ([element, children], f_) = (its, Closure::cast_ref(&f));
    let x = match FOLDS {
        true => f_.apply2(acc, element),
        false => f_.apply1(element),
    };
    Dict::of(&inst).bind_with(x, vec![inst, children, f], |c, acc| {
        let (children, caps) = (
            LArray::from_obj(c[1].take()),
            vec![c[0].clone(), c[2].take()],
        );
        let acc = if FOLDS { acc } else { Obj::boxed(0) };
        Dict::of(&c[0]).fold_with(children, 0, acc, caps, |_, caps, acc, child| {
            let child = get(SnapshotTask::<Obj>::cast_ref(child).clone());
            let [inst, f] = [0, 1].map(|i: usize| caps[i].clone());
            over_a_tree::<FOLDS>(inst, SnapshotTree::from_obj(child), f, acc)
        })
    })
}

// ----- The leftovers' entries

/// `instToSnapshotTreeTransformedSnap` (`α` erased).
#[lean_obj::lean_export("Lean.Language.instToSnapshotTreeTransformedSnap", erased = [0], red_arg(x1))]
pub fn entry_inst_to_snapshot_tree_transformed_snap(inst: ToSnapshotTree<Obj>) -> Obj {
    inst_to_snapshot_tree_transformed_snap(inst.into_obj())
}

/// `instToSnapshotTreeOption` (`α` erased).
#[lean_obj::lean_export("Lean.Language.instToSnapshotTreeOption", erased = [0], red_arg(x1))]
pub fn entry_inst_to_snapshot_tree_option(inst: ToSnapshotTree<Obj>) -> Obj {
    inst_to_snapshot_tree_option(inst.into_obj())
}

/// `SnapshotTask.cancelRec` (`α` erased).
#[lean_obj::lean_export("Lean.Language.SnapshotTask.cancelRec._redArg", world, boxed)]
pub fn entry_cancel_rec(inst: Obj, t: Obj) -> Obj {
    cancel_rec(inst, SnapshotTask::<Obj>::from_obj(t));
    Obj::boxed(0)
}

/// `SnapshotTask.cancelRec` (`α` erased; the `_redArg` with the instance and task typed).
#[lean_obj::lean_export("Lean.Language.SnapshotTask.cancelRec", erased = [0], world, boxed)]
pub fn entry_cancel_rec_full(inst: ToSnapshotTree<Obj>, t: SnapshotTask<Obj>) -> Obj {
    cancel_rec(inst.into_obj(), t);
    Obj::boxed(0)
}

/// `DynamicSnapshot.toTyped?` (`α` erased).
#[lean_obj::lean_export("Lean.Language.DynamicSnapshot.toTyped?", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn entry_to_typed_q(
    inst: &lean_types::init::dynamic::TypeName<Obj>,
    snap: &lean_types::lean::language::basic::DynamicSnapshot,
) -> LOption<Obj> {
    to_typed_q(inst.as_obj(), snap)
}

/// `SnapshotTree.forM` (`m` erased).
#[lean_obj::lean_export("Lean.Language.SnapshotTree.forM._redArg")]
pub fn entry_snapshot_tree_for_m(inst: Obj, s: Obj, f: Obj) -> Obj {
    over_a_tree::<false>(inst, SnapshotTree::from_obj(s), f, Obj::boxed(0))
}

/// `SnapshotTree.foldM` (`m` and `α` erased).
#[lean_obj::lean_export("Lean.Language.SnapshotTree.foldM._redArg")]
pub fn entry_snapshot_tree_fold_m(inst: Obj, s: Obj, f: Obj, init: Obj) -> Obj {
    over_a_tree::<true>(inst, SnapshotTree::from_obj(s), f, init)
}

// ----- The compiled lambdas the ports close over, as entries (their paps reach Rust)

/// `SnapshotTask.bindIO._redArg._lam_0 act a`: the task of `act a` (a `BaseIO` action).
#[lean_obj::lean_export("Lean.Language.SnapshotTask.bindIO._redArg._lam_0", world, boxed)]
pub fn bind_io_lam_0(act: Obj, a: Obj) -> Obj {
    let t = SnapshotTask::<Obj>::from_obj(Closure::from_obj(act).into_apply2(a, Obj::boxed(0)));
    t.task().clone().into_obj()
}

/// `mkIncrementalProcessor._redArg._lam_0 oldRef process ictx`: `process` on the previous
/// snapshot, the result remembered for the next call.
#[lean_obj::lean_export("Lean.Language.mkIncrementalProcessor._redArg._lam_0", world, boxed)]
pub fn mk_incremental_processor_lam_0(old_ref: &Obj, process: Obj, ictx: Obj) -> Obj {
    let r = lean_obj::monad::LeanRef::<Obj>::new(old_ref.clone())
        .expect("the processor's state is a reference");
    let old = r.get();
    let snap = Closure::from_obj(process).into_apply3(old, ictx, Obj::boxed(0));
    r.set(LOption::some(snap.clone()).into_obj());
    snap
}

/// `SnapshotTask.transformWith._redArg._lam_0 f trans a`: `f a` run under `trans`.
#[lean_obj::lean_export("Lean.Language.SnapshotTask.transformWith._redArg._lam_0", boxed)]
pub fn transform_with_lam_0(f: Obj, trans: &Obj, a: Obj) -> Obj {
    Closure::from_obj(f).into_apply2(a, trans.clone())
}

/// `SnapshotTree.transform`'s `(·.transform trans)` for a child (its `mapMUnsafe` lambda).
#[lean_obj::lean_export(
    "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.Lean.Language.SnapshotTree.transform.spec_0._lam_0",
    boxed
)]
pub fn tree_transform_lam_0(trans: &Obj, t: Obj) -> Obj {
    tree_transform(
        SnapshotTree::from_obj(t),
        SnapshotTreeTransform::cast_ref(trans),
    )
}

/// `SnapshotTree.waitAll.go._lam_0 ts t`: `go (t.children.toList ++ ts)`.
#[lean_obj::lean_export(
    "_private.Lean.Language.Basic.0.Lean.Language.SnapshotTree.waitAll.go._lam_0",
    world,
    boxed
)]
pub fn wait_all_go_lam_0(ts: Obj, t: Obj) -> Obj {
    let t = SnapshotTree::from_obj(t);
    let children = t.children().iter().cloned().collect();
    wait_all_go(List::from_vec_onto(children, List::from_obj(ts))).into_obj()
}

/// `SnapshotTask.cancelRec._redArg._lam_0 inst _ t`: `cancelRec t` (a step of the children's
/// `forM`).
#[lean_obj::lean_export("Lean.Language.SnapshotTask.cancelRec._redArg._lam_0", world, boxed)]
pub fn cancel_rec_lam_0(inst: Obj, _acc: Obj, t: Obj) -> Obj {
    cancel_rec(inst, SnapshotTask::<Obj>::from_obj(t));
    Obj::boxed(0)
}

/// `SnapshotTask.cancelRec._redArg._lam_1 inst _ _ snap`: each child of `snap`'s tree
/// cancelled recursively, in order.
#[lean_obj::lean_export("Lean.Language.SnapshotTask.cancelRec._redArg._lam_1", world, boxed)]
pub fn cancel_rec_lam_1(inst: Obj, _monad: Obj, _rec: Obj, snap: Obj) -> Obj {
    let tree = to_snapshot_tree(ToSnapshotTree::from_obj(inst), snap);
    let tree_inst = inst_to_snapshot_tree_snapshot_tree();
    for c in tree.children().iter() {
        cancel_rec(
            tree_inst.clone(),
            SnapshotTask::<Obj>::from_obj(c.clone().into_obj()),
        );
    }
    Obj::boxed(0)
}

/// [`get`] at the snapshot's view, for Rust callers holding typed views (spec 016:
/// Rust callers call it directly; the export keeps the `Obj` signature).
pub fn get_as<T: Value>(t: SnapshotTask<T>) -> T {
    T::from_obj(get(lean_obj::retype(t)))
}

/// [`snapshot_task_map`] at the snapshots' views (spec 016).
pub fn snapshot_task_map_as<A: Value, B: Value>(
    t: SnapshotTask<A>,
    f: Obj,
    stx_q: lean_types::Option<Syntax>,
    reporting_range: lean_types::lean::language::basic::ReportingRange,
    sync: bool,
) -> SnapshotTask<B> {
    lean_obj::retype(snapshot_task_map(
        lean_obj::retype(t),
        f,
        stx_q,
        reporting_range,
        sync,
    ))
}

/// [`entry_to_typed_q`] at the snapshot's view (spec 016).
pub fn entry_to_typed_q_as<T: Value>(
    inst: &lean_types::init::dynamic::TypeName<T>,
    snap: &lean_types::lean::language::basic::DynamicSnapshot,
) -> lean_types::Option<T> {
    lean_obj::retype(entry_to_typed_q(lean_obj::retype_ref(inst), snap))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Language.instImpl._@.Lean.Language.Basic.3093936625._hygCtx._hyg.8", module = "Lean.Language.Basic")] pub c_l_lean_language_instimpl_00_x40_lean_language_basic_3093936625_hygctx_hyg_8 "Lean.Language.instImpl._@.Lean.Language.Basic.3093936625._hygCtx._hyg.8" = {
        let v861_x_1 = s("SnapshotLeaf");
        let v861_x_2 = c_l_lean_language_instimpl_closed_0_00_x40_lean_language_basic_3470488393_hygctx_hyg_30();
        let v861_x_3 = c_l_lean_language_snapshot_desc_autoparam_closed_0();
        f_l_lean_name_mkstr3(v861_x_3.clone(), v861_x_2.clone(), v861_x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_language_instimpl_closed_0_00_x40_lean_language_basic_3470488393_hygctx_hyg_30 "Lean.Language.instImpl._closed_0._@.Lean.Language.Basic.3470488393._hygCtx._hyg.30" = {
        s("Language")
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Language.instInhabitedSnapshotTreeTransform", module = "Lean.Language.Basic")] pub c_l_lean_language_instinhabitedsnapshottreetransform "Lean.Language.instInhabitedSnapshotTreeTransform" = { c_l_lean_language_instinhabitedsnapshottreetransform_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Language.instInhabitedSnapshotTreeTransform.default", module = "Lean.Language.Basic")] pub c_l_lean_language_instinhabitedsnapshottreetransform_default "Lean.Language.instInhabitedSnapshotTreeTransform.default" = {
        let v865_x_1 = nat(0);
        let v865_x_2 = s("");
        ctor(0, [v865_x_2.clone(), v865_x_1.clone(), v865_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Language.instTypeNameSnapshotLeaf", module = "Lean.Language.Basic")] pub c_l_lean_language_insttypenamesnapshotleaf "Lean.Language.instTypeNameSnapshotLeaf" = { c_l_lean_language_instimpl_00_x40_lean_language_basic_3093936625_hygctx_hyg_8() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Language.instTypeNameSnapshotTree", module = "Lean.Language.Basic")] pub c_l_lean_language_insttypenamesnapshottree "Lean.Language.instTypeNameSnapshotTree" = {
        let v863_x_1 = s("SnapshotTree");
        let v863_x_2 = c_l_lean_language_instimpl_closed_0_00_x40_lean_language_basic_3470488393_hygctx_hyg_30();
        let v863_x_3 = c_l_lean_language_snapshot_desc_autoparam_closed_0();
        f_l_lean_name_mkstr3(v863_x_3.clone(), v863_x_2.clone(), v863_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Language.Snapshot.desc._autoParam", module = "Lean.Language.Basic")] pub c_l_lean_language_snapshot_desc_autoparam "Lean.Language.Snapshot.desc._autoParam" = {
        let v884_x_1 = boxed(0);
        let v882_x_1 = c_l_lean_language_snapshot_desc_autoparam_closed_27();
        let v884_x_2 = f_l_lean_name_mkstr1(v882_x_1.clone());
        let v881_x_1 = nat(8);
        let v881_x_2 = nat(0);
        let v881_x_3 = c_l_lean_language_snapshot_desc_autoparam_closed_27();
        let v884_x_3 = ctor(0, [v881_x_3.clone(), v881_x_2.clone(), v881_x_1.clone()], 0).finish();
        let v884_x_4 = boxed(2);
        let v885_x_1 = ctor(3, [v884_x_4.clone(), v884_x_3.clone(), v884_x_2.clone(), v884_x_1.clone()], 0).finish();
        let v879_x_1 = s(".");
        let v880_x_1 = f_l_lean_mkatom(v879_x_1.clone());
        let v874_x_1 = s("decl_name%");
        let v875_x_1 = f_l_lean_mkatom(v874_x_1.clone());
        let v875_x_2 = c_l_lean_language_snapshot_desc_autoparam_closed_5();
        let v876_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v875_x_2.clone()).push(v875_x_1.clone()));
        let v872_x_1 = s("declName");
        let v872_x_2 = c_l_lean_language_snapshot_desc_autoparam_closed_14();
        let v872_x_3 = c_l_lean_language_snapshot_desc_autoparam_closed_1();
        let v872_x_4 = c_l_lean_language_snapshot_desc_autoparam_closed_0();
        let v876_x_2 = f_l_lean_name_mkstr4(v872_x_4.clone(), v872_x_3.clone(), v872_x_2.clone(), v872_x_1.clone());
        let v876_x_3 = boxed(2);
        let v877_x_1 = ctor(1, [v876_x_3.clone(), v876_x_2.clone(), v876_x_1.clone()], 0).finish();
        let v877_x_2 = c_l_lean_language_snapshot_desc_autoparam_closed_5();
        let v880_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v877_x_2.clone()).push(v877_x_1.clone()));
        let v885_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v880_x_2.clone()).push(v880_x_1.clone()));
        let v886_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v885_x_2.clone()).push(v885_x_1.clone()));
        let v870_x_1 = s("proj");
        let v870_x_2 = c_l_lean_language_snapshot_desc_autoparam_closed_14();
        let v870_x_3 = c_l_lean_language_snapshot_desc_autoparam_closed_1();
        let v870_x_4 = c_l_lean_language_snapshot_desc_autoparam_closed_0();
        let v886_x_2 = f_l_lean_name_mkstr4(v870_x_4.clone(), v870_x_3.clone(), v870_x_2.clone(), v870_x_1.clone());
        let v886_x_3 = boxed(2);
        let v887_x_1 = ctor(1, [v886_x_3.clone(), v886_x_2.clone(), v886_x_1.clone()], 0).finish();
        let v867_x_1 = c_l_lean_language_snapshot_desc_autoparam_closed_10();
        let v868_x_1 = f_l_lean_mkatom(v867_x_1.clone());
        let v868_x_2 = c_l_lean_language_snapshot_desc_autoparam_closed_5();
        let v887_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v868_x_2.clone()).push(v868_x_1.clone()));
        let v888_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v887_x_2.clone()).push(v887_x_1.clone()));
        let v866_x_1 = c_l_lean_language_snapshot_desc_autoparam_closed_10();
        let v866_x_2 = c_l_lean_language_snapshot_desc_autoparam_closed_2();
        let v866_x_3 = c_l_lean_language_snapshot_desc_autoparam_closed_1();
        let v866_x_4 = c_l_lean_language_snapshot_desc_autoparam_closed_0();
        let v888_x_2 = f_l_lean_name_mkstr4(v866_x_4.clone(), v866_x_3.clone(), v866_x_2.clone(), v866_x_1.clone());
        let v888_x_3 = boxed(2);
        let v889_x_1 = ctor(1, [v888_x_3.clone(), v888_x_2.clone(), v888_x_1.clone()], 0).finish();
        let v889_x_2 = c_l_lean_language_snapshot_desc_autoparam_closed_5();
        let v890_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v889_x_2.clone()).push(v889_x_1.clone()));
        let v899_x_1 = s("null");
        let v890_x_2 = f_l_lean_name_mkstr1(v899_x_1.clone());
        let v890_x_3 = boxed(2);
        let v891_x_1 = ctor(1, [v890_x_3.clone(), v890_x_2.clone(), v890_x_1.clone()], 0).finish();
        let v891_x_2 = c_l_lean_language_snapshot_desc_autoparam_closed_5();
        let v892_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v891_x_2.clone()).push(v891_x_1.clone()));
        let v897_x_1 = s("tacticSeq1Indented");
        let v897_x_2 = c_l_lean_language_snapshot_desc_autoparam_closed_2();
        let v897_x_3 = c_l_lean_language_snapshot_desc_autoparam_closed_1();
        let v897_x_4 = c_l_lean_language_snapshot_desc_autoparam_closed_0();
        let v892_x_2 = f_l_lean_name_mkstr4(v897_x_4.clone(), v897_x_3.clone(), v897_x_2.clone(), v897_x_1.clone());
        let v892_x_3 = boxed(2);
        let v893_x_1 = ctor(1, [v892_x_3.clone(), v892_x_2.clone(), v892_x_1.clone()], 0).finish();
        let v893_x_2 = c_l_lean_language_snapshot_desc_autoparam_closed_5();
        let v895_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v893_x_2.clone()).push(v893_x_1.clone()));
        let v894_x_1 = s("tacticSeq");
        let v894_x_2 = c_l_lean_language_snapshot_desc_autoparam_closed_2();
        let v894_x_3 = c_l_lean_language_snapshot_desc_autoparam_closed_1();
        let v894_x_4 = c_l_lean_language_snapshot_desc_autoparam_closed_0();
        let v895_x_2 = f_l_lean_name_mkstr4(v894_x_4.clone(), v894_x_3.clone(), v894_x_2.clone(), v894_x_1.clone());
        let v895_x_3 = boxed(2);
        ctor(1, [v895_x_3.clone(), v895_x_2.clone(), v895_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_language_snapshot_desc_autoparam_closed_0 "Lean.Language.Snapshot.desc._autoParam._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_language_snapshot_desc_autoparam_closed_1 "Lean.Language.Snapshot.desc._autoParam._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_language_snapshot_desc_autoparam_closed_10 "Lean.Language.Snapshot.desc._autoParam._closed_10" = { s("exact") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_language_snapshot_desc_autoparam_closed_14 "Lean.Language.Snapshot.desc._autoParam._closed_14" = { s("Term") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_language_snapshot_desc_autoparam_closed_2 "Lean.Language.Snapshot.desc._autoParam._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_language_snapshot_desc_autoparam_closed_27 "Lean.Language.Snapshot.desc._autoParam._closed_27" = { s("toString") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_language_snapshot_desc_autoparam_closed_5 "Lean.Language.Snapshot.desc._autoParam._closed_5" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Language.instImpl._@.Lean.Language.Basic.3470488393._hygCtx._hyg.30", module = "Lean.Language.Basic")] pub c_lean_language_instimpl_lean_language_basic_3470488393_hygctx_hyg_30 "Lean.Language.instImpl._@.Lean.Language.Basic.3470488393._hygCtx._hyg.30" = { lean_obj::Value::into_obj(lean_name!("Lean.Language.SnapshotTree")) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "basic/derived.rs"]
pub mod derived;
