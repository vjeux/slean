//! spec 043 FR21, FR39: a command of an earlier version of the file, or of the module's last build, that's given back while something of it runs once more for what it says: its linters, some of them, or
//! all of it, beside the commands below it.

use super::commands::Entries;
use super::lints::Lints;
use crate::elab::command::head_scope;
use crate::elab::command_linters::prev_linter_states_task;
use crate::elab::language::lean::main::{
    Elaboration, PARSE_CMD_DESC, Reports, do_elab, dynamic_leaf, elab_and_report, empty_snapshot,
    new_promise, promise_result, resolve, snapshot,
};
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Shared, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::{PosRaw, Syntax};
use lean_types::init::system::promise::Promise;
use lean_types::lean::language::basic::SnapshotTree;
use lean_types::lean::language::lean::LeanProcessingContext;
use lean_types::lean::language::lean::types::{CommandParsedSnapshot, CommandResultSnapshot};
use lean_types::prelude::*;
use slean_init::system::init::system::promise::result_d;

/// spec 043 FR21: what a command of an earlier version of the file left when its linters were about to start
/// (moved onto this one's text), and its recording.
pub struct GivenBack {
    pub left: lean_types::lean::elab::command::State,
    pub rec: std::sync::Arc<slean_record::Recording>,
    /// What it leaves in this version: the commands below take their names' numbers from there. (Its linters take theirs from `left`, behind those that the
    /// command had: spec 043 FR38.)
    pub state: lean_types::lean::elab::command::State,
}

/// spec 043 FR39: the command `e` is given back, and leaves `left`: resolves `to` with what it says, for which it, or some of its linters, runs as a task where `how` says so.
/// `refs`: what it refers to, where it has no info trees. Its code quality entries are in the tasks that come of this, `adds` of them.
///
/// Where some of them run, they do so alone first. If they say something, or refer to something, or look at what the command says of its terms, which isn't there, all of it runs: another one may go by
/// that. So does it where a cell that a linter uses holds something else by its [`Turn`].
pub(crate) fn beside(
    mut to: Reports,
    mut e: Elaboration,
    given: super::commands::Given,
    ctx: &LeanProcessingContext,
) -> Vec<lean_types::Task<Entries>> {
    use super::commands::Beside;
    to.entries = (0..given.adds).map(|_| new_promise()).collect();
    let entries = (to.entries.iter()).map(|its| result_d(its, LArray::new()));
    let entries = entries.collect();
    let (refs, hands_on) = (given.refs, given.hands_on);
    let (given, lints, turn) = match given.beside {
        Beside::Nothing => {
            to.nothing(given.state, refs);
            return entries;
        }
        Beside::Linters(given, lints, turn) => (given, lints, turn),
        Beside::All(lints) => {
            let stx = e.stx.clone();
            let in_order = lints.in_order;
            e.lints = Some(lints);
            let act = Closure::from_fn_with(e.into_captures(&to, ctx), 1, move |caps, _| {
                let (to, e, ctx) = Elaboration::of_captures(caps);
                elaborates(&to, e, &ctx, in_order, hands_on.as_ref());
                Obj::boxed(0)
            });
            let task = as_a_task(act);
            if in_order {
                super::commands::runs_behind(&stx, task);
            }
            return entries;
        }
    };
    let stx = e.stx.clone();
    let any = lints.only.as_ref().is_none_or(|only| !only.is_empty());
    (e.given, e.lints) = (Some(given), Some(lints));
    e.given_tree = LOption::some(refs);
    let its = e.into_captures(&to, ctx);
    let alone = Closure::from_fn_with(its.clone(), 1, |caps, _| {
        let (_, mut e, ctx) = Elaboration::of_captures(caps);
        let (given, lints) = (e.given.take(), e.lints.take());
        let is_silent = given.is_some_and(|given| lints_in_silence(&e, given, lints, &ctx));
        Obj::boxed(is_silent.into())
    });
    let in_order = turn.as_ref().is_some_and(|turn| turn.in_order);
    let (after, stays) = turn.map_or((None, None), |turn| (turn.after, Some(turn.stays)));
    let ends = Closure::from_fn_with(its, 2, move |caps, args| {
        let (to, mut e, ctx) = Elaboration::of_captures(caps);
        e.lints = Some(Lints::default());
        let refs = std::mem::replace(&mut e.given_tree, LOption::none()).into_option();
        let is_silent = args[0].unbox() == Some(1) && stays.as_ref().is_none_or(|stays| stays());
        match (is_silent, e.given.take(), refs) {
            (true, Some(given), Some(refs)) => to.nothing(given.state, refs),
            _ => {
                super::commands::speaks(&e.stx);
                elaborates(&to, e, &ctx, in_order, hands_on.as_ref());
            }
        }
        Obj::boxed(0)
    });
    let alone = match any {
        true => as_a_task(alone),
        false => lean_types::Task::pure(Obj::boxed(1)),
    };
    let first = match after {
        Some(after) => super::lints::behind(after.get().clone(), alone),
        None => alone,
    };
    let task = lean_types::externs::init::system::io::base_io_map_task::<Obj, Obj>(
        ends.into_obj(),
        first,
        Nat::small(0),
        false,
    );
    if in_order {
        super::commands::runs_behind(&stx, task);
    }
    entries
}

/// spec 043 FR39: a command that's given back, some of whose linters had used a reference cell that a linter writes, or what the stateful ones of the command before had left: whether that's what they had
/// found there is known once those above it are through.
pub struct Turn {
    /// Whether those of the commands below that use a cell wait for it.
    pub in_order: bool,
    /// The task that those above it are, if they aren't through.
    pub after: Option<Shared<lean_types::Task<Obj>>>,
    /// Asked then: whether each of these cells holds what it held; and if so, the linters needn't run, and what they had left there is put there.
    pub stays: Box<dyn Fn() -> bool + Send + Sync>,
}

/// The command `e` is elaborated, for what it says. `in_order`: whoever comes after its linters waits for this. `hands_on` gets what its stateful linters leave.
fn elaborates(
    to: &Reports,
    e: Elaboration,
    ctx: &LeanProcessingContext,
    in_order: bool,
    hands_on: Option<&Shared<Promise<LArray<Obj>>>>,
) {
    let above = e.before.code_quality_entry_tasks().len();
    let left = elab_and_report(to, e, ctx);
    // (the command does what it did, and adds as many)
    let own = left.code_quality_entry_tasks().iter().skip(above);
    for (its, promise) in own.zip(to.entries.iter()) {
        let has = Closure::from_fn_with(vec![promise.clone().into_obj()], 2, |caps, args| {
            resolve(
                Promise::<Entries>::cast_ref(&caps[0]),
                Entries::cast_ref(&args[0]).clone(),
            );
            Obj::boxed(0)
        });
        lean_types::externs::init::system::io::base_io_map_task::<Obj, Obj>(
            has.into_obj(),
            lean_obj::retype(its.clone()),
            Nat::small(0),
            true,
        );
    }
    if let Some(to) = hands_on {
        let its = prev_linter_states_task(left.prev_linter_states());
        let to = vec![to.get().clone().into_obj()];
        let gets = Closure::from_fn_with(to, 2, |to, mut its| {
            let to = Promise::<Obj>::cast_ref(&to[0]);
            lean_types::externs::init::system::promise::resolve(its.swap_remove(0), to);
            Obj::boxed(0)
        });
        let _ = lean_types::externs::init::system::io::base_io_map_task::<LArray<Obj>, Obj>(
            gets.into_obj(),
            its,
            Nat::small(0),
            true,
        );
    }
    if in_order {
        let all = promise_result(&to.report).get().clone();
        crate::elab::language::basic::wait_all(all).get();
    }
}

fn as_a_task(act: Closure) -> lean_types::Task<Obj> {
    lean_types::externs::init::system::io::base_io_as_task::<Obj>(act.into_obj(), Nat::small(0))
}

/// Runs the linters that `lints` names on what the command `e` left, `given`. Whether they say nothing, and refer to nothing.
fn lints_in_silence(
    e: &Elaboration,
    given: GivenBack,
    lints: Option<Lints>,
    ctx: &LeanProcessingContext,
) -> bool {
    let snap =
        lean_types::lean::language::basic::SnapshotBundle::mk(LOption::none(), new_promise());
    let above = given.left.code_quality_entry_tasks().len();
    let left = do_elab(
        e.stx.clone(),
        e.cmds.clone(),
        e.before.clone(),
        e.begin_pos.clone(),
        snap,
        e.cancel_tk.clone(),
        Some(given),
        lints,
        ctx,
    );
    let its = snapshot(
        &PARSE_CMD_DESC,
        crate::elab::language::basic::of_message_log(left.messages().clone()),
        LOption::none(),
        left.trace_state().clone(),
        false,
    );
    let tree = SnapshotTree::mk(its, left.snapshot_tasks().clone());
    // (asked once all of them have ended)
    is_silent(&tree)
        && !super::commands::has_looked_at_trees(&e.stx)
        && (left.code_quality_entry_tasks().iter().skip(above)).all(|t| t.get().is_empty())
        && !crate::server::server::references::kept::has_any_tree(left.info_state())
}

/// spec 043 FR21: `cmd`, a command of an earlier version (moved onto the text of `ctx`), given back but for its
/// linters, which run again: they see the state of the process as it is now, as they do in Lean, which
/// elaborates the command again. `before` is the state before it, `cmds` the commands.
pub fn lint_again(
    cmd: CommandParsedSnapshot,
    given: GivenBack,
    begin_pos: PosRaw,
    before: lean_types::lean::elab::command::State,
    cmds: LArray<Syntax>,
    ctx: &LeanProcessingContext,
) -> (
    CommandParsedSnapshot,
    lean_types::lean::elab::command::State,
) {
    let to = Reports::new();
    let elab = cmd.elab_snap().clone();
    resolve(&to.elab, elab.elab_snap().task().get().clone());
    let e = Elaboration {
        stx: cmd.stx().clone(),
        kept_stx: cmd.stx().clone(),
        begin_pos,
        scope: head_scope(before.scopes()),
        before,
        cmds,
        old: LOption::none(),
        cancel_tk: slean_init::system::init::system::cancel_token::new(),
        init_range: elab.report_snap().reporting_range().clone(),
        given: Some(given),
        lints: None,
        given_tree: elab
            .info_tree_snap()
            .task()
            .get()
            .to_snapshot()
            .info_tree_q()
            .clone(),
    };
    let state = elab_and_report(&to, e, ctx);
    let (result, info) = (elab.result_snap().clone(), elab.info_tree_snap().clone());
    let report = elab.report_snap().clone();
    let elab = elab
        .with_result_snap(result.with_task(promise_result(&to.result)))
        .with_info_tree_snap(info.with_task(promise_result(&to.finished)))
        .with_report_snap(report.with_task(promise_result(&to.report)));
    (cmd.with_elab_snap(elab), state)
}

impl Elaboration {
    /// All of it, with `to` and `ctx`, as a closure's captures.
    fn into_captures(self, to: &Reports, ctx: &LeanProcessingContext) -> Vec<Obj> {
        let given = self.given.map(|g| lean_types::Prod::new(g.left, g.state));
        // (a closure holds 14 at most)
        let all = vec![
            to.elab.clone().into_obj(),
            to.result.clone().into_obj(),
            to.finished.clone().into_obj(),
            to.report.clone().into_obj(),
            self.stx.into_obj(),
            self.kept_stx.into_obj(),
            self.begin_pos.into_obj(),
            self.before.into_obj(),
            self.scope.into_obj(),
            self.cmds.into_obj(),
            self.old.into_obj(),
            self.cancel_tk.into_obj(),
            self.init_range.into_obj(),
            LOption::from_option(given).into_obj(),
            self.given_tree.into_obj(),
            Lints::into_value(self.lints).into_obj(),
            ctx.clone().into_obj(),
            to.entries.clone().into_obj(),
        ];
        vec![LArray::from_vec(all).into_obj()]
    }

    /// [`Elaboration::into_captures`] undone. (What its linters read is recorded anew.)
    fn of_captures(caps: &mut [Obj]) -> (Reports, Elaboration, LeanProcessingContext) {
        type Given = lean_types::Prod<
            lean_types::lean::elab::command::State,
            lean_types::lean::elab::command::State,
        >;
        let mut all: Vec<Obj> = LArray::<Obj>::from_obj(caps[0].take())
            .iter()
            .cloned()
            .collect();
        let to = Reports {
            elab: Value::from_obj(all[0].take()),
            result: Value::from_obj(all[1].take()),
            finished: Value::from_obj(all[2].take()),
            report: Value::from_obj(all[3].take()),
            entries: Value::from_obj(all[17].take()),
        };
        let given = LOption::<Given>::from_obj(all[13].take()).into_option();
        let e = Elaboration {
            stx: Value::from_obj(all[4].take()),
            kept_stx: Value::from_obj(all[5].take()),
            begin_pos: Value::from_obj(all[6].take()),
            before: Value::from_obj(all[7].take()),
            scope: Value::from_obj(all[8].take()),
            cmds: Value::from_obj(all[9].take()),
            old: Value::from_obj(all[10].take()),
            cancel_tk: Value::from_obj(all[11].take()),
            init_range: Value::from_obj(all[12].take()),
            given: given.map(|g| GivenBack {
                left: g.fst().clone(),
                rec: Default::default(),
                state: g.snd().clone(),
            }),
            given_tree: Value::from_obj(all[14].take()),
            lints: Lints::of_value(Value::from_obj(all[15].take())),
        };
        (to, e, Value::from_obj(all[16].take()))
    }
}

impl Reports {
    /// Resolves all of them for a command that has nothing to say, and leaves `left`, with what it refers to.
    fn nothing(
        &self,
        left: lean_types::lean::elab::command::State,
        refs: lean_types::lean::elab::info_tree::types::InfoTree,
    ) {
        use lean_types::lean::language::basic::{SnapshotApi as _, SnapshotLeaf};
        let empty = || empty_snapshot(&PARSE_CMD_DESC);
        let result = CommandResultSnapshot::mk(empty(), left);
        resolve(&self.elab, dynamic_leaf(SnapshotLeaf::mk(empty())));
        resolve(&self.result, result);
        let refers = empty().with_info_tree_q(LOption::some(refs));
        resolve(&self.finished, SnapshotLeaf::mk(refers));
        let tree = SnapshotTree::mk(empty_snapshot(&PARSE_CMD_DESC), LArray::new());
        resolve(&self.report, tree);
        for its in self.entries.iter() {
            resolve(its, LArray::new());
        }
    }
}

/// Whether no snapshot of `tree` says anything. This waits for its tasks.
pub fn is_silent(tree: &lean_types::lean::language::basic::SnapshotTree) -> bool {
    use lean_types::lean::language::basic::{
        DiagnosticsApi as _, SnapshotApi as _, SnapshotTaskApi as _, SnapshotTreeApi as _,
    };
    use lean_types::lean::message::MessageLogApi as _;
    use lean_types::lean::util::trace::TraceStateApi as _;
    use slean_rt::containers::PersistentArrayExt;
    let its = tree.element();
    let log = its.diagnostics().msg_log();
    let messages = [log.reported(), log.unreported()];
    messages
        .iter()
        .all(|m| PersistentArrayExt::size(*m).is_zero())
        && PersistentArrayExt::size(its.traces().traces()).is_zero()
        && !its.is_fatal()
        && tree.children().iter().all(|c| is_silent(c.task().get()))
}
