//! spec 043 FR21, FR39: which of a command's linters run, once it's known that it left what it had left, and after what; and its state as it was before they ran.

use crate::elab::command_linters::*;
use crate::elab::linter_registries::Registry;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Shared, Value};
use lean_types::Prod;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::init::system::promise::Promise;
use lean_types::lean::elab::command::{State, StatefulLinterEntry};
use lean_types::lean::elab::info_tree::types::{InfoState, InfoTree, InfoTreeView};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::language::basic::SnapshotTree;
use lean_types::lean::linter::persistent_lint_log::CodeQualityLogEntry;
use lean_types::monad::{CommandFamily, CommandM};
use lean_types::prelude::*;

/// The state [`run_linters_async`] starts from, in what it changes of it: with this, a state after it is turned
/// back ([`before_linters`]). (Names and numbers alone: [`slean_record::begin_linters`].)
pub(crate) struct LintersFrom {
    ngen: Shared<lean_types::init::meta_types::NameGenerator>,
    aux_decl_ngen: Shared<lean_types::lean::core_m::DeclNameGenerator>,
    next_macro_scope: Shared<Nat>,
    tasks: usize,
    /// The code quality entries' tasks, and how many it adds.
    entries: (usize, usize),
    messages: Shared<Nat>,
}

impl LintersFrom {
    pub(crate) fn of(s: &State, entries: usize) -> LintersFrom {
        LintersFrom {
            ngen: Shared::new(s.ngen().clone()),
            aux_decl_ngen: Shared::new(s.aux_decl_n_gen().clone()),
            next_macro_scope: Shared::new(s.next_macro_scope().clone()),
            tasks: s.snapshot_tasks().len(),
            entries: (s.code_quality_entry_tasks().len(), entries),
            messages: Shared::new(messages_in(s)),
        }
    }
}

/// How many messages `s` holds.
fn messages_in(s: &State) -> Nat {
    use lean_types::lean::data::persistent_array::PersistentArrayApi as _;
    use lean_types::lean::message::MessageLogApi as _;
    let log = s.messages();
    let (reported, unreported) = (log.reported().size(), log.unreported().size());
    reported.add(unreported)
}

/// spec 043 FR21: a command's last state `s` as it was when its linters were about to be started (`from`:
/// [`slean_record::Linted::from`]): without their task, their code quality entries and the hole that stands for
/// their info trees. `None` when the command left anything else after that.
pub fn before_linters(s: &State, from: &(dyn std::any::Any + Send + Sync)) -> Option<State> {
    use slean_rt::containers::PersistentHashMapExt;
    use slean_rt::containers::persistent_array::PersistentArrayExt;
    let from = from.downcast_ref::<LintersFrom>()?;
    let first = |v: Vec<_>, n: usize| (v.len() == n + 1).then(|| v[..n].to_vec());
    let tasks = first(s.snapshot_tasks().iter().cloned().collect(), from.tasks)?;
    let info = s.info_state();
    let InfoTreeView::Context { i: ctx, t } = info.trees().get(0)?.view() else {
        return None;
    };
    let InfoTreeView::Node { i, children } = t.view() else {
        return None;
    };
    let last = PersistentArrayExt::size(children)
        .to_small()?
        .checked_sub(1)?;
    let InfoTreeView::Hole { mvar_id } = children.get(last)?.view() else {
        return None;
    };
    let tree = InfoTree::context(
        ctx.clone(),
        InfoTree::node(i.clone(), children.clone().pop()),
    );
    info.lazy_assignment().find(mvar_id)?;
    let lazy = info.lazy_assignment().clone().erase(mvar_id);
    let (before, added) = from.entries;
    let entries = s.code_quality_entry_tasks();
    if entries.len() != before + added || messages_in(s) != *from.messages.get() {
        return None;
    }
    let entries = LArray::from_vec(entries.iter().take(before).cloned().collect());
    let info = info.clone().with_trees(info.trees().clone().set(0, tree));
    Some(
        s.clone()
            .with_snapshot_tasks(LArray::from_vec(tasks))
            .with_code_quality_entry_tasks(entries)
            .with_info_state(info.with_lazy_assignment(lazy))
            .with_ngen(from.ngen.get().clone())
            .with_aux_decl_n_gen(from.aux_decl_ngen.get().clone())
            .with_next_macro_scope(from.next_macro_scope.get().clone()),
    )
}

/// Whether `env` has linters that hand something on from one command to the next.
pub fn hand_something_on(env: &LeanEnvironment) -> bool {
    let all = Registry::Stateful.visible::<StatefulLinterEntry>(env);
    !all.is_empty()
}

/// Which linters of a command run, and after what (spec 043 FR39).
#[derive(Default)]
pub struct Lints {
    /// Those with these names; `None`: all.
    pub only: Option<LArray<Name>>,
    /// Whether they run on a state that has no info trees. Else all of them run where one of `only` says something: another one may go by what's said.
    pub alone: bool,
    /// Whether they run in the order of the commands, behind those of the one before: they may keep something in a reference cell.
    pub in_order: bool,
    /// The task that they wait for then.
    pub after: Option<lean_types::Task<Obj>>,
}

/// [`Lints`] as a value of Lean's, for a closure to hold.
pub(crate) type LintsValue = lean_types::Option<
    Prod<lean_types::Option<LArray<Name>>, Prod<Obj, lean_types::Option<lean_types::Task<Obj>>>>,
>;

impl Lints {
    pub(crate) fn into_value(its: Option<Lints>) -> LintsValue {
        lean_types::Option::from_option(its.map(|its| {
            let after = lean_types::Option::from_option(its.after);
            let how = usize::from(its.in_order) | usize::from(its.alone) << 1;
            let order = Prod::new(Obj::boxed(how), after);
            Prod::new(lean_types::Option::from_option(its.only), order)
        }))
    }

    pub(crate) fn of_value(value: LintsValue) -> Option<Lints> {
        value.get().map(|its| Lints {
            only: its.fst().get().cloned(),
            in_order: its.snd().fst().unbox().is_some_and(|how| how & 1 != 0),
            alone: its.snd().fst().unbox().is_some_and(|how| how & 2 != 0),
            after: its.snd().snd().get().cloned(),
        })
    }
}

/// `fun infoSt => do …; runLinters stx lintersInfoPromise lintersCodeQualityEntriesPromise`. Or only the linters `only`, and all of them where one of these says something,
/// since another one may go by that; but where they run `alone`, who has them run finds it.
pub(crate) fn lints_as_a_task(
    (tree, stx): (SnapshotTree, Syntax),
    promises: (Promise<InfoTree>, Promise<LArray<CodeQualityLogEntry>>),
    apart: bool,
    only: Option<LArray<Name>>,
    alone: bool,
) -> Closure {
    let held = vec![
        tree.into_obj(),
        stx.into_obj(),
        promises.0.into_obj(),
        promises.1.into_obj(),
        Obj::boxed(usize::from(apart) | usize::from(alone) << 1),
        lean_types::Option::from_option(only).into_obj(),
    ];
    Closure::from_monadic_fn_with::<CommandFamily>(held, 1, |m, caps, mut args| {
        let info_st = InfoState::from_obj(args.pop().expect("the info state"));
        let how = caps[4].unbox().unwrap_or(0);
        let (apart, alone) = (how & 1 != 0, how & 2 != 0);
        let only = lean_types::Option::<LArray<Name>>::from_obj(caps[5].take()).into_option();
        let stx = Syntax::from_obj(caps[1].take());
        let (info, entries) = (caps[2].take(), caps[3].take());
        let lint = |m: &mut CommandM<'_>| -> R<()> {
            install_tree_messages(m, SnapshotTree::cast_ref(&caps[0]), info_st);
            let promises = (
                lean_types::Option::some(Value::from_obj(info)),
                lean_types::Option::some(Value::from_obj(entries)),
            );
            match only {
                None => run_linters_of(m, stx, promises, None),
                Some(only) => run_some_linters(m, stx, promises, only, alone),
            }
        };
        let r = match apart {
            false => lint(m),
            true => slean_record::in_linters(|| lint(m)),
        };
        r.map(|()| Obj::boxed(0)).map_err(Value::into_obj)
    })
}

/// [`run_linters_of`] of the linters `only`, and of all of them where one of these says something, unless they run `alone`. (Some run twice then. Where that could show, the run doesn't come so far:
/// [`super::commands::speaks`].)
fn run_some_linters(
    m: &mut CommandM<'_>,
    stx: Syntax,
    promises: (
        lean_types::Option<Promise<InfoTree>>,
        lean_types::Option<Promise<LArray<CodeQualityLogEntry>>>,
    ),
    only: LArray<Name>,
    alone: bool,
) -> R<()> {
    use lean_types::lean::util::trace::TraceStateApi as _;
    let before = m.get_state();
    let own: Promise<LArray<CodeQualityLogEntry>> =
        lean_types::externs::init::system::promise::new();
    let entries = promise_result_d(&own, LArray::new());
    let none = lean_types::Option::none();
    run_linters_of(
        m,
        stx.clone(),
        (none, lean_types::Option::some(own)),
        Some(only),
    )?;
    let said = m.with_state(|s| {
        messages_in(s) != messages_in(&before) || !s.trace_state().traces().size().is_zero()
    });
    if (said || !entries.get().is_empty()) && !alone {
        super::commands::speaks(&stx);
        m.state().set(before);
        return run_linters_of(m, stx, promises, None);
    }
    let code_quality = entries.get().iter().cloned().collect();
    let produced = Produced {
        code_quality,
        ..Produced::new()
    };
    produced.resolve(m, promises.0.get(), promises.1.get());
    Ok(())
}

/// `then`, once `first` has ended as well.
pub(crate) fn behind(
    first: lean_types::Task<Obj>,
    then: lean_types::Task<Obj>,
) -> lean_types::Task<Obj> {
    let next = Closure::from_fn_with(vec![then.into_obj()], 2, |caps, _| caps[0].take());
    lean_types::externs::init::system::io::base_io_bind_task::<Obj, Obj>(
        first,
        next.into_obj(),
        Nat::from_u64(0),
        true,
    )
}

/// The run `f` of the linter `name` on `stx`, noted of it alone as well where that's asked for (spec 043 FR39).
pub(crate) fn recorded<T>(apart: bool, stx: &Syntax, name: &Name, f: impl FnOnce() -> T) -> T {
    if !apart {
        return f();
    }
    let name = lean_types::names::kept(name);
    let (r, cells, looked) = slean_record::one_linter(&name, f);
    super::commands::wrote_cells(stx, &name, &cells);
    if looked {
        super::commands::looks_at_trees(stx);
    }
    r
}
