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
use slean_init::system::init::system::promise::result_d;

/// The state [`run_linters_async`] starts from, in what it changes of it: with this, a state after it is turned
/// back ([`before_linters`]). (Names and numbers alone: [`slean_record::begin_linters`].)
pub(crate) struct LintersFrom {
    ngen: Shared<lean_types::init::meta_types::NameGenerator>,
    aux_decl_ngen: Shared<lean_types::lean::core_m::DeclNameGenerator>,
    next_macro_scope: Shared<Nat>,
    tasks: usize,
    /// The code quality entries' tasks.
    entries: usize,
    /// How many tasks it adds, and holes: one for the stateful linters, too, where there are any.
    started: usize,
    /// How many tasks of code quality entries.
    adds: usize,
    messages: Shared<Nat>,
}

impl LintersFrom {
    pub(crate) fn of(s: &State, started: usize, adds: usize) -> LintersFrom {
        LintersFrom {
            ngen: Shared::new(s.ngen().clone()),
            aux_decl_ngen: Shared::new(s.aux_decl_n_gen().clone()),
            next_macro_scope: Shared::new(s.next_macro_scope().clone()),
            tasks: s.snapshot_tasks().len(),
            entries: s.code_quality_entry_tasks().len(),
            started,
            adds,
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
/// their info trees. (What the command before left for the stateful ones isn't in it: whoever runs them again has that.) `None` when the command left anything else after that.
pub fn before_linters(s: &State, from: &(dyn std::any::Any + Send + Sync)) -> Option<State> {
    use slean_rt::containers::PersistentHashMapExt;
    use slean_rt::containers::persistent_array::PersistentArrayExt;
    let from = from.downcast_ref::<LintersFrom>()?;
    let first = |v: Vec<_>, n: usize| (v.len() == n + from.started).then(|| v[..n].to_vec());
    let tasks = first(s.snapshot_tasks().iter().cloned().collect(), from.tasks)?;
    let info = s.info_state();
    let InfoTreeView::Context { i: ctx, t } = info.trees().get(0)?.view() else {
        return None;
    };
    let InfoTreeView::Node { i, children } = t.view() else {
        return None;
    };
    let (mut children, mut lazy) = (children.clone(), info.lazy_assignment().clone());
    for _ in 0..from.started {
        let last = PersistentArrayExt::size(&children)
            .to_small()?
            .checked_sub(1)?;
        let hole = children.get(last)?.clone();
        let InfoTreeView::Hole { mvar_id } = hole.view() else {
            return None;
        };
        lazy.find(mvar_id)?;
        (children, lazy) = (children.pop(), lazy.erase(mvar_id));
    }
    let tree = InfoTree::context(ctx.clone(), InfoTree::node(i.clone(), children));
    let (before, entries) = (from.entries, s.code_quality_entry_tasks());
    if entries.len() != before + from.adds || messages_in(s) != *from.messages.get() {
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

/// What all stateful linters of a command together are known as, which run as one: each can ask for what the others left.
pub fn stateful() -> Name {
    crate::elab::options::name_of(&["Lean", "Elab", "Command", "runStatefulLinters"])
}

/// What the linters of a command that runs in `env` were handed, or hand on, `all` by their places in this process, without those of other imports.
pub fn handed_in(env: &LeanEnvironment, all: &LArray<Obj>) -> Option<Obj> {
    let its = Registry::Stateful.visible::<StatefulLinterEntry>(env);
    let its = its.iter().map(|(i, _)| all.get(*i).cloned());
    Some(LArray::from_vec(its.collect::<Option<Vec<_>>>()?).into_obj())
}

/// [`handed_in`] undone: the others have what they begin with.
pub fn to_be_handed(env: &LeanEnvironment, its: &Obj) -> Option<LArray<Obj>> {
    let places = Registry::Stateful.visible::<StatefulLinterEntry>(env);
    let its = LArray::<Obj>::from_obj(its.is_array().then(|| its.clone())?);
    let all = (places.len() == its.len()).then(initial_linter_states)?;
    let put = |all: LArray<Obj>, ((i, _), its): (&(usize, _), &Obj)| all.set(*i, its.clone());
    Some(places.iter().zip(its.iter()).fold(all, put))
}

/// What the stateful linters of a command hand on that are still to run: the promise of that, and the task that the next command has of it.
pub fn handed_later() -> (Promise<LArray<Obj>>, lean_types::Task<LArray<Obj>>) {
    let promise = lean_types::externs::init::system::promise::new();
    let task = result_d(&promise, initial_linter_states());
    (promise, task)
}

/// What's known of a command's linters once they're started, for its stateful ones.
#[derive(Default)]
pub(crate) struct Started {
    /// Whether they're recorded apart from the command.
    pub apart: bool,
    /// Whether they run in the commands' order, and these then, too, which wait for what they say.
    pub in_order: bool,
}

/// Which linters of a command run, and after what (spec 043 FR39).
#[derive(Default)]
pub struct Lints {
    /// Those with these names, on a state that has no info trees: another one may go by what these say, so who has them run asks that. `None`: all.
    pub only: Option<LArray<Name>>,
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
            let order = Prod::new(Obj::boxed(its.in_order.into()), after);
            Prod::new(lean_types::Option::from_option(its.only), order)
        }))
    }

    pub(crate) fn of_value(value: LintsValue) -> Option<Lints> {
        value.get().map(|its| Lints {
            only: its.fst().get().cloned(),
            in_order: its.snd().fst().unbox() == Some(1),
            after: its.snd().snd().get().cloned(),
        })
    }
}

/// `fun infoSt => do …; runLinters stx lintersInfoPromise lintersCodeQualityEntriesPromise`; or only the linters `only` ([`Lints::only`]). Behind a
/// terminal command's, the module linters on the module's commands `module`.
pub(crate) fn lints_as_a_task(
    (tree, stx): (SnapshotTree, Syntax),
    promises: (Promise<InfoTree>, Promise<LArray<CodeQualityLogEntry>>),
    apart: bool,
    only: Option<LArray<Name>>,
    module: Option<LArray<Syntax>>,
) -> Closure {
    let held = vec![
        tree.into_obj(),
        stx.into_obj(),
        promises.0.into_obj(),
        promises.1.into_obj(),
        Obj::boxed(apart.into()),
        lean_types::Option::from_option(only).into_obj(),
        lean_types::Option::from_option(module).into_obj(),
    ];
    Closure::from_monadic_fn_with::<CommandFamily>(held, 1, |m, caps, mut args| {
        let info_st = InfoState::from_obj(args.pop().expect("the info state"));
        let apart = caps[4].unbox() == Some(1);
        let only = lean_types::Option::<LArray<Name>>::from_obj(caps[5].take()).into_option();
        let module = lean_types::Option::<LArray<Syntax>>::from_obj(caps[6].take()).into_option();
        let stx = Syntax::from_obj(caps[1].take());
        let (info, entries) = (caps[2].take(), caps[3].take());
        let lint = |m: &mut CommandM<'_>| -> R<()> {
            install_tree_messages(m, SnapshotTree::cast_ref(&caps[0]), info_st);
            let promises = (
                lean_types::Option::some(Value::from_obj(info)),
                lean_types::Option::some(Value::from_obj(entries)),
            );
            run_linters_of(m, stx, promises, only)?;
            match module {
                Some(cmds) => run_module_linters(m, cmds, lean_types::Option::none()),
                None => Ok(()),
            }
        };
        let r = match apart {
            false => lint(m),
            true => slean_record::in_linters(|| lint(m)),
        };
        r.map(|()| Obj::boxed(0)).map_err(Value::into_obj)
    })
}

/// `then`, once `first` has ended as well.
pub fn behind(first: lean_types::Task<Obj>, then: lean_types::Task<Obj>) -> lean_types::Task<Obj> {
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
    let (r, frame, looked) = slean_record::one_linter(&name, f);
    super::commands::used_cells(stx, &name, frame);
    if looked {
        super::commands::looks_at_trees(stx);
    }
    r
}
