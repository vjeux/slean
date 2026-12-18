//! Port of `Lean.ScopedEnvExtension` (`src/Lean/ScopedEnvExtension.lean`): environment extensions
//! whose entries are global, local to the current scope, or scoped to a namespace and active once
//! it is opened. A scoped extension's state is a stack with one state per open scope; opening a
//! namespace adds its scoped entries to the top state.
//!
//! Registration (`registerScopedEnvExtensionUnsafe`), the import function and the monad-generic
//! `pushScope`/`popScope`/`setDelimitsLocal`/`activateScoped` loops stay Lean's (forwarded by the
//! generated exports).

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::containers::ListView;
use lean_types::init::prelude::{Inhabited, Name};
use lean_types::lean::attributes::AttributeKind;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::s_map::SMap;
use lean_types::lean::environment::PersistentEnvExtensionDescrCoreApi as _;
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::environment::{AsyncMode, LeanEnvironment, OLeanEntries};
use lean_types::lean::scoped_env_extension::StateApi as _;
use lean_types::lean::scoped_env_extension::{
    Entry, EntryView, ScopedEntries, ScopedEnvExtension, ScopedEnvExtensionDescr, State, StateStack,
};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};
use slean_rt::containers::{PersistentArrayExt, SMapExt, TreeSetExt, name::quick_cmp};

type Descr = ScopedEnvExtensionDescr<Obj, Obj, Obj>;
type Ext = ScopedEnvExtension<Obj, Obj, Obj>;
type Stack = StateStack<Obj, Obj, Obj>;

fn closure(f: &Obj) -> &Closure {
    Closure::cast_ref(f)
}

/// Field `i` of an owned constructor value, moved out (the value keeps `box(0)` there), so that
/// updating it and putting it back is in place when the value was exclusive, as Lean's
/// `{ s with f := g s.f }` is.
fn take_field<T: Value, F: Value>(x: T, i: usize) -> (T, F) {
    let mut o = x.into_obj();
    let f = o.make_mut().expect("a constructor").take(i);
    (T::from_obj(o), F::from_obj(f))
}

/// `Descr.tracksScopes`: scope changes are recorded like content changes.
#[lean_obj::lean_export("Lean.ScopedEnvExtension.Descr.tracksScopes", erased = [0, 1, 2], boxed, red_arg(x3 borrowed), red_arg_boxed)]
pub fn tracks_scopes(descr: &Descr) -> bool {
    let _ = descr;

    descr.track_gen() || descr.log_writes()
}

fn note(descr: &Descr, s: State<Obj>, b: &Obj) -> State<Obj> {
    let _ = (descr, b);

    {
        if !tracks_scopes(descr) {
            return s;
        }
        let s = s.with_scope_changed(true);
        match descr.entry_decl_q().get() {
            Some(decl) => {
                let (s, decls): (State<Obj>, LArray<Name>) = take_field(s, 2);
                let decls = decls.push(Name::from_obj(closure(decl).apply1(b.clone())));
                s.with_scope_changed_decls(decls)
            }
            None => s,
        }
    }
}

/// `Descr.noteScopeChange descr s b`: marks `s` changed and records `b`'s declaration.
#[lean_obj::lean_export("Lean.ScopedEnvExtension.Descr.noteScopeChange", erased = [0, 1, 2], red_arg(x3, x4, x5))]
pub fn note_scope_change(descr: Descr, s: State<Obj>, b: Obj) -> State<Obj> {
    note(&descr, s, &b)
}

/// `ScopedEntries.insert`: appends `b` to the entries of namespace `ns`.
#[lean_obj::lean_export("Lean.ScopedEnvExtension.ScopedEntries.insert", erased = [0], red_arg(x1, x2, x3))]
pub fn scoped_entries_insert(entries: ScopedEntries<Obj>, ns: Name, b: Obj) -> ScopedEntries<Obj> {
    // `ScopedEntries` is its map.
    let map = SMap::<Name, Obj>::from_obj(entries.into_obj());
    let bs = match map.find(&ns) {
        None => PersistentArray::<Obj>::empty().push(b),
        Some(bs) => PersistentArray::<Obj>::cast_ref(bs).clone().push(b),
    };
    ScopedEntries::mk(map.insert(ns, bs.into_obj()))
}

/// `stateStack.map f` (`f` applied from the top of the stack down).
fn map_states(
    states: List<State<Obj>>,
    f: impl FnMut(State<Obj>) -> State<Obj>,
) -> List<State<Obj>> {
    let v: Vec<State<Obj>> = states.iter().cloned().collect();
    drop(states);
    let mapped: Vec<State<Obj>> = v.into_iter().map(f).collect();
    mapped
        .into_iter()
        .rev()
        .fold(List::nil(), |tail, s| List::cons(s, tail))
}

/// `{ s with state := addEntry s.state b }` (a lazy imported `state` forced first: crate::env::lazy_import).
fn add_to_state(descr: &Descr, s: State<Obj>, b: &Obj) -> State<Obj> {
    let (s, state): (State<Obj>, Obj) = take_field(s, 0);
    let state = crate::env::lazy_import::force_scoped_of(descr.as_obj(), state);
    s.with_state(closure(descr.add_entry()).apply2(state, b.clone()))
}

/// `addEntryFn descr s e`: a global entry goes into every state of the stack, a scoped one into
/// the namespace's entries and the states where the namespace is active.
#[lean_obj::lean_export("Lean.ScopedEnvExtension.addEntryFn", erased = [0, 1, 2], red_arg(x3, x4, x5))]
pub fn add_entry_fn(descr: Descr, s: Stack, e: Entry<Obj>) -> Stack {
    let stack = s.state_stack().clone();
    let entries = s.scoped_entries().clone();
    let new_entries = s.new_entries().clone();
    drop(s);
    let to_olean = closure(descr.to_o_lean_entry());
    match e.view() {
        EntryView::Global { a0: b } => {
            let new_entries = List::cons(Entry::global(to_olean.apply1(b.clone())), new_entries);
            let stack = map_states(stack, |st| add_to_state(&descr, st, b));
            StateStack::mk(stack, entries, new_entries)
        }
        EntryView::Scoped { a0: ns, a1: b } => {
            let entries = scoped_entries_insert(entries, ns.clone(), b.clone());
            let new_entries = List::cons(
                Entry::scoped(ns.clone(), to_olean.apply1(b.clone())),
                new_entries,
            );
            let stack = map_states(stack, |st| {
                if st.active_scopes().contains(quick_cmp, ns) {
                    let st = add_to_state(&descr, st, b);
                    note(&descr, st, b)
                } else {
                    st
                }
            });
            StateStack::mk(stack, entries, new_entries)
        }
        _ => unreachable!(),
    }
}

/// `exportEntriesFn descr env s`: the new entries, oldest first, through `exportEntry?` into the
/// exported, server and private module data.
#[lean_obj::lean_export("Lean.ScopedEnvExtension.exportEntriesFn", erased = [0, 1, 2], red_arg(x3, x4, x5))]
pub fn export_entries_fn(
    descr: Descr,
    env: LeanEnvironment,
    s: Stack,
) -> OLeanEntries<LArray<Entry<Obj>>> {
    let mut parts: [LArray<Entry<Obj>>; 3] = [LArray::new(), LArray::new(), LArray::new()];
    let entries: Vec<&Entry<Obj>> = s.new_entries().iter().collect();
    let export = closure(descr.export_entry_q());
    for entry in entries.into_iter().rev() {
        let (ns, e) = match entry.view() {
            EntryView::Global { a0 } => (None, a0),
            EntryView::Scoped { a0, a1 } => (Some(a0), a1),
            _ => unreachable!(),
        };
        let r = OLeanEntries::<LOption<Obj>>::from_obj(
            export.apply2(env.clone().into_obj(), e.clone()),
        );
        for (part, opt) in parts
            .iter_mut()
            .zip([r.exported(), r.server(), r.private()])
        {
            if let Some(e) = opt.get() {
                let entry = match ns {
                    None => Entry::global(e.clone()),
                    Some(ns) => Entry::scoped(ns.clone(), e.clone()),
                };
                *part = std::mem::take(part).push(entry);
            }
        }
    }
    let [exported, server, private] = parts;
    OLeanEntries::mk(exported, server, private)
}

/// `ScopedEnvExtension.modifyScopes`: applies the stack operation `f` (local to the current
/// branch, unlogged); when it changes the state in effect and the extension tracks scopes, the
/// generation is bumped and, with `logWrites`, `changed_decls` are logged.
/// A scope operation as a recorded entry: its name and argument.
fn scope_op(name: &str, arg: Obj) -> Obj {
    Obj::new_ctor(0, [lean_obj::LString::new(name).into_obj(), arg], 0).finish()
}

fn modify_scopes(
    ext: Ext,
    mut env: LeanEnvironment,
    changed: bool,
    changed_decls: &[Name],
    op: Obj,
    f: impl Fn(Stack) -> Stack + 'static,
) -> LeanEnvironment {
    let record = changed && tracks_scopes(ext.descr());
    if record && ext.descr().log_writes() {
        for d in changed_decls {
            env = crate::env::environment::log_decl_change(env, d.clone());
        }
    }
    let f = Closure::from_fn_local(1, move |mut args| {
        let s = Stack::from_obj(args.pop().expect("one argument"));
        f(s).into_obj()
    });
    let pext = ext.ext().clone();
    drop(ext);
    // The scope operation `op` versions the write (its effect depends only on the state).
    crate::env::environment::record_op_write(
        lean_types::lean::environment::EnvExtension::<Obj>::cast_ref(
            pext.to_env_extension().as_obj(),
        ),
        &op,
    );
    crate::env::environment::persistent_modify_state(
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(pext)),
        env,
        f.into_obj(),
        &AsyncMode::local(),
        Name::anonymous(),
        record,
        lean_types::lean::environment::WriteLog::unlogged(),
    )
}

/// `ext.ext.getState (asyncMode := .local) env`: the extension's state stack as it is: a pure extension's lazy states stay lazy (spec 017 FR23),
/// the functions here forcing only the top state they change (`add_to_state`). Forcing every one
/// of them made the first `open` of a file compute every pure scoped extension's imported state
/// (72 ms on the command chain of Mathlib's Order/Filter/Basic; stock Lean computes them at
/// import), where `activateScoped` changes only the extensions with entries in the namespace.
fn local_state(ext: &Ext, env: &LeanEnvironment) -> Stack {
    ::lean_obj::retype(crate::env::environment::persistent_get_state(
        Inhabited::mk(::lean_obj::retype(default_stack())),
        ::lean_obj::retype_ref(ext.ext()),
        env.clone(),
        &AsyncMode::local(),
        Name::anonymous(),
        false,
    ))
}

/// The derived `Inhabited (StateStack α β σ)` value.
fn default_stack() -> Stack {
    StateStack::mk(List::nil(), ScopedEntries::mk(SMap::empty()), List::nil())
}

/// `ScopedEnvExtension.pushScope`: the new scope starts as a copy of the current state.
#[lean_obj::lean_export("Lean.ScopedEnvExtension.pushScope", erased = [0, 1, 2], red_arg(x3, x4))]
pub fn push_scope(ext: Ext, env: LeanEnvironment) -> LeanEnvironment {
    modify_scopes(
        ext,
        env,
        false,
        &[],
        scope_op("pushScope", Obj::boxed(0)),
        |s| {
            let (s, stack): (Stack, List<State<Obj>>) = take_field(s, 0);
            let stack = match stack.view() {
                ListView::Nil => stack,
                ListView::Cons { head, .. } => {
                    let top = head.clone().with_delimits_local(true);
                    let top = top
                        .with_scope_changed(false)
                        .with_scope_changed_decls(LArray::new());
                    List::cons(top, stack)
                }
            };
            s.with_state_stack(stack)
        },
    )
}

/// `ScopedEnvExtension.popScope`.
#[lean_obj::lean_export("Lean.ScopedEnvExtension.popScope", erased = [0, 1, 2], red_arg(x3, x4))]
pub fn pop_scope(ext: Ext, env: LeanEnvironment) -> LeanEnvironment {
    let s = local_state(&ext, &env);
    let ListView::Cons { head: top, tail } = s.state_stack().view() else {
        return env;
    };
    let ListView::Cons { .. } = tail.view() else {
        return env;
    };
    let (changed, decls): (bool, Vec<Name>) = (
        top.scope_changed(),
        top.scope_changed_decls()
            .iter()
            .cloned()
            .collect::<Vec<_>>(),
    );
    let rest = tail.clone();
    drop(s);
    modify_scopes(
        ext,
        env,
        changed,
        &decls,
        scope_op("popScope", Obj::boxed(0)),
        move |s| s.with_state_stack(rest.clone()),
    )
}

/// `ScopedEnvExtension.setDelimitsLocal ext env depth`: `delimitsLocal := false` on the top
/// `depth` states.
#[lean_obj::lean_export("Lean.ScopedEnvExtension.setDelimitsLocal", erased = [0, 1, 2], red_arg(x3, x4, x5))]
pub fn set_delimits_local(ext: Ext, env: LeanEnvironment, depth: Nat) -> LeanEnvironment {
    let op = scope_op("setDelimitsLocal", depth.clone().into_obj());
    let depth = depth.to_small().unwrap_or(usize::MAX);
    modify_scopes(ext, env, false, &[], op, move |s| {
        let (s, stack): (Stack, List<State<Obj>>) = take_field(s, 0);
        let mut n = 0;
        s.with_state_stack(map_states(stack, |st| {
            n += 1;
            if n <= depth {
                st.with_delimits_local(false)
            } else {
                st
            }
        }))
    })
}

/// `ScopedEnvExtension.writeLog ext b`.
fn write_log(ext: &Ext, b: &Obj) -> lean_types::lean::environment::WriteLog {
    let _ = (ext, b);

    lean_types::lean::environment::WriteLog::decl(match ext.descr().entry_decl_q().get() {
        Some(decl) => Name::from_obj(closure(decl).apply1(b.clone())),
        None => Name::anonymous(),
    })
}

/// The extension's own async mode (`ext.toEnvExtension.asyncMode`, `addEntry`'s default).
fn add_entry_core(ext: Ext, env: LeanEnvironment, entry: Entry<Obj>, b: &Obj) -> LeanEnvironment {
    let log = write_log(&ext, b);
    let _ = &log;
    let pext = ext.ext().clone();
    drop(ext);
    let mode = pext.to_env_extension().async_mode().clone();

    crate::env::environment::add_entry(
        ::lean_obj::retype(pext),
        env,
        ::lean_obj::retype(entry),
        &mode,
        Name::anonymous(),
        log,
    )
}

/// `ScopedEnvExtension.addEntry ext env b`: a global entry.
/// `addEntry` over any views of the extension's types (spec 016: callers hold typed views,
/// the export glue instantiates `Obj`; the same objects).
#[lean_obj::lean_export("Lean.ScopedEnvExtension.addEntry", erased = [0, 1, 2], red_arg(x3, x4, x5), types(x3 = "lean_types::lean::scoped_env_extension::ScopedEnvExtension<lean_obj::Obj, lean_obj::Obj, lean_obj::Obj>", x5 = "lean_obj::Obj"))]
pub fn add_entry<A: Value, B: Value, S: Value>(
    ext: ScopedEnvExtension<A, B, S>,
    env: LeanEnvironment,
    b: B,
) -> LeanEnvironment {
    add_entry_obj(lean_obj::retype(ext), env, b.into_obj())
}

pub fn add_entry_obj(ext: Ext, env: LeanEnvironment, b: Obj) -> LeanEnvironment {
    add_entry_core(ext, env, Entry::global(b.clone()), &b)
}

/// `ScopedEnvExtension.addScopedEntry ext env ns b`.
/// Over any views of the extension's types (spec 016).
#[lean_obj::lean_export("Lean.ScopedEnvExtension.addScopedEntry", erased = [0, 1, 2], red_arg(x3, x4, x5, x6), types(x3 = "lean_types::lean::scoped_env_extension::ScopedEnvExtension<lean_obj::Obj, lean_obj::Obj, lean_obj::Obj>", x6 = "lean_obj::Obj"))]
pub fn add_scoped_entry<A: Value, B: Value, S: Value>(
    ext: ScopedEnvExtension<A, B, S>,
    env: LeanEnvironment,
    ns: Name,
    b: B,
) -> LeanEnvironment {
    add_scoped_entry_obj(lean_obj::retype(ext), env, ns, b.into_obj())
}

pub fn add_scoped_entry_obj(ext: Ext, env: LeanEnvironment, ns: Name, b: Obj) -> LeanEnvironment {
    add_entry_core(ext, env, Entry::scoped(ns, b.clone()), &b)
}

/// `stateStackModify ext states b`: adds the local entry `b` to the top state, and to the states
/// below it down to the first that delimits local entries.
#[lean_obj::lean_export("Lean.stateStackModify", erased = [0, 1, 2], red_arg(x3, x4, x5))]
pub fn state_stack_modify(ext: Ext, states: List<State<Obj>>, b: Obj) -> List<State<Obj>> {
    stack_modify(ext.descr(), states, &b)
}

fn stack_modify(descr: &Descr, states: List<State<Obj>>, b: &Obj) -> List<State<Obj>> {
    let ListView::Cons { head, tail } = states.view() else {
        return states;
    };
    let (top, rest) = (head.clone(), tail.clone());
    drop(states);
    let top = note(descr, add_to_state(descr, top, b), b);
    let rest = if top.delimits_local() {
        rest
    } else {
        stack_modify(descr, rest, b)
    };
    List::cons(top, rest)
}

/// `ScopedEnvExtension.addLocalEntry ext env b`.
/// Over any views of the extension's types (spec 016).
#[lean_obj::lean_export("Lean.ScopedEnvExtension.addLocalEntry", erased = [0, 1, 2], red_arg(x3, x4, x5), types(x3 = "lean_types::lean::scoped_env_extension::ScopedEnvExtension<lean_obj::Obj, lean_obj::Obj, lean_obj::Obj>", x5 = "lean_obj::Obj"))]
pub fn add_local_entry<A: Value, B: Value, S: Value>(
    ext: ScopedEnvExtension<A, B, S>,
    env: LeanEnvironment,
    b: B,
) -> LeanEnvironment {
    add_local_entry_obj(lean_obj::retype(ext), env, b.into_obj())
}

pub fn add_local_entry_obj(ext: Ext, env: LeanEnvironment, b: Obj) -> LeanEnvironment {
    let log = write_log(&ext, &b);
    let descr = ext.descr().clone();
    let pext = ext.ext().clone();
    drop(ext);
    let f = Closure::from_fn_local(1, move |mut args| {
        let s = Stack::from_obj(args.pop().expect("one argument"));
        let (s, stack): (Stack, List<State<Obj>>) = take_field(s, 0);
        s.with_state_stack(stack_modify(&descr, stack, &b))
            .into_obj()
    });
    let _ = &log;
    // `PersistentEnvExtension.modifyState`'s defaults: `bumpGen := true`.
    crate::env::environment::persistent_modify_state(
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(pext)),
        env,
        f.into_obj(),
        &AsyncMode::local(),
        Name::anonymous(),
        true,
        log,
    )
}

/// `ScopedEnvExtension.addCore env ext b kind ns`.
#[lean_obj::lean_export("Lean.ScopedEnvExtension.addCore", erased = [0, 1, 2], boxed, red_arg(x3, x4, x5, x6, x7), red_arg_boxed, repr(x6 = u8))]
pub fn add_core(
    env: LeanEnvironment,
    ext: Ext,
    b: Obj,
    kind: AttributeKind,
    ns: Name,
) -> LeanEnvironment {
    match kind {
        AttributeKind::Global => add_entry(ext, env, b),
        AttributeKind::Local => add_local_entry(ext, env, b),
        AttributeKind::Scoped => add_scoped_entry(ext, env, ns, b),
    }
}

/// `ScopedEnvExtension.getState ext env asyncMode genRecorded`: the top state.
#[lean_obj::lean_export("Lean.ScopedEnvExtension.getState", erased = [0, 1, 2], boxed, red_arg(x3 borrowed, x4 borrowed, x5, x6 borrowed, x7), red_arg_boxed)]
pub fn get_state(
    inst: &Inhabited<Obj>,
    ext: &Ext,
    env: LeanEnvironment,
    mode: &AsyncMode,
    gen_recorded: bool,
) -> Obj {
    state_ref(inst, ext, &env, mode, gen_recorded)
}
/// `ScopedEnvExtension.getState` on a borrowed environment, the default stack built only on the
/// original's panic paths (see `environment::persistent_state_ref`).
pub(crate) fn state_ref(
    inst: &Inhabited<Obj>,
    ext: &Ext,
    env: &LeanEnvironment,
    mode: &AsyncMode,
    gen_recorded: bool,
) -> Obj {
    let pext = lean_types::lean::environment::PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(
        ext.ext().as_obj(),
    );
    let s = Stack::from_obj(crate::env::environment::persistent_state_ref(
        || default_stack().into_obj(),
        pext,
        env,
        mode,
        &Name::anonymous(),
        gen_recorded,
    ));
    match s.state_stack().view() {
        ListView::Cons { head, .. } => {
            let state = head.state().clone();
            let lazy = ext
                .ext()
                .to_env_extension()
                .idx()
                .to_u64()
                .is_some_and(|i| crate::env::lazy_import::scoped_may_be_lazy(i as usize));
            if lazy {
                crate::env::lazy_import::force_scoped(state)
            } else {
                state
            }
        }
        // `unreachable!`: Lean panics and returns the default.
        ListView::Nil => inst.default().clone(),
    }
}

/// `ScopedEnvExtension.activateScoped ext env ns`: opening `ns` adds its scoped entries to the
/// top state.
#[lean_obj::lean_export("Lean.ScopedEnvExtension.activateScoped", erased = [0, 1, 2], red_arg(x3, x4, x5))]
pub fn activate_scoped(ext: Ext, env: LeanEnvironment, ns: Name) -> LeanEnvironment {
    let ns_key = ns.clone().into_obj();
    let s = local_state(&ext, &env);
    let ListView::Cons { head: top, tail } = s.state_stack().view() else {
        return env;
    };
    if top.active_scopes().contains(quick_cmp, &ns) {
        return env;
    }
    let (top, stack) = (top.clone(), tail.clone());
    let bs = s
        .scoped_entries()
        .map()
        .find(&ns)
        .map(|bs| PersistentArray::<Obj>::cast_ref(bs).clone());
    drop(s);
    let (top, active): (
        State<Obj>,
        lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
    ) = take_field(top, 1);
    let active = active.insert(quick_cmp, ns);
    let descr = ext.descr().clone();
    let top = match &bs {
        Some(bs) => bs.foldl(
            top.with_active_scopes(active).with_delimits_local(true),
            |top, b| note(&descr, add_to_state(&descr, top, b), b),
        ),
        None => top.with_active_scopes(active),
    };
    let decls: Vec<Name> = match (&bs, descr.entry_decl_q().get()) {
        (Some(bs), Some(decl)) => bs.foldl(Vec::new(), |mut ds, b| {
            ds.push(Name::from_obj(closure(decl).apply1(b.clone())));
            ds
        }),
        _ => Vec::new(),
    };
    let op = scope_op("activateScoped", ns_key);
    modify_scopes(ext, env, bs.is_some(), &decls, op, move |s| {
        s.with_state_stack(List::cons(top.clone(), stack.clone()))
    })
}

/// `ScopedEnvExtension.modifyState ext env f`: `f` on the top state, which is then changed.
#[lean_obj::lean_export("Lean.ScopedEnvExtension.modifyState", erased = [0, 1, 2], red_arg(x3, x4, x5))]
pub fn modify_state(ext: Ext, env: LeanEnvironment, f: Obj) -> LeanEnvironment {
    let tracks = tracks_scopes(ext.descr());
    let pext = ext.ext().clone();
    drop(ext);
    let mode = pext.to_env_extension().async_mode().clone();
    let lazy = pext
        .to_env_extension()
        .idx()
        .to_u64()
        .is_some_and(|i| crate::env::lazy_import::scoped_may_be_lazy(i as usize));
    // `f` is a capture of the Lean closure (spec 003 FR13): an asynchronous extension's update
    // may run on the thread finishing the kernel check.
    let g = Closure::from_fn_with(vec![f], 1, move |caps, mut args| {
        let f = &caps[0];
        let s = Stack::from_obj(args.pop().expect("one argument"));
        let (s, stack): (Stack, List<State<Obj>>) = take_field(s, 0);
        let stack = match stack.view() {
            ListView::Cons { head, tail } => {
                let (top, rest) = (head.clone(), tail.clone());
                drop(stack);
                let _ = tracks;
                let (top, state): (State<Obj>, Obj) = take_field(top, 0);
                let state = if lazy {
                    crate::env::lazy_import::force_scoped(state)
                } else {
                    state
                };
                let top = top.with_state(closure(f).apply1(state));
                let top = {
                    let changed = tracks || top.scope_changed();
                    top.with_scope_changed(changed)
                };
                List::cons(top, rest)
            }
            ListView::Nil => stack,
        };
        s.with_state_stack(stack).into_obj()
    });
    // `PersistentEnvExtension.modifyState`'s defaults: the extension's async mode,
    // `bumpGen := true`, `log := .missing`.
    crate::env::environment::persistent_modify_state(
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(pext)),
        env,
        g.into_obj(),
        &mode,
        Name::anonymous(),
        true,
        lean_types::lean::environment::WriteLog::missing(),
    )
}

/// spec 017 FR23: `s`, a pure scoped extension's state stack, with every lazy `state` forced: what
/// Lean code reading the stack itself sees (through `PersistentEnvExtension.getState` or
/// `modifyState`, or `EnvExtension`'s, rather than ScopedEnvExtension's functions, which force the
/// top state themselves), the reference holding computed states there. A stack without a lazy
/// state is returned as it is.
pub fn force_lazy_states(s: Obj) -> Obj {
    let stack = Stack::from_obj(s);
    if !stack
        .state_stack()
        .iter()
        .any(|st| crate::env::lazy_import::is_lazy_scoped(st.state()))
    {
        return stack.into_obj();
    }
    let (stack, states): (Stack, List<State<Obj>>) = take_field(stack, 0);
    let forced: Vec<State<Obj>> = states
        .iter()
        .map(|st| {
            let st = st.clone();
            if crate::env::lazy_import::is_lazy_scoped(st.state()) {
                let (st, state): (State<Obj>, Obj) = take_field(st, 0);
                st.with_state(crate::env::lazy_import::force_scoped(state))
            } else {
                st
            }
        })
        .collect();
    stack.with_state_stack(List::from_vec(forced)).into_obj()
}

/// `addImportedGlobals mkInitial ofOLeanEntry addImportedEntry as`: the global entries of the
/// imported modules, given in module order, added one by one (each through `ofOLeanEntry` in
/// `ImportM`) to `mkInitial`'s state; `Descr.importGlobals`' default. A closure over this entry
/// is what descriptors hold ([`simple_scoped_env_ext_descr_mk`], [`scoped_env_ext_descr_mk`]), which a
/// compacted region can save.
#[lean_obj::lean_export("Lean.ScopedEnvExtension.addImportedGlobals", erased = [0, 1, 2], io, boxed, red_arg(x3, x4, x5, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn add_imported_globals(
    mk_initial: Obj,
    of_olean_entry: Obj,
    add_imported_entry: Obj,
    as_: &LArray<LArray<Entry<Obj>>>,
    ctx: &lean_types::lean::environment::Context,
) -> Result<Obj, ScopedIoError> {
    use lean_obj::closure::decode_est_out;
    let io = |r: Obj| decode_est_out(r).map_err(ScopedIoError::from_obj);
    let mut s = io(closure(&mk_initial).apply1(Obj::boxed(0)))?;
    for a in as_.iter() {
        for e in a.iter() {
            if let EntryView::Global { a0 } = e.view() {
                let b = io(closure(&of_olean_entry).apply4(
                    s.clone(),
                    a0.clone(),
                    ctx.clone().into_obj(),
                    Obj::boxed(0),
                ))?;
                s = closure(&add_imported_entry).apply2(s, b);
            }
        }
    }
    Ok(s)
}

/// `addImportedFn descr as`: the state `descr.importGlobals as` builds from the imported global
/// entries, the scoped ones collected by namespace (each through `ofOLeanEntry` on that state, in
/// `ImportM`), then `finalizeImport`; one state on the stack.
#[lean_obj::lean_export("Lean.ScopedEnvExtension.addImportedFn", erased = [0, 1, 2], io, boxed, red_arg(x3, x4, x5 borrowed, void), red_arg_boxed)]
pub fn add_imported_fn(
    descr: Descr,
    as_: LArray<LArray<Entry<Obj>>>,
    ctx: &lean_types::lean::environment::Context,
) -> Result<Stack, lean_types::init::system::io_error::Error> {
    let as_ = &as_;
    // spec 017 FR23: a pure extension's scoped entries now (a pass over the entries), its state
    // (every global entry added) on first use; scope operations copy states without reading it
    let lazy_mode = crate::env::lazy_import::mode();
    if lazy_mode != crate::env::lazy_import::Mode::Off
        && crate::env::lazy_import::descr_is_pure(descr.as_obj())
    {
        let mut scoped = ScopedEntries::<Obj>::mk(SMap::empty());
        for a in as_.iter() {
            for e in a.iter() {
                // the pure constructor's `ofOLeanEntry` returns its entry
                if let EntryView::Scoped { a0: ns, a1 } = e.view() {
                    scoped = scoped_entries_insert(scoped, ns.clone(), a1.clone());
                }
            }
        }
        let lazy = crate::env::lazy_import::lazy_scoped_state(
            descr.import_globals().clone(),
            ctx.clone().into_obj(),
            descr.finalize_import().clone(),
            as_.clone().into_obj(),
        );
        if lazy_mode == crate::env::lazy_import::Mode::Check {
            let eager = add_imported_eager(descr.clone(), as_, ctx)?;
            if let ListView::Cons { head, .. } = eager.state_stack().view() {
                let forced = crate::env::lazy_import::force_scoped(lazy.clone());
                if let Some(d) = crate::env::parallel_import::graph_diff(&forced, head.state()) {
                    eprintln!(
                        "slean: lazy-import-check: {}: the lazy scoped state differs ({d})",
                        crate::env::module_data::name_string(descr.name())
                    );
                }
            }
            if crate::env::parallel_import::graph_diff(
                scoped.as_obj(),
                eager.scoped_entries().as_obj(),
            )
            .is_some()
            {
                eprintln!(
                    "slean: lazy-import-check: {}: the scoped entries differ",
                    crate::env::module_data::name_string(descr.name())
                );
            }
        }
        let state = State::<Obj>::mk(
            lazy,
            lean_types::lean_std::data::tree_set::basic::TreeSet::empty(),
            true,
            false,
            LArray::new(),
        );
        return Ok(StateStack::mk(
            List::cons(state, List::nil()),
            scoped,
            List::nil(),
        ));
    }
    add_imported_eager(descr, as_, ctx)
}

/// [`add_imported_fn`] computing the state at once.
fn add_imported_eager(
    descr: Descr,
    as_: &LArray<LArray<Entry<Obj>>>,
    ctx: &lean_types::lean::environment::Context,
) -> Result<Stack, lean_types::init::system::io_error::Error> {
    use lean_obj::closure::decode_est_out;
    type IoError = lean_types::init::system::io_error::Error;
    let io = |r: Obj| decode_est_out(r).map_err(IoError::from_obj);
    // `let mut s ← descr.importGlobals as`
    let s = io(closure(descr.import_globals()).apply3(
        as_.clone().into_obj(),
        ctx.clone().into_obj(),
        Obj::boxed(0),
    ))?;
    let mut scoped = ScopedEntries::<Obj>::mk(SMap::empty());
    let of_olean = closure(descr.of_o_lean_entry());
    for a in as_.iter() {
        for e in a.iter() {
            if let EntryView::Scoped { a0: ns, a1 } = e.view() {
                let b = io(of_olean.apply4(
                    s.clone(),
                    a1.clone(),
                    ctx.clone().into_obj(),
                    Obj::boxed(0),
                ))?;
                scoped = scoped_entries_insert(scoped, ns.clone(), b);
            }
        }
    }
    let s = closure(descr.finalize_import()).apply1(s);
    let state = lean_types::lean::scoped_env_extension::State::mk(
        s,
        lean_types::lean_std::data::tree_set::basic::TreeSet::empty(),
        true,
        false,
        LArray::new(),
    );
    Ok(StateStack::mk(
        List::cons(state, List::nil()),
        scoped,
        List::nil(),
    ))
}

/// spec 011 FR31: the scoped extensions whose import may continue from a base's, besides the keyed
/// declarations attributes' (`keyed_decls_attribute::is_keyed`): `finalizeImport` is `id` (so the
/// base's state is the fold of its modules' entries), and `ofOLeanEntry` reads only the state and
/// the constants of its entry's module. The parser extension's import is most of the extensions'
/// finalization (51 of 73 ms on `import Lean`, every parser entry evaluated). The base's state
/// starts from the builtin tables of the process that saved its image, as a hit's states do.
const CONTINUED: [&str; 1] = ["Lean.Parser.parserExtension"];

/// spec 011 FR31: the import of the scoped extension `name` continued from `base`, the state stack
/// its import of a base's modules gave ([`add_imported_eager`]'s), over the later modules' entries
/// `as_`: their entries folded onto its state and scoped entries, as the cold import folds them
/// after the base's. `None` for an extension neither in [`CONTINUED`] nor a keyed declarations
/// attribute's, or a base that is not one import's stack.
pub fn add_imported_continued(
    name: &Name,
    base: &Obj,
    as_: &LArray<LArray<Entry<Obj>>>,
    ctx: &lean_types::lean::environment::Context,
) -> Option<Result<Obj, lean_types::init::system::io_error::Error>> {
    use lean_obj::closure::decode_est_out;
    type IoError = lean_types::init::system::io_error::Error;
    let n = crate::env::module_data::name_string(name);
    if !CONTINUED.contains(&n.as_str()) && !crate::env::keyed_decls_attribute::is_keyed(&n) {
        return None;
    }
    let exts = LArray::<Obj>::from_obj(
        lean_obj::monad::LeanRef::new(
            crate::lean_globals::lean::scoped_env_extension::SCOPED_ENV_EXTENSIONS_REF
                .get()
                .clone(),
        )
        .expect("scopedEnvExtensionsRef: an IO.Ref")
        .get(),
    );
    let descr = exts
        .iter()
        .map(|e| Ext::cast_ref(e).descr().clone())
        .find(|d| lean_types::externs::init::prelude::name_beq(d.name(), name))?;
    let base = Stack::cast_ref(base);
    let ListView::Cons { head, tail } = base.state_stack().view() else {
        return None;
    };
    if !matches!(tail.view(), ListView::Nil) {
        return None;
    }
    let io = |r: Obj| decode_est_out(r).map_err(IoError::from_obj);
    let mut s = head.state().clone();
    // v4.37's parser extension state holds the alias table its `mkInitial` reads after the
    // imported modules' initializers, which the imported parsers take (lazily compiled with it):
    // the later modules' initializers may have registered aliases since the base's state was made
    // (tests/pkg/lazy_parser: `bangTok`, registered by an `initialize` of a module a worker's
    // earlier import made, was missing for a later module's parser).
    if n == "Lean.Parser.parserExtension" {
        s = crate::parser::safe::extension::with_current_aliases(s);
    }
    let mut scoped = base.scoped_entries().clone();
    let of_olean = closure(descr.of_o_lean_entry());
    let r = (|| -> Result<Obj, IoError> {
        // The later modules' global entries first (the default `importGlobals`: each through
        // `ofOLeanEntry` and `addImportedEntry`), then their scoped entries on that state, as
        // `addImportedFn` orders them.
        for a in as_.iter() {
            for e in a.iter() {
                if let EntryView::Global { a0 } = e.view() {
                    let b = io(of_olean.apply4(
                        s.clone(),
                        a0.clone(),
                        ctx.clone().into_obj(),
                        Obj::boxed(0),
                    ))?;
                    s = closure(descr.add_imported_entry()).apply2(s.clone(), b);
                }
            }
        }
        for a in as_.iter() {
            for e in a.iter() {
                if let EntryView::Scoped { a0: ns, a1 } = e.view() {
                    let b = io(of_olean.apply4(
                        s.clone(),
                        a1.clone(),
                        ctx.clone().into_obj(),
                        Obj::boxed(0),
                    ))?;
                    scoped = scoped_entries_insert(scoped.clone(), ns.clone(), b);
                }
            }
        }
        let s = closure(descr.finalize_import()).apply1(s.clone());
        let state = lean_types::lean::scoped_env_extension::State::mk(
            s,
            lean_types::lean_std::data::tree_set::basic::TreeSet::empty(),
            true,
            false,
            LArray::new(),
        );
        Ok(Stack::mk(List::cons(state, List::nil()), scoped.clone(), List::nil()).into_obj())
    })();
    Some(r)
}

// ----- Registration: `ScopedEnvExtension.mkInitial`, `registerScopedEnvExtensionUnsafe` -----

type ScopedIoError = lean_types::init::system::io_error::Error;

static NO_SCOPE_CHANGED_DECLS: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| LArray::<Name>::new().into_obj());

/// `ScopedEnvExtension.mkInitial descr`: one scope holding the descriptor's initial state.
#[lean_obj::lean_export("Lean.ScopedEnvExtension.mkInitial", erased = [0, 1, 2], io, boxed, red_arg(x3, void), red_arg_boxed)]
pub fn mk_initial(descr: Descr) -> Result<Stack, ScopedIoError> {
    use lean_types::lean::scoped_env_extension::{ScopedEntries, StateStackApi};
    let st = lean_obj::closure::decode_est_out(
        Closure::cast_ref(descr.mk_initial()).apply1(Obj::boxed(0)),
    )
    .map_err(ScopedIoError::from_obj)?;
    let scope = lean_types::lean::scoped_env_extension::State::mk(
        st,
        lean_types::lean_std::data::tree_set::basic::TreeSet::empty(),
        true,
        false,
        LArray::from_obj(NO_SCOPE_CHANGED_DECLS.get().clone()),
    );
    Ok(Stack::mk(
        List::cons(scope, List::nil()),
        ScopedEntries::from_obj(SMap::<Name, PersistentArray<Obj>>::empty().into_obj()),
        List::nil(),
    ))
}

static RSEU_NO_ENTRIES: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| LArray::<Obj>::new().into_obj());

/// `registerScopedEnvExtensionUnsafe`'s `exportEntriesFn` (`_lam_0`): `fun _ => #[]`.
#[lean_obj::lean_export("Lean.registerScopedEnvExtensionUnsafe._redArg._lam_0", boxed)]
pub fn rseu_no_entries_lam(_s: &Obj) -> Obj {
    RSEU_NO_ENTRIES.get().clone()
}

static RSEU_STATS_PREFIX: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    Format::text(lean_obj::LString::new("number of local entries: ")).into_obj()
});

/// `registerScopedEnvExtensionUnsafe`'s `statsFn` (`_lam_1`): `format "number of local entries: "
/// ++ format s.newEntries.length`.
#[lean_obj::lean_export("Lean.registerScopedEnvExtensionUnsafe._redArg._lam_1", boxed)]
pub fn rseu_stats_lam(s: &Obj) -> Obj {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    use lean_types::lean::scoped_env_extension::StateStackApi;
    let n = Nat::from_u64(Stack::cast_ref(s).new_entries().iter().count() as u64);
    let text = Format::text(slean_init::core_data::init::data::repr::nat_repr_fast(n));
    Format::append(Format::from_obj(RSEU_STATS_PREFIX.get().clone()), text).into_obj()
}

lean_obj::import! {
    pap fn scoped_mk_initial_pap(a: Obj, b: Obj, c: Obj, descr: Obj) -> Closure =
        "l_Lean_ScopedEnvExtension_mkInitial___boxed" / 5;
    pap fn scoped_add_imported_fn_pap(a: Obj, b: Obj, c: Obj, descr: Obj) -> Closure =
        "l_Lean_ScopedEnvExtension_addImportedFn___boxed" / 7;
    pap fn scoped_add_entry_fn_pap(a: Obj, b: Obj, c: Obj, descr: Obj) -> Closure =
        "l_Lean_ScopedEnvExtension_addEntryFn" / 6;
    pap fn scoped_export_entries_fn_pap(a: Obj, b: Obj, c: Obj, descr: Obj) -> Closure =
        "l_Lean_ScopedEnvExtension_exportEntriesFn" / 6;
    pap fn rseu_no_entries_lam_pap() -> Closure =
        "l_Lean_registerScopedEnvExtensionUnsafe___redArg___lam__0___boxed" / 1;
    pap fn rseu_stats_lam_pap() -> Closure =
        "l_Lean_registerScopedEnvExtensionUnsafe___redArg___lam__1___boxed" / 1;
}

/// `registerScopedEnvExtensionUnsafe descr`: a persistent extension of the scoped state stack,
/// registered in `scopedEnvExtensionsRef` (a `logWrites` extension without `entryDecl?` is
/// an IO error).
#[lean_obj::lean_export("Lean.registerScopedEnvExtensionUnsafe", erased = [0, 1, 2], io, boxed, red_arg(x3, void), red_arg_boxed)]
pub fn register_scoped_env_extension_unsafe(descr: Descr) -> Result<Ext, ScopedIoError> {
    use lean_types::lean::environment::{
        PersistentEnvExtensionDescr, PersistentEnvExtensionDescrApi,
    };

    if descr.log_writes() && descr.entry_decl_q().get().is_none() {
        use lean_types::init::system::io_error::ErrorApi as _;
        let n = slean_init::core_data::init::data::to_string::name::name_to_string(
            descr.name().clone(),
            true,
        );
        return Err(ScopedIoError::user_error(lean_obj::LString::new(&format!(
            "scoped environment extension `{}` with `logWrites` must set `entryDecl?`",
            n.as_str()
        ))));
    }

    let d = || descr.clone().into_obj();
    let b = || Obj::boxed(0);
    let (track_gen, log_writes) = (descr.track_gen(), descr.log_writes());
    let core = lean_types::lean::environment::PersistentEnvExtensionDescrCore::<Obj, Obj, Obj>::mk(
        descr.name().clone(),
        scoped_mk_initial_pap(b(), b(), b(), d()).into_obj(),
        scoped_add_imported_fn_pap(b(), b(), b(), d()).into_obj(),
        scoped_add_entry_fn_pap(b(), b(), b(), d()).into_obj(),
        scoped_export_entries_fn_pap(b(), b(), b(), d()).into_obj(),
        rseu_stats_lam_pap().into_obj(),
        AsyncMode::from_obj(Obj::boxed(2)),
        LOption::none(),
        track_gen,
        log_writes,
    );
    let pd = PersistentEnvExtensionDescr::<Obj, Obj, Obj>::mk(
        core,
        rseu_no_entries_lam_pap().into_obj(),
    );
    let ext = crate::env::environment::register_persistent_env_extension_unsafe(
        &Inhabited::mk(Obj::boxed(0)),
        pd,
    )?;
    let r = Ext::mk(descr, lean_obj::Lean::from_obj(ext.into_obj()));
    let exts_ref = lean_obj::monad::LeanRef::new(
        crate::lean_globals::lean::scoped_env_extension::SCOPED_ENV_EXTENSIONS_REF
            .get()
            .clone(),
    )
    .expect("scopedEnvExtensionsRef: an IO.Ref");
    let exts = LArray::<Obj>::from_obj(exts_ref.get());
    // spec 011 FR30: registered again under its name, it keeps its place
    let again = exts.iter().position(|e| {
        use lean_types::lean::scoped_env_extension::{
            ScopedEnvExtensionApi as _, ScopedEnvExtensionDescrApi as _,
        };
        lean_types::externs::init::prelude::name_beq(
            Ext::cast_ref(e).descr().name(),
            r.descr().name(),
        )
    });
    exts_ref.set(
        match again {
            Some(i) => exts.set(i, r.clone().into_obj()),
            None => exts.push(r.clone().into_obj()),
        }
        .into_obj(),
    );
    Ok(r)
}

// ----- `registerSimpleScopedEnvExtension` -----

/// `registerSimpleScopedEnvExtension`'s `toOLeanEntry` (`_lam_0`): `id`.
#[lean_obj::lean_export("Lean.registerSimpleScopedEnvExtension._redArg._lam_0", boxed)]
pub fn rsse_id_lam(x: &Obj) -> Obj {
    x.clone()
}

/// `registerSimpleScopedEnvExtension`'s `ofOLeanEntry` (`_lam_1`, an `ImportM` action returning
/// its `EST.Out` cell): `fun _ a => return a`.
#[lean_obj::lean_export("Lean.registerSimpleScopedEnvExtension._redArg._lam_1", world, boxed)]
pub fn rsse_of_olean_entry_lam(_s: &Obj, a: Obj, _ctx: &Obj) -> Obj {
    lean_obj::closure::est_out(Ok(a))
}

/// `registerSimpleScopedEnvExtension`'s `mkInitial` (`_lam_2`, given the initial state; an `IO`
/// action returning its `EST.Out` cell): `return descr.initial`.
#[lean_obj::lean_export("Lean.registerSimpleScopedEnvExtension._redArg._lam_2", world, boxed)]
pub fn rsse_mk_initial_lam(initial: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(initial))
}

lean_obj::import! {
    pap fn rsse_id_lam_pap() -> Closure =
        "l_Lean_registerSimpleScopedEnvExtension___redArg___lam__0___boxed" / 1;
    pap fn rsse_of_olean_entry_lam_pap() -> Closure =
        "l_Lean_registerSimpleScopedEnvExtension___redArg___lam__1___boxed" / 4;
    pap fn rsse_mk_initial_lam_pap(initial: Obj) -> Closure =
        "l_Lean_registerSimpleScopedEnvExtension___redArg___lam__2___boxed" / 2;
}

/// `registerSimpleScopedEnvExtension descr`: a scoped extension whose entries are their own
/// `.olean` entries.
#[lean_obj::lean_export("Lean.registerSimpleScopedEnvExtension", erased = [0, 1], io, boxed, red_arg(x2, void), red_arg_boxed)]
pub fn register_simple_scoped_env_extension(
    descr: lean_types::lean::scoped_env_extension::SimpleScopedEnvExtensionDescr<Obj, Obj>,
) -> Result<Obj, ScopedIoError> {
    use lean_types::lean::scoped_env_extension::SimpleScopedEnvExtensionDescrApi;
    let (track_gen, log_writes, entry_decl_q) = (
        descr.track_gen(),
        descr.log_writes(),
        descr.entry_decl_q().clone(),
    );
    let d = {
        // v4.37 passes the descriptor's own `addImportedEntry` and `importGlobals` (defaults:
        // `addEntry`, and `addImportedGlobals (pure initial) (fun _ a => pure a) addImportedEntry`).
        use lean_types::lean::scoped_env_extension::{
            ScopedEnvExtensionDescr, ScopedEnvExtensionDescrApi as _,
        };
        ScopedEnvExtensionDescr::<Obj, Obj, Obj>::mk(
            descr.name().clone(),
            rsse_mk_initial_lam_pap(descr.initial().clone()).into_obj(),
            rsse_of_olean_entry_lam_pap().into_obj(),
            rsse_id_lam_pap().into_obj(),
            descr.add_entry().clone(),
            descr.add_imported_entry().clone(),
            descr.finalize_import().clone(),
            descr.export_entry_q().clone(),
            track_gen,
            log_writes,
            entry_decl_q,
            descr.import_globals().clone(),
        )
    };
    let ext = register_scoped_env_extension_unsafe(d)?;
    // Pure by construction (`ofOLeanEntry` returns its entry, `mkInitial` the initial state):
    // Parallel import may compute its imported state on a worker, lazy import on
    // first use; its exported entries are its `newEntries` only (`exportEntriesFn`).
    {
        use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
        use lean_types::lean::scoped_env_extension::ScopedEnvExtensionApi;
        let idx = ext.ext().to_env_extension().idx().to_u64();
        crate::env::parallel_import::note_pure(idx);
        crate::env::lazy_import::note_pure(idx);
        crate::env::lazy_import::note_export_local(idx);
        crate::env::lazy_import::note_pure_scoped(idx, ext.descr().as_obj());
    }
    Ok(ext.into_obj())
}

/// `registerSimpleScopedEnvExtensionWithSummaries descr build addImported`: a simple scoped
/// extension whose imported global entries are added through per-module summaries rather than one
/// by one. When a module is exported, `build env globals` summarizes the global entries it exports
/// at each olean level, if any, kept by a separate persistent extension named
/// `descr.name ++ moduleSummary`. On import, `addImported descr.initial mods` adds the global entries
/// of all imported modules, given in module order, each with its entries and its summary (`none`
/// for a module without global entries).
#[lean_obj::lean_export("Lean.registerSimpleScopedEnvExtensionWithSummaries", erased = [0, 1, 2], io, boxed, red_arg(x3, x4, x5, void), red_arg_boxed)]
pub fn register_simple_scoped_env_extension_with_summaries(
    descr: lean_types::lean::scoped_env_extension::SimpleScopedEnvExtensionDescr<Obj, Obj>,
    build: Obj,
    add_imported: Obj,
) -> Result<Obj, ScopedIoError> {
    use lean_types::lean::scoped_env_extension::SimpleScopedEnvExtensionDescrApi as _;
    // Every closure is built as v4.37's compiled `_redArg` builds it: a closure over one of its
    // lambdas (exported below), so that a compacted region (an `--incr-save` or
    // `--incr-header-save` snapshot, an import image) can save it by symbol. A Rust closure's
    // boxed state is an external object, which the compactor refuses, and both the descriptor and
    // the summary extension are reachable from the environment.
    // `descr.name ++ `moduleSummary`: `Name.append`, before the macro scopes of a hygienic name.
    let summary_name = slean_init::core_data::init::prelude::name_append(
        descr.name().clone(),
        Name::str(Name::anonymous(), LString::new("moduleSummary")),
    );
    let import_globals = with_summaries_import_globals_pap(
        summary_name.clone().into_obj(),
        add_imported,
        descr.initial().clone(),
    );
    let ext = Ext::from_obj(register_simple_scoped_env_extension(
        descr.with_import_globals(import_globals.into_obj()),
    )?);
    // The summary extension: its exported entries summarize the scoped extension's global ones.
    let core = lean_types::lean::environment::PersistentEnvExtensionDescrCore::<Obj, Obj, Obj>::mk(
        summary_name,
        // `mkInitial := pure ()`
        with_summaries_mk_initial_pap(Obj::boxed(0)).into_obj(),
        // `addImportedFn := fun _ => pure ()`
        with_summaries_add_imported_fn_pap(Obj::boxed(0)).into_obj(),
        // `addEntryFn := fun s _ => s`
        with_summaries_add_entry_fn_pap().into_obj(),
        // `exportEntriesFnEx`, over the extension, `getState`'s default and `build`
        with_summaries_export_entries_ex_pap(
            ext.clone().into_obj(),
            default_stack().into_obj(),
            build,
        )
        .into_obj(),
        // `statsFn`'s default, `fun _ => .nil`
        with_summaries_stats_fn_pap().into_obj(),
        AsyncMode::main_only(),
        LOption::none(),
        false,
        false,
    );
    let descr = lean_types::lean::environment::PersistentEnvExtensionDescr::<Obj, Obj, Obj>::mk(
        core,
        // `exportEntriesFn`'s default when `exportEntriesFnEx` is given: `fun _ => #[]`
        with_summaries_export_entries_fn_pap().into_obj(),
    );
    // `σ := Unit`, whose `Inhabited` value is `()`.
    crate::env::environment::register_persistent_env_extension_unsafe(
        &Inhabited::mk(Obj::boxed(0)),
        descr,
    )?;
    Ok(ext.into_obj())
}

lean_obj::import! {
    pap fn with_summaries_import_globals_pap(summary_name: Obj, add_imported: Obj, initial: Obj) -> Closure =
        "l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3___boxed" / 6;
    pap fn with_summaries_export_entries_ex_pap(ext: Obj, stack_default: Obj, build: Obj) -> Closure =
        "l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__5" / 5;
    pap fn with_summaries_mk_initial_pap(unit: Obj) -> Closure =
        "l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__6___boxed" / 2;
    pap fn with_summaries_add_imported_fn_pap(unit: Obj) -> Closure =
        "l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__7___boxed" / 4;
    pap fn with_summaries_add_entry_fn_pap() -> Closure =
        "l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__0" / 2;
    pap fn with_summaries_stats_fn_pap() -> Closure =
        "l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__1" / 1;
    pap fn with_summaries_export_entries_fn_pap() -> Closure =
        "l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__2" / 1;
}

/// `registerSimpleScopedEnvExtensionWithSummaries`' `importGlobals` (`_redArg._lam_3`): the
/// summary extension looked up by name in `persistentEnvExtensionsRef` (referencing it would
/// create a cycle through its export function, which the compactor cannot save), then
/// `addImported descr.initial` of each module's entries with its summary (its exported entries'
/// first, `none` without one).
#[lean_obj::lean_export(
    "Lean.registerSimpleScopedEnvExtensionWithSummaries._redArg._lam_3",
    world,
    boxed
)]
pub fn with_summaries_import_globals(
    summary_name: Name,
    add_imported: Obj,
    initial: Obj,
    as_: LArray<Obj>,
    ctx: &lean_types::lean::environment::Context,
) -> Obj {
    use lean_obj::closure::est_out;
    use lean_types::lean::environment::{ContextApi as _, PersistentEnvExtensionApi as _};
    let exts =
        LArray::<lean_types::lean::environment::PersistentEnvExtension<Obj, Obj, Obj>>::from_obj(
            lean_obj::monad::LeanRef::new(
                crate::lean_globals::lean::environment::PERSISTENT_ENV_EXTENSIONS_REF
                    .get()
                    .clone(),
            )
            .expect("persistentEnvExtensionsRef: an IO.Ref")
            .get(),
        );
    let Some(summary_ext) = exts
        .iter()
        .find(|e| lean_types::externs::init::prelude::name_beq(e.name(), &summary_name))
        .cloned()
    else {
        let msg = format!(
            "summary extension '{}' is not registered",
            crate::data::panic::name_str(&summary_name)
        );
        return est_out(Err(ScopedIoError::user_error(LString::new(&msg)).into_obj()));
    };
    let env = ctx.env();
    let mods: Vec<Obj> = as_
        .iter()
        .enumerate()
        .map(|(i, a)| {
            let summary = crate::env::environment::get_module_entries(
                Inhabited::mk(Obj::boxed(0)),
                &summary_ext,
                env,
                &Nat::small(i),
                lean_types::lean::environment::OLeanLevel::Exported,
            )
            .get(0)
            .cloned();
            lean_types::Prod::<LOption<Obj>, Obj>::new(LOption::from_option(summary), a.clone())
                .into_obj()
        })
        .collect();
    // `addImported`'s `EST.Out`, as the compiled lambda returns it
    closure(&add_imported).apply4(
        initial,
        LArray::from_vec(mods).into_obj(),
        ctx.clone().into_obj(),
        Obj::boxed(0),
    )
}

/// The summary extension's `exportEntriesFnEx` (`_redArg._lam_5`): the scoped extension's
/// exported entries at each level, their global ones summarized by `build` (`#[build env
/// globals]`, or `#[]` without any).
#[lean_obj::lean_export("Lean.registerSimpleScopedEnvExtensionWithSummaries._redArg._lam_5")]
pub fn with_summaries_export_entries_ex(
    ext: Obj,
    stack_default: Obj,
    build: Obj,
    env: LeanEnvironment,
    _level: Obj,
) -> Obj {
    use lean_types::lean::environment::{
        EnvExtensionApi as _, OLeanEntriesApi as _, PersistentEnvExtensionApi as _,
    };
    let ext = Ext::from_obj(ext);
    let pext = lean_types::lean::environment::PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(
        ext.ext().as_obj(),
    );
    let stack = Stack::from_obj(crate::env::environment::persistent_state_ref(
        || stack_default.clone(),
        pext,
        &env,
        pext.to_env_extension().async_mode(),
        &Name::anonymous(),
        false,
    ));
    let es = export_entries_fn(ext.descr().clone(), env.clone(), stack);
    // `summarize` (`_lam_4`)
    let summarize = |es: &LArray<Entry<Obj>>| -> LArray<Obj> {
        let globals: Vec<Obj> = es
            .iter()
            .filter_map(|e| match e.view() {
                EntryView::Global { a0 } => Some(a0.clone()),
                _ => None,
            })
            .collect();
        if globals.is_empty() {
            LArray::new()
        } else {
            LArray::from_vec(vec![
                closure(&build)
                    .apply2(env.clone().into_obj(), LArray::from_vec(globals).into_obj()),
            ])
        }
    };
    OLeanEntries::<LArray<Obj>>::mk(
        summarize(es.exported()),
        summarize(es.server()),
        summarize(es.r#private()),
    )
    .into_obj()
}

/// The summary extension's `mkInitial := pure ()` (`_redArg._lam_6`, over `()`).
#[lean_obj::lean_export(
    "Lean.registerSimpleScopedEnvExtensionWithSummaries._redArg._lam_6",
    world,
    boxed
)]
pub fn with_summaries_mk_initial(unit: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(unit))
}

/// The summary extension's `addImportedFn := fun _ => pure ()` (`_redArg._lam_7`, over `()`).
#[lean_obj::lean_export(
    "Lean.registerSimpleScopedEnvExtensionWithSummaries._redArg._lam_7",
    world,
    boxed
)]
pub fn with_summaries_add_imported_fn(unit: Obj, _as: &Obj, _ctx: &Obj) -> Obj {
    lean_obj::closure::est_out(Ok(unit))
}

/// The summary extension's `addEntryFn := fun s _ => s` (`_redArg._lam_0`).
#[lean_obj::lean_export("Lean.registerSimpleScopedEnvExtensionWithSummaries._redArg._lam_0")]
pub fn with_summaries_add_entry_fn(s: Obj, _e: Obj) -> Obj {
    s
}

/// The summary extension's `statsFn`, its default `fun _ => .nil` (`_redArg._lam_1`).
#[lean_obj::lean_export("Lean.registerSimpleScopedEnvExtensionWithSummaries._redArg._lam_1")]
pub fn with_summaries_stats_fn(_s: Obj) -> lean_types::init::data::format::basic::Format {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    Format::nil()
}

/// The summary extension's `exportEntriesFn`, `fun _ => #[]` when `exportEntriesFnEx` is given
/// (`_redArg._lam_2`).
#[lean_obj::lean_export("Lean.registerSimpleScopedEnvExtensionWithSummaries._redArg._lam_2")]
pub fn with_summaries_export_entries_fn(_env: Obj) -> LArray<Obj> {
    LArray::new()
}

// ----- `Descr`'s hand-written `Inhabited` instance (Lean source: src/Lean/ScopedEnvExtension.lean),
// every closure a pap of its exported lambda (or of the compiled `instInhabitedEIO`/`id`) -----

lean_obj::import! {
    pap fn ied_eio_default_pap(e1: Obj, e2: Obj, inst: Obj) -> Closure =
        "l_instInhabitedEIO___aux__1___boxed" / 4;
    pap fn ied_id_pap(e: Obj) -> Closure = "l_id___boxed" / 2;
    pap fn ied_lam_0_pap() -> Closure =
        "l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__0___boxed" / 4;
    pap fn ied_lam_1_pap(d: Obj) -> Closure =
        "l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__1___boxed" / 2;
    pap fn ied_lam_2_pap() -> Closure =
        "l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__2___boxed" / 2;
    pap fn ied_lam_3_pap() -> Closure =
        "l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__3___boxed" / 2;
}

/// The `EST.Out` of `throw default` (`IO.Error`'s default: a user error).
fn inhabited_default_throw() -> Obj {
    lean_obj::closure::est_out(Err(slean_init::system::init::system::io_error::user_error(
        lean_obj::LString::new("(`Inhabited.default` for `IO.Error`)"),
    )
    .into_obj()))
}

/// `instInhabitedDescr`'s `ofOLeanEntry` (`_lam_0`, an `ImportM` action): `throw default`.
#[lean_obj::lean_export(
    "Lean.ScopedEnvExtension.instInhabitedDescr._redArg._lam_0",
    world,
    boxed
)]
pub fn ied_lam_0(_s: &Obj, _e: &Obj, _ctx: &Obj) -> Obj {
    inhabited_default_throw()
}
/// Its `toOLeanEntry` (`_lam_1`, the entry's default fixed): `fun _ => default`.
#[lean_obj::lean_export("Lean.ScopedEnvExtension.instInhabitedDescr._redArg._lam_1", boxed)]
pub fn ied_lam_1(d: &Obj, _e: &Obj) -> Obj {
    d.clone()
}
/// Its `addEntry` (`_lam_2`): `fun s _ => s`.
#[lean_obj::lean_export("Lean.ScopedEnvExtension.instInhabitedDescr._redArg._lam_2", boxed)]
pub fn ied_lam_2(s: &Obj, _e: &Obj) -> Obj {
    s.clone()
}
/// Its `exportEntry?` (`_lam_3`): every level gets the entry.
#[lean_obj::lean_export("Lean.ScopedEnvExtension.instInhabitedDescr._redArg._lam_3", boxed)]
pub fn ied_lam_3(_env: &Obj, e: Obj) -> Obj {
    use lean_types::lean::environment::OLeanEntriesApi;
    let some = LOption::<Obj>::some(e).into_obj();
    OLeanEntries::<Obj>::mk(some.clone(), some.clone(), some).into_obj()
}
/// `ScopedEnvExtension.instInhabitedDescr` (given the entry's default, `Inhabited α`): the default
/// name, initial state and imported entry, `addEntry := fun s _ => s`, and the fields' defaults.
pub fn inst_inhabited_descr(d: Obj) -> Descr {
    let err = slean_init::lean_globals::init::system::io_error::INST_INHABITED_ERROR
        .get()
        .clone();
    crate::env::scoped_env_extension::scoped_env_ext_descr_mk::<Obj, Obj, Obj>(
        Name::anonymous(),
        ied_eio_default_pap(Obj::boxed(0), Obj::boxed(0), err.into_obj()).into_obj(),
        ied_lam_0_pap().into_obj(),
        ied_lam_1_pap(d).into_obj(),
        ied_lam_2_pap().into_obj(),
        ied_id_pap(Obj::boxed(0)).into_obj(),
        ied_lam_3_pap().into_obj(),
        false,
        false,
        LOption::none(),
    )
}
/// `ScopedEnvExtension.instInhabitedDescr` as exported (`Inhabited (Descr α β σ)`, given
/// `Inhabited α`).
#[lean_obj::lean_export("Lean.ScopedEnvExtension.instInhabitedDescr", erased = [0, 1, 2], red_arg(x3))]
pub fn inst_inhabited_descr_inst(d: Inhabited<Obj>) -> Inhabited<Descr> {
    Inhabited::from_obj(inst_inhabited_descr(d.into_obj()).into_obj())
}

/// `ScopedEnvExtension.add ext b kind` (src/Lean/ScopedEnvExtension.lean; runtime's, from elab-do):
/// `modifyEnv (ext.addCore · b kind (← getCurrNamespace))` (`MonadResolveName m`: its
/// `getCurrNamespace` first; `MonadEnv m`: its `modifyEnv` second).
#[lean_obj::lean_export("Lean.ScopedEnvExtension.add", erased = [0, 1, 2, 3], boxed, red_arg(x4, x5, x6, x7, x8, x9), red_arg_boxed, repr(x9 = u8))]
pub fn add(
    monad: lean_types::init::prelude::Monad<Obj>,
    resolve: lean_types::lean::resolve_name::MonadResolveName<Obj>,
    menv: lean_types::lean::environment::MonadEnv<Obj>,
    ext: Ext,
    b: Obj,
    kind: AttributeKind,
) -> Obj {
    let d = crate::data::monad::Dict::new(&monad);
    let get_ns = resolve
        .as_obj()
        .ctor()
        .expect("a MonadResolveName instance")
        .field(0)
        .clone();
    let caps = vec![
        menv.into_obj(),
        ext.into_obj(),
        b,
        Obj::boxed(kind as usize),
    ];
    d.bind_with(get_ns, caps, |c, ns| {
        use lean_types::lean::environment::MonadEnvApi as _;
        let menv = lean_types::lean::environment::MonadEnv::<Obj>::cast_ref(&c[0]);
        let f = Closure::from_fn_with(
            vec![c[1].clone(), c[2].clone(), c[3].clone(), ns],
            1,
            |c, a| {
                let kind = match c[2].unbox() {
                    Some(0) => AttributeKind::Global,
                    Some(1) => AttributeKind::Local,
                    _ => AttributeKind::Scoped,
                };
                add_core(
                    LeanEnvironment::from_obj(a[0].clone()),
                    Ext::from_obj(c[0].clone()),
                    c[1].clone(),
                    kind,
                    Name::from_obj(c[3].clone()),
                )
                .into_obj()
            },
        );
        Closure::cast_ref(menv.modify_env()).apply1(f.into_obj())
    })
}

/// `pushScope`/`popScope`/`setDelimitsLocal`/`activateScoped`'s loop (src/Lean/ScopedEnvExtension.lean):
/// `for ext in (← scopedEnvExtensionsRef.get) do modifyEnv (op ext ·)`, the reference read through
/// `MonadLiftT (ST IO.RealWorld) m` and `op` chosen by `tag` (0 `pushScope`, 1 `popScope`,
/// 2 `setDelimitsLocal arg`, 3 `activateScoped arg`).
fn for_each_scoped_ext(
    monad: lean_types::init::prelude::Monad<Obj>,
    menv: lean_types::lean::environment::MonadEnv<Obj>,
    lift: Obj,
    tag: usize,
    arg: Obj,
) -> Obj {
    fn step(_: &crate::data::monad::Dict, c: &[Obj], _: Obj, ext: &Obj) -> Obj {
        use lean_types::lean::environment::MonadEnvApi as _;
        let menv = lean_types::lean::environment::MonadEnv::<Obj>::cast_ref(&c[0]);
        let caps = vec![ext.clone(), c[1].clone(), c[2].clone()];
        let f = Closure::from_fn_with(caps, 1, |c, a| {
            let ext = Ext::from_obj(c[0].clone());
            let env = LeanEnvironment::from_obj(a[0].clone());
            match c[1].unbox() {
                Some(0) => push_scope(ext, env),
                Some(1) => pop_scope(ext, env),
                Some(2) => set_delimits_local(ext, env, Nat::from_obj(c[2].clone())),
                _ => activate_scoped(ext, env, Name::from_obj(c[2].clone())),
            }
            .into_obj()
        });
        Closure::cast_ref(menv.modify_env()).apply1(f.into_obj())
    }
    let d = crate::data::monad::Dict::new(&monad);
    // `scopedEnvExtensionsRef.get`: an `ST IO.RealWorld` action (its value returned directly)
    let get = Closure::from_fn_with(Vec::new(), 1, |_, _| {
        lean_obj::monad::LeanRef::new(
            crate::lean_globals::lean::scoped_env_extension::SCOPED_ENV_EXTENSIONS_REF
                .get()
                .clone(),
        )
        .expect("scopedEnvExtensionsRef: an IO.Ref")
        .get()
    });
    let lifted = Closure::cast_ref(&lift).apply2(Obj::boxed(0), get.into_obj());
    let caps = vec![d.inst(), menv.into_obj(), Obj::boxed(tag), arg];
    d.bind_with(lifted, caps, |c, exts| {
        crate::data::monad::Dict::of(&c[0]).fold_with(
            LArray::<Obj>::from_obj(exts),
            0,
            Obj::boxed(0),
            c[1..].to_vec(),
            step,
        )
    })
}

/// `pushScope`: every scoped extension's `pushScope` on the environment.
#[lean_obj::lean_export("Lean.pushScope", erased = [0], red_arg(x1, x2, x3))]
pub fn push_scope_m(
    monad: lean_types::init::prelude::Monad<Obj>,
    menv: lean_types::lean::environment::MonadEnv<Obj>,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
) -> Obj {
    for_each_scoped_ext(monad, menv, lift.into_obj(), 0, Obj::boxed(0))
}

/// `popScope`: every scoped extension's `popScope` on the environment.
#[lean_obj::lean_export("Lean.popScope", erased = [0], red_arg(x1, x2, x3))]
pub fn pop_scope_m(
    monad: lean_types::init::prelude::Monad<Obj>,
    menv: lean_types::lean::environment::MonadEnv<Obj>,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
) -> Obj {
    for_each_scoped_ext(monad, menv, lift.into_obj(), 1, Obj::boxed(0))
}

/// `setDelimitsLocal depth`: every scoped extension's `setDelimitsLocal · depth`.
#[lean_obj::lean_export("Lean.setDelimitsLocal", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn set_delimits_local_m(
    monad: lean_types::init::prelude::Monad<Obj>,
    menv: lean_types::lean::environment::MonadEnv<Obj>,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    depth: Nat,
) -> Obj {
    for_each_scoped_ext(monad, menv, lift.into_obj(), 2, depth.into_obj())
}

/// `activateScoped namespaceName`: every scoped extension's `activateScoped · namespaceName`.
#[lean_obj::lean_export("Lean.activateScoped", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn activate_scoped_m(
    monad: lean_types::init::prelude::Monad<Obj>,
    menv: lean_types::lean::environment::MonadEnv<Obj>,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    ns: Name,
) -> Obj {
    for_each_scoped_ext(monad, menv, lift.into_obj(), 3, ns.into_obj())
}

/// `builtin_initialize scopedEnvExtensionsRef : IO.Ref (Array (ScopedEnvExtension …)) ← IO.mkRef
/// #[]` (src/Lean/ScopedEnvExtension.lean:164): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.ScopedEnvExtension.0.Lean.initFn._@.Lean.ScopedEnvExtension.3284267871._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_scoped_env_extensions_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    Ok(lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(
        lean_obj::LArray::<lean_obj::Obj>::new().into_obj(),
    )
    .as_obj()
    .clone())
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "scoped_env_extension/derived.rs"]
pub mod derived;

/// `{ … : SimpleScopedEnvExtension.Descr }` with its default `importGlobals`, `addImportedGlobals
/// (pure initial) (fun _ a => pure a) addImportedEntry` (src/Lean/ScopedEnvExtension.lean), built as
/// compiled Lean builds it ([`default_import_globals`]).
#[allow(clippy::too_many_arguments)]
pub fn simple_scoped_env_ext_descr_mk<T0: Value, T1: Value>(
    name: Name,
    add_entry: Obj,
    initial: T1,
    finalize_import: Obj,
    export_entry_q: Obj,
    track_gen: bool,
    log_writes: bool,
    entry_decl_q: lean_types::Option<Obj>,
) -> lean_types::lean::scoped_env_extension::SimpleScopedEnvExtensionDescr<T0, T1> {
    use lean_types::lean::scoped_env_extension::{
        SimpleScopedEnvExtensionDescr, SimpleScopedEnvExtensionDescrApi as _,
    };
    let add_imported_entry = add_entry.clone();
    let import_globals = default_import_globals(
        simple_mk_initial_pap(initial.clone().into_obj()).into_obj(),
        simple_of_olean_entry_pap().into_obj(),
        add_imported_entry.clone(),
    );
    SimpleScopedEnvExtensionDescr::mk(
        name,
        add_entry,
        add_imported_entry,
        initial,
        finalize_import,
        export_entry_q,
        track_gen,
        log_writes,
        entry_decl_q,
        import_globals,
    )
}

/// `{ … : ScopedEnvExtension.Descr }` with its default `importGlobals`, `addImportedGlobals
/// mkInitial ofOLeanEntry addImportedEntry` ([`default_import_globals`]).
#[allow(clippy::too_many_arguments)]
pub fn scoped_env_ext_descr_mk<T0: Value, T1: Value, T2: Value>(
    name: Name,
    mk_initial: Obj,
    of_o_lean_entry: Obj,
    to_o_lean_entry: Obj,
    add_entry: Obj,
    finalize_import: Obj,
    export_entry_q: Obj,
    track_gen: bool,
    log_writes: bool,
    entry_decl_q: lean_types::Option<Obj>,
) -> lean_types::lean::scoped_env_extension::ScopedEnvExtensionDescr<T0, T1, T2> {
    use lean_types::lean::scoped_env_extension::{
        ScopedEnvExtensionDescr, ScopedEnvExtensionDescrApi as _,
    };
    let add_imported_entry = add_entry.clone();
    let import_globals = default_import_globals(
        mk_initial.clone(),
        of_o_lean_entry.clone(),
        add_imported_entry.clone(),
    );
    ScopedEnvExtensionDescr::mk(
        name,
        mk_initial,
        of_o_lean_entry,
        to_o_lean_entry,
        add_entry,
        add_imported_entry,
        finalize_import,
        export_entry_q,
        track_gen,
        log_writes,
        entry_decl_q,
        import_globals,
    )
}

lean_obj::import! {
    /// `pure initial : IO σ`, the `mkInitial` of `registerSimpleScopedEnvExtension` (its `_lam_2`).
    pap fn simple_mk_initial_pap(initial: Obj) -> Closure =
        "l_Lean_registerSimpleScopedEnvExtension___redArg___lam__2___boxed" / 2;
    /// `fun _ a => pure a : σ → α → ImportM α`, the `ofOLeanEntry` of
    /// `registerSimpleScopedEnvExtension` (its `_lam_1`).
    pap fn simple_of_olean_entry_pap() -> Closure =
        "l_Lean_registerSimpleScopedEnvExtension___redArg___lam__1___boxed" / 4;
    pap fn add_imported_globals_pap(
        sigma: Obj,
        alpha: Obj,
        beta: Obj,
        mk_initial: Obj,
        of_o_lean_entry: Obj,
        add_imported_entry: Obj,
    ) -> Closure = "l_Lean_ScopedEnvExtension_addImportedGlobals___boxed" / 9;
}

/// A descriptor's default `importGlobals`, `addImportedGlobals mkInitial ofOLeanEntry
/// addImportedEntry` (src/Lean/ScopedEnvExtension.lean), built as compiled Lean builds it: the
/// compiled `addImportedGlobals` applied to its three erased types and those three fields. A
/// closure over compiled code is what a compacted region (an `--incr-save` snapshot, an import
/// image) can hold, where a Rust closure's boxed state is an external object it refuses: the
/// descriptor lives in the environment's extensions, which every snapshot reaches.
fn default_import_globals(mk_initial: Obj, of_o_lean_entry: Obj, add_imported_entry: Obj) -> Obj {
    add_imported_globals_pap(
        Obj::boxed(0),
        Obj::boxed(0),
        Obj::boxed(0),
        mk_initial,
        of_o_lean_entry,
        add_imported_entry,
    )
    .into_obj()
}
