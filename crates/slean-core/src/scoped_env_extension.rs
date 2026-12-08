//! Lean/ScopedEnvExtension.lean
//!
//! Scoped environment extensions: a persistent environment extension whose state is a stack of
//! scopes (one per `section`/`namespace`), with entries that are global, scoped to a namespace
//! (active once the namespace is opened) or local to the current scope. Written from the Lean
//! source over lean-abi's views (PORT-DESIGN.md; the week-2 pilot of an extension-table module).
//!
//! The parts the skeleton generator will emit are hand-written here, in the sections marked
//! "ABI": the compiled symbols of every required declaration form (`_redArg`, `___boxed`), the
//! calls into compiled Lean of other modules, and the closures handed to Lean.

#![allow(non_snake_case, clippy::missing_safety_doc)]

use lean_abi::init::data::format::basic::Format;
use lean_abi::init::prelude::Name;
use lean_abi::init::system::io_error::Error as IOError;
use lean_abi::lean::environment::{
    AsyncMode, OLeanEntries, PersistentEnvExtension, PersistentEnvExtensionDescr,
    PersistentEnvExtensionDescrCore, WriteLog,
};
use lean_abi::lean::scoped_env_extension as v;
use lean_abi::lean_std::data::tree_set::basic::TreeSet;
use lean_abi::{Array, Closure, Handle, List, Obj, Option as LOption, Str};
use slean_rt::lean::*;

use crate::data::{persistent_array, smap};
use slean_leanobj::statics::{ObjOnce, StaticClosure};

pub const MODULE: &str = "Lean.ScopedEnvExtension";

type O = *mut lean_object;
type Descr = v::ScopedEnvExtensionDescr<Obj, Obj, Obj>;
type Entry = v::Entry<Obj>;
type State = v::State<Obj>;
type StateStack = v::StateStack<Obj, Obj, Obj>;
type ScopedEntries = v::ScopedEntries<Obj>;
type Ext = v::ScopedEnvExtension<Obj, Obj, Obj>;
type PExt = PersistentEnvExtension<Entry, Entry, StateStack>;
type SimpleDescr = v::SimpleScopedEnvExtensionDescr<Obj, Obj>;

// ---------------------------------------------------------------------------------------------
// Helpers over Lean's objects (the generator's runtime will provide these)
// ---------------------------------------------------------------------------------------------

/// `o` as a view of another type (the same object).
fn cast<T: Handle>(o: impl Handle) -> T {
    unsafe { T::from_raw(o.into_raw()) }
}

/// A new reference to a borrowed view, as another type.
fn share<T: Handle>(o: &impl Handle) -> T {
    unsafe {
        lean_inc(o.as_raw());
        T::from_raw(o.as_raw())
    }
}

/// `f a`, `f` borrowed, `a` consumed.
fn app1(f: &Closure, a: impl Handle) -> Obj {
    unsafe {
        lean_inc(f.as_raw());
        Obj::from_raw(lean_apply_1(f.as_raw(), a.into_raw()))
    }
}

/// `f a b`, `f` borrowed.
fn app2(f: &Closure, a: impl Handle, b: impl Handle) -> Obj {
    unsafe {
        lean_inc(f.as_raw());
        Obj::from_raw(lean_apply_2(f.as_raw(), a.into_raw(), b.into_raw()))
    }
}

/// A closure of `f` (a function of object parameters only) with `fixed` arguments.
fn closure<const N: usize>(f: *const (), arity: u32, fixed: [Obj; N]) -> Closure {
    unsafe {
        let c = lean_alloc_closure(f as *mut _, arity, N as u32);
        for (i, a) in fixed.into_iter().enumerate() {
            lean_closure_set(c, i as u32, a.into_raw());
        }
        Closure::from_raw(c)
    }
}

/// Runs the `IO α` action `act` (borrowed): its value, or the error result.
fn run_io(act: &Obj) -> Result<Obj, O> {
    unsafe {
        lean_inc(act.as_raw());
        let r = lean_apply_1(act.as_raw(), lean_box(0));
        io_value(r)
    }
}

/// An IO result's value (consumed), or the result itself when it is an error.
fn io_value(r: O) -> Result<Obj, O> {
    unsafe {
        if lean_io_result_is_error(r) {
            return Err(r);
        }
        let v = lean_io_result_get_value(r);
        lean_inc(v);
        lean_dec(r);
        Ok(Obj::from_raw(v))
    }
}

fn io_ok(v: impl Handle) -> O {
    unsafe { lean_io_result_mk_ok(v.into_raw()) }
}

fn io_error(e: IOError) -> O {
    unsafe { lean_io_result_mk_error(e.into_raw()) }
}

fn anonymous() -> Name {
    cast(Obj::boxed(0))
}

/// `{}` : `NameSet` (a `Std.TreeSet`: an empty tree, `Impl.leaf`).
fn empty_name_set() -> TreeSet<Name> {
    cast(Obj::boxed(1))
}

/// `s.contains n` on a `NameSet` (borrowed).
fn name_set_contains(s: &TreeSet<Name>, n: &Name) -> bool {
    unsafe { crate::std_data::tree_map::contains(crate::name::quick_cmp, s.as_raw(), n.as_raw()) }
}

/// `s.insert n` on a `NameSet` (owned); `n` is not in `s`.
fn name_set_insert(s: TreeSet<Name>, n: Name) -> TreeSet<Name> {
    unsafe {
        cast(Obj::from_raw(crate::std_data::tree_map::insert(
            crate::name::quick_cmp,
            n.into_raw(),
            lean_box(0),
            s.into_raw(),
        )))
    }
}

/// The `SMap Name (PArray β)` operations of `ScopedEntries` (its `PersistentHashMap`
/// specialization's empty node is this module's own).
static EMPTY_ENTRIES: slean_leanobj::statics::ObjOnce = slean_leanobj::statics::ObjOnce::new();
static SMAP_OPS: smap::SMapOps = smap::SMapOps {
    key: &slean_leanobj::containers::NAME,
    shape: crate::data::persistent_hash_map::REUSE,
    empty: &EMPTY_ENTRIES,
};

// Closed terms, persistent like the compiled code's (allocations count as heartbeats).
static EMPTY_ARRAY: ObjOnce = ObjOnce::new();
static EMPTY_SCOPED_ENTRIES: ObjOnce = ObjOnce::new();
static EMPTY_PARRAY: ObjOnce = ObjOnce::new();
static DEFAULT_STATE_STACK: ObjOnce = ObjOnce::new();
static PUSH_SCOPE_LAM: StaticClosure = StaticClosure::new(push_scope_lam as *const _, 1);

/// A closed term (persistent: owning it costs nothing).
fn closed<T: Handle>(c: &'static ObjOnce, init: unsafe extern "C-unwind" fn() -> O) -> T {
    unsafe { T::from_raw(c.get(init)) }
}

/// `#[]`
fn empty_array<T: Handle>() -> Array<T> {
    unsafe extern "C-unwind" fn init() -> O {
        unsafe { lean_mk_empty_array() }
    }
    closed(&EMPTY_ARRAY, init)
}

/// `{}` : `PersistentArray α`
fn empty_parray() -> O {
    unsafe extern "C-unwind" fn init() -> O {
        unsafe { persistent_array::empty() }
    }
    EMPTY_PARRAY.get(init)
}

/// `{}` : `ScopedEntries β` (`map := {}`: an empty `SMap` in stage 1).
fn empty_scoped_entries() -> ScopedEntries {
    unsafe extern "C-unwind" fn init() -> O {
        unsafe { smap::from_hash_map(crate::std_data::hash_map::empty(), true) }
    }
    closed(&EMPTY_SCOPED_ENTRIES, init)
}

/// A new `State` with `state := s` and the other fields' defaults.
fn initial_state(s: Obj) -> State {
    State::mk(s, empty_name_set(), true, false, empty_array())
}

/// `[x]`.
fn singleton<T: Handle>(x: T) -> List<T> {
    List::cons(x, List::nil())
}

/// The elements of a list (borrowed), in order.
fn list_items<T: Handle>(l: &List<T>) -> Vec<&T> {
    l.iter().collect()
}

// ---------------------------------------------------------------------------------------------
// ABI: calls into compiled Lean (other modules)
// ---------------------------------------------------------------------------------------------

unsafe extern "C" {
    // Lean.Environment
    fn l_Lean_PersistentEnvExtension_addEntry___redArg(
        ext: O,
        env: O,
        b: O,
        async_mode: O,
        async_decl: O,
        log: O,
    ) -> O;
    fn l_Lean_PersistentEnvExtension_getState___redArg(
        inst: O,
        ext: O,
        env: O,
        async_mode: O,
        async_decl: O,
        gen_recorded: u8,
    ) -> O;
    fn l_Lean_PersistentEnvExtension_modifyState___redArg(
        ext: O,
        env: O,
        f: O,
        async_mode: O,
        async_decl: O,
        bump_gen: u8,
        log: O,
    ) -> O;
    fn l_Lean_registerPersistentEnvExtensionUnsafe___redArg(descr: O) -> O;
    fn l_Lean_Environment_logDeclChange(env: O, decl: O) -> O;
    fn l_Lean_instInhabitedPersistentEnvExtension___redArg() -> O;
    // Init
    fn l_Lean_Name_toString(n: O, escape: u8) -> O;
    fn l_mkPanicMessageWithDecl(module: O, decl: O, line: O, col: O, msg: O) -> O;
    fn l_panic___redArg(inst: O, msg: O) -> O;
    fn l_ST_Prim_Ref_get___boxed(sigma: O, alpha: O, r: O, world: O) -> O;
}

/// `ext.ext.getState (asyncMode := asyncMode) (genRecorded := genRecorded) env` (`ext`,
/// `asyncMode` borrowed).
fn pext_get_state(ext: &PExt, env: Obj, async_mode: &AsyncMode, gen_recorded: bool) -> StateStack {
    unsafe {
        cast(Obj::from_raw(
            l_Lean_PersistentEnvExtension_getState___redArg(
                default_state_stack().into_raw(),
                ext.as_raw(),
                env.into_raw(),
                async_mode.as_raw(),
                lean_box(0),
                gen_recorded as u8,
            ),
        ))
    }
}

/// `ext.ext.modifyState (asyncMode := asyncMode) (bumpGen := bumpGen) (log := log) env f`.
fn pext_modify_state(
    ext: &PExt,
    env: Obj,
    f: Closure,
    async_mode: &AsyncMode,
    bump_gen: bool,
    log: WriteLog,
) -> Obj {
    unsafe {
        Obj::from_raw(l_Lean_PersistentEnvExtension_modifyState___redArg(
            share::<Obj>(ext).into_raw(),
            env.into_raw(),
            f.into_raw(),
            async_mode.as_raw(),
            lean_box(0),
            bump_gen as u8,
            log.into_raw(),
        ))
    }
}

/// `ext.ext.addEntry (log := log) env e` (default `asyncMode`, the extension's own).
fn pext_add_entry(ext: &PExt, env: Obj, e: Entry, log: WriteLog) -> Obj {
    unsafe {
        Obj::from_raw(l_Lean_PersistentEnvExtension_addEntry___redArg(
            share::<Obj>(ext).into_raw(),
            env.into_raw(),
            e.into_raw(),
            ext.to_env_extension().async_mode().as_raw(),
            lean_box(0),
            log.into_raw(),
        ))
    }
}

// ---------------------------------------------------------------------------------------------
// The module (Lean/ScopedEnvExtension.lean, in its order)
// ---------------------------------------------------------------------------------------------

/// `Descr.tracksScopes`
pub fn tracks_scopes(descr: &Descr) -> bool {
    descr.track_gen() || descr.log_writes()
}

/// `Descr.noteScopeChange`
pub fn note_scope_change(descr: Descr, s: State, b: Obj) -> State {
    if !tracks_scopes(&descr) {
        return s;
    }
    let decls: Array<Name> = s.scope_changed_decls().clone();
    let decls = match descr.entry_decl_q().get() {
        Some(decl) => decls.push(cast(app1(decl, b))),
        None => decls,
    };
    s.with_scope_changed(true).with_scope_changed_decls(decls)
}

/// `instInhabitedDescr` (`[Inhabited α]`): `name := default`, the defaults of the function
/// types (`IO`'s default throws `default : IO.Error`), `addEntry := fun s _ => s`.
pub fn inst_inhabited_descr(inst_alpha: Obj) -> Descr {
    Descr::mk(
        anonymous(),
        cast(closure(default_io_lam as *const (), 1, [])),
        closure(default_import_lam as *const (), 4, []),
        closure(const_lam as *const (), 2, [inst_alpha]),
        closure(first_lam as *const (), 2, []),
        closure(id_lam as *const (), 1, []),
        closure(uniform_some_lam as *const (), 2, []),
        false,
        false,
        LOption::none(),
    )
}

/// `mkInitial`: `IO (StateStack α β σ)`.
pub fn mk_initial(descr: Descr) -> O {
    match run_io(descr.mk_initial()) {
        Err(e) => e,
        Ok(s) => io_ok(StateStack::mk(
            singleton(initial_state(s)),
            empty_scoped_entries(),
            List::nil(),
        )),
    }
}

/// `ScopedEntries.insert`
pub fn scoped_entries_insert(scoped_entries: ScopedEntries, ns: Name, b: Obj) -> ScopedEntries {
    unsafe {
        let m = scoped_entries.into_raw();
        let bs = smap::find(&SMAP_OPS, m, ns.as_raw()).unwrap_or_else(empty_parray);
        let bs = persistent_array::push(bs, b.into_raw());
        cast(Obj::from_raw(smap::insert(&SMAP_OPS, m, ns.into_raw(), bs)))
    }
}

/// `descr.ofOLeanEntry s a` in `ImportM` (the context borrowed).
fn of_olean_entry(descr: &Descr, s: Obj, a: Obj, ctx: &Obj) -> Result<Obj, O> {
    unsafe {
        let f = descr.of_o_lean_entry();
        lean_inc(f.as_raw());
        lean_inc(ctx.as_raw());
        io_value(lean_apply_4(
            f.as_raw(),
            s.into_raw(),
            a.into_raw(),
            ctx.as_raw(),
            lean_box(0),
        ))
    }
}

/// `addImportedFn`: `ImportM (StateStack α β σ)` (`as` and the context borrowed).
pub fn add_imported_fn(descr: Descr, as_: &Array<Array<Entry>>, ctx: &Obj) -> O {
    let mut s = match run_io(descr.mk_initial()) {
        Ok(s) => s,
        Err(e) => return e,
    };
    let mut scoped_entries = empty_scoped_entries();
    for a in as_.iter() {
        for e in a.iter() {
            match e.view() {
                v::EntryView::Global { a0 } => {
                    let b = match of_olean_entry(&descr, s.clone(), a0.clone(), ctx) {
                        Ok(b) => b,
                        Err(e) => return e,
                    };
                    s = app2(descr.add_entry(), s, b);
                }
                v::EntryView::Scoped { a0: ns, a1 } => {
                    let b = match of_olean_entry(&descr, s.clone(), a1.clone(), ctx) {
                        Ok(b) => b,
                        Err(e) => return e,
                    };
                    scoped_entries = scoped_entries_insert(scoped_entries, ns.clone(), b);
                }
                v::EntryView::_Phantom(_) => unreachable!(),
            }
        }
    }
    s = app1(descr.finalize_import(), s);
    io_ok(StateStack::mk(
        singleton(initial_state(s)),
        scoped_entries,
        List::nil(),
    ))
}

/// `addEntryFn`
pub fn add_entry_fn(descr: Descr, s: StateStack, e: Entry) -> StateStack {
    let stack: List<State> = s.state_stack().clone();
    let scoped_entries: ScopedEntries = s.scoped_entries().clone();
    let new_entries: List<Entry> = s.new_entries().clone();
    drop(s);
    match e.view() {
        v::EntryView::Global { a0: b } => {
            let new_entries = List::cons(
                Entry::global(app1(descr.to_o_lean_entry(), b.clone())),
                new_entries,
            );
            let stack = List::from_vec(
                list_items(&stack)
                    .into_iter()
                    .map(|st| {
                        st.clone().with_state(app2(
                            descr.add_entry(),
                            st.state().clone(),
                            b.clone(),
                        ))
                    })
                    .collect(),
            );
            StateStack::mk(stack, scoped_entries, new_entries)
        }
        v::EntryView::Scoped { a0: ns, a1: b } => {
            let scoped_entries = scoped_entries_insert(scoped_entries, ns.clone(), b.clone());
            let new_entries = List::cons(
                Entry::scoped(ns.clone(), app1(descr.to_o_lean_entry(), b.clone())),
                new_entries,
            );
            let stack = List::from_vec(
                list_items(&stack)
                    .into_iter()
                    .map(|st| {
                        if name_set_contains(st.active_scopes(), ns) {
                            let st = st.clone().with_state(app2(
                                descr.add_entry(),
                                st.state().clone(),
                                b.clone(),
                            ));
                            note_scope_change(descr.clone(), st, b.clone())
                        } else {
                            st.clone()
                        }
                    })
                    .collect(),
            );
            StateStack::mk(stack, scoped_entries, new_entries)
        }
        v::EntryView::_Phantom(_) => unreachable!(),
    }
}

/// `exportEntriesFn`: the new entries, oldest first, at each level `exportEntry?` keeps them.
pub fn export_entries_fn(descr: Descr, env: Obj, s: StateStack) -> OLeanEntries<Array<Entry>> {
    let (mut exported, mut server, mut private) = (Vec::new(), Vec::new(), Vec::new());
    let entries = list_items(s.new_entries());
    for entry in entries.into_iter().rev() {
        let (ns, e) = match entry.view() {
            v::EntryView::Global { a0 } => (None, a0),
            v::EntryView::Scoped { a0, a1 } => (Some(a0), a1),
            v::EntryView::_Phantom(_) => unreachable!(),
        };
        let r: OLeanEntries<LOption<Obj>> =
            cast(app2(descr.export_entry_q(), env.clone(), e.clone()));
        let mk = |x: &Obj| match ns {
            None => Entry::global(x.clone()),
            Some(ns) => Entry::scoped(ns.clone(), x.clone()),
        };
        if let Some(x) = r.exported().get() {
            exported.push(mk(x));
        }
        if let Some(x) = r.server().get() {
            server.push(mk(x));
        }
        if let Some(x) = r.private().get() {
            private.push(mk(x));
        }
    }
    OLeanEntries::mk(
        Array::from_vec(exported),
        Array::from_vec(server),
        Array::from_vec(private),
    )
}

/// `scopedEnvExtensionsRef` (`builtin_initialize`, set by this module's initializer).
#[unsafe(no_mangle)]
pub static mut l_Lean_scopedEnvExtensionsRef: O = std::ptr::null_mut();

/// `registerScopedEnvExtensionUnsafe`: `IO (ScopedEnvExtension α β σ)`.
pub fn register_scoped_env_extension_unsafe(descr: Descr) -> O {
    if descr.log_writes() && descr.entry_decl_q().get().is_none() {
        let name: Str =
            unsafe { Str::from_raw(l_Lean_Name_toString(descr.name().clone().into_raw(), 1)) };
        let msg = format!(
            "scoped environment extension `{}` with `logWrites` must set `entryDecl?`",
            name.as_str()
        );
        return io_error(IOError::user_error(Str::new(&msg)));
    }
    let d: Obj = descr.clone().0;
    let core = PersistentEnvExtensionDescrCore::<Entry, Entry, StateStack>::mk(
        descr.name().clone(),
        cast(closure(
            l_Lean_ScopedEnvExtension_mkInitial___redArg___boxed as *const (),
            2,
            [d.clone()],
        )),
        closure(
            l_Lean_ScopedEnvExtension_addImportedFn___redArg___boxed as *const (),
            4,
            [d.clone()],
        ),
        closure(
            l_Lean_ScopedEnvExtension_addEntryFn___redArg as *const (),
            3,
            [d.clone()],
        ),
        closure(
            l_Lean_ScopedEnvExtension_exportEntriesFn___redArg as *const (),
            3,
            [d],
        ),
        closure(stats_lam as *const (), 1, []),
        AsyncMode::main_only(),
        LOption::none(),
        descr.track_gen(),
        descr.log_writes(),
    );
    // `exportEntriesFn`'s default when `exportEntriesFnEx` is given: `fun _ => #[]`.
    let pdescr =
        PersistentEnvExtensionDescr::mk(core, closure(empty_array_lam as *const (), 1, []));
    let ext: PExt = match io_value(unsafe {
        l_Lean_registerPersistentEnvExtensionUnsafe___redArg(pdescr.into_raw())
    }) {
        Ok(e) => cast(e),
        Err(e) => return e,
    };
    let ext = Ext::mk(descr, ext);
    unsafe {
        let r = l_Lean_scopedEnvExtensionsRef;
        let exts = lean_st_ref_take(r);
        lean_st_ref_put(r, lean_array_push(exts, share::<Obj>(&ext).into_raw()));
    }
    io_ok(ext)
}

/// `ScopedEnvExtension.modifyScopes` (private): applies the scope-stack operation `f`,
/// recording it like a content change when `changed` and the extension tracks scopes.
fn modify_scopes(
    ext: &Ext,
    env: Obj,
    changed: bool,
    f: Closure,
    changed_decls: Array<Name>,
) -> Obj {
    let record = changed && tracks_scopes(ext.descr());
    let mut env = env;
    if record && ext.descr().log_writes() {
        for d in changed_decls.iter() {
            env = unsafe {
                Obj::from_raw(l_Lean_Environment_logDeclChange(
                    env.into_raw(),
                    d.clone().into_raw(),
                ))
            };
        }
    }
    pext_modify_state(
        ext.ext(),
        env,
        f,
        &AsyncMode::local(),
        record,
        WriteLog::unlogged(),
    )
}

/// `ScopedEnvExtension.pushScope`
pub fn push_scope(ext: Ext, env: Obj) -> Obj {
    modify_scopes(
        &ext,
        env,
        false,
        unsafe { Closure::from_raw(PUSH_SCOPE_LAM.get()) },
        empty_array(),
    )
}

/// `ScopedEnvExtension.popScope`
pub fn pop_scope(ext: Ext, env: Obj) -> Obj {
    let s = pext_get_state(ext.ext(), env.clone(), &AsyncMode::local(), false);
    let Some((top, rest)) = s.state_stack().view() else {
        return env;
    };
    if rest.is_nil() {
        return env;
    }
    let f = closure(set_stack_lam as *const (), 2, [rest.clone().0]);
    modify_scopes(
        &ext,
        env,
        top.scope_changed(),
        f,
        top.scope_changed_decls().clone(),
    )
}

/// `ScopedEnvExtension.setDelimitsLocal`
pub fn set_delimits_local(ext: Ext, env: Obj, depth: Obj) -> Obj {
    modify_scopes(
        &ext,
        env,
        false,
        closure(set_delimits_lam as *const (), 2, [depth]),
        empty_array(),
    )
}

/// `ScopedEnvExtension.setDelimitsLocal.go`: `delimitsLocal := false` on the top `n` states.
fn set_delimits_local_go(n: usize, stack: &List<State>) -> List<State> {
    match stack.view() {
        Some((st, rest)) if n > 0 => List::cons(
            st.clone().with_delimits_local(false),
            set_delimits_local_go(n - 1, rest),
        ),
        _ => stack.clone(),
    }
}

/// `ScopedEnvExtension.writeLog` (private): `.decl` of the entry's declaration.
fn write_log(ext: &Ext, b: Obj) -> WriteLog {
    WriteLog::decl(match ext.descr().entry_decl_q().get() {
        Some(decl) => cast(app1(decl, b)),
        None => anonymous(),
    })
}

/// `ScopedEnvExtension.addEntry`
pub fn add_entry(ext: Ext, env: Obj, b: Obj) -> Obj {
    let log = write_log(&ext, b.clone());
    pext_add_entry(ext.ext(), env, Entry::global(b), log)
}

/// `ScopedEnvExtension.addScopedEntry`
pub fn add_scoped_entry(ext: Ext, env: Obj, namespace_name: Name, b: Obj) -> Obj {
    let log = write_log(&ext, b.clone());
    pext_add_entry(ext.ext(), env, Entry::scoped(namespace_name, b), log)
}

/// `stateStackModify`: adds `b` to the top state and, through scopes that do not delimit local
/// entries, to the states below.
pub fn state_stack_modify(ext: Ext, states: List<State>, b: Obj) -> List<State> {
    let Some((top, rest)) = states.view() else {
        return states;
    };
    let descr = ext.descr();
    let top = top
        .clone()
        .with_state(app2(descr.add_entry(), top.state().clone(), b.clone()));
    let top = note_scope_change(descr.clone(), top, b.clone());
    let bot = if top.delimits_local() {
        rest.clone()
    } else {
        state_stack_modify(ext.clone(), rest.clone(), b)
    };
    List::cons(top, bot)
}

/// `ScopedEnvExtension.addLocalEntry`
pub fn add_local_entry(ext: Ext, env: Obj, b: Obj) -> Obj {
    let log = write_log(&ext, b.clone());
    let f = closure(add_local_lam as *const (), 3, [ext.clone().0, b]);
    pext_modify_state(ext.ext(), env, f, &AsyncMode::local(), true, log)
}

/// `ScopedEnvExtension.addCore` (`kind`: `AttributeKind`, global 0, local 1, scoped 2).
pub fn add_core(env: Obj, ext: Ext, b: Obj, kind: u8, namespace_name: Name) -> Obj {
    match kind {
        0 => add_entry(ext, env, b),
        1 => add_local_entry(ext, env, b),
        _ => add_scoped_entry(ext, env, namespace_name, b),
    }
}

/// `ScopedEnvExtension.add` (`[Monad m] [MonadResolveName m] [MonadEnv m]`): `m Unit`.
pub fn add(monad: Obj, resolve_name: Obj, monad_env: Obj, ext: Ext, b: Obj, kind: u8) -> Obj {
    let get_ns: Obj = unsafe { resolve_name.field::<Obj>(0) }.clone();
    let k = closure(
        add_lam1 as *const (),
        5,
        [monad_env, ext.0, b, Obj::boxed(kind as usize)],
    );
    bind(&monad, get_ns, k)
}

/// `ScopedEnvExtension.getState`: the state in effect (`inst`, `ext`, `asyncMode` borrowed).
pub fn get_state(
    inst: &Obj,
    ext: &Ext,
    env: Obj,
    async_mode: &AsyncMode,
    gen_recorded: bool,
) -> Obj {
    let s = pext_get_state(ext.ext(), env, async_mode, gen_recorded);
    match s.state_stack().view() {
        Some((top, _)) => top.state().clone(),
        None => unsafe {
            let msg = l_mkPanicMessageWithDecl(
                Str::new("Lean.ScopedEnvExtension").as_raw(),
                Str::new("Lean.ScopedEnvExtension.getState").as_raw(),
                lean_box(285),
                lean_box(16),
                Str::new("unreachable code has been reached").as_raw(),
            );
            Obj::from_raw(l_panic___redArg(inst.as_raw(), msg))
        },
    }
}

/// `ScopedEnvExtension.activateScoped`
pub fn activate_scoped(ext: Ext, env: Obj, namespace_name: Name) -> Obj {
    let s = pext_get_state(ext.ext(), env.clone(), &AsyncMode::local(), false);
    let Some((top, stack)) = s.state_stack().view() else {
        return env;
    };
    if name_set_contains(top.active_scopes(), &namespace_name) {
        return env;
    }
    let active_scopes = name_set_insert(top.active_scopes().clone(), namespace_name.clone());
    let bs = unsafe {
        smap::find(
            &SMAP_OPS,
            s.scoped_entries().as_raw(),
            namespace_name.as_raw(),
        )
    };
    let has_bs = bs.is_some();
    let descr = ext.descr();
    let mut entries: Vec<Obj> = Vec::new();
    if let Some(bs) = bs {
        unsafe {
            persistent_array::for_each(bs, &mut |b| {
                lean_inc(b);
                entries.push(Obj::from_raw(b))
            });
            lean_dec(bs);
        }
    }
    let top = if has_bs {
        let mut top = top
            .clone()
            .with_active_scopes(active_scopes)
            .with_delimits_local(true);
        for b in &entries {
            top = top
                .clone()
                .with_state(app2(descr.add_entry(), top.state().clone(), b.clone()));
            top = note_scope_change(descr.clone(), top, b.clone());
        }
        top
    } else {
        top.clone().with_active_scopes(active_scopes)
    };
    let decls = match (has_bs, descr.entry_decl_q().get()) {
        (true, Some(decl)) => Array::from_vec(
            entries
                .iter()
                .map(|b| cast::<Name>(app1(decl, b.clone())))
                .collect(),
        ),
        _ => empty_array(),
    };
    let f = closure(
        set_stack_lam as *const (),
        2,
        [List::cons(top, stack.clone()).0],
    );
    modify_scopes(&ext, env, has_bs, f, decls)
}

/// `ScopedEnvExtension.modifyState`
pub fn modify_state(ext: Ext, env: Obj, f: Obj) -> Obj {
    let lam = closure(modify_state_lam as *const (), 3, [ext.clone().0, f]);
    let pext = ext.ext();
    pext_modify_state(
        pext,
        env,
        lam,
        pext.to_env_extension().async_mode(),
        true,
        WriteLog::missing(),
    )
}

/// `Lean.pushScope`, `popScope`, `setDelimitsLocal` and `activateScoped`
/// (`[Monad m] [MonadEnv m] [MonadLiftT (ST IO.RealWorld) m]`): `modifyEnv` with `op ext` for
/// every registered scoped extension, in registration order. `op` is a Lean closure taking an
/// extension and returning the environment update.
fn for_each_scoped_ext(monad: Obj, monad_env: Obj, lift: Obj, op: Closure) -> Obj {
    let r = unsafe {
        lean_inc(l_Lean_scopedEnvExtensionsRef);
        Obj::from_raw(l_Lean_scopedEnvExtensionsRef)
    };
    let get = closure(
        l_ST_Prim_Ref_get___boxed as *const (),
        4,
        [Obj::boxed(0), Obj::boxed(0), r],
    );
    let lifted = app2(&cast(lift), Obj::boxed(0), get);
    bind(
        &monad.clone(),
        lifted,
        closure(ext_loop_start_lam as *const (), 4, [monad, monad_env, op.0]),
    )
}

/// `Lean.pushScope`
pub fn push_scope_m(monad: Obj, monad_env: Obj, lift: Obj) -> Obj {
    for_each_scoped_ext(
        monad,
        monad_env,
        lift,
        closure(
            l_Lean_ScopedEnvExtension_pushScope___redArg as *const (),
            2,
            [],
        ),
    )
}

/// `Lean.popScope`
pub fn pop_scope_m(monad: Obj, monad_env: Obj, lift: Obj) -> Obj {
    for_each_scoped_ext(
        monad,
        monad_env,
        lift,
        closure(
            l_Lean_ScopedEnvExtension_popScope___redArg as *const (),
            2,
            [],
        ),
    )
}

/// `Lean.setDelimitsLocal`
pub fn set_delimits_local_m(monad: Obj, monad_env: Obj, lift: Obj, depth: Obj) -> Obj {
    for_each_scoped_ext(
        monad,
        monad_env,
        lift,
        closure(set_delimits_op_lam as *const (), 3, [depth]),
    )
}

/// `Lean.activateScoped`
pub fn activate_scoped_m(monad: Obj, monad_env: Obj, lift: Obj, namespace_name: Obj) -> Obj {
    for_each_scoped_ext(
        monad,
        monad_env,
        lift,
        closure(activate_op_lam as *const (), 3, [namespace_name]),
    )
}

/// `registerSimpleScopedEnvExtension`: `IO (SimpleScopedEnvExtension α σ)`.
pub fn register_simple_scoped_env_extension(descr: SimpleDescr) -> O {
    let d = Descr::mk(
        descr.name().clone(),
        cast(closure(
            return_lam as *const (),
            2,
            [descr.initial().clone()],
        )),
        closure(return_second_lam as *const (), 4, []),
        closure(id_lam as *const (), 1, []),
        descr.add_entry().clone(),
        descr.finalize_import().clone(),
        descr.export_entry_q().clone(),
        descr.track_gen(),
        descr.log_writes(),
        descr.entry_decl_q().clone(),
    );
    register_scoped_env_extension_unsafe(d)
}

/// `instInhabitedStateStack.default`: `{ stateStack := [], scopedEntries := {}, newEntries := [] }`.
fn default_state_stack() -> StateStack {
    unsafe extern "C-unwind" fn init() -> O {
        StateStack::mk(List::nil(), empty_scoped_entries(), List::nil()).into_raw()
    }
    closed(&DEFAULT_STATE_STACK, init)
}

/// `instInhabitedScopedEnvExtension.default` (`[Inhabited α]`).
fn default_ext(inst_alpha: Obj) -> Ext {
    Ext::mk(inst_inhabited_descr(inst_alpha), unsafe {
        cast(Obj::from_raw(
            l_Lean_instInhabitedPersistentEnvExtension___redArg(),
        ))
    })
}

// ---------------------------------------------------------------------------------------------
// Monad dictionaries (elaborator core's monad runtime will provide these)
// ---------------------------------------------------------------------------------------------

/// `x >>= k` with the `Monad m` dictionary `monad` (borrowed): `Bind.bind` is field 1.
fn bind(monad: &Obj, x: Obj, k: Closure) -> Obj {
    unsafe {
        let b = monad.field::<Closure>(1);
        lean_inc(b.as_raw());
        Obj::from_raw(lean_apply_4(
            b.as_raw(),
            lean_box(0),
            lean_box(0),
            x.into_raw(),
            k.into_raw(),
        ))
    }
}

/// `pure v`: `Applicative` is field 0 of `Monad`, `Pure.pure` field 1 of `Applicative`.
fn pure(monad: &Obj, v: Obj) -> Obj {
    unsafe {
        let p = monad.field::<Obj>(0).field::<Closure>(1);
        lean_inc(p.as_raw());
        Obj::from_raw(lean_apply_2(p.as_raw(), lean_box(0), v.into_raw()))
    }
}

/// `modifyEnv f` with the `MonadEnv m` dictionary (field 1).
fn modify_env(monad_env: &Obj, f: Closure) -> Obj {
    unsafe { app1(monad_env.field::<Closure>(1), f) }
}

// ---------------------------------------------------------------------------------------------
// ABI: closures handed to Lean (object parameters only; fixed arguments first)
// ---------------------------------------------------------------------------------------------

unsafe extern "C" fn default_io_lam(_w: O) -> O {
    io_error(IOError::user_error(Str::new(
        "(`Inhabited.default` for `IO.Error`)",
    )))
}

unsafe extern "C" fn default_import_lam(s: O, a: O, ctx: O, w: O) -> O {
    unsafe {
        lean_dec(s);
        lean_dec(a);
        lean_dec(ctx);
        default_io_lam(w)
    }
}

/// `fun _ => c`
unsafe extern "C" fn const_lam(c: O, x: O) -> O {
    unsafe {
        lean_dec(x);
        c
    }
}

/// `fun s _ => s`
unsafe extern "C" fn first_lam(s: O, x: O) -> O {
    unsafe {
        lean_dec(x);
        s
    }
}

/// `id`
unsafe extern "C" fn id_lam(x: O) -> O {
    x
}

/// `fun _ a => .uniform (some a)`
unsafe extern "C" fn uniform_some_lam(env: O, a: O) -> O {
    unsafe {
        lean_dec(env);
        let some: LOption<Obj> = LOption::some(Obj::from_raw(a));
        OLeanEntries::mk(some.clone(), some.clone(), some).into_raw()
    }
}

/// `return a` in `IO` (`fun _ => pure a` applied to the world).
unsafe extern "C" fn return_lam(a: O, _w: O) -> O {
    unsafe { lean_io_result_mk_ok(a) }
}

/// `fun _ a => return a` in `ImportM`.
unsafe extern "C" fn return_second_lam(s: O, a: O, ctx: O, _w: O) -> O {
    unsafe {
        lean_dec(s);
        lean_dec(ctx);
        lean_io_result_mk_ok(a)
    }
}

/// `fun _ => #[]`
unsafe extern "C" fn empty_array_lam(s: O) -> O {
    unsafe {
        lean_dec(s);
        Array::<Obj>::empty().into_raw()
    }
}

/// `statsFn`: `format "number of local entries: " ++ format s.newEntries.length`.
unsafe extern "C" fn stats_lam(s: O) -> O {
    let s: StateStack = unsafe { StateStack::from_raw(s) };
    let n = s.new_entries().iter().count();
    Format::append(
        Format::text(Str::new("number of local entries: ")),
        Format::text(Str::new(&n.to_string())),
    )
    .into_raw()
}

/// `pushScope`'s update: the new scope starts as a copy of the current state.
unsafe extern "C" fn push_scope_lam(s: O) -> O {
    let s: StateStack = unsafe { StateStack::from_raw(s) };
    let stack: List<State> = s.state_stack().clone();
    let Some((state, _)) = stack.view() else {
        return s.into_raw();
    };
    let new_top = state
        .clone()
        .with_delimits_local(true)
        .with_scope_changed(false)
        .with_scope_changed_decls(empty_array());
    s.with_state_stack(List::cons(new_top, stack.clone()))
        .into_raw()
}

/// `fun s => { s with stateStack := stack }`
unsafe extern "C" fn set_stack_lam(stack: O, s: O) -> O {
    unsafe {
        StateStack::from_raw(s)
            .with_state_stack(List::from_raw(stack))
            .into_raw()
    }
}

/// `fun s => { s with stateStack := go depth s.stateStack }`
unsafe extern "C" fn set_delimits_lam(depth: O, s: O) -> O {
    let s: StateStack = unsafe { StateStack::from_raw(s) };
    let depth: Obj = unsafe { Obj::from_raw(depth) };
    let n = if depth.is_scalar() {
        depth.unbox()
    } else {
        usize::MAX
    };
    let stack = set_delimits_local_go(n, s.state_stack());
    s.with_state_stack(stack).into_raw()
}

/// `addLocalEntry`'s update.
unsafe extern "C" fn add_local_lam(ext: O, b: O, s: O) -> O {
    let (ext, b, s): (Ext, Obj, StateStack) = unsafe {
        (
            Ext::from_raw(ext),
            Obj::from_raw(b),
            StateStack::from_raw(s),
        )
    };
    let stack = state_stack_modify(ext, s.state_stack().clone(), b);
    s.with_state_stack(stack).into_raw()
}

/// `modifyState`'s update: `f` on the top state, which may now differ from the enclosing scope's.
unsafe extern "C" fn modify_state_lam(ext: O, f: O, s: O) -> O {
    let (ext, f, s): (Ext, Closure, StateStack) = unsafe {
        (
            Ext::from_raw(ext),
            Closure::from_raw(f),
            StateStack::from_raw(s),
        )
    };
    let Some((top, stack)) = s.state_stack().view() else {
        return s.into_raw();
    };
    let scope_changed = top.scope_changed() || tracks_scopes(ext.descr());
    let top = top
        .clone()
        .with_state(app1(&f, top.state().clone()))
        .with_scope_changed(scope_changed);
    let stack = List::cons(top, stack.clone());
    s.with_state_stack(stack).into_raw()
}

/// `add`'s continuation after `getCurrNamespace`: `modifyEnv (ext.addCore · b kind ns)`.
unsafe extern "C" fn add_lam1(monad_env: O, ext: O, b: O, kind: O, ns: O) -> O {
    let monad_env = unsafe { Obj::from_raw(monad_env) };
    let f = unsafe {
        closure(
            add_lam2 as *const (),
            5,
            [
                Obj::from_raw(ext),
                Obj::from_raw(b),
                Obj::from_raw(kind),
                Obj::from_raw(ns),
            ],
        )
    };
    modify_env(&monad_env, f).into_raw()
}

unsafe extern "C" fn add_lam2(ext: O, b: O, kind: O, ns: O, env: O) -> O {
    unsafe {
        add_core(
            Obj::from_raw(env),
            Ext::from_raw(ext),
            Obj::from_raw(b),
            lean_unbox(kind) as u8,
            Name::from_raw(ns),
        )
        .into_raw()
    }
}

/// `fun ext env => ext.setDelimitsLocal env depth`
unsafe extern "C" fn set_delimits_op_lam(depth: O, ext: O, env: O) -> O {
    unsafe {
        set_delimits_local(Ext::from_raw(ext), Obj::from_raw(env), Obj::from_raw(depth)).into_raw()
    }
}

/// `fun ext env => ext.activateScoped env namespaceName`
unsafe extern "C" fn activate_op_lam(ns: O, ext: O, env: O) -> O {
    unsafe {
        activate_scoped(Ext::from_raw(ext), Obj::from_raw(env), Name::from_raw(ns)).into_raw()
    }
}

/// The loop over the registered extensions, once the array is read.
unsafe extern "C" fn ext_loop_start_lam(monad: O, monad_env: O, op: O, exts: O) -> O {
    unsafe {
        ext_loop(
            Obj::from_raw(monad),
            Obj::from_raw(monad_env),
            Closure::from_raw(op),
            Array::from_raw(exts),
            0,
        )
    }
}

unsafe extern "C" fn ext_loop_next_lam(monad: O, monad_env: O, op: O, exts: O, i: O, _u: O) -> O {
    unsafe {
        lean_dec(_u);
        ext_loop(
            Obj::from_raw(monad),
            Obj::from_raw(monad_env),
            Closure::from_raw(op),
            Array::from_raw(exts),
            lean_unbox(i),
        )
    }
}

/// `modifyEnv (op exts[i])`, then the rest; `pure ()` at the end.
fn ext_loop(monad: Obj, monad_env: Obj, op: Closure, exts: Array<Obj>, i: usize) -> O {
    let Some(ext) = exts.get(i) else {
        return pure(&monad, Obj::boxed(0)).into_raw();
    };
    let update: Closure = cast(app1(&op, ext.clone()));
    let step = modify_env(&monad_env, update);
    let k = closure(
        ext_loop_next_lam as *const (),
        6,
        [monad.clone(), monad_env, op.0, exts.0, Obj::boxed(i + 1)],
    );
    bind(&monad, step, k).into_raw()
}

// ---------------------------------------------------------------------------------------------
// ABI: the compiled symbols (every required form; `Erased` parameters are ignored)
// ---------------------------------------------------------------------------------------------

use lean_abi::crosscheck::Shape;

/// The check serialization of environment and state updates (what the update allocated).
const DELTA: Shape<'static> = Shape::Custom(&crate::check::write_delta);
/// The check serialization of a getter's result (its address).
const ADDR: Shape<'static> = Shape::Custom(&crate::check::by_address);

/// A borrowed parameter as a view.
unsafe fn bor<'a, T: Handle>(p: &'a O) -> &'a T {
    unsafe { &*(p as *const O as *const T) }
}

unsafe fn own<T: Handle>(p: O) -> T {
    unsafe { T::from_raw(p) }
}

slean_leanobj::ctor_elims! {
    fields: [1, 2];
    ctor_idx: l_Lean_ScopedEnvExtension_Entry_ctorIdx___impl, l_Lean_ScopedEnvExtension_Entry_ctorIdx___impl___boxed;
    ctor_elim: l_Lean_ScopedEnvExtension_Entry_ctorElim___redArg, l_Lean_ScopedEnvExtension_Entry_ctorElim, l_Lean_ScopedEnvExtension_Entry_ctorElim___boxed;
    elims: [
        l_Lean_ScopedEnvExtension_Entry_global_elim___redArg, l_Lean_ScopedEnvExtension_Entry_global_elim;
        l_Lean_ScopedEnvExtension_Entry_scoped_elim___redArg, l_Lean_ScopedEnvExtension_Entry_scoped_elim;
    ];
}

slean_leanobj::entry!(MODULE, "Lean.ScopedEnvExtension.Descr.tracksScopes",
    fn l_Lean_ScopedEnvExtension_Descr_tracksScopes___redArg(descr: O) -> u8, owned [],
    tracks_scopes(bor(&descr)) as u8);

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_Descr_tracksScopes___redArg___boxed(
    descr: O,
) -> O {
    unsafe {
        let r = l_Lean_ScopedEnvExtension_Descr_tracksScopes___redArg(descr);
        lean_dec(descr);
        lean_box(r as usize)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_Descr_tracksScopes(
    _a: O,
    _b: O,
    _s: O,
    descr: O,
) -> u8 {
    unsafe { l_Lean_ScopedEnvExtension_Descr_tracksScopes___redArg(descr) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_Descr_tracksScopes___boxed(
    _a: O,
    _b: O,
    _s: O,
    descr: O,
) -> O {
    unsafe { l_Lean_ScopedEnvExtension_Descr_tracksScopes___redArg___boxed(descr) }
}

slean_leanobj::entry!(MODULE, "Lean.ScopedEnvExtension.Descr.noteScopeChange",
    fn l_Lean_ScopedEnvExtension_Descr_noteScopeChange___redArg(descr: O, s: O, b: O) -> O, owned [descr, s, b], shape: DELTA,
    note_scope_change(own(descr), own(s), own(b)).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_Descr_noteScopeChange(
    _a: O,
    _b: O,
    _s: O,
    descr: O,
    s: O,
    b: O,
) -> O {
    unsafe { l_Lean_ScopedEnvExtension_Descr_noteScopeChange___redArg(descr, s, b) }
}

slean_leanobj::entry!(MODULE, "Lean.ScopedEnvExtension.instInhabitedDescr",
    fn l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg(inst: O) -> O, unchecked,
    inst_inhabited_descr(own(inst)).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_instInhabitedDescr(
    _a: O,
    _b: O,
    _s: O,
    inst: O,
) -> O {
    unsafe { l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg(inst) }
}

slean_leanobj::entry!(MODULE, "Lean.ScopedEnvExtension.instInhabitedScopedEntries",
    fn l_Lean_ScopedEnvExtension_instInhabitedScopedEntries___redArg() -> O, unchecked,
    empty_scoped_entries().into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_instInhabitedScopedEntries___redArg___boxed(
    _u: O,
) -> O {
    unsafe { l_Lean_ScopedEnvExtension_instInhabitedScopedEntries___redArg() }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_instInhabitedScopedEntries(_b: O) -> O {
    unsafe { l_Lean_ScopedEnvExtension_instInhabitedScopedEntries___redArg() }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg() -> O
{
    unsafe { l_Lean_ScopedEnvExtension_instInhabitedScopedEntries___redArg() }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___boxed(
    _u: O,
) -> O {
    unsafe { l_Lean_ScopedEnvExtension_instInhabitedScopedEntries___redArg() }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default(_b: O) -> O {
    unsafe { l_Lean_ScopedEnvExtension_instInhabitedScopedEntries___redArg() }
}

slean_leanobj::entry!(MODULE, "Lean.ScopedEnvExtension.instInhabitedStateStack",
    fn l_Lean_ScopedEnvExtension_instInhabitedStateStack___redArg() -> O, unchecked,
    default_state_stack().into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_instInhabitedStateStack___redArg___boxed(
    _u: O,
) -> O {
    unsafe { l_Lean_ScopedEnvExtension_instInhabitedStateStack___redArg() }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_instInhabitedStateStack(
    _a: O,
    _b: O,
    _s: O,
) -> O {
    unsafe { l_Lean_ScopedEnvExtension_instInhabitedStateStack___redArg() }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___redArg() -> O {
    unsafe { l_Lean_ScopedEnvExtension_instInhabitedStateStack___redArg() }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___redArg___boxed(
    _u: O,
) -> O {
    unsafe { l_Lean_ScopedEnvExtension_instInhabitedStateStack___redArg() }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_instInhabitedStateStack_default(
    _a: O,
    _b: O,
    _s: O,
) -> O {
    unsafe { l_Lean_ScopedEnvExtension_instInhabitedStateStack___redArg() }
}

slean_leanobj::entry!(MODULE, "Lean.ScopedEnvExtension.mkInitial",
    fn l_Lean_ScopedEnvExtension_mkInitial___redArg(descr: O) -> O, unchecked,
    mk_initial(own(descr)));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_mkInitial___redArg___boxed(
    descr: O,
    _w: O,
) -> O {
    unsafe { l_Lean_ScopedEnvExtension_mkInitial___redArg(descr) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_mkInitial(_a: O, _b: O, _s: O, descr: O) -> O {
    unsafe { l_Lean_ScopedEnvExtension_mkInitial___redArg(descr) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_mkInitial___boxed(
    _a: O,
    _b: O,
    _s: O,
    descr: O,
    _w: O,
) -> O {
    unsafe { l_Lean_ScopedEnvExtension_mkInitial___redArg(descr) }
}

slean_leanobj::entry!(MODULE, "Lean.ScopedEnvExtension.ScopedEntries.insert",
    fn l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg(se: O, ns: O, b: O) -> O, owned [se, ns, b], shape: DELTA,
    scoped_entries_insert(own(se), own(ns), own(b)).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_ScopedEntries_insert(
    _b: O,
    se: O,
    ns: O,
    b: O,
) -> O {
    unsafe { l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg(se, ns, b) }
}

slean_leanobj::entry!(MODULE, "Lean.ScopedEnvExtension.addImportedFn",
    fn l_Lean_ScopedEnvExtension_addImportedFn___redArg(descr: O, as_: O, ctx: O) -> O, unchecked,
    add_imported_fn(own(descr), bor(&as_), bor(&ctx)));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_addImportedFn___redArg___boxed(
    descr: O,
    as_: O,
    ctx: O,
    _w: O,
) -> O {
    unsafe {
        let r = l_Lean_ScopedEnvExtension_addImportedFn___redArg(descr, as_, ctx);
        lean_dec(as_);
        lean_dec(ctx);
        r
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_addImportedFn(
    _a: O,
    _b: O,
    _s: O,
    descr: O,
    as_: O,
    ctx: O,
) -> O {
    unsafe { l_Lean_ScopedEnvExtension_addImportedFn___redArg(descr, as_, ctx) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_addImportedFn___boxed(
    _a: O,
    _b: O,
    _s: O,
    descr: O,
    as_: O,
    ctx: O,
    w: O,
) -> O {
    unsafe { l_Lean_ScopedEnvExtension_addImportedFn___redArg___boxed(descr, as_, ctx, w) }
}

slean_leanobj::entry!(MODULE, "Lean.ScopedEnvExtension.addEntryFn",
    fn l_Lean_ScopedEnvExtension_addEntryFn___redArg(descr: O, s: O, e: O) -> O, owned [descr, s, e], shape: DELTA,
    add_entry_fn(own(descr), own(s), own(e)).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_addEntryFn(
    _a: O,
    _b: O,
    _s: O,
    descr: O,
    s: O,
    e: O,
) -> O {
    unsafe { l_Lean_ScopedEnvExtension_addEntryFn___redArg(descr, s, e) }
}

slean_leanobj::entry!(MODULE, "Lean.ScopedEnvExtension.exportEntriesFn",
    fn l_Lean_ScopedEnvExtension_exportEntriesFn___redArg(descr: O, env: O, s: O) -> O, owned [descr, env, s], shape: DELTA,
    export_entries_fn(own(descr), own(env), own(s)).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_exportEntriesFn(
    _a: O,
    _b: O,
    _s: O,
    descr: O,
    env: O,
    s: O,
) -> O {
    unsafe { l_Lean_ScopedEnvExtension_exportEntriesFn___redArg(descr, env, s) }
}

slean_leanobj::entry!(MODULE, "Lean.registerScopedEnvExtensionUnsafe",
    fn l_Lean_registerScopedEnvExtensionUnsafe___redArg(descr: O) -> O, unchecked,
    register_scoped_env_extension_unsafe(own(descr)));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_registerScopedEnvExtensionUnsafe___redArg___boxed(
    descr: O,
    _w: O,
) -> O {
    unsafe { l_Lean_registerScopedEnvExtensionUnsafe___redArg(descr) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_registerScopedEnvExtensionUnsafe(
    _a: O,
    _b: O,
    _s: O,
    descr: O,
) -> O {
    unsafe { l_Lean_registerScopedEnvExtensionUnsafe___redArg(descr) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_registerScopedEnvExtensionUnsafe___boxed(
    _a: O,
    _b: O,
    _s: O,
    descr: O,
    _w: O,
) -> O {
    unsafe { l_Lean_registerScopedEnvExtensionUnsafe___redArg(descr) }
}

slean_leanobj::entry!(MODULE, "Lean.ScopedEnvExtension.pushScope",
    fn l_Lean_ScopedEnvExtension_pushScope___redArg(ext: O, env: O) -> O, owned [ext, env], shape: DELTA,
    push_scope(own(ext), own(env)).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_pushScope(
    _a: O,
    _b: O,
    _s: O,
    ext: O,
    env: O,
) -> O {
    unsafe { l_Lean_ScopedEnvExtension_pushScope___redArg(ext, env) }
}

slean_leanobj::entry!(MODULE, "Lean.ScopedEnvExtension.popScope",
    fn l_Lean_ScopedEnvExtension_popScope___redArg(ext: O, env: O) -> O, owned [ext, env], shape: DELTA,
    pop_scope(own(ext), own(env)).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_popScope(
    _a: O,
    _b: O,
    _s: O,
    ext: O,
    env: O,
) -> O {
    unsafe { l_Lean_ScopedEnvExtension_popScope___redArg(ext, env) }
}

slean_leanobj::entry!(MODULE, "Lean.ScopedEnvExtension.setDelimitsLocal",
    fn l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg(ext: O, env: O, depth: O) -> O, owned [ext, env, depth], shape: DELTA,
    set_delimits_local(own(ext), own(env), own(depth)).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_setDelimitsLocal(
    _a: O,
    _b: O,
    _s: O,
    ext: O,
    env: O,
    depth: O,
) -> O {
    unsafe { l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg(ext, env, depth) }
}

slean_leanobj::entry!(MODULE, "Lean.ScopedEnvExtension.addEntry",
    fn l_Lean_ScopedEnvExtension_addEntry___redArg(ext: O, env: O, b: O) -> O, owned [ext, env, b], shape: DELTA,
    add_entry(own(ext), own(env), own(b)).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_addEntry(
    _a: O,
    _b: O,
    _s: O,
    ext: O,
    env: O,
    b: O,
) -> O {
    unsafe { l_Lean_ScopedEnvExtension_addEntry___redArg(ext, env, b) }
}

slean_leanobj::entry!(MODULE, "Lean.ScopedEnvExtension.addScopedEntry",
    fn l_Lean_ScopedEnvExtension_addScopedEntry___redArg(ext: O, env: O, ns: O, b: O) -> O, owned [ext, env, ns, b], shape: DELTA,
    add_scoped_entry(own(ext), own(env), own(ns), own(b)).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_addScopedEntry(
    _a: O,
    _b: O,
    _s: O,
    ext: O,
    env: O,
    ns: O,
    b: O,
) -> O {
    unsafe { l_Lean_ScopedEnvExtension_addScopedEntry___redArg(ext, env, ns, b) }
}

slean_leanobj::entry!(MODULE, "Lean.stateStackModify",
    fn l_Lean_stateStackModify___redArg(ext: O, states: O, b: O) -> O, owned [ext, states, b], shape: DELTA,
    state_stack_modify(own(ext), own(states), own(b)).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_stateStackModify(
    _a: O,
    _b: O,
    _s: O,
    ext: O,
    states: O,
    b: O,
) -> O {
    unsafe { l_Lean_stateStackModify___redArg(ext, states, b) }
}

slean_leanobj::entry!(MODULE, "Lean.ScopedEnvExtension.addLocalEntry",
    fn l_Lean_ScopedEnvExtension_addLocalEntry___redArg(ext: O, env: O, b: O) -> O, owned [ext, env, b], shape: DELTA,
    add_local_entry(own(ext), own(env), own(b)).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_addLocalEntry(
    _a: O,
    _b: O,
    _s: O,
    ext: O,
    env: O,
    b: O,
) -> O {
    unsafe { l_Lean_ScopedEnvExtension_addLocalEntry___redArg(ext, env, b) }
}

slean_leanobj::entry!(MODULE, "Lean.ScopedEnvExtension.addCore",
    fn l_Lean_ScopedEnvExtension_addCore___redArg(env: O, ext: O, b: O, kind: u8, ns: O) -> O, owned [env, ext, b, ns], shape: DELTA,
    add_core(own(env), own(ext), own(b), kind, own(ns)).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_addCore___redArg___boxed(
    env: O,
    ext: O,
    b: O,
    kind: O,
    ns: O,
) -> O {
    unsafe { l_Lean_ScopedEnvExtension_addCore___redArg(env, ext, b, lean_unbox(kind) as u8, ns) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_addCore(
    _a: O,
    _b: O,
    _s: O,
    env: O,
    ext: O,
    b: O,
    kind: u8,
    ns: O,
) -> O {
    unsafe { l_Lean_ScopedEnvExtension_addCore___redArg(env, ext, b, kind, ns) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_addCore___boxed(
    _a: O,
    _b: O,
    _s: O,
    env: O,
    ext: O,
    b: O,
    kind: O,
    ns: O,
) -> O {
    unsafe { l_Lean_ScopedEnvExtension_addCore___redArg___boxed(env, ext, b, kind, ns) }
}

slean_leanobj::entry!(MODULE, "Lean.ScopedEnvExtension.add",
    fn l_Lean_ScopedEnvExtension_add___redArg(monad: O, resolve: O, menv: O, ext: O, b: O, kind: u8) -> O, unchecked,
    add(own(monad), own(resolve), own(menv), own(ext), own(b), kind).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_add___redArg___boxed(
    monad: O,
    resolve: O,
    menv: O,
    ext: O,
    b: O,
    kind: O,
) -> O {
    unsafe {
        l_Lean_ScopedEnvExtension_add___redArg(monad, resolve, menv, ext, b, lean_unbox(kind) as u8)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_add(
    _m: O,
    _a: O,
    _b: O,
    _s: O,
    monad: O,
    resolve: O,
    menv: O,
    ext: O,
    b: O,
    kind: u8,
) -> O {
    unsafe { l_Lean_ScopedEnvExtension_add___redArg(monad, resolve, menv, ext, b, kind) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_add___boxed(
    _m: O,
    _a: O,
    _b: O,
    _s: O,
    monad: O,
    resolve: O,
    menv: O,
    ext: O,
    b: O,
    kind: O,
) -> O {
    unsafe { l_Lean_ScopedEnvExtension_add___redArg___boxed(monad, resolve, menv, ext, b, kind) }
}

slean_leanobj::entry!(MODULE, "Lean.ScopedEnvExtension.getState",
    fn l_Lean_ScopedEnvExtension_getState___redArg(inst: O, ext: O, env: O, async_mode: O, gen_recorded: u8) -> O, owned [env], shape: ADDR,
    get_state(bor(&inst), bor(&ext), own(env), bor(&async_mode), gen_recorded != 0).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_getState___redArg___boxed(
    inst: O,
    ext: O,
    env: O,
    async_mode: O,
    gen_recorded: O,
) -> O {
    unsafe {
        let r = l_Lean_ScopedEnvExtension_getState___redArg(
            inst,
            ext,
            env,
            async_mode,
            lean_unbox(gen_recorded) as u8,
        );
        lean_dec(inst);
        lean_dec(ext);
        lean_dec(async_mode);
        r
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_getState(
    _a: O,
    _b: O,
    _s: O,
    inst: O,
    ext: O,
    env: O,
    async_mode: O,
    gen_recorded: u8,
) -> O {
    unsafe { l_Lean_ScopedEnvExtension_getState___redArg(inst, ext, env, async_mode, gen_recorded) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_getState___boxed(
    _a: O,
    _b: O,
    _s: O,
    inst: O,
    ext: O,
    env: O,
    async_mode: O,
    gen_recorded: O,
) -> O {
    unsafe {
        l_Lean_ScopedEnvExtension_getState___redArg___boxed(
            inst,
            ext,
            env,
            async_mode,
            gen_recorded,
        )
    }
}

slean_leanobj::entry!(MODULE, "Lean.ScopedEnvExtension.activateScoped",
    fn l_Lean_ScopedEnvExtension_activateScoped___redArg(ext: O, env: O, ns: O) -> O, owned [ext, env, ns], shape: DELTA,
    activate_scoped(own(ext), own(env), own(ns)).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_activateScoped(
    _a: O,
    _b: O,
    _s: O,
    ext: O,
    env: O,
    ns: O,
) -> O {
    unsafe { l_Lean_ScopedEnvExtension_activateScoped___redArg(ext, env, ns) }
}

slean_leanobj::entry!(MODULE, "Lean.ScopedEnvExtension.modifyState",
    fn l_Lean_ScopedEnvExtension_modifyState___redArg(ext: O, env: O, f: O) -> O, owned [ext, env, f], shape: DELTA,
    modify_state(own(ext), own(env), own(f)).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ScopedEnvExtension_modifyState(
    _a: O,
    _b: O,
    _s: O,
    ext: O,
    env: O,
    f: O,
) -> O {
    unsafe { l_Lean_ScopedEnvExtension_modifyState___redArg(ext, env, f) }
}

slean_leanobj::entry!(MODULE, "Lean.pushScope",
    fn l_Lean_pushScope___redArg(monad: O, menv: O, lift: O) -> O, unchecked,
    push_scope_m(own(monad), own(menv), own(lift)).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_pushScope(_m: O, monad: O, menv: O, lift: O) -> O {
    unsafe { l_Lean_pushScope___redArg(monad, menv, lift) }
}

slean_leanobj::entry!(MODULE, "Lean.popScope",
    fn l_Lean_popScope___redArg(monad: O, menv: O, lift: O) -> O, unchecked,
    pop_scope_m(own(monad), own(menv), own(lift)).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_popScope(_m: O, monad: O, menv: O, lift: O) -> O {
    unsafe { l_Lean_popScope___redArg(monad, menv, lift) }
}

slean_leanobj::entry!(MODULE, "Lean.setDelimitsLocal",
    fn l_Lean_setDelimitsLocal___redArg(monad: O, menv: O, lift: O, depth: O) -> O, unchecked,
    set_delimits_local_m(own(monad), own(menv), own(lift), own(depth)).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_setDelimitsLocal(_m: O, monad: O, menv: O, lift: O, depth: O) -> O {
    unsafe { l_Lean_setDelimitsLocal___redArg(monad, menv, lift, depth) }
}

slean_leanobj::entry!(MODULE, "Lean.activateScoped",
    fn l_Lean_activateScoped___redArg(monad: O, menv: O, lift: O, ns: O) -> O, unchecked,
    activate_scoped_m(own(monad), own(menv), own(lift), own(ns)).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_activateScoped(_m: O, monad: O, menv: O, lift: O, ns: O) -> O {
    unsafe { l_Lean_activateScoped___redArg(monad, menv, lift, ns) }
}

slean_leanobj::entry!(MODULE, "Lean.registerSimpleScopedEnvExtension",
    fn l_Lean_registerSimpleScopedEnvExtension___redArg(descr: O) -> O, unchecked,
    register_simple_scoped_env_extension(own(descr)));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_registerSimpleScopedEnvExtension___redArg___boxed(
    descr: O,
    _w: O,
) -> O {
    unsafe { l_Lean_registerSimpleScopedEnvExtension___redArg(descr) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_registerSimpleScopedEnvExtension(_a: O, _s: O, descr: O) -> O {
    unsafe { l_Lean_registerSimpleScopedEnvExtension___redArg(descr) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_registerSimpleScopedEnvExtension___boxed(
    _a: O,
    _s: O,
    descr: O,
    _w: O,
) -> O {
    unsafe { l_Lean_registerSimpleScopedEnvExtension___redArg(descr) }
}

slean_leanobj::entry!(MODULE, "Lean.instInhabitedScopedEnvExtension",
    fn l_Lean_instInhabitedScopedEnvExtension___redArg(inst: O) -> O, unchecked,
    default_ext(own(inst)).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_instInhabitedScopedEnvExtension(_a: O, inst: O, _b: O, _s: O) -> O {
    unsafe { l_Lean_instInhabitedScopedEnvExtension___redArg(inst) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_instInhabitedScopedEnvExtension_default___redArg(inst: O) -> O {
    unsafe { l_Lean_instInhabitedScopedEnvExtension___redArg(inst) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_instInhabitedScopedEnvExtension_default(
    _a: O,
    _b: O,
    _s: O,
    inst: O,
) -> O {
    unsafe { l_Lean_instInhabitedScopedEnvExtension___redArg(inst) }
}

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_ScopedEnvExtension, meta_initialize_Lean_ScopedEnvExtension, initialize_Lean_ScopedEnvExtension;
    imports: [Lean_Attributes: runtime_initialize_Lean_Attributes, initialize_Lean_Attributes];
    globals: [l_Lean_scopedEnvExtensionsRef];
    aliases: [];
    runtime: |_| unsafe {
        // `builtin_initialize scopedEnvExtensionsRef : IO.Ref (Array ...) ← IO.mkRef #[]`
        let r = lean_st_mk_ref(lean_mk_empty_array());
        lean_mark_persistent(r);
        l_Lean_scopedEnvExtensionsRef = r;
        None
    };
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_ScopedEnvExtension_Entry_ctorIdx___impl as *const (),
        l_Lean_ScopedEnvExtension_Entry_ctorIdx___impl___boxed as *const (),
        l_Lean_ScopedEnvExtension_Entry_ctorElim___redArg as *const (),
        l_Lean_ScopedEnvExtension_Entry_ctorElim as *const (),
        l_Lean_ScopedEnvExtension_Entry_ctorElim___boxed as *const (),
        l_Lean_ScopedEnvExtension_Entry_global_elim___redArg as *const (),
        l_Lean_ScopedEnvExtension_Entry_global_elim as *const (),
        l_Lean_ScopedEnvExtension_Entry_scoped_elim___redArg as *const (),
        l_Lean_ScopedEnvExtension_Entry_scoped_elim as *const (),
        l_Lean_ScopedEnvExtension_Descr_tracksScopes as *const (),
        l_Lean_ScopedEnvExtension_Descr_tracksScopes___boxed as *const (),
        l_Lean_ScopedEnvExtension_Descr_tracksScopes___redArg___boxed as *const (),
        l_Lean_ScopedEnvExtension_Descr_noteScopeChange as *const (),
        l_Lean_ScopedEnvExtension_instInhabitedDescr as *const (),
        l_Lean_ScopedEnvExtension_instInhabitedScopedEntries as *const (),
        l_Lean_ScopedEnvExtension_instInhabitedScopedEntries___redArg___boxed as *const (),
        l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default as *const (),
        l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg as *const (),
        l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___boxed as *const (),
        l_Lean_ScopedEnvExtension_instInhabitedStateStack as *const (),
        l_Lean_ScopedEnvExtension_instInhabitedStateStack___redArg___boxed as *const (),
        l_Lean_ScopedEnvExtension_instInhabitedStateStack_default as *const (),
        l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___redArg as *const (),
        l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___redArg___boxed as *const (),
        l_Lean_ScopedEnvExtension_mkInitial as *const (),
        l_Lean_ScopedEnvExtension_mkInitial___boxed as *const (),
        l_Lean_ScopedEnvExtension_mkInitial___redArg___boxed as *const (),
        l_Lean_ScopedEnvExtension_ScopedEntries_insert as *const (),
        l_Lean_ScopedEnvExtension_addImportedFn as *const (),
        l_Lean_ScopedEnvExtension_addImportedFn___boxed as *const (),
        l_Lean_ScopedEnvExtension_addImportedFn___redArg___boxed as *const (),
        l_Lean_ScopedEnvExtension_addEntryFn as *const (),
        l_Lean_ScopedEnvExtension_exportEntriesFn as *const (),
        l_Lean_registerScopedEnvExtensionUnsafe as *const (),
        l_Lean_registerScopedEnvExtensionUnsafe___boxed as *const (),
        l_Lean_registerScopedEnvExtensionUnsafe___redArg___boxed as *const (),
        l_Lean_ScopedEnvExtension_pushScope as *const (),
        l_Lean_ScopedEnvExtension_popScope as *const (),
        l_Lean_ScopedEnvExtension_setDelimitsLocal as *const (),
        l_Lean_ScopedEnvExtension_addEntry as *const (),
        l_Lean_ScopedEnvExtension_addScopedEntry as *const (),
        l_Lean_stateStackModify as *const (),
        l_Lean_ScopedEnvExtension_addLocalEntry as *const (),
        l_Lean_ScopedEnvExtension_addCore as *const (),
        l_Lean_ScopedEnvExtension_addCore___boxed as *const (),
        l_Lean_ScopedEnvExtension_addCore___redArg___boxed as *const (),
        l_Lean_ScopedEnvExtension_add as *const (),
        l_Lean_ScopedEnvExtension_add___boxed as *const (),
        l_Lean_ScopedEnvExtension_add___redArg___boxed as *const (),
        l_Lean_ScopedEnvExtension_getState as *const (),
        l_Lean_ScopedEnvExtension_getState___boxed as *const (),
        l_Lean_ScopedEnvExtension_getState___redArg___boxed as *const (),
        l_Lean_ScopedEnvExtension_activateScoped as *const (),
        l_Lean_ScopedEnvExtension_modifyState as *const (),
        l_Lean_pushScope as *const (),
        l_Lean_popScope as *const (),
        l_Lean_setDelimitsLocal as *const (),
        l_Lean_activateScoped as *const (),
        l_Lean_registerSimpleScopedEnvExtension as *const (),
        l_Lean_registerSimpleScopedEnvExtension___boxed as *const (),
        l_Lean_registerSimpleScopedEnvExtension___redArg___boxed as *const (),
        l_Lean_instInhabitedScopedEnvExtension as *const (),
        l_Lean_instInhabitedScopedEnvExtension_default as *const (),
        l_Lean_instInhabitedScopedEnvExtension_default___redArg as *const (),
        &raw const l_Lean_scopedEnvExtensionsRef as *const (),
        runtime_initialize_Lean_ScopedEnvExtension as *const (),
        meta_initialize_Lean_ScopedEnvExtension as *const (),
        initialize_Lean_ScopedEnvExtension as *const (),
    ]
}
