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
    PersistentEnvExtensionDescrCore,
};
use lean_abi::lean::scoped_env_extension as v;
use lean_abi::lean_std::data::tree_set::basic::TreeSet;
use lean_abi::{Array, Closure, Handle, List, Obj, Option as LOption, Str};
use slean_rt::lean::*;

use crate::data::{persistent_array, smap};
use slean_leanobj::statics::{ObjOnce, StaticClosure};

pub const MODULE: &str = "Lean.ScopedEnvExtension";

use crate::abi::*;
type Descr = v::ScopedEnvExtensionDescr<Obj, Obj, Obj>;
type Entry = v::Entry<Obj>;
type State = v::State<Obj>;
type StateStack = v::StateStack<Obj, Obj, Obj>;
type ScopedEntries = v::ScopedEntries<Obj>;
type Ext = v::ScopedEnvExtension<Obj, Obj, Obj>;
type PExt = PersistentEnvExtension<Entry, Entry, StateStack>;
type SimpleDescr = v::SimpleScopedEnvExtensionDescr<Obj, Obj>;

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
    // Lean's compiled `NameSet.insert`: the twin does not yet allocate as it does.
    unsafe {
        cast(Obj::from_raw(l_Lean_NameSet_insert(
            s.into_raw(),
            n.into_raw(),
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
static EMPTY_SCOPED_ENTRIES: ObjOnce = ObjOnce::new();
static EMPTY_PARRAY: ObjOnce = ObjOnce::new();
static DEFAULT_STATE_STACK: ObjOnce = ObjOnce::new();
static PUSH_SCOPE_LAM: StaticClosure = StaticClosure::new(push_scope_lam as *const _, 1);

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
    fn l_Lean_PersistentEnvExtension_getState___redArg(
        inst: O,
        ext: O,
        env: O,
        async_mode: O,
        async_decl: O,
        gen_recorded: u8,
    ) -> O;
    fn l_Lean_registerPersistentEnvExtensionUnsafe___redArg(descr: O) -> O;
    fn l_Lean_Environment_logDeclChange(env: O, decl: O) -> O;
    fn l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(
        sigma: O,
        ext: O,
        env: O,
    ) -> O;
    // The compiled original of this module's `ScopedEntries.insert` (linked under its
    // `slean_lean_` name; called directly, so no symbol lookup runs at the first call).
    fn slean_lean_l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg(m: O, ns: O, b: O) -> O;
    fn l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(
        sigma: O,
        ext: O,
        env: O,
        f: O,
        async_mode: O,
        async_decl: O,
        bump_gen: u8,
    ) -> O;
    fn l_Lean_instInhabitedPersistentEnvExtension___redArg() -> O;
    // Init
    fn l_Lean_Name_toString(n: O, escape: u8) -> O;
    fn l_mkPanicMessageWithDecl(module: O, decl: O, line: O, col: O, msg: O) -> O;
    fn l_panic___redArg(inst: O, msg: O) -> O;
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
    // As the compiled original: `s` is reset and reused, and its declarations array is pushed in
    // place when `s` was exclusive.
    let decl: Option<Closure> = descr.entry_decl_q().get().cloned();
    drop(descr);
    unsafe {
        let s = s.into_raw();
        let delimits = lean_ctor_get_uint8(s, (3 * std::mem::size_of::<usize>()) as u32);
        let ([state, active, decls], cell) = reset::<3>(s);
        let decls = match decl {
            Some(d) => lean_array_push(decls, lean_apply_1(d.into_raw(), b.into_raw())),
            None => {
                drop(b);
                decls
            }
        };
        let r = reuse(cell, 0, [state, active, decls], 2);
        lean_ctor_set_uint8(r, (3 * std::mem::size_of::<usize>()) as u32, delimits);
        lean_ctor_set_uint8(r, (3 * std::mem::size_of::<usize>() + 1) as u32, 1);
        State::from_raw(r)
    }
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
        let bs = match smap::find(&SMAP_OPS, m, ns.as_raw()) {
            Some(bs) => {
                // Lean's `find?` allocates its `some`.
                slean_leanobj::abi::add_heartbeats(1);
                bs
            }
            None => empty_parray(),
        };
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
    // As the compiled original: `s` and `e` are reset and reused, the stack is
    // mapped as `List.mapTR` does (each cell and state reused when exclusive, then reversed),
    // and the scoped entries are inserted by Lean's own `ScopedEntries.insert`.
    unsafe {
        let ([stack, scoped, new_entries], scell) = reset::<3>(s.into_raw());
        let e = e.into_raw();
        let descr = descr.into_raw();
        let to_olean = lean_ctor_get(descr, 3);
        lean_inc(to_olean);
        if lean_ptr_tag(e) == 0 {
            let ([b], ecell) = reset::<1>(e);
            lean_inc(b);
            let stack = map_states(descr, None, b, stack);
            let ob = lean_apply_1(to_olean, b);
            let g = reuse(ecell, 0, [ob], 0);
            let ne = lean_alloc_ctor(1, 2, 0);
            lean_ctor_set(ne, 0, g);
            lean_ctor_set(ne, 1, new_entries);
            lean_dec(descr);
            StateStack::from_raw(reuse(scell, 0, [stack, scoped, ne], 0))
        } else {
            let ([ns, b], ecell) = reset::<2>(e);
            lean_inc(b);
            lean_inc(b);
            let stack = map_states(descr, Some(ns), b, stack);
            lean_inc(ns);
            let scoped =
                slean_lean_l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg(scoped, ns, b);
            let ob = lean_apply_1(to_olean, b);
            let g = reuse(ecell, 1, [ns, ob], 0);
            let ne = lean_alloc_ctor(1, 2, 0);
            lean_ctor_set(ne, 0, g);
            lean_ctor_set(ne, 1, new_entries);
            lean_dec(descr);
            StateStack::from_raw(reuse(scell, 0, [stack, scoped, ne], 0))
        }
    }
}

/// `stateStack.map fun s => { s with state := descr.addEntry s.state b }` (global, `ns = None`), or
/// the same through `noteScopeChange` on the states where `ns` is active (scoped), as `List.mapTR`
/// runs it: each cell and state reset and reused, then `List.reverse` (Lean's). `descr` is
/// borrowed; `b` and `l` are owned.
unsafe fn map_states(descr: O, ns: Option<O>, b: O, l: O) -> O {
    unsafe extern "C" {
        fn l_List_reverse___redArg(l: O) -> O;
    }
    unsafe {
        let off = 3 * std::mem::size_of::<usize>() as u32;
        let add_entry = lean_ctor_get(descr, 4);
        let mut acc = lean_box(0);
        let mut l = l;
        while !lean_is_scalar(l) {
            let ([head, tail], cell) = reset::<2>(l);
            let active = match ns {
                None => true,
                Some(ns) => tracks_name(lean_ctor_get(head, 1), ns),
            };
            let head = if active {
                let delimits = lean_ctor_get_uint8(head, off);
                let changed = lean_ctor_get_uint8(head, off + 1);
                let ([st, act, decls], hcell) = reset::<3>(head);
                lean_inc(add_entry);
                lean_inc(b);
                let st = lean_apply_2(add_entry, st, b);
                let h = reuse(hcell, 0, [st, act, decls], 2);
                lean_ctor_set_uint8(h, off, delimits);
                lean_ctor_set_uint8(h, off + 1, changed);
                if ns.is_some() {
                    lean_inc(descr);
                    lean_inc(b);
                    note_scope_change(Descr::from_raw(descr), State::from_raw(h), Obj::from_raw(b))
                        .into_raw()
                } else {
                    h
                }
            } else {
                head
            };
            acc = reuse(cell, 1, [head, acc], 0);
            l = tail;
        }
        lean_dec(b);
        l_List_reverse___redArg(acc)
    }
}

/// `activeScopes.contains ns` (both borrowed).
unsafe fn tracks_name(active_scopes: O, ns: O) -> bool {
    unsafe { crate::std_data::tree_map::contains(crate::name::quick_cmp, active_scopes, ns) }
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

// The auto-param syntax (`by exact decl_name%`) of the `name` fields of `ScopedEnvExtension.Descr`
// and `SimpleScopedEnvExtension.Descr`: the structure instance elaborator evaluates it for a
// descriptor written without `name`. Copied from the original's meta initializer.
#[unsafe(no_mangle)]
pub static mut l_Lean_ScopedEnvExtension_Descr_name___autoParam: O = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_SimpleScopedEnvExtension_Descr_name___autoParam: O = std::ptr::null_mut();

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
    // As the compiled original, which inlines `PersistentEnvExtension.modifyState`: the
    // `{ ps with state := f ps.state }` closure, then `modifyStateCore` directly.
    let wrapper = closure(ps_state_lam as *const (), 2, [cast(f)]);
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
    unsafe {
        let to_env_ext = ext.ext().to_env_extension().clone();
        Obj::from_raw(
            l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(
                lean_box(0),
                to_env_ext.into_raw(),
                env.into_raw(),
                wrapper.into_raw(),
                lean_box(1),
                lean_box(0),
                record as u8,
            ),
        )
    }
}

/// `fun ps => { ps with state := f ps.state }`, reusing `ps` when it is exclusive.
unsafe extern "C" fn ps_state_lam(f: O, ps: O) -> O {
    unsafe {
        let imported = lean_ctor_get(ps, 0);
        let state = lean_ctor_get(ps, 1);
        if lean_is_exclusive(ps) {
            let st = lean_apply_1(f, state);
            lean_ctor_set(ps, 1, st);
            return ps;
        }
        lean_inc(imported);
        lean_inc(state);
        lean_dec(ps);
        let st = lean_apply_1(f, state);
        let r = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(r, 0, imported);
        lean_ctor_set(r, 1, st);
        r
    }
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
    let rest = rest.clone();
    let changed = top.scope_changed();
    let decls = top.scope_changed_decls().clone();
    // Released before the update, as in the compiled original.
    drop(s);
    let f = closure(set_stack_lam as *const (), 2, [rest.0]);
    modify_scopes(&ext, env, changed, f, decls)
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

/// `ScopedEnvExtension.addEntry`
pub fn add_entry(ext: Ext, env: Obj, b: Obj) -> Obj {
    let e = Entry::global(b.clone());
    add_entry_inline(&ext, env, e, b)
}

/// `ScopedEnvExtension.addScopedEntry`
pub fn add_scoped_entry(ext: Ext, env: Obj, namespace_name: Name, b: Obj) -> Obj {
    let e = Entry::scoped(namespace_name, b.clone());
    add_entry_inline(&ext, env, e, b)
}

/// `ext.ext.addEntry (log := .decl (entryDecl? b)) env e` as the compiled originals inline it:
/// the `{ s with state := addEntryFn s.state e }` closure, the declaration name, the logged
/// change when the extension logs writes, then `modifyStateCore` directly.
fn add_entry_inline(ext: &Ext, env: Obj, e: Entry, b: Obj) -> Obj {
    let pext = ext.ext();
    let to_env = pext.to_env_extension().clone();
    let add_entry_fn: Obj = cast(pext.add_entry_fn().clone());
    let async_mode: Obj = cast(to_env.async_mode().clone());
    let log_writes = to_env.log_writes();
    let f = closure(add_entry_lam as *const (), 3, [add_entry_fn, cast(e)]);
    let decl_name: Obj = match ext.descr().entry_decl_q().get() {
        Some(decl) => app1(decl, b),
        None => {
            drop(b);
            cast(anonymous())
        }
    };
    unsafe {
        let env = if log_writes {
            l_Lean_Environment_logDeclChange(env.into_raw(), decl_name.into_raw())
        } else {
            drop(decl_name);
            env.into_raw()
        };
        Obj::from_raw(
            l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(
                lean_box(0),
                to_env.into_raw(),
                env,
                f.into_raw(),
                async_mode.as_raw(),
                lean_box(0),
                1,
            ),
        )
    }
}

/// `fun s => { s with state := addEntryFn s.state e }`, reusing `s` when it is exclusive.
unsafe extern "C" fn add_entry_lam(add_entry_fn: O, e: O, s: O) -> O {
    unsafe {
        let imported = lean_ctor_get(s, 0);
        let state = lean_ctor_get(s, 1);
        if lean_is_exclusive(s) {
            let st = lean_apply_2(add_entry_fn, state, e);
            lean_ctor_set(s, 1, st);
            return s;
        }
        lean_inc(imported);
        lean_inc(state);
        lean_dec(s);
        let st = lean_apply_2(add_entry_fn, state, e);
        let r = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(r, 0, imported);
        lean_ctor_set(r, 1, st);
        r
    }
}

/// `stateStackModify`: adds `b` to the top state and, through scopes that do not delimit local
/// entries, to the states below.
pub fn state_stack_modify(ext: Ext, states: List<State>, b: Obj) -> List<State> {
    // As the compiled original: each cons cell and state is reset and reused, and the state
    // moves into `addEntry` (in place when it was exclusive).
    unsafe {
        let st = states.into_raw();
        if lean_is_scalar(st) {
            return List::from_raw(st);
        }
        let descr: Descr = ext.descr().clone();
        let ([head, tail], cell) = reset::<2>(st);
        let add_entry = descr.add_entry().clone();
        let off = 3 * std::mem::size_of::<usize>() as u32;
        let delimits = lean_ctor_get_uint8(head, off);
        let scope_changed = lean_ctor_get_uint8(head, off + 1);
        let ([state, active, decls], hcell) = reset::<3>(head);
        let state = lean_apply_2(add_entry.into_raw(), state, b.clone().into_raw());
        let h = reuse(hcell, 0, [state, active, decls], 2);
        lean_ctor_set_uint8(h, off, delimits);
        lean_ctor_set_uint8(h, off + 1, scope_changed);
        let top = note_scope_change(descr, State::from_raw(h), b.clone()).into_raw();
        let bot = if lean_ctor_get_uint8(top, off) == 0 {
            state_stack_modify(ext, List::from_raw(tail), b).into_raw()
        } else {
            tail
        };
        List::from_raw(reuse(cell, 1, [top, bot], 0))
    }
}

/// `ScopedEnvExtension.addLocalEntry`
pub fn add_local_entry(ext: Ext, env: Obj, b: Obj) -> Obj {
    // As the compiled original, which inlines `PersistentEnvExtension.modifyState` (`.local`):
    // one closure over the extension state, the declaration name, the logged change, then
    // `modifyStateCore`.
    let decl: Option<Closure> = ext.descr().entry_decl_q().get().cloned();
    let pext = ext.ext().clone();
    let f = closure(add_local_lam as *const (), 3, [ext.0, b.clone()]);
    let decl_name: Obj = match decl {
        Some(d) => app1(&d, b),
        None => {
            drop(b);
            cast(anonymous())
        }
    };
    let to_env = pext.to_env_extension().clone();
    unsafe {
        let env = if to_env.log_writes() {
            l_Lean_Environment_logDeclChange(env.into_raw(), decl_name.into_raw())
        } else {
            drop(decl_name);
            env.into_raw()
        };
        Obj::from_raw(
            l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(
                lean_box(0),
                to_env.into_raw(),
                env,
                f.into_raw(),
                lean_box(1),
                lean_box(0),
                1,
            ),
        )
    }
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
    // As the compiled original: the state is released before the update, so that
    // `modifyStateCore` finds it as shared as Lean does; the top state is copied once, then each
    // scoped entry updates that copy in place.
    let s = pext_get_state(ext.ext(), env.clone(), &AsyncMode::local(), false);
    let Some((top, stack)) = s.state_stack().view() else {
        return env;
    };
    let (top, stack): (State, List<State>) = (top.clone(), stack.clone());
    let scoped = s.scoped_entries().clone();
    drop(s);
    if name_set_contains(top.active_scopes(), &namespace_name) {
        return env;
    }
    let active_scopes = name_set_insert(top.active_scopes().clone(), namespace_name.clone());
    let bs = unsafe { smap::find(&SMAP_OPS, scoped.as_raw(), namespace_name.as_raw()) };
    drop(scoped);
    let descr = ext.descr().clone();
    let off = 3 * std::mem::size_of::<usize>() as u32;
    let (top, decls, has_bs) = match bs {
        None => (top.with_active_scopes(active_scopes), empty_array(), false),
        Some(bs) => unsafe {
            let mut entries: Vec<O> = Vec::new();
            persistent_array::for_each(bs, &mut |b| {
                lean_inc(b);
                entries.push(b)
            });
            lean_dec(bs);
            let mut t = top
                .with_active_scopes(active_scopes)
                .with_delimits_local(true)
                .into_raw();
            for &b in &entries {
                let delimits = lean_ctor_get_uint8(t, off);
                let changed = lean_ctor_get_uint8(t, off + 1);
                let ([st, active, sdecls], cell) = reset::<3>(t);
                lean_inc(b);
                let st = lean_apply_2(descr.add_entry().clone().into_raw(), st, b);
                let h = reuse(cell, 0, [st, active, sdecls], 2);
                lean_ctor_set_uint8(h, off, delimits);
                lean_ctor_set_uint8(h, off + 1, changed);
                lean_inc(b);
                t = note_scope_change(descr.clone(), State::from_raw(h), Obj::from_raw(b))
                    .into_raw();
            }
            let decls: Array<Name> = match descr.entry_decl_q().get() {
                Some(decl) => Array::from_vec(
                    entries
                        .iter()
                        .map(|&b| {
                            lean_inc(b);
                            cast::<Name>(app1(decl, Obj::from_raw(b)))
                        })
                        .collect(),
                ),
                None => empty_array(),
            };
            for b in entries {
                lean_dec(b);
            }
            (State::from_raw(t), decls, true)
        },
    };
    let f = closure(set_stack_lam as *const (), 2, [List::cons(top, stack).0]);
    modify_scopes(&ext, env, has_bs, f, decls)
}

/// `ScopedEnvExtension.modifyState`
pub fn modify_state(ext: Ext, env: Obj, f: Obj) -> Obj {
    // As the compiled original, which inlines `PersistentEnvExtension.modifyState`: one closure
    // over the extension state, then `modifyStateCore`.
    let descr: Obj = cast(ext.descr().clone());
    let to_env = ext.ext().to_env_extension().clone();
    drop(ext);
    let async_mode: Obj = cast(to_env.async_mode().clone());
    let lam = closure(modify_state_lam as *const (), 3, [f, descr]);
    unsafe {
        let env = if to_env.log_writes() {
            let e = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(
                lean_box(0),
                to_env.clone().into_raw(),
                env.as_raw(),
            );
            drop(env);
            e
        } else {
            env.into_raw()
        };
        Obj::from_raw(
            l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(
                lean_box(0),
                to_env.into_raw(),
                env,
                lam.into_raw(),
                async_mode.as_raw(),
                lean_box(0),
                1,
            ),
        )
    }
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
/// `fun ps => { ps with state := { ps.state with stateStack := stateStackModify ext … b } }`,
/// resetting and reusing `ps` and its state as the compiled original does.
unsafe extern "C" fn add_local_lam(ext: O, b: O, ps: O) -> O {
    unsafe {
        let ([imported, state], cell) = reset::<2>(ps);
        let ([stack, scoped, new_entries], scell) = reset::<3>(state);
        let stack = state_stack_modify(Ext::from_raw(ext), List::from_raw(stack), Obj::from_raw(b));
        let state = reuse(scell, 0, [stack.into_raw(), scoped, new_entries], 0);
        reuse(cell, 0, [imported, state], 0)
    }
}

/// `modifyState`'s update, over the extension state: `f` on the top state, which may now
/// differ from the enclosing scope's; `ps`, its state, the stack's cell and the top state are
/// reset and reused as in the compiled original.
unsafe extern "C" fn modify_state_lam(f: O, descr: O, ps: O) -> O {
    unsafe {
        let state = lean_ctor_get(ps, 1);
        if lean_is_scalar(lean_ctor_get(state, 0)) {
            lean_dec(f);
            lean_dec(descr);
            return ps;
        }
        let ([imported, state], cell) = reset::<2>(ps);
        let ([stack, scoped, new_entries], scell) = reset::<3>(state);
        let ([head, tail], ccell) = reset::<2>(stack);
        let off = 3 * std::mem::size_of::<usize>() as u32;
        let delimits = lean_ctor_get_uint8(head, off);
        let scope_changed = lean_ctor_get_uint8(head, off + 1);
        let ([st, active, decls], hcell) = reset::<3>(head);
        let changed = if scope_changed == 0 {
            tracks_scopes(&Descr::from_raw(descr)) as u8
        } else {
            lean_dec(descr);
            scope_changed
        };
        let st = lean_apply_1(f, st);
        let h = reuse(hcell, 0, [st, active, decls], 2);
        lean_ctor_set_uint8(h, off, delimits);
        lean_ctor_set_uint8(h, off + 1, changed);
        let stack = reuse(ccell, 1, [h, tail], 0);
        let state = reuse(scell, 0, [stack, scoped, new_entries], 0);
        reuse(cell, 0, [imported, state], 0)
    }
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

// `Lean.pushScope`, `popScope`, `setDelimitsLocal` and `activateScoped`, monad-generic loops over
// every scoped extension, stay Lean's: their continuations allocate as `Array.forIn` does, which a
// Rust loop did not match (one heartbeat more per extension). Each extension's own
// update is the Rust port above.
slean_leanobj::forward! {
    fn l_Lean_pushScope___redArg(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object) -> *mut lean_object;
    fn l_Lean_pushScope(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object) -> *mut lean_object;
    fn l_Lean_popScope___redArg(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object) -> *mut lean_object;
    fn l_Lean_popScope(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object) -> *mut lean_object;
    fn l_Lean_setDelimitsLocal___redArg(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object) -> *mut lean_object;
    fn l_Lean_setDelimitsLocal(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object) -> *mut lean_object;
    fn l_Lean_activateScoped___redArg(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object) -> *mut lean_object;
    fn l_Lean_activateScoped(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object) -> *mut lean_object;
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
    globals: [
        l_Lean_scopedEnvExtensionsRef,
        l_Lean_ScopedEnvExtension_Descr_name___autoParam,
        l_Lean_SimpleScopedEnvExtension_Descr_name___autoParam,
    ];
    aliases: [];
    runtime: |_| unsafe {
        // `builtin_initialize scopedEnvExtensionsRef : IO.Ref (Array ...) ← IO.mkRef #[]`
        let r = lean_st_mk_ref(lean_mk_empty_array());
        lean_mark_persistent(r);
        l_Lean_scopedEnvExtensionsRef = r;
        None
    };
    meta: |b| unsafe {
        // The original's meta initializer sets the auto-param syntax (in its own, renamed
        // globals); the port's globals take the same objects (spec 017 FR7).
        type F = unsafe extern "C" fn(u8) -> O;
        let r = slean_leanobj::original!(F, "meta_initialize_Lean_ScopedEnvExtension")(b);
        if lean_io_result_is_error(r) {
            return Some(r);
        }
        lean_dec(r);
        use slean_leanobj::port::original_global_value as orig;
        l_Lean_ScopedEnvExtension_Descr_name___autoParam =
            orig("l_Lean_ScopedEnvExtension_Descr_name___autoParam");
        l_Lean_SimpleScopedEnvExtension_Descr_name___autoParam =
            orig("l_Lean_SimpleScopedEnvExtension_Descr_name___autoParam");
        None
    };
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = vec![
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
        l_Lean_registerSimpleScopedEnvExtension as *const (),
        l_Lean_registerSimpleScopedEnvExtension___boxed as *const (),
        l_Lean_registerSimpleScopedEnvExtension___redArg___boxed as *const (),
        l_Lean_instInhabitedScopedEnvExtension as *const (),
        l_Lean_instInhabitedScopedEnvExtension_default as *const (),
        l_Lean_instInhabitedScopedEnvExtension_default___redArg as *const (),
        &raw const l_Lean_scopedEnvExtensionsRef as *const (),
        &raw const l_Lean_ScopedEnvExtension_Descr_name___autoParam as *const (),
        &raw const l_Lean_SimpleScopedEnvExtension_Descr_name___autoParam as *const (),
        runtime_initialize_Lean_ScopedEnvExtension as *const (),
        meta_initialize_Lean_ScopedEnvExtension as *const (),
        initialize_Lean_ScopedEnvExtension as *const (),
    ];
    v.extend(forwarders());
    v
}
