//! Lean/EnvExtension.lean
//!
//! Further environment extension API over `Lean.Environment`'s primitives: simple persistent
//! extensions (a list of entries and a state), tag extensions (a set of declaration names) and
//! map extensions (a map from declaration names). The declaration-keyed accessors record their key
//! for incremental elaboration rather than the whole state they read (INCREMENTAL.md 11).

#![allow(non_snake_case, clippy::missing_safety_doc, clippy::too_many_arguments)]

use crate::abi::*;
use crate::std_data::tree_map;
use lean_abi::init::data::format::basic::Format;
use lean_abi::{Handle, Obj, Str};
use slean_rt::lean::*;

pub const MODULE: &str = "Lean.EnvExtension";

// ---------------------------------------------------------------------------------------------
// ABI: calls into compiled Lean
// ---------------------------------------------------------------------------------------------

unsafe extern "C" {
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
    fn l_Lean_PersistentEnvExtension_addEntry___redArg(
        ext: O,
        env: O,
        b: O,
        async_mode: O,
        async_decl: O,
        log: O,
    ) -> O;
    fn l_Lean_PersistentEnvExtension_getModuleEntries___redArg(
        inst: O,
        ext: O,
        env: O,
        m: O,
        level: u8,
    ) -> O;
    fn l_Lean_Environment_getModuleIdxFor_x3f(env: O, n: O) -> O;
    fn l_Lean_registerPersistentEnvExtensionUnsafe___redArg(descr: O) -> O;
    fn l_Lean_takeNewEntries___redArg(new_entries: O, old_entries: O) -> O;
    fn l_Lean_Environment_allImportedModuleNames(env: O) -> O;
    fn l_Lean_instInhabitedPersistentEnvExtension___redArg() -> O;
    fn l_Lean_Name_toString(n: O, escape: u8) -> O;
    fn l_mkPanicMessageWithDecl(module: O, decl: O, line: O, col: O, msg: O) -> O;
}

/// `PersistentEnvExtension` fields: toEnvExtension, name, addImportedFn, addEntryFn,
/// exportEntriesFn, statsFn. `EnvExtension` fields: idx, mkInitial, asyncMode, replay?, name,
/// genIdx?.
const P_TO_ENV_EXT: u32 = 0;
const P_NAME: u32 = 1;
const E_ASYNC_MODE: u32 = 2;
const E_NAME: u32 = 4;

/// `ext.toEnvExtension.asyncMode` (borrowed).
unsafe fn async_mode_of(ext: O) -> O {
    unsafe { lean_ctor_get(lean_ctor_get(ext, P_TO_ENV_EXT), E_ASYNC_MODE) }
}

/// The recording key of an extension: its `EnvExtension`'s name, as `getState` records it.
unsafe fn ext_fp(ext: O) -> u128 {
    unsafe {
        slean_leanobj::fingerprint::name_fp(lean_ctor_get(lean_ctor_get(ext, P_TO_ENV_EXT), E_NAME))
    }
}

/// `toString n`
fn name_str(n: O) -> String {
    unsafe {
        lean_inc(n);
        let s: Str = Str::from_raw(l_Lean_Name_toString(n, 1));
        s.as_str().to_string()
    }
}

/// `panic! msg` at `decl` (`line:col` of Lean/EnvExtension.lean) in a definition whose
/// `Inhabited Environment` instance is `⟨env⟩`: the message, and `env` returned.
fn panic_env(env: O, decl: &str, line: usize, col: usize, msg: &str) -> O {
    unsafe {
        let m = l_mkPanicMessageWithDecl(
            Str::new("Lean.EnvExtension").as_raw(),
            Str::new(decl).as_raw(),
            lean_usize_to_nat(line),
            lean_usize_to_nat(col),
            Str::new(msg).as_raw(),
        );
        let r = lean_panic_fn_borrowed(env, m);
        lean_dec(env);
        r
    }
}

/// `ext.getState (asyncMode) (asyncDecl) env` without recording the whole-state read (the caller
/// records its key); `inst` is the state's `Inhabited` instance.
unsafe fn get_state_unrecorded(inst: O, ext: O, env: O, async_mode: O, async_decl: O) -> O {
    slean_record::unrecorded(|| unsafe {
        l_Lean_PersistentEnvExtension_getState___redArg(inst, ext, env, async_mode, async_decl, 0)
    })
}

/// `Inhabited (List Name × NameSet)`: a tag extension's state default.
unsafe fn tag_state_default() -> O {
    unsafe { simple_state_inst(lean_box(1)) }
}

/// `Array.binSearchAux lt id as k`: an element neither less nor greater than the key (`lt_k a`:
/// `a < k`, `k_lt a`: `k < a`), over the whole array.
unsafe fn bin_search(as_: O, lt_k: impl Fn(O) -> bool, k_lt: impl Fn(O) -> bool) -> Option<O> {
    unsafe {
        let n = lean_array_size(as_);
        if n == 0 {
            return None;
        }
        let (mut lo, mut hi) = (0usize, n - 1);
        loop {
            let m = (lo + hi) / 2;
            let a = lean_array_get_core(as_, m);
            if lt_k(a) {
                if m + 1 <= hi {
                    lo = m + 1;
                } else {
                    return None;
                }
            } else if k_lt(a) {
                if m == 0 || m - 1 < lo {
                    return None;
                }
                hi = m - 1;
            } else {
                return Some(a);
            }
        }
    }
}

fn quick_lt(a: O, b: O) -> bool {
    unsafe { crate::name::quick_cmp(a, b) == std::cmp::Ordering::Less }
}

// ---------------------------------------------------------------------------------------------
// The module (Lean/EnvExtension.lean, in its order)
// ---------------------------------------------------------------------------------------------

/// `mkStateFromImportedEntries addEntryFn initState as`
pub fn mk_state_from_imported_entries(add_entry_fn: O, init_state: O, as_: O) -> O {
    unsafe {
        let mut r = init_state;
        for i in 0..lean_array_size(as_) {
            let es = lean_array_get_core(as_, i);
            for j in 0..lean_array_size(es) {
                let e = lean_array_get_core(es, j);
                lean_inc(add_entry_fn);
                lean_inc(e);
                r = lean_apply_2(add_entry_fn, r, e);
            }
        }
        lean_dec(add_entry_fn);
        lean_dec(as_);
        r
    }
}

/// `SimplePersistentEnvExtension.replayOfFilter p addEntryFn newEntries _ s`: the new entries `p s`
/// keeps, and the state with them added.
pub fn replay_of_filter(p: O, add_entry_fn: O, new_entries: O, s: O) -> O {
    unsafe {
        let mut kept: Vec<O> = Vec::new();
        let mut l = new_entries;
        while !lean_is_scalar(l) {
            let a = lean_ctor_get(l, 0);
            lean_inc(p);
            lean_inc(s);
            lean_inc(a);
            let keep = lean_apply_2(p, s, a);
            if lean_unbox(keep) != 0 {
                lean_inc(a);
                kept.push(a);
            }
            l = lean_ctor_get(l, 1);
        }
        lean_dec(new_entries);
        lean_dec(p);
        let mut list = lean_box(0);
        for &a in kept.iter().rev() {
            let c = lean_alloc_ctor(1, 2, 0);
            lean_ctor_set(c, 0, a);
            lean_ctor_set(c, 1, list);
            list = c;
        }
        let mut st = s;
        for &a in &kept {
            lean_inc(add_entry_fn);
            lean_inc(a);
            st = lean_apply_2(add_entry_fn, st, a);
        }
        lean_dec(add_entry_fn);
        let r = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(r, 0, list);
        lean_ctor_set(r, 1, st);
        r
    }
}

/// `registerSimplePersistentEnvExtension descr`: `IO (SimplePersistentEnvExtension α σ)`.
pub fn register_simple_persistent_env_extension(descr: O) -> O {
    unsafe {
        let field = |i: u32| {
            let o = lean_ctor_get(descr, i);
            lean_inc(o);
            Obj::from_raw(o)
        };
        let name = field(0);
        let add_entry_fn = field(1);
        let add_imported_fn = field(2);
        let to_array_fn = field(3);
        let export_ex = field(4);
        let async_mode = field(5);
        let replay = field(6);
        let log_writes = lean_ctor_get_uint8(descr, 8 * 7);
        lean_dec(descr);
        // `mkInitial := pure ([], descr.addImportedFn #[])`: the state is computed now.
        lean_inc(add_imported_fn.as_raw());
        let initial = Obj::from_raw(lean_apply_1(
            add_imported_fn.as_raw(),
            empty_array::<Obj>().into_raw(),
        ));
        let initial = Obj::ctor(0, [Obj::boxed(0), initial], 0);
        let mk_initial = closure(return_lam as *const (), 2, [initial]);
        let add_imported = closure(simple_add_imported_lam as *const (), 4, [add_imported_fn]);
        let add_entry = closure(simple_add_entry_lam as *const (), 3, [add_entry_fn]);
        let export = closure(simple_export_lam as *const (), 4, [export_ex, to_array_fn]);
        let stats = closure(simple_stats_lam as *const (), 1, []);
        let replay_q = if replay.is_scalar() {
            Obj::boxed(0)
        } else {
            let f: Obj = replay.field::<Obj>(0).clone();
            Obj::ctor(
                1,
                [closure(simple_replay_lam as *const (), 5, [f]).into_obj()],
                0,
            )
        };
        let mut core = Obj::ctor(
            0,
            [
                name,
                mk_initial.into_obj(),
                add_imported.into_obj(),
                add_entry.into_obj(),
                export.into_obj(),
                stats.into_obj(),
                async_mode,
                replay_q,
            ],
            2,
        );
        core.set_scalar::<u8>(64, 0); // trackGen := false
        core.set_scalar::<u8>(65, log_writes);
        let pdescr = Obj::ctor(
            0,
            [
                core,
                closure(empty_array_lam as *const (), 1, []).into_obj(),
            ],
            0,
        );
        l_Lean_registerPersistentEnvExtensionUnsafe___redArg(pdescr.into_raw())
    }
}

/// `SimplePersistentEnvExtension.getEntries` (`ext`, `asyncMode` borrowed)
pub fn simple_get_entries(inst: O, ext: O, env: O, async_mode: O) -> O {
    unsafe {
        let s = l_Lean_PersistentEnvExtension_getState___redArg(
            simple_state_inst(inst),
            ext,
            env,
            async_mode,
            lean_box(0),
            0,
        );
        let r = lean_ctor_get(s, 0);
        lean_inc(r);
        lean_dec(s);
        r
    }
}

/// `SimplePersistentEnvExtension.getState` (`ext`, `asyncMode` borrowed)
pub fn simple_get_state(inst: O, ext: O, env: O, async_mode: O, async_decl: O) -> O {
    unsafe {
        let s = l_Lean_PersistentEnvExtension_getState___redArg(
            simple_state_inst(inst),
            ext,
            env,
            async_mode,
            async_decl,
            0,
        );
        let r = lean_ctor_get(s, 1);
        lean_inc(r);
        lean_dec(s);
        r
    }
}

/// `Inhabited (List α × σ)` from `Inhabited σ`: `([], default)`.
unsafe fn simple_state_inst(inst: O) -> O {
    unsafe {
        let p = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(p, 0, lean_box(0));
        lean_ctor_set(p, 1, inst);
        p
    }
}

/// `SimplePersistentEnvExtension.setState ext env s`
pub fn simple_set_state(ext: O, env: O, s: O) -> O {
    unsafe {
        let f = closure(set_snd_lam as *const (), 2, [Obj::from_raw(s)]);
        let am = async_mode_of(ext);
        l_Lean_PersistentEnvExtension_modifyState___redArg(
            ext,
            env,
            f.into_raw(),
            am,
            lean_box(0),
            1,
            lean_box(0),
        )
    }
}

/// `SimplePersistentEnvExtension.modifyState ext env f`
pub fn simple_modify_state(ext: O, env: O, f: O) -> O {
    unsafe {
        let g = closure(map_snd_lam as *const (), 2, [Obj::from_raw(f)]);
        let am = async_mode_of(ext);
        l_Lean_PersistentEnvExtension_modifyState___redArg(
            ext,
            env,
            g.into_raw(),
            am,
            lean_box(0),
            1,
            lean_box(0),
        )
    }
}

/// `mkTagDeclarationExtension name asyncMode logWrites`
pub fn mk_tag_declaration_extension(name: O, async_mode: O, log_writes: u8) -> O {
    unsafe {
        let replay = closure(tag_replay_lam as *const (), 3, []);
        let mut d = Obj::ctor(
            0,
            [
                Obj::from_raw(name),
                closure(tag_add_entry_lam as *const (), 2, []).into_obj(),
                closure(tag_add_imported_lam as *const (), 1, []).into_obj(),
                closure(tag_to_array_lam as *const (), 1, []).into_obj(),
                Obj::boxed(0),
                Obj::from_raw(async_mode),
                Obj::ctor(1, [replay.into_obj()], 0),
            ],
            1,
        );
        d.set_scalar::<u8>(56, log_writes);
        register_simple_persistent_env_extension(d.into_raw())
    }
}

/// `TagDeclarationExtension.instInhabited`
#[unsafe(no_mangle)]
pub static mut l_Lean_TagDeclarationExtension_instInhabited: O = std::ptr::null_mut();

/// `TagDeclarationExtension.instInhabited._aux_1` (the same object).
#[unsafe(no_mangle)]
pub static mut l_Lean_TagDeclarationExtension_instInhabited___aux__1: O = std::ptr::null_mut();

// The auto-param syntax (`by exact decl_name%`) of `SimplePersistentEnvExtensionDescr.name` and of
// the `name` arguments of `mkTagDeclarationExtension`/`mkMapDeclarationExtension`: the elaborator
// evaluates them when a user omits the name. Copied from the original's meta initializer.
#[unsafe(no_mangle)]
pub static mut l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam: O = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_mkTagDeclarationExtension___auto__1: O = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_mkMapDeclarationExtension___auto__3: O = std::ptr::null_mut();

/// `TagDeclarationExtension.tag ext env declName`
pub fn tag(ext: O, env: O, decl_name: O) -> O {
    unsafe {
        if lean_is_scalar(decl_name) {
            lean_dec(ext);
            return env;
        }
        let idx = l_Lean_Environment_getModuleIdxFor_x3f(env, decl_name);
        if !lean_is_scalar(idx) {
            // `assert!`: the panic's value (`env`) is the result.
            lean_dec(idx);
            lean_dec(ext);
            lean_dec(decl_name);
            return panic_env(
                env,
                "Lean.TagDeclarationExtension.tag",
                120,
                4,
                "assertion violation: env.getModuleIdxFor? declName |>.isNone -- See comment at `TagDeclarationExtension`\n    -- Only the state visible on this branch, as in `MapDeclarationExtension.insert`: a tag added on\n    -- the still-running branch of `declName` is missed, which only costs a superfluous log entry.\n    ",
            );
        }
        let fp = ext_fp(ext);
        let key = || slean_leanobj::fingerprint::name_fp(decl_name);
        if slean_record::active() {
            slean_record::record_ext_key(fp, key());
        }
        lean_inc(env);
        let s = get_state_unrecorded(tag_state_default(), ext, env, lean_box(1), lean_box(0));
        let present = tree_map::contains(crate::name::quick_cmp, lean_ctor_get(s, 1), decl_name);
        lean_dec(s);
        if present {
            lean_dec(ext);
            lean_dec(decl_name);
            return env;
        }
        // `ext.addEntry (asyncDecl := declName) (log := .decl declName) env declName`
        slean_record::write_ext_key(fp, key(), key());
        lean_inc(decl_name);
        lean_inc(decl_name);
        let log = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(log, 0, decl_name);
        let am = async_mode_of(ext);
        lean_inc(am);
        let r = slean_record::unrecorded(|| {
            l_Lean_PersistentEnvExtension_addEntry___redArg(ext, env, decl_name, am, decl_name, log)
        });
        lean_dec(am);
        r
    }
}

/// `TagDeclarationExtension.isTagged ext env declName asyncMode` (`ext`, `asyncMode` borrowed)
pub fn is_tagged(ext: O, env: O, decl_name: O, async_mode: O) -> bool {
    unsafe {
        let idx = l_Lean_Environment_getModuleIdxFor_x3f(env, decl_name);
        if lean_is_scalar(idx) {
            if slean_record::active() {
                slean_record::record_ext_key(
                    ext_fp(ext),
                    slean_leanobj::fingerprint::name_fp(decl_name),
                );
            }
            lean_inc(decl_name);
            let s = get_state_unrecorded(tag_state_default(), ext, env, async_mode, decl_name);
            let r = tree_map::contains(crate::name::quick_cmp, lean_ctor_get(s, 1), decl_name);
            lean_dec(s);
            lean_dec(decl_name);
            r
        } else {
            let m = lean_ctor_get(idx, 0);
            let entries = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(
                tag_state_default(),
                ext,
                env,
                m,
                0,
            );
            lean_dec(idx);
            lean_dec(env);
            let r = bin_search(
                entries,
                |a| quick_lt(a, decl_name),
                |a| quick_lt(decl_name, a),
            )
            .is_some();
            lean_dec(entries);
            lean_dec(decl_name);
            r
        }
    }
}

/// `mkMapDeclarationExtension name asyncMode logWrites exportEntriesFn`
pub fn mk_map_declaration_extension(
    name: O,
    async_mode: O,
    log_writes: u8,
    export_entries_fn: O,
) -> O {
    unsafe {
        let mut core = Obj::ctor(
            0,
            [
                Obj::from_raw(name),
                closure(return_lam as *const (), 2, [Obj::boxed(1)]).into_obj(),
                closure(map_add_imported_lam as *const (), 3, []).into_obj(),
                closure(map_add_entry_lam as *const (), 2, []).into_obj(),
                closure(
                    map_export_lam as *const (),
                    3,
                    [Obj::from_raw(export_entries_fn)],
                )
                .into_obj(),
                closure(nil_format_lam as *const (), 1, []).into_obj(),
                Obj::from_raw(async_mode),
                Obj::ctor(
                    1,
                    [closure(map_replay_lam as *const (), 4, []).into_obj()],
                    0,
                ),
            ],
            2,
        );
        core.set_scalar::<u8>(64, 0);
        core.set_scalar::<u8>(65, log_writes);
        let pdescr = Obj::ctor(
            0,
            [
                core,
                closure(empty_array_lam as *const (), 1, []).into_obj(),
            ],
            0,
        );
        l_Lean_registerPersistentEnvExtensionUnsafe___redArg(pdescr.into_raw())
    }
}

/// `MapDeclarationExtension.insert ext env declName val allowOverwrite`
pub fn map_insert(ext: O, env: O, decl_name: O, val: O, allow_overwrite: bool) -> O {
    unsafe {
        let idx = l_Lean_Environment_getModuleIdxFor_x3f(env, decl_name);
        if !lean_is_scalar(idx) {
            let m = lean_ctor_get(idx, 0);
            let names = l_Lean_Environment_allImportedModuleNames(env);
            let mod_name = if lean_is_scalar(m) && lean_unbox(m) < lean_array_size(names) {
                name_str(lean_array_get_core(names, lean_unbox(m)))
            } else {
                "[anonymous]".to_string()
            };
            lean_dec(names);
            let msg = format!(
                "cannot insert `{}` into `{}`, it is not defined in the current module but in `{mod_name}`",
                name_str(decl_name),
                name_str(lean_ctor_get(ext, P_NAME))
            );
            lean_dec(idx);
            lean_dec(val);
            lean_dec(decl_name);
            lean_dec(ext);
            return panic_env(env, "Lean.MapDeclarationExtension.insert", 179, 4, &msg);
        }
        let fp = ext_fp(ext);
        let key = || slean_leanobj::fingerprint::name_fp(decl_name);
        if !allow_overwrite {
            if slean_record::active() {
                slean_record::record_ext_key(fp, key());
            }
            lean_inc(env);
            let s = get_state_unrecorded(lean_box(1), ext, env, lean_box(1), lean_box(0));
            let present = tree_map::contains(crate::name::quick_cmp, s, decl_name);
            lean_dec(s);
            if present {
                let msg = format!(
                    "cannot insert `{}` into `{}`, it is already present; declaration-keyed extension entries are write-once (pass `allowOverwrite := true` if this update is intended)",
                    name_str(decl_name),
                    name_str(lean_ctor_get(ext, P_NAME))
                );
                lean_dec(val);
                lean_dec(decl_name);
                lean_dec(ext);
                return panic_env(env, "Lean.MapDeclarationExtension.insert", 186, 4, &msg);
            }
        }
        // `ext.addEntry (asyncDecl := declName) (log := .decl declName) env (declName, val)`
        if slean_record::recording_enabled() {
            let vfp = slean_record::entry_fp(val as *const u8).unwrap_or(slean_record::ABSENT);
            slean_record::write_ext_key(fp, key(), vfp);
        }
        lean_inc(decl_name);
        lean_inc(decl_name);
        let entry = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(entry, 0, decl_name);
        lean_ctor_set(entry, 1, val);
        let log = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(log, 0, decl_name);
        let am = async_mode_of(ext);
        lean_inc(am);
        let r = slean_record::unrecorded(|| {
            l_Lean_PersistentEnvExtension_addEntry___redArg(ext, env, entry, am, decl_name, log)
        });
        lean_dec(am);
        r
    }
}

/// `MapDeclarationExtension.find? ext env declName asyncMode level` (`ext`, `asyncMode` borrowed)
pub fn map_find(inst: O, ext: O, env: O, decl_name: O, async_mode: O, level: u8) -> O {
    unsafe {
        let idx = l_Lean_Environment_getModuleIdxFor_x3f(env, decl_name);
        if lean_is_scalar(idx) {
            lean_dec(inst);
            if slean_record::active() {
                slean_record::record_ext_key(
                    ext_fp(ext),
                    slean_leanobj::fingerprint::name_fp(decl_name),
                );
            }
            lean_inc(decl_name);
            let s = get_state_unrecorded(lean_box(1), ext, env, async_mode, decl_name);
            let r = match tree_map::get(crate::name::quick_cmp, s, decl_name) {
                Some(v) => {
                    lean_inc(v);
                    let o = lean_alloc_ctor(1, 1, 0);
                    lean_ctor_set(o, 0, v);
                    o
                }
                None => lean_box(0),
            };
            lean_dec(decl_name);
            lean_dec(s);
            r
        } else {
            let m = lean_ctor_get(idx, 0);
            let entries = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(
                lean_box(1),
                ext,
                env,
                m,
                level,
            );
            lean_dec(idx);
            lean_dec(env);
            let r = match bin_search(
                entries,
                |a| quick_lt(lean_ctor_get(a, 0), decl_name),
                |a| quick_lt(decl_name, lean_ctor_get(a, 0)),
            ) {
                Some(e) => {
                    let v = lean_ctor_get(e, 1);
                    lean_inc(v);
                    let o = lean_alloc_ctor(1, 1, 0);
                    lean_ctor_set(o, 0, v);
                    o
                }
                None => lean_box(0),
            };
            lean_dec(entries);
            lean_dec(decl_name);
            lean_dec(inst);
            r
        }
    }
}

/// `MapDeclarationExtension.contains ext env declName asyncMode` (`ext`, `asyncMode` borrowed)
pub fn map_contains(inst: O, ext: O, env: O, decl_name: O, async_mode: O) -> bool {
    unsafe {
        let idx = l_Lean_Environment_getModuleIdxFor_x3f(env, decl_name);
        if lean_is_scalar(idx) {
            lean_dec(inst);
            if slean_record::active() {
                slean_record::record_ext_key(
                    ext_fp(ext),
                    slean_leanobj::fingerprint::name_fp(decl_name),
                );
            }
            lean_inc(decl_name);
            let s = get_state_unrecorded(lean_box(1), ext, env, async_mode, decl_name);
            let r = tree_map::contains(crate::name::quick_cmp, s, decl_name);
            lean_dec(decl_name);
            lean_dec(s);
            r
        } else {
            let m = lean_ctor_get(idx, 0);
            let entries = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(
                lean_box(1),
                ext,
                env,
                m,
                0,
            );
            lean_dec(idx);
            lean_dec(env);
            let r = bin_search(
                entries,
                |a| quick_lt(lean_ctor_get(a, 0), decl_name),
                |a| quick_lt(decl_name, lean_ctor_get(a, 0)),
            )
            .is_some();
            lean_dec(entries);
            lean_dec(decl_name);
            lean_dec(inst);
            r
        }
    }
}

// ---------------------------------------------------------------------------------------------
// ABI: closures handed to Lean (fixed arguments first)
// ---------------------------------------------------------------------------------------------

/// `pure a` in `IO`
unsafe extern "C" fn return_lam(a: O, _w: O) -> O {
    unsafe { lean_io_result_mk_ok(a) }
}

/// `fun _ => #[]`
unsafe extern "C" fn empty_array_lam(x: O) -> O {
    unsafe {
        lean_dec(x);
        empty_array::<Obj>().into_raw()
    }
}

/// `fun as => pure ([], descr.addImportedFn as)` in `ImportM`
unsafe extern "C" fn simple_add_imported_lam(add_imported_fn: O, as_: O, ctx: O, _w: O) -> O {
    unsafe {
        lean_dec(ctx);
        let s = lean_apply_1(add_imported_fn, as_);
        let p = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(p, 0, lean_box(0));
        lean_ctor_set(p, 1, s);
        lean_io_result_mk_ok(p)
    }
}

/// `fun (entries, s) e => (e :: entries, descr.addEntryFn s e)`
unsafe extern "C" fn simple_add_entry_lam(add_entry_fn: O, s: O, e: O) -> O {
    unsafe {
        let entries = lean_ctor_get(s, 0);
        let st = lean_ctor_get(s, 1);
        lean_inc(entries);
        lean_inc(st);
        lean_dec(s);
        lean_inc(e);
        let cons = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(cons, 0, e);
        lean_ctor_set(cons, 1, entries);
        let st2 = lean_apply_2(add_entry_fn, st, e);
        let p = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(p, 0, cons);
        lean_ctor_set(p, 1, st2);
        p
    }
}

/// `List.reverse`
unsafe fn list_reverse(l: O) -> O {
    unsafe {
        let mut r = lean_box(0);
        let mut c = l;
        while !lean_is_scalar(c) {
            let h = lean_ctor_get(c, 0);
            lean_inc(h);
            let n = lean_alloc_ctor(1, 2, 0);
            lean_ctor_set(n, 0, h);
            lean_ctor_set(n, 1, r);
            r = n;
            c = lean_ctor_get(c, 1);
        }
        lean_dec(l);
        r
    }
}

/// `exportEntriesFnEx env s`: `fn env s.2 s.1.reverse`, or `.uniform (toArrayFn s.1.reverse)`.
unsafe extern "C" fn simple_export_lam(export_ex: O, to_array_fn: O, env: O, s: O) -> O {
    unsafe {
        let entries = lean_ctor_get(s, 0);
        let st = lean_ctor_get(s, 1);
        lean_inc(entries);
        lean_inc(st);
        lean_dec(s);
        let rev = list_reverse(entries);
        if lean_is_scalar(export_ex) {
            lean_dec(env);
            lean_dec(st);
            let a = lean_apply_1(to_array_fn, rev);
            lean_inc_n(a, 2);
            let r = lean_alloc_ctor(0, 3, 0);
            lean_ctor_set(r, 0, a);
            lean_ctor_set(r, 1, a);
            lean_ctor_set(r, 2, a);
            r
        } else {
            lean_dec(to_array_fn);
            let f = lean_ctor_get(export_ex, 0);
            lean_inc(f);
            lean_dec(export_ex);
            lean_apply_3(f, env, st, rev)
        }
    }
}

/// `fun s => format "number of local entries: " ++ format s.1.length`
unsafe extern "C" fn simple_stats_lam(s: O) -> O {
    unsafe {
        let mut n = 0usize;
        let mut c = lean_ctor_get(s, 0);
        while !lean_is_scalar(c) {
            n += 1;
            c = lean_ctor_get(c, 1);
        }
        lean_dec(s);
        Format::append(
            Format::text(Str::new("number of local entries: ")),
            Format::text(Str::new(&n.to_string())),
        )
        .into_raw()
    }
}

/// `fun oldState newState _ (entries, s) => let (newEntries, s) := replay (takeNewEntries
/// newState.1 oldState.1) newState.2 s; (newEntries ++ entries, s)`
unsafe extern "C" fn simple_replay_lam(
    replay: O,
    old_state: O,
    new_state: O,
    new_consts: O,
    st: O,
) -> O {
    unsafe {
        lean_dec(new_consts);
        let new_list = lean_ctor_get(new_state, 0);
        let new_s = lean_ctor_get(new_state, 1);
        lean_inc(new_list);
        lean_inc(new_s);
        lean_dec(new_state);
        let new_entries = l_Lean_takeNewEntries___redArg(new_list, lean_ctor_get(old_state, 0));
        lean_dec(old_state);
        let entries = lean_ctor_get(st, 0);
        let s = lean_ctor_get(st, 1);
        lean_inc(entries);
        lean_inc(s);
        lean_dec(st);
        let r = lean_apply_3(replay, new_entries, new_s, s);
        let ne = lean_ctor_get(r, 0);
        let s2 = lean_ctor_get(r, 1);
        lean_inc(ne);
        lean_inc(s2);
        lean_dec(r);
        // `newEntries ++ entries`
        let mut items: Vec<O> = Vec::new();
        let mut c = ne;
        while !lean_is_scalar(c) {
            let h = lean_ctor_get(c, 0);
            lean_inc(h);
            items.push(h);
            c = lean_ctor_get(c, 1);
        }
        lean_dec(ne);
        let mut l = entries;
        for &h in items.iter().rev() {
            let n = lean_alloc_ctor(1, 2, 0);
            lean_ctor_set(n, 0, h);
            lean_ctor_set(n, 1, l);
            l = n;
        }
        let p = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(p, 0, l);
        lean_ctor_set(p, 1, s2);
        p
    }
}

/// `fun ⟨entries, _⟩ => (entries, s)`
unsafe extern "C" fn set_snd_lam(s: O, p: O) -> O {
    unsafe {
        let entries = lean_ctor_get(p, 0);
        lean_inc(entries);
        lean_dec(p);
        let r = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(r, 0, entries);
        lean_ctor_set(r, 1, s);
        r
    }
}

/// `fun ⟨entries, s⟩ => (entries, f s)`
unsafe extern "C" fn map_snd_lam(f: O, p: O) -> O {
    unsafe {
        let entries = lean_ctor_get(p, 0);
        let s = lean_ctor_get(p, 1);
        lean_inc(entries);
        lean_inc(s);
        lean_dec(p);
        let r = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(r, 0, entries);
        lean_ctor_set(r, 1, lean_apply_1(f, s));
        r
    }
}

/// Tag extensions: `addImportedFn := fun _ => {}`
unsafe extern "C" fn tag_add_imported_lam(as_: O) -> O {
    unsafe {
        lean_dec(as_);
        lean_box(1)
    }
}

/// `addEntryFn := fun s n => s.insert n` (a `NameSet`: `TreeSet.insert` keeps a present element)
unsafe extern "C" fn tag_add_entry_lam(s: O, n: O) -> O {
    unsafe { l_Lean_NameSet_insert(s, n) }
}

/// `toArrayFn := fun es => es.toArray.qsort Name.quickLt`
unsafe extern "C" fn tag_to_array_lam(es: O) -> O {
    unsafe {
        let mut v: Vec<O> = Vec::new();
        let mut c = es;
        while !lean_is_scalar(c) {
            let h = lean_ctor_get(c, 0);
            lean_inc(h);
            v.push(h);
            c = lean_ctor_get(c, 1);
        }
        lean_dec(es);
        // Names are distinct (`tag` and the replay filter keep them so): any sort is `qsort`'s.
        v.sort_by(|&a, &b| crate::name::quick_cmp(a, b));
        let a = lean_alloc_array(v.len(), v.len());
        for (i, &o) in v.iter().enumerate() {
            *lean_array_cptr(a).add(i) = o;
        }
        a
    }
}

/// `fun s n => !s.contains n`
unsafe extern "C" fn tag_filter_lam(s: O, n: O) -> O {
    unsafe {
        let r = !tree_map::contains(crate::name::quick_cmp, s, n);
        lean_dec(s);
        lean_dec(n);
        lean_box(r as usize)
    }
}

/// Map extensions: `addImportedFn := fun _ => pure {}` in `ImportM`
unsafe extern "C" fn map_add_imported_lam(as_: O, ctx: O, _w: O) -> O {
    unsafe {
        lean_dec(as_);
        lean_dec(ctx);
        lean_io_result_mk_ok(lean_box(1))
    }
}

/// `addEntryFn := fun s (n, v) => s.insert n v`
unsafe extern "C" fn map_add_entry_lam(s: O, e: O) -> O {
    unsafe {
        let n = lean_ctor_get(e, 0);
        let v = lean_ctor_get(e, 1);
        lean_inc(n);
        lean_inc(v);
        lean_dec(e);
        l_Lean_NameMap_insert___redArg(s, n, v)
    }
}

/// `exportEntriesFnEx env s := exportEntriesFn env s`
unsafe extern "C" fn map_export_lam(f: O, env: O, s: O) -> O {
    unsafe { lean_apply_2(f, env, s) }
}

/// `statsFn := fun _ => Format.nil`
unsafe extern "C" fn nil_format_lam(s: O) -> O {
    unsafe {
        lean_dec(s);
        Format::nil().into_raw()
    }
}

/// `replay? := some fun _ newState newConsts s => newConsts.foldl (init := s) fun s c => if let
/// some a := newState.find? c then s.insert c a else s`
unsafe extern "C" fn map_replay_lam(old_state: O, new_state: O, new_consts: O, s: O) -> O {
    unsafe {
        lean_dec(old_state);
        let mut st = s;
        let mut c = new_consts;
        while !lean_is_scalar(c) {
            let n = lean_ctor_get(c, 0);
            if let Some(a) = tree_map::get(crate::name::quick_cmp, new_state, n) {
                lean_inc(n);
                lean_inc(a);
                st = l_Lean_NameMap_insert___redArg(st, n, a);
            }
            c = lean_ctor_get(c, 1);
        }
        lean_dec(new_consts);
        lean_dec(new_state);
        st
    }
}

/// `replay? := some (replayOfFilter (!·.contains ·) (·.insert ·))`: a function of the new
/// entries, an ignored state and the state.
unsafe extern "C" fn tag_replay_lam(new_entries: O, new_state: O, s: O) -> O {
    unsafe {
        lean_dec(new_state);
        let p = closure(tag_filter_lam as *const (), 2, []);
        let add = closure(tag_add_entry_lam as *const (), 2, []);
        replay_of_filter(p.into_raw(), add.into_raw(), new_entries, s)
    }
}

// ---------------------------------------------------------------------------------------------
// ABI: the compiled symbols (every required form; `Erased` parameters are ignored)
// ---------------------------------------------------------------------------------------------

slean_leanobj::entry!(MODULE, "Lean.MapDeclarationExtension.contains",
    fn l_Lean_MapDeclarationExtension_contains___redArg(inst: O, ext: O, env: O, decl_name: O, async_mode: O) -> u8, unchecked,
    map_contains(inst, ext, env, decl_name, async_mode) as u8);

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_MapDeclarationExtension_contains___redArg___boxed(
    inst: O,
    ext: O,
    env: O,
    decl_name: O,
    async_mode: O,
) -> O {
    unsafe {
        let r =
            l_Lean_MapDeclarationExtension_contains___redArg(inst, ext, env, decl_name, async_mode);
        lean_dec(ext);
        lean_dec(async_mode);
        lean_box(r as usize)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_MapDeclarationExtension_contains(
    _a: O,
    inst: O,
    ext: O,
    env: O,
    decl_name: O,
    async_mode: O,
) -> u8 {
    unsafe {
        l_Lean_MapDeclarationExtension_contains___redArg(inst, ext, env, decl_name, async_mode)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_MapDeclarationExtension_contains___boxed(
    _a: O,
    inst: O,
    ext: O,
    env: O,
    decl_name: O,
    async_mode: O,
) -> O {
    unsafe {
        l_Lean_MapDeclarationExtension_contains___redArg___boxed(
            inst, ext, env, decl_name, async_mode,
        )
    }
}

slean_leanobj::entry!(MODULE, "Lean.MapDeclarationExtension.find?",
    fn l_Lean_MapDeclarationExtension_find_x3f___redArg(inst: O, ext: O, env: O, decl_name: O, async_mode: O, level: u8) -> O, unchecked,
    map_find(inst, ext, env, decl_name, async_mode, level));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_MapDeclarationExtension_find_x3f___redArg___boxed(
    inst: O,
    ext: O,
    env: O,
    decl_name: O,
    async_mode: O,
    level: O,
) -> O {
    unsafe {
        let r = l_Lean_MapDeclarationExtension_find_x3f___redArg(
            inst,
            ext,
            env,
            decl_name,
            async_mode,
            lean_unbox(level) as u8,
        );
        lean_dec(ext);
        lean_dec(async_mode);
        r
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_MapDeclarationExtension_find_x3f(
    _a: O,
    inst: O,
    ext: O,
    env: O,
    decl_name: O,
    async_mode: O,
    level: u8,
) -> O {
    unsafe {
        l_Lean_MapDeclarationExtension_find_x3f___redArg(
            inst, ext, env, decl_name, async_mode, level,
        )
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_MapDeclarationExtension_find_x3f___boxed(
    _a: O,
    inst: O,
    ext: O,
    env: O,
    decl_name: O,
    async_mode: O,
    level: O,
) -> O {
    unsafe {
        l_Lean_MapDeclarationExtension_find_x3f___redArg___boxed(
            inst, ext, env, decl_name, async_mode, level,
        )
    }
}

slean_leanobj::entry!(MODULE, "Lean.MapDeclarationExtension.insert",
    fn l_Lean_MapDeclarationExtension_insert___redArg(ext: O, env: O, decl_name: O, val: O, allow_overwrite: u8) -> O, unchecked,
    map_insert(ext, env, decl_name, val, allow_overwrite != 0));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_MapDeclarationExtension_insert___redArg___boxed(
    ext: O,
    env: O,
    decl_name: O,
    val: O,
    allow_overwrite: O,
) -> O {
    unsafe {
        l_Lean_MapDeclarationExtension_insert___redArg(
            ext,
            env,
            decl_name,
            val,
            lean_unbox(allow_overwrite) as u8,
        )
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_MapDeclarationExtension_insert(
    _a: O,
    ext: O,
    env: O,
    decl_name: O,
    val: O,
    allow_overwrite: u8,
) -> O {
    unsafe {
        l_Lean_MapDeclarationExtension_insert___redArg(ext, env, decl_name, val, allow_overwrite)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_MapDeclarationExtension_insert___boxed(
    _a: O,
    ext: O,
    env: O,
    decl_name: O,
    val: O,
    allow_overwrite: O,
) -> O {
    unsafe {
        l_Lean_MapDeclarationExtension_insert___redArg___boxed(
            ext,
            env,
            decl_name,
            val,
            allow_overwrite,
        )
    }
}

slean_leanobj::entry!(MODULE, "Lean.SimplePersistentEnvExtension.getEntries",
    fn l_Lean_SimplePersistentEnvExtension_getEntries___redArg(inst: O, ext: O, env: O, async_mode: O) -> O, unchecked,
    simple_get_entries(inst, ext, env, async_mode));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_SimplePersistentEnvExtension_getEntries___redArg___boxed(
    inst: O,
    ext: O,
    env: O,
    async_mode: O,
) -> O {
    unsafe {
        let r = l_Lean_SimplePersistentEnvExtension_getEntries___redArg(inst, ext, env, async_mode);
        lean_dec(ext);
        lean_dec(async_mode);
        r
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_SimplePersistentEnvExtension_getEntries(
    _a: O,
    _s: O,
    inst: O,
    ext: O,
    env: O,
    async_mode: O,
) -> O {
    unsafe { l_Lean_SimplePersistentEnvExtension_getEntries___redArg(inst, ext, env, async_mode) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_SimplePersistentEnvExtension_getEntries___boxed(
    _a: O,
    _s: O,
    inst: O,
    ext: O,
    env: O,
    async_mode: O,
) -> O {
    unsafe {
        l_Lean_SimplePersistentEnvExtension_getEntries___redArg___boxed(inst, ext, env, async_mode)
    }
}

slean_leanobj::entry!(MODULE, "Lean.SimplePersistentEnvExtension.getState",
    fn l_Lean_SimplePersistentEnvExtension_getState___redArg(inst: O, ext: O, env: O, async_mode: O, async_decl: O) -> O, unchecked,
    simple_get_state(inst, ext, env, async_mode, async_decl));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_SimplePersistentEnvExtension_getState___redArg___boxed(
    inst: O,
    ext: O,
    env: O,
    async_mode: O,
    async_decl: O,
) -> O {
    unsafe {
        let r = l_Lean_SimplePersistentEnvExtension_getState___redArg(
            inst, ext, env, async_mode, async_decl,
        );
        lean_dec(ext);
        lean_dec(async_mode);
        r
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_SimplePersistentEnvExtension_getState(
    _a: O,
    _s: O,
    inst: O,
    ext: O,
    env: O,
    async_mode: O,
    async_decl: O,
) -> O {
    unsafe {
        l_Lean_SimplePersistentEnvExtension_getState___redArg(
            inst, ext, env, async_mode, async_decl,
        )
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_SimplePersistentEnvExtension_getState___boxed(
    _a: O,
    _s: O,
    inst: O,
    ext: O,
    env: O,
    async_mode: O,
    async_decl: O,
) -> O {
    unsafe {
        l_Lean_SimplePersistentEnvExtension_getState___redArg___boxed(
            inst, ext, env, async_mode, async_decl,
        )
    }
}

slean_leanobj::entry!(MODULE, "Lean.SimplePersistentEnvExtension.instInhabited",
    fn l_Lean_SimplePersistentEnvExtension_instInhabited___redArg() -> O, unchecked,
    l_Lean_instInhabitedPersistentEnvExtension___redArg());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_SimplePersistentEnvExtension_instInhabited___redArg___boxed(
    _u: O,
) -> O {
    unsafe { l_Lean_SimplePersistentEnvExtension_instInhabited___redArg() }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_SimplePersistentEnvExtension_instInhabited(
    _a: O,
    _s: O,
    _inst: O,
) -> O {
    unsafe { l_Lean_SimplePersistentEnvExtension_instInhabited___redArg() }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_SimplePersistentEnvExtension_instInhabited___boxed(
    _a: O,
    _s: O,
    inst: O,
) -> O {
    unsafe {
        lean_dec(inst);
        l_Lean_SimplePersistentEnvExtension_instInhabited___redArg()
    }
}

slean_leanobj::entry!(MODULE, "Lean.SimplePersistentEnvExtension.modifyState",
    fn l_Lean_SimplePersistentEnvExtension_modifyState___redArg(ext: O, env: O, f: O) -> O, unchecked,
    simple_modify_state(ext, env, f));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_SimplePersistentEnvExtension_modifyState(
    _a: O,
    _s: O,
    ext: O,
    env: O,
    f: O,
) -> O {
    unsafe { l_Lean_SimplePersistentEnvExtension_modifyState___redArg(ext, env, f) }
}

slean_leanobj::entry!(MODULE, "Lean.SimplePersistentEnvExtension.replayOfFilter",
    fn l_Lean_SimplePersistentEnvExtension_replayOfFilter___redArg(p: O, add_entry_fn: O, new_entries: O, s: O) -> O, unchecked,
    replay_of_filter(p, add_entry_fn, new_entries, s));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_SimplePersistentEnvExtension_replayOfFilter(
    _a: O,
    _s: O,
    p: O,
    add_entry_fn: O,
    new_entries: O,
    _x: O,
    s: O,
) -> O {
    unsafe {
        l_Lean_SimplePersistentEnvExtension_replayOfFilter___redArg(p, add_entry_fn, new_entries, s)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_SimplePersistentEnvExtension_replayOfFilter___boxed(
    _a: O,
    _s: O,
    p: O,
    add_entry_fn: O,
    new_entries: O,
    x: O,
    s: O,
) -> O {
    unsafe {
        let r = l_Lean_SimplePersistentEnvExtension_replayOfFilter___redArg(
            p,
            add_entry_fn,
            new_entries,
            s,
        );
        lean_dec(x);
        r
    }
}

slean_leanobj::entry!(MODULE, "Lean.SimplePersistentEnvExtension.setState",
    fn l_Lean_SimplePersistentEnvExtension_setState___redArg(ext: O, env: O, s: O) -> O, unchecked,
    simple_set_state(ext, env, s));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_SimplePersistentEnvExtension_setState(
    _a: O,
    _s: O,
    ext: O,
    env: O,
    s: O,
) -> O {
    unsafe { l_Lean_SimplePersistentEnvExtension_setState___redArg(ext, env, s) }
}

slean_leanobj::entry!(MODULE, "Lean.TagDeclarationExtension.isTagged",
    fn l_Lean_TagDeclarationExtension_isTagged(ext: O, env: O, decl_name: O, async_mode: O) -> u8, unchecked,
    is_tagged(ext, env, decl_name, async_mode) as u8);

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_TagDeclarationExtension_isTagged___boxed(
    ext: O,
    env: O,
    decl_name: O,
    async_mode: O,
) -> O {
    unsafe {
        let r = l_Lean_TagDeclarationExtension_isTagged(ext, env, decl_name, async_mode);
        lean_dec(ext);
        lean_dec(async_mode);
        lean_box(r as usize)
    }
}

slean_leanobj::entry!(MODULE, "Lean.TagDeclarationExtension.tag",
    fn l_Lean_TagDeclarationExtension_tag(ext: O, env: O, decl_name: O) -> O, unchecked,
    tag(ext, env, decl_name));

slean_leanobj::entry!(MODULE, "Lean.instInhabitedMapDeclarationExtension",
    fn l_Lean_instInhabitedMapDeclarationExtension___redArg() -> O, unchecked,
    l_Lean_instInhabitedPersistentEnvExtension___redArg());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_instInhabitedMapDeclarationExtension___redArg___boxed(_u: O) -> O {
    unsafe { l_Lean_instInhabitedMapDeclarationExtension___redArg() }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_instInhabitedMapDeclarationExtension(_a: O) -> O {
    unsafe { l_Lean_instInhabitedMapDeclarationExtension___redArg() }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_instInhabitedMapDeclarationExtension_default___redArg() -> O {
    unsafe { l_Lean_instInhabitedMapDeclarationExtension___redArg() }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_instInhabitedMapDeclarationExtension_default___redArg___boxed(
    _u: O,
) -> O {
    unsafe { l_Lean_instInhabitedMapDeclarationExtension___redArg() }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_instInhabitedMapDeclarationExtension_default(_a: O) -> O {
    unsafe { l_Lean_instInhabitedMapDeclarationExtension___redArg() }
}

slean_leanobj::entry!(MODULE, "Lean.mkMapDeclarationExtension",
    fn l_Lean_mkMapDeclarationExtension___redArg(name: O, async_mode: O, log_writes: u8, export_entries_fn: O) -> O, unchecked,
    mk_map_declaration_extension(name, async_mode, log_writes, export_entries_fn));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_mkMapDeclarationExtension___redArg___boxed(
    name: O,
    async_mode: O,
    log_writes: O,
    export_entries_fn: O,
    _w: O,
) -> O {
    unsafe {
        l_Lean_mkMapDeclarationExtension___redArg(
            name,
            async_mode,
            lean_unbox(log_writes) as u8,
            export_entries_fn,
        )
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_mkMapDeclarationExtension(
    _a: O,
    name: O,
    async_mode: O,
    log_writes: u8,
    export_entries_fn: O,
) -> O {
    unsafe {
        l_Lean_mkMapDeclarationExtension___redArg(name, async_mode, log_writes, export_entries_fn)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_mkMapDeclarationExtension___boxed(
    _a: O,
    name: O,
    async_mode: O,
    log_writes: O,
    export_entries_fn: O,
    _w: O,
) -> O {
    unsafe {
        l_Lean_mkMapDeclarationExtension___redArg(
            name,
            async_mode,
            lean_unbox(log_writes) as u8,
            export_entries_fn,
        )
    }
}

slean_leanobj::entry!(MODULE, "Lean.mkStateFromImportedEntries",
    fn l_Lean_mkStateFromImportedEntries___redArg(add_entry_fn: O, init_state: O, as_: O) -> O, unchecked,
    mk_state_from_imported_entries(add_entry_fn, init_state, as_));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_mkStateFromImportedEntries(
    _a: O,
    _s: O,
    add_entry_fn: O,
    init_state: O,
    as_: O,
) -> O {
    unsafe { l_Lean_mkStateFromImportedEntries___redArg(add_entry_fn, init_state, as_) }
}

slean_leanobj::entry!(MODULE, "Lean.mkTagDeclarationExtension",
    fn l_Lean_mkTagDeclarationExtension(name: O, async_mode: O, log_writes: u8) -> O, unchecked,
    mk_tag_declaration_extension(name, async_mode, log_writes));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_mkTagDeclarationExtension___boxed(
    name: O,
    async_mode: O,
    log_writes: O,
    _w: O,
) -> O {
    unsafe { l_Lean_mkTagDeclarationExtension(name, async_mode, lean_unbox(log_writes) as u8) }
}

slean_leanobj::entry!(MODULE, "Lean.registerSimplePersistentEnvExtension",
    fn l_Lean_registerSimplePersistentEnvExtension___redArg(descr: O) -> O, unchecked,
    register_simple_persistent_env_extension(descr));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_registerSimplePersistentEnvExtension___redArg___boxed(
    descr: O,
    _w: O,
) -> O {
    unsafe { l_Lean_registerSimplePersistentEnvExtension___redArg(descr) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_registerSimplePersistentEnvExtension(
    _a: O,
    _s: O,
    _inst: O,
    descr: O,
) -> O {
    unsafe { l_Lean_registerSimplePersistentEnvExtension___redArg(descr) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_registerSimplePersistentEnvExtension___boxed(
    _a: O,
    _s: O,
    inst: O,
    descr: O,
    _w: O,
) -> O {
    unsafe {
        lean_dec(inst);
        l_Lean_registerSimplePersistentEnvExtension___redArg(descr)
    }
}

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_EnvExtension, meta_initialize_Lean_EnvExtension, initialize_Lean_EnvExtension;
    imports: [Lean_Environment: runtime_initialize_Lean_Environment, initialize_Lean_Environment];
    globals: [
        l_Lean_TagDeclarationExtension_instInhabited,
        l_Lean_TagDeclarationExtension_instInhabited___aux__1,
        l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam,
        l_Lean_mkTagDeclarationExtension___auto__1,
        l_Lean_mkMapDeclarationExtension___auto__3,
    ];
    aliases: [];
    runtime: |_| unsafe {
        let d = l_Lean_instInhabitedPersistentEnvExtension___redArg();
        lean_mark_persistent(d);
        // The original sets `instInhabited` and its `_aux_1` to the same object (spec 017 FR7).
        l_Lean_TagDeclarationExtension_instInhabited = d;
        l_Lean_TagDeclarationExtension_instInhabited___aux__1 = d;
        None
    };
    meta: |b| unsafe {
        // The original's meta initializer sets the auto-param syntax (in its own, renamed
        // globals); the port's globals take the same objects (spec 017 FR7).
        type F = unsafe extern "C" fn(u8) -> O;
        let r = slean_leanobj::original!(F, "meta_initialize_Lean_EnvExtension")(b);
        if lean_io_result_is_error(r) {
            return Some(r);
        }
        lean_dec(r);
        use slean_leanobj::port::original_global_value as orig;
        l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam =
            orig("l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam");
        l_Lean_mkTagDeclarationExtension___auto__1 = orig("l_Lean_mkTagDeclarationExtension___auto__1");
        l_Lean_mkMapDeclarationExtension___auto__3 = orig("l_Lean_mkMapDeclarationExtension___auto__3");
        None
    };
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_MapDeclarationExtension_contains as *const (),
        l_Lean_MapDeclarationExtension_contains___boxed as *const (),
        l_Lean_MapDeclarationExtension_contains___redArg___boxed as *const (),
        l_Lean_MapDeclarationExtension_find_x3f as *const (),
        l_Lean_MapDeclarationExtension_find_x3f___boxed as *const (),
        l_Lean_MapDeclarationExtension_find_x3f___redArg___boxed as *const (),
        l_Lean_MapDeclarationExtension_insert as *const (),
        l_Lean_MapDeclarationExtension_insert___boxed as *const (),
        l_Lean_MapDeclarationExtension_insert___redArg___boxed as *const (),
        l_Lean_SimplePersistentEnvExtension_getEntries as *const (),
        l_Lean_SimplePersistentEnvExtension_getEntries___boxed as *const (),
        l_Lean_SimplePersistentEnvExtension_getEntries___redArg___boxed as *const (),
        l_Lean_SimplePersistentEnvExtension_getState as *const (),
        l_Lean_SimplePersistentEnvExtension_getState___boxed as *const (),
        l_Lean_SimplePersistentEnvExtension_getState___redArg___boxed as *const (),
        l_Lean_SimplePersistentEnvExtension_instInhabited as *const (),
        l_Lean_SimplePersistentEnvExtension_instInhabited___boxed as *const (),
        l_Lean_SimplePersistentEnvExtension_instInhabited___redArg___boxed as *const (),
        l_Lean_SimplePersistentEnvExtension_modifyState as *const (),
        l_Lean_SimplePersistentEnvExtension_replayOfFilter as *const (),
        l_Lean_SimplePersistentEnvExtension_replayOfFilter___boxed as *const (),
        l_Lean_SimplePersistentEnvExtension_setState as *const (),
        l_Lean_TagDeclarationExtension_isTagged___boxed as *const (),
        l_Lean_instInhabitedMapDeclarationExtension as *const (),
        l_Lean_instInhabitedMapDeclarationExtension___redArg___boxed as *const (),
        l_Lean_instInhabitedMapDeclarationExtension_default as *const (),
        l_Lean_instInhabitedMapDeclarationExtension_default___redArg as *const (),
        l_Lean_instInhabitedMapDeclarationExtension_default___redArg___boxed as *const (),
        l_Lean_mkMapDeclarationExtension as *const (),
        l_Lean_mkMapDeclarationExtension___boxed as *const (),
        l_Lean_mkMapDeclarationExtension___redArg___boxed as *const (),
        l_Lean_mkStateFromImportedEntries as *const (),
        l_Lean_mkTagDeclarationExtension___boxed as *const (),
        l_Lean_registerSimplePersistentEnvExtension as *const (),
        l_Lean_registerSimplePersistentEnvExtension___boxed as *const (),
        l_Lean_registerSimplePersistentEnvExtension___redArg___boxed as *const (),
        &raw const l_Lean_TagDeclarationExtension_instInhabited as *const (),
        &raw const l_Lean_TagDeclarationExtension_instInhabited___aux__1 as *const (),
        &raw const l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam as *const (),
        &raw const l_Lean_mkTagDeclarationExtension___auto__1 as *const (),
        &raw const l_Lean_mkMapDeclarationExtension___auto__3 as *const (),
        runtime_initialize_Lean_EnvExtension as *const (),
        meta_initialize_Lean_EnvExtension as *const (),
        initialize_Lean_EnvExtension as *const (),
    ]
}
