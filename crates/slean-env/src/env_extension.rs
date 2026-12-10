//! Port of `Lean.EnvExtension` (`src/Lean/EnvExtension.lean`): simple persistent extensions and the
//! declaration-keyed tag and map extensions. Lookups and writes of a local declaration record the
//! extension at that declaration only (INCREMENTAL.md 11, `slean_record::keyed`) and read the
//! state underneath unrecorded.
//!
//! The registration functions (`registerSimplePersistentEnvExtension`,
//! `mkTagDeclarationExtension`, `mkMapDeclarationExtension`), `replayOfFilter` and the
//! `Inhabited` instances stay Lean's (forwarded by the generated exports).

use lean_calls::init::data::to_string::name::to_string as name_to_string;
use lean_calls::init::prelude::panic_core;
use lean_calls::lean::environment as env;
use lean_containers::{TreeMapExt, TreeSetExt, name::quick_cmp};
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Inhabited, Name};
use lean_types::lean::env_extension::MapDeclarationExtension;
use lean_types::lean::environment::{
    AsyncMode, LeanEnvironment, OLeanLevel, PersistentEnvExtension, WriteLog,
};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use lean_types::{List, Prod};
use std::cmp::Ordering;

/// A `SimplePersistentEnvExtension α σ`: `PersistentEnvExtension α α (List α × σ)`.
type Simple = PersistentEnvExtension<Obj, Obj, Prod<List<Obj>, Obj>>;
/// A `MapDeclarationExtension α`'s persistent extension, over `NameMap α`.
type MapExt = PersistentEnvExtension<Prod<Name, Obj>, Prod<Name, Obj>, Obj>;

fn simple(ext: &Obj) -> &Simple {
    Simple::cast_ref(ext)
}

/// The recording key of a persistent extension (its `EnvExtension`'s name).
fn ext_fp<A: Value, B: Value, S: Value>(ext: &PersistentEnvExtension<A, B, S>) -> slean_record::Fp {
    slean_record::keyed::ext_fp(ext.to_env_extension().name())
}
/// A keyed read of `ext` at `decl`. The extension's fingerprint (a blake3 hash of its name) is
/// computed only while a frame records: computed on every call it was 1% of core/simp in plain
/// runs, which record nothing.
#[inline]
fn read_key<A: Value, B: Value, S: Value>(ext: &PersistentEnvExtension<A, B, S>, decl: &Name) {
    if slean_record::active() {
        slean_record::keyed::read(ext_fp(ext), decl);
    }
}
/// A keyed write of `ext` at `decl` with `entry`, fingerprinted only when this process records.
#[inline]
fn write_key<A: Value, B: Value, S: Value>(
    ext: &PersistentEnvExtension<A, B, S>,
    decl: &Name,
    entry: &Obj,
) {
    if slean_record::recording_enabled() {
        slean_record::keyed::write(ext_fp(ext), decl, entry);
    }
}

/// `ext.getState (asyncMode) (asyncDecl) env`, not recorded as a whole-extension read (the caller
/// recorded its key).
fn get_state_unrecorded<A: Value, B: Value, S: Value>(
    default: S,
    ext: &PersistentEnvExtension<A, B, S>,
    environment: LeanEnvironment,
    mode: &AsyncMode,
    decl: Name,
) -> S {
    slean_record::unrecorded(|| {
        env::get_state(Inhabited::mk(default), ext, environment, mode, decl, false)
    })
}

/// `panic! msg` at `decl` (`line:col` of Lean/EnvExtension.lean) in a definition whose
/// `Inhabited Environment` instance is `⟨env⟩`: the message (`mkPanicMessageWithDecl`), and `env`.
fn panic_env(
    environment: LeanEnvironment,
    decl: &str,
    line: usize,
    col: usize,
    msg: &str,
) -> LeanEnvironment {
    let m = format!("PANIC at {decl} Lean.EnvExtension:{line}:{col}: {msg}");
    panic_core(&Inhabited::mk(environment), LString::new(&m))
}

fn name_str(n: &Name) -> String {
    name_to_string(n.clone(), true).as_str().to_string()
}

/// `Name.quickLt` as an ordering test.
fn quick_lt(a: &Name, b: &Name) -> bool {
    quick_cmp(a, b) == Ordering::Less
}

/// `Array.binSearchContains`: whether a sorted array has an element neither less nor greater
/// than the key.
fn bin_search<T: Value>(
    a: &LArray<T>,
    lt_k: impl Fn(&T) -> bool,
    k_lt: impl Fn(&T) -> bool,
) -> Option<&T> {
    // `Array.binSearchAux` over `[0, n - 1]`, read in place (no copy of the entries).
    if a.is_empty() {
        return None;
    }
    let (mut lo, mut hi) = (0usize, a.len() - 1);
    loop {
        let m = (lo + hi) / 2;
        let x = a.get(m)?;
        if lt_k(x) {
            if m + 1 > hi {
                return None;
            }
            lo = m + 1;
        } else if k_lt(x) {
            if m == 0 || m - 1 < lo {
                return None;
            }
            hi = m - 1;
        } else {
            return Some(x);
        }
        if lo > hi {
            return None;
        }
    }
}

/// `mkStateFromImportedEntries addEntryFn initState as`.
pub fn mk_state_from_imported_entries(
    add_entry_fn: Obj,
    init_state: Obj,
    as_: LArray<LArray<Obj>>,
) -> Obj {
    let f = Closure::cast_ref(&add_entry_fn);
    as_.iter().fold(init_state, |r, es| {
        es.iter().fold(r, |r, e| f.apply2(r, e.clone()))
    })
}

/// The `Inhabited (List α × σ)` default from `Inhabited σ`: `([], default)`.
fn simple_default(inst: Inhabited<Obj>) -> Prod<List<Obj>, Obj> {
    Prod::new(List::nil(), inst.default().clone())
}

/// `SimplePersistentEnvExtension.getEntries ext env asyncMode`.
pub fn simple_get_entries(
    inst: Inhabited<Obj>,
    ext: &Obj,
    environment: LeanEnvironment,
    mode: &AsyncMode,
) -> List<Obj> {
    let s = env::get_state(
        Inhabited::mk(simple_default(inst)),
        simple(ext),
        environment,
        mode,
        Name::anonymous(),
        false,
    );
    s.fst().clone()
}

/// `SimplePersistentEnvExtension.getState ext env asyncMode asyncDecl`.
pub fn simple_get_state(
    inst: Inhabited<Obj>,
    ext: &Obj,
    environment: LeanEnvironment,
    mode: &AsyncMode,
    decl: Name,
) -> Obj {
    simple_state_ref(inst, ext, &environment, mode, &decl)
}
/// `SimplePersistentEnvExtension.getState` on a borrowed environment (see
/// `environment::persistent_state_ref`).
pub(crate) fn simple_state_ref(
    inst: Inhabited<Obj>,
    ext: &Obj,
    environment: &LeanEnvironment,
    mode: &AsyncMode,
    decl: &Name,
) -> Obj {
    let pext =
        lean_types::lean::environment::PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext);
    let s = crate::environment::persistent_state_ref(
        || simple_default(inst).into_obj(),
        pext,
        environment,
        mode,
        decl,
        false,
    );
    Prod::<Obj, Obj>::cast_ref(&s).snd().clone()
}

/// `PersistentEnvExtension.modifyState ext env g` with its defaults (the extension's async mode,
/// `bumpGen := true`, `log := .missing`).
fn modify_pair(
    ext: Obj,
    environment: LeanEnvironment,
    g: impl Fn(Obj, Obj) -> Obj + 'static,
) -> LeanEnvironment {
    let pext = Simple::from_obj(ext);
    let mode = pext.to_env_extension().async_mode().clone();
    let f = Closure::from_fn(1, move |mut args| {
        let s = Prod::<List<Obj>, Obj>::from_obj(args.pop().expect("one argument"));
        let (entries, state) = (s.fst().clone(), s.snd().clone());
        drop(s);
        Prod::new(entries, g(Obj::boxed(0), state)).into_obj()
    });
    env::persistent_env_extension_modify_state(
        pext,
        environment,
        f.into_obj(),
        &mode,
        Name::anonymous(),
        true,
        WriteLog::missing(),
    )
}

/// `SimplePersistentEnvExtension.setState ext env s`.
pub fn simple_set_state(ext: Obj, environment: LeanEnvironment, s: Obj) -> LeanEnvironment {
    modify_pair(ext, environment, move |_, _| s.clone())
}

/// `SimplePersistentEnvExtension.modifyState ext env f`.
pub fn simple_modify_state(ext: Obj, environment: LeanEnvironment, f: Obj) -> LeanEnvironment {
    modify_pair(ext, environment, move |_, state| {
        Closure::cast_ref(&f).apply1(state)
    })
}

/// A tag extension's state default: `([], {})`.
/// `TagDeclarationExtension`'s `Inhabited` state, built once (spec 002 FR16).
static TAG_DEFAULT: lean_obj::LeanLazy<Prod<List<Obj>, Obj>> =
    lean_obj::LeanLazy::new(|| Prod::new(List::nil(), TreeSet::<Name>::empty().into_obj()));
fn tag_default() -> Prod<List<Obj>, Obj> {
    TAG_DEFAULT.get().clone()
}

/// `TagDeclarationExtension.tag ext env declName`.
pub fn tag(ext: Obj, environment: LeanEnvironment, decl: Name) -> LeanEnvironment {
    if decl.obj().unbox().is_some() {
        // Anonymous: ignored (partial elaboration).
        return environment;
    }
    if env::get_module_idx_for_q(&environment, &decl)
        .get()
        .is_some()
    {
        // `assert!`: the panic's value (`env`) is the result.
        return panic_env(
            environment,
            "Lean.TagDeclarationExtension.tag",
            120,
            4,
            "assertion violation: env.getModuleIdxFor? declName |>.isNone -- See comment at `TagDeclarationExtension`\n    -- Only the state visible on this branch, as in `MapDeclarationExtension.insert`: a tag added on\n    -- the still-running branch of `declName` is missed, which only costs a superfluous log entry.\n    ",
        );
    }
    let pext = Simple::from_obj(ext);
    read_key(&pext, &decl);
    let s = get_state_unrecorded(
        tag_default(),
        &pext,
        environment.clone(),
        &AsyncMode::local(),
        Name::anonymous(),
    );
    let present = TreeSet::<Name>::cast_ref(s.snd()).contains(quick_cmp, &decl);
    drop(s);
    if present {
        return environment;
    }
    // `ext.addEntry (asyncDecl := declName) (log := .decl declName) env declName`
    write_key(&pext, &decl, decl.obj());
    let mode = pext.to_env_extension().async_mode().clone();
    slean_record::unrecorded(|| {
        env::add_entry(
            pext,
            environment,
            decl.clone().into_obj(),
            &mode,
            decl.clone(),
            WriteLog::decl(decl),
        )
    })
}

/// `TagDeclarationExtension.isTagged ext env declName asyncMode`.
pub fn is_tagged(ext: &Obj, environment: LeanEnvironment, decl: Name, mode: &AsyncMode) -> bool {
    let pext = simple(ext);
    match env::get_module_idx_for_q(&environment, &decl).get() {
        None => {
            read_key(pext, &decl);
            let s = get_state_unrecorded(tag_default(), pext, environment, mode, decl.clone());
            TreeSet::<Name>::cast_ref(s.snd()).contains(quick_cmp, &decl)
        }
        Some(m) => {
            let entries = env::get_module_entries(
                Inhabited::mk(tag_default()),
                pext,
                &environment,
                m,
                OLeanLevel::Exported as u8,
            );
            bin_search(
                &entries,
                |a| quick_lt(Name::cast_ref(a), &decl),
                |a| quick_lt(&decl, Name::cast_ref(a)),
            )
            .is_some()
        }
    }
}

/// `MapDeclarationExtension.insert ext env declName val allowOverwrite`.
pub fn map_insert(
    ext: MapDeclarationExtension<Obj>,
    environment: LeanEnvironment,
    decl: Name,
    val: Obj,
    allow_overwrite: bool,
) -> LeanEnvironment {
    let pext: MapExt = ext.to_persistent_env_extension().clone();
    drop(ext);
    if let Some(m) = env::get_module_idx_for_q(&environment, &decl).get() {
        let names = env::all_imported_module_names(&environment);
        let module = m
            .to_small()
            .and_then(|i| names.get(i))
            .map_or_else(|| "[anonymous]".to_string(), name_str);
        let msg = format!(
            "cannot insert `{}` into `{}`, it is not defined in the current module but in `{module}`",
            name_str(&decl),
            name_str(pext.name())
        );
        return panic_env(
            environment,
            "Lean.MapDeclarationExtension.insert",
            179,
            4,
            &msg,
        );
    }
    if !allow_overwrite {
        read_key(&pext, &decl);
        let s = get_state_unrecorded(
            TreeMap::<Name, Obj>::empty().into_obj(),
            &pext,
            environment.clone(),
            &AsyncMode::local(),
            Name::anonymous(),
        );
        if TreeMap::<Name, Obj>::cast_ref(&s).contains(quick_cmp, &decl) {
            let msg = format!(
                "cannot insert `{}` into `{}`, it is already present; declaration-keyed extension entries are write-once (pass `allowOverwrite := true` if this update is intended)",
                name_str(&decl),
                name_str(pext.name())
            );
            return panic_env(
                environment,
                "Lean.MapDeclarationExtension.insert",
                186,
                4,
                &msg,
            );
        }
    }
    // `ext.addEntry (asyncDecl := declName) (log := .decl declName) env (declName, val)`
    write_key(&pext, &decl, &val);
    let mode = pext.to_env_extension().async_mode().clone();
    let entry = Prod::new(decl.clone(), val);
    slean_record::unrecorded(|| {
        env::add_entry(
            pext,
            environment,
            entry,
            &mode,
            decl.clone(),
            WriteLog::decl(decl),
        )
    })
}

/// The entry of `decl` in an imported module's sorted entries, by `Name.quickLt` on the keys.
fn find_imported<'a>(
    entries: &'a LArray<Prod<Name, Obj>>,
    decl: &Name,
) -> Option<&'a Prod<Name, Obj>> {
    bin_search(
        entries,
        |a| quick_lt(a.fst(), decl),
        |a| quick_lt(decl, a.fst()),
    )
}

/// `MapDeclarationExtension.find? ext env declName asyncMode level`.
pub fn map_find(
    inst: Inhabited<Obj>,
    ext: &MapDeclarationExtension<Obj>,
    environment: LeanEnvironment,
    decl: Name,
    mode: &AsyncMode,
    level: OLeanLevel,
) -> lean_types::Option<Obj> {
    drop(inst);
    let pext = ext.to_persistent_env_extension();
    match env::get_module_idx_for_q(&environment, &decl).get() {
        None => {
            read_key(pext, &decl);
            let s = get_state_unrecorded(
                TreeMap::<Name, Obj>::empty().into_obj(),
                pext,
                environment,
                mode,
                decl.clone(),
            );
            lean_types::Option::from_option(
                TreeMap::<Name, Obj>::cast_ref(&s)
                    .get(quick_cmp, &decl)
                    .cloned(),
            )
        }
        Some(m) => {
            let default = TreeMap::<Name, Obj>::empty().into_obj();
            let entries =
                env::get_module_entries(Inhabited::mk(default), pext, &environment, m, level as u8);
            lean_types::Option::from_option(find_imported(&entries, &decl).map(|e| e.snd().clone()))
        }
    }
}

/// `MapDeclarationExtension.contains ext env declName asyncMode`.
pub fn map_contains(
    inst: Inhabited<Obj>,
    ext: &MapDeclarationExtension<Obj>,
    environment: LeanEnvironment,
    decl: Name,
    mode: &AsyncMode,
) -> bool {
    drop(inst);
    let pext = ext.to_persistent_env_extension();
    match env::get_module_idx_for_q(&environment, &decl).get() {
        None => {
            read_key(pext, &decl);
            let s = get_state_unrecorded(
                TreeMap::<Name, Obj>::empty().into_obj(),
                pext,
                environment,
                mode,
                decl.clone(),
            );
            TreeMap::<Name, Obj>::cast_ref(&s).contains(quick_cmp, &decl)
        }
        Some(m) => {
            let default = TreeMap::<Name, Obj>::empty().into_obj();
            let entries = env::get_module_entries(
                Inhabited::mk(default),
                pext,
                &environment,
                m,
                OLeanLevel::Exported as u8,
            );
            find_imported(&entries, &decl).is_some()
        }
    }
}

#[allow(dead_code)]
fn _uses(_: &Nat) {}

/// `SimplePersistentEnvExtension.replayOfFilter p addEntryFn newEntries _ s`: the new entries `p s`
/// keeps, and `s` with them added in order.
pub fn replay_of_filter(
    p: Obj,
    add_entry_fn: Obj,
    new_entries: lean_types::List<Obj>,
    _old: &Obj,
    s: Obj,
) -> lean_types::Prod<lean_types::List<Obj>, Obj> {
    use lean_types::ProdApi;
    let (p, add) = (Closure::cast_ref(&p), Closure::cast_ref(&add_entry_fn));
    let kept: Vec<Obj> = new_entries
        .iter()
        .filter(|a| p.apply2(s.clone(), (*a).clone()).unbox() == Some(1))
        .cloned()
        .collect();
    let s2 = kept.iter().fold(s, |acc, a| add.apply2(acc, a.clone()));
    lean_types::Prod::new(lean_types::List::from_vec(kept), s2)
}
