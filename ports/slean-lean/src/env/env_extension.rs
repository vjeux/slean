//! Port of `Lean.EnvExtension` (`src/Lean/EnvExtension.lean`): simple persistent extensions and the
//! declaration-keyed tag and map extensions. Lookups and writes of a local declaration record the
//! extension at that declaration only (`slean_record::keyed`) and read the
//! state underneath unrecorded.
//!
//! The registration functions (`registerSimplePersistentEnvExtension`,
//! `mkTagDeclarationExtension`, `mkMapDeclarationExtension`), `replayOfFilter` and the
//! `Inhabited` instances stay Lean's (forwarded by the generated exports).

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::compat::write_log_decl;
use lean_types::init::prelude::{Inhabited, Name};
use lean_types::lean::env_extension::MapDeclarationExtension;
use lean_types::lean::environment::{
    AsyncMode, LeanEnvironment, OLeanLevel, PersistentEnvExtension,
};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use lean_types::{List, Prod};
use slean_rt::containers::asked;
use slean_rt::containers::{TreeMapExt, TreeSetExt, name::quick_cmp};

/// A `SimplePersistentEnvExtension α σ`: `PersistentEnvExtension α α (List α × σ)`.
type Simple = PersistentEnvExtension<Obj, Obj, Prod<List<Obj>, Obj>>;
/// A `MapDeclarationExtension α`'s persistent extension, over `NameMap α`.
type MapExt = PersistentEnvExtension<Prod<Name, Obj>, Prod<Name, Obj>, Obj>;

fn simple(ext: &Obj) -> &Simple {
    Simple::cast_ref(ext)
}

/// The recording key of a persistent extension (its `EnvExtension`'s name).
pub(super) fn ext_fp<A: Value, B: Value, S: Value>(
    ext: &PersistentEnvExtension<A, B, S>,
) -> slean_record::Fp {
    crate::env::environment::ext_key(ext.to_env_extension())
}
/// A keyed read of `ext` at `decl` in `environment`, in the mode `mode`.
#[inline]
fn read_key<A: Value, B: Value, S: Value>(
    ext: &PersistentEnvExtension<A, B, S>,
    environment: &LeanEnvironment,
    decl: &Name,
    mode: &AsyncMode,
) {
    let ext = ext.to_env_extension();
    crate::env::environment::record_state_read(ext, environment, (mode, decl), true);
}
/// A keyed write of `ext` at `decl` with `entry`, fingerprinted only when this process records.
#[inline]
fn write_key<A: Value, B: Value, S: Value>(
    ext: &PersistentEnvExtension<A, B, S>,
    decl: &Name,
    entry: &Obj,
    asked: bool,
) {
    if slean_record::recording_enabled() {
        let ext = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext.as_obj());
        match crate::env::environment::look_at_added(ext, entry, asked) {
            true => slean_record::keyed::write(ext_fp(ext), decl, entry),
            false => slean_record::write_ext(ext_fp(ext)),
        }
    }
}

/// `ext.getState (asyncMode) (asyncDecl) env`, not recorded as a whole-extension read (the caller
/// recorded its key): this crate's `PersistentEnvExtension.getState` called directly on the
/// borrowed environment and name (no clones; `default` is built only on
/// the original's panic path).
fn get_state_unrecorded<A: Value, B: Value, S: Value>(
    default: impl FnOnce() -> S,
    ext: &PersistentEnvExtension<A, B, S>,
    environment: &LeanEnvironment,
    mode: &AsyncMode,
    decl: &Name,
) -> S {
    let ext = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext.as_obj());
    S::from_obj(slean_record::unrecorded(|| {
        crate::env::environment::persistent_state_ref(
            || default().into_obj(),
            ext,
            environment,
            mode,
            decl,
            false,
        )
    }))
}

/// `ext.getModuleEntries env m level` as imported (`default` is the `Inhabited σ` value of the
/// original's panic path), for a lookup. A pack-held module's deferred marker is left as it is (spec
/// 017 FR59).
fn module_entries<A: Value, B: Value, S: Value>(
    default: S,
    ext: &PersistentEnvExtension<A, B, S>,
    environment: &LeanEnvironment,
    m: &Nat,
    level: OLeanLevel,
) -> LArray<Obj> {
    slean_record::unrecorded(|| {
        crate::env::environment::imported_module_entries(
            Inhabited::mk(default.into_obj()),
            PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext.as_obj()),
            environment,
            m,
            level,
        )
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
    lean_types::externs::init::prelude::panic_core(&Inhabited::mk(environment), LString::new(&m))
}

/// `mkStateFromImportedEntries addEntryFn initState as`.
#[lean_obj::lean_export("Lean.mkStateFromImportedEntries", erased = [0, 1], red_arg(x2, x3, x4))]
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
#[lean_obj::lean_export("Lean.SimplePersistentEnvExtension.getEntries", erased = [0, 1], boxed, red_arg(x2, x3 borrowed, x4, x5 borrowed), red_arg_boxed)]
pub fn simple_get_entries(
    inst: Inhabited<Obj>,
    ext: &Obj,
    environment: LeanEnvironment,
    mode: &AsyncMode,
) -> List<Obj> {
    let s: Prod<List<Obj>, Obj> =
        ::lean_obj::retype(crate::env::environment::persistent_get_state(
            Inhabited::mk(simple_default(inst).into_obj()),
            ::lean_obj::retype_ref(simple(ext)),
            environment,
            mode,
            Name::anonymous(),
            false,
        ));
    s.fst().clone()
}

/// `SimplePersistentEnvExtension.getState ext env asyncMode asyncDecl`, for Lean code. (slean's own asks
/// [`simple_state_ref`], and says itself what it asks the state for.)
#[lean_obj::lean_export("Lean.SimplePersistentEnvExtension.getState", erased = [0, 1], lends = [4, 6], boxed, red_arg(x2, x3 borrowed, x4, x5 borrowed, x6), red_arg_boxed)]
pub fn simple_get_state(
    inst: Inhabited<Obj>,
    ext: &Obj,
    environment: &LeanEnvironment,
    mode: &AsyncMode,
    decl: &Name,
) -> Obj {
    crate::env::environment::given_state(lean_obj::Value::cast_ref(ext));
    let whole = simple_whole_state(inst, ext, environment, mode, decl);
    crate::env::pack_read::build_what_it_made(whole.as_obj());
    Prod::<Obj, Obj>::cast_ref(whole.state()).snd().clone()
}
/// spec 031 FR99: `SimplePersistentEnvExtension.getState` for a caller that reads the state at the
/// declaration `decl` only (a map keyed by declaration names, as `Match.Extension.getMatcherInfo?`
/// reads it): recorded as a read of that key, not of the whole state.
pub fn simple_get_state_keyed(
    inst: Inhabited<Obj>,
    ext: &Obj,
    environment: LeanEnvironment,
    mode: &AsyncMode,
    decl: Name,
) -> Obj {
    let pext =
        lean_types::lean::environment::PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext);
    read_key(pext, &environment, &decl, mode);
    slean_record::unrecorded(|| simple_state_ref(inst, ext, &environment, mode, &decl))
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
    let whole = simple_whole_state(inst, ext, environment, mode, decl);
    Prod::<Obj, Obj>::cast_ref(whole.state()).snd().clone()
}

fn simple_whole_state(
    inst: Inhabited<Obj>,
    ext: &Obj,
    environment: &LeanEnvironment,
    mode: &AsyncMode,
    decl: &Name,
) -> lean_types::lean::environment::PersistentEnvExtensionState<Obj, Obj> {
    let pext =
        lean_types::lean::environment::PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext);
    crate::env::environment::persistent_whole_state(
        || simple_default(inst).into_obj(),
        pext,
        environment,
        mode,
        decl,
        false,
    )
}

/// `PersistentEnvExtension.modifyState ext env g` with its defaults (the extension's async mode,
/// `bumpGen := true`, `log := .missing`).
/// `SimplePersistentEnvExtension.modifyState`'s and `setState`'s write: `f` (a pap of their exported
/// lambda, so that its fixed arguments are marked with it for an asynchronous extension's task) on
/// the `(entries, state)` pair.
fn modify_pair(ext: Obj, environment: LeanEnvironment, f: Obj) -> LeanEnvironment {
    let pext = Simple::from_obj(ext);
    let mode = pext.to_env_extension().async_mode().clone();
    crate::env::environment::persistent_modify_state(
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(pext)),
        environment,
        f,
        &mode,
        Name::anonymous(),
        true,
        lean_types::compat::write_log_missing(),
    )
}

lean_obj::import! {
    pap fn spes_lam_0_pap(s: Obj) -> Closure =
        "l_Lean_SimplePersistentEnvExtension_setState___redArg___lam__0" / 2;
    pap fn spems_lam_0_pap(f: Obj) -> Closure =
        "l_Lean_SimplePersistentEnvExtension_modifyState___redArg___lam__0" / 2;
}

/// `SimplePersistentEnvExtension.setState`'s update (`_lam_0`, given the state):
/// `fun (entries, _) => (entries, s)`.
#[lean_obj::lean_export("Lean.SimplePersistentEnvExtension.setState._redArg._lam_0")]
pub fn spes_lam_0(st: Obj, p: Obj) -> Obj {
    let p = Prod::<List<Obj>, Obj>::from_obj(p);
    Prod::new(p.fst().clone(), st).into_obj()
}

/// `SimplePersistentEnvExtension.modifyState`'s update (`_lam_0`, given `f`):
/// `fun (entries, s) => (entries, f s)`.
#[lean_obj::lean_export("Lean.SimplePersistentEnvExtension.modifyState._redArg._lam_0")]
pub fn spems_lam_0(f: Obj, p: Obj) -> Obj {
    let p = Prod::<List<Obj>, Obj>::from_obj(p);
    let st = Closure::from_obj(f).into_apply1(p.snd().clone());
    Prod::new(p.fst().clone(), st).into_obj()
}

/// `SimplePersistentEnvExtension.setState ext env s`.
#[lean_obj::lean_export("Lean.SimplePersistentEnvExtension.setState", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn simple_set_state(ext: Obj, environment: LeanEnvironment, s: Obj) -> LeanEnvironment {
    modify_pair(ext, environment, spes_lam_0_pap(s).into_obj())
}

/// `SimplePersistentEnvExtension.modifyState ext env f`.
#[lean_obj::lean_export("Lean.SimplePersistentEnvExtension.modifyState", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn simple_modify_state(ext: Obj, environment: LeanEnvironment, f: Obj) -> LeanEnvironment {
    modify_pair(ext, environment, spems_lam_0_pap(f).into_obj())
}

/// A tag extension's state default: `([], {})`.
/// `TagDeclarationExtension`'s `Inhabited` state, built once (spec 002 FR16).
static TAG_DEFAULT: lean_obj::LeanLazy<Prod<List<Obj>, Obj>> =
    lean_obj::LeanLazy::new(|| Prod::new(List::nil(), TreeSet::<Name>::empty().into_obj()));
fn tag_default() -> Prod<List<Obj>, Obj> {
    TAG_DEFAULT.get().clone()
}

/// `TagDeclarationExtension.tag ext env declName`.
#[lean_obj::lean_export("Lean.TagDeclarationExtension.tag")]
pub fn tag(ext: Obj, environment: LeanEnvironment, decl: Name) -> LeanEnvironment {
    if decl.obj().unbox().is_some() {
        // Anonymous: ignored (partial elaboration).
        return environment;
    }
    if crate::env::environment::module_idx_for(&environment, &decl).is_some() {
        // `assert!`: the panic's value (`env`) is the result.
        // (`assert!`'s message is its source text up to the next term: v4.36 adds a comment.)
        return panic_env(
            environment,
            "Lean.TagDeclarationExtension.tag",
            120,
            4,
            "assertion violation: env.getModuleIdxFor? declName |>.isNone -- See comment at `TagDeclarationExtension`\n    -- Only the state visible on this branch, as in `MapDeclarationExtension.insert`: a tag added on\n    -- the still-running branch of `declName` is missed, which only costs a superfluous log entry.\n    ",
        );
    }
    let pext = Simple::from_obj(ext);
    read_key(&pext, &environment, &decl, &AsyncMode::local());
    // v4.36: a declaration tagged already on this branch is not tagged again; up to v4.35 its entry
    // is added again (and exported twice).

    let s = get_state_unrecorded(
        tag_default,
        &pext,
        &environment,
        &AsyncMode::local(),
        &Name::anonymous(),
    );
    let present = TreeSet::<Name>::cast_ref(s.snd()).contains(quick_cmp, &decl);
    drop(s);
    if present {
        return environment;
    }

    // `ext.addEntry (asyncDecl := declName) (log := .decl declName) env declName`
    write_key(&pext, &decl, decl.obj(), true);
    let mode = pext.to_env_extension().async_mode().clone();
    slean_record::unrecorded(|| {
        crate::env::environment::add_entry(
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(pext)),
            environment,
            decl.clone().into_obj(),
            &mode,
            decl.clone(),
            lean_types::compat::write_log_decl(decl),
        )
    })
}

/// `TagDeclarationExtension.isTagged ext env declName asyncMode`.
pub fn is_tagged(ext: &Obj, environment: LeanEnvironment, decl: Name, mode: &AsyncMode) -> bool {
    is_tagged_ref(ext, &environment, &decl, mode)
}

/// [`is_tagged`] for Rust callers, the environment and the name borrowed: no reference count of
/// the shared environment is written (a local declaration reads the
/// state through this crate's `getState`, an imported one its module's entries through
/// `getModuleEntries`, both called directly).
pub fn is_tagged_ref(
    ext: &Obj,
    environment: &LeanEnvironment,
    decl: &Name,
    mode: &AsyncMode,
) -> bool {
    let pext = simple(ext);
    match crate::env::environment::module_idx_for(environment, decl) {
        None => {
            read_key(pext, environment, decl, mode);
            let s = get_state_unrecorded(tag_default, pext, environment, mode, decl);
            TreeSet::<Name>::cast_ref(s.snd()).contains(quick_cmp, decl)
        }
        Some(m) => is_tagged_in(ext, environment, &m, decl),
    }
}

/// [`is_tagged`] for a declaration of the module `m`, also for one that it keeps to itself.
pub fn is_tagged_in(ext: &Obj, environment: &LeanEnvironment, m: &Nat, decl: &Name) -> bool {
    let entries = module_entries(
        tag_default(),
        simple(ext),
        environment,
        m,
        OLeanLevel::Exported,
    );
    crate::env::pack_read::has_name(&entries, decl)
}

/// `MapDeclarationExtension.insert ext env declName val allowOverwrite`.
#[lean_obj::lean_export("Lean.MapDeclarationExtension.insert", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5), red_arg_boxed)]
pub fn map_insert(
    ext: MapDeclarationExtension<Obj>,
    environment: LeanEnvironment,
    decl: Name,
    val: Obj,
    allow_overwrite: bool,
) -> LeanEnvironment {
    let pext: MapExt = ext.to_persistent_env_extension().clone();
    drop(ext);
    if let Some(m) = crate::env::environment::module_idx_for(&environment, &decl) {
        let names = crate::env::environment::all_imported_module_names(&environment);
        let module = m
            .to_small()
            .and_then(|i| names.get(i))
            .unwrap_or(&Name::anonymous())
            .to_string();
        let msg = format!(
            "cannot insert `{}` into `{}`, it is not defined in the current module but in `{module}`",
            decl,
            pext.name()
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
        read_key(&pext, &environment, &decl, &AsyncMode::local());
        let s = get_state_unrecorded(
            || TreeMap::<Name, Obj>::empty().into_obj(),
            &pext,
            &environment,
            &AsyncMode::local(),
            &Name::anonymous(),
        );
        if TreeMap::<Name, Obj>::cast_ref(&s).contains(quick_cmp, &decl) {
            let msg = format!(
                "cannot insert `{}` into `{}`, it is already present; declaration-keyed extension entries are write-once (pass `allowOverwrite := true` if this update is intended)",
                decl,
                pext.name()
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
    let entry = Prod::new(decl.clone(), val);
    write_key(&pext, &decl, entry.as_obj(), !allow_overwrite);
    let mode = pext.to_env_extension().async_mode().clone();
    slean_record::unrecorded(|| {
        crate::env::environment::add_entry(
            ::lean_obj::retype(pext),
            environment,
            ::lean_obj::retype(entry),
            &mode,
            decl.clone(),
            write_log_decl(decl),
        )
    })
}

/// What imported module `m` holds of `ext` for `decl`, for a lookup of `decl` only: found
/// in the module's sorted entries by `Name.quickLt` on the keys, or built alone where they are a
/// pack's deferred ones (spec 017 FR59: one go-to-definition or hover built every declaration range
/// or docstring of the module it looked in).
fn map_entry(
    ext: &MapDeclarationExtension<Obj>,
    environment: &LeanEnvironment,
    m: &Nat,
    level: OLeanLevel,
    decl: &Name,
) -> Option<Obj> {
    let default = TreeMap::<Name, Obj>::empty().into_obj();
    let pext = ext.to_persistent_env_extension();
    let entries = module_entries(default, pext, environment, m, level);
    crate::env::pack_read::module_pair(entries, decl)
}

/// `MapDeclarationExtension.find? ext env declName asyncMode level`.
/// `MapDeclarationExtension.find?` over any view of the value (spec 016: callers hold typed views,
/// the export glue instantiates `Obj`; the same objects).
#[lean_obj::lean_export("Lean.MapDeclarationExtension.find?", erased = [0], boxed, red_arg(x1, x2 borrowed, x3, x4, x5 borrowed, x6), red_arg_boxed, repr(x6 = u8), types(x1 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>", x2 = "&lean_types::lean::env_extension::MapDeclarationExtension<lean_obj::Obj>"))]
pub fn map_find<T: lean_obj::Value>(
    inst: impl std::borrow::Borrow<Inhabited<T>>,
    ext: &MapDeclarationExtension<T>,
    environment: LeanEnvironment,
    decl: Name,
    mode: &AsyncMode,
    level: OLeanLevel,
) -> lean_types::Option<T> {
    drop(inst);
    map_find_with(
        lean_obj::retype_ref(ext),
        &environment,
        &decl,
        mode,
        level,
        |v| lean_types::Option::from_option(v.cloned().map(lean_obj::retype)),
    )
}

/// Whether `ext` says where declarations stand (`declRangeExt`, or a copy of it), which an edit changes that adds one
/// above them.
fn is_places(ext: &MapDeclarationExtension<Obj>) -> bool {
    let places = crate::lean_globals::lean::declaration_range::DECL_RANGE_EXT.get();
    crate::env::environment::is_table(ext.to_persistent_env_extension(), places.as_obj())
}

/// [`map_find`] for Rust callers, the environment and the name borrowed: `f` gets the value found,
/// lent, and nothing is cloned or allocated on the way (as [`is_tagged_ref`]).
pub fn map_find_with<R>(
    ext: &MapDeclarationExtension<Obj>,
    environment: &LeanEnvironment,
    decl: &Name,
    mode: &AsyncMode,
    level: OLeanLevel,
    f: impl FnOnce(Option<&Obj>) -> R,
) -> R {
    let pext = ext.to_persistent_env_extension();
    match crate::env::environment::module_idx_for(environment, decl) {
        None => {
            read_key(pext, environment, decl, mode);
            let s = get_state_unrecorded(
                || TreeMap::<Name, Obj>::empty().into_obj(),
                pext,
                environment,
                mode,
                decl,
            );
            f(TreeMap::<Name, Obj>::cast_ref(&s).get(quick_cmp, decl))
        }
        Some(m) => {
            // (where one of the run's own stands is no question to its imports)
            if asked::on() && is_places(ext) {
                asked::place_of(decl);
            }
            let entry = map_entry(ext, environment, &m, level, decl);
            f(entry.as_ref())
        }
    }
}

/// `MapDeclarationExtension.contains ext env declName asyncMode`.
#[lean_obj::lean_export("Lean.MapDeclarationExtension.contains", erased = [0], boxed, red_arg(x1, x2 borrowed, x3, x4, x5 borrowed), red_arg_boxed, types(x1 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn map_contains(
    inst: impl std::borrow::Borrow<Inhabited<Obj>>,
    ext: &MapDeclarationExtension<Obj>,
    environment: LeanEnvironment,
    decl: Name,
    mode: &AsyncMode,
) -> bool {
    drop(inst);
    map_contains_ref(ext, &environment, &decl, mode)
}

/// [`map_contains`] for Rust callers, the environment and the name borrowed: no reference count
/// of the shared environment is written (as [`is_tagged_ref`]).
pub fn map_contains_ref(
    ext: &MapDeclarationExtension<Obj>,
    environment: &LeanEnvironment,
    decl: &Name,
    mode: &AsyncMode,
) -> bool {
    let pext = ext.to_persistent_env_extension();
    match crate::env::environment::module_idx_for(environment, decl) {
        None => {
            read_key(pext, environment, decl, mode);
            let s = get_state_unrecorded(
                || TreeMap::<Name, Obj>::empty().into_obj(),
                pext,
                environment,
                mode,
                decl,
            );
            TreeMap::<Name, Obj>::cast_ref(&s).contains(quick_cmp, decl)
        }
        Some(m) => map_entry(ext, environment, &m, OLeanLevel::Exported, decl).is_some(),
    }
}

/// `SimplePersistentEnvExtension.replayOfFilter p addEntryFn newEntries _ s`: the new entries `p s`
/// keeps, and `s` with them added in order.
#[lean_obj::lean_export("Lean.SimplePersistentEnvExtension.replayOfFilter", erased = [0, 1], boxed, red_arg(x2, x3, x4, x6))]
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

// ----- `registerSimplePersistentEnvExtension` (its closures paps of its exported lambdas) -----

/// `registerSimplePersistentEnvExtension`'s `addEntryFn` (`_lam_0`, given the descriptor's):
/// `fun (entries, s) e => (e :: entries, descr.addEntryFn s e)`.
#[lean_obj::lean_export("Lean.registerSimplePersistentEnvExtension._redArg._lam_0")]
pub fn rspe_add_entry_lam(add_entry_fn: Obj, s: Obj, e: Obj) -> Obj {
    let s = Prod::<List<Obj>, Obj>::from_obj(s);
    let entries = List::cons(e.clone(), s.fst().clone());
    let st = Closure::from_obj(add_entry_fn).into_apply2(s.snd().clone(), e);
    Prod::new(entries, st).into_obj()
}

/// `registerSimplePersistentEnvExtension`'s `exportEntriesFnEx` (`_lam_1`, given the descriptor's
/// `exportEntriesFnEx?` and `toArrayFn`): the descriptor's function on the entries in order, or
/// `.uniform (toArrayFn entries.reverse)`.
#[lean_obj::lean_export("Lean.registerSimplePersistentEnvExtension._redArg._lam_1")]
pub fn rspe_export_entries_lam(export_q: Obj, to_array_fn: Obj, env: Obj, s: Obj) -> Obj {
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi};
    let s = Prod::<List<Obj>, Obj>::from_obj(s);
    let mut rev: Vec<Obj> = s.fst().iter().cloned().collect();
    rev.reverse();
    let entries = List::from_vec(rev);
    match lean_types::Option::<Obj>::cast_ref(&export_q).get() {
        None => {
            let arr = Closure::from_obj(to_array_fn).into_apply1(entries.into_obj());
            OLeanEntries::<Obj>::mk(arr.clone(), arr.clone(), arr).into_obj()
        }
        Some(f) => Closure::cast_ref(f).apply3(env, s.snd().clone(), entries.into_obj()),
    }
}

static RSPE_STATS_PREFIX: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    Format::text(LString::new("number of local entries: ")).into_obj()
});

/// `registerSimplePersistentEnvExtension`'s `statsFn` (`_lam_2`): `format "number of local
/// entries: " ++ format s.1.length`.
#[lean_obj::lean_export("Lean.registerSimplePersistentEnvExtension._redArg._lam_2")]
pub fn rspe_stats_lam(s: Obj) -> Obj {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    let s = Prod::<List<Obj>, Obj>::from_obj(s);
    let n = Nat::from_u64(s.fst().iter().count() as u64);
    let text = Format::text(slean_init::core_data::init::data::repr::nat_repr_fast(n));
    Format::append(Format::from_obj(RSPE_STATS_PREFIX.get().clone()), text).into_obj()
}

static RSPE_NO_ENTRIES: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| LArray::<Obj>::new().into_obj());

/// `registerSimplePersistentEnvExtension`'s `exportEntriesFn` (`_lam_3`): `fun _ => #[]`.
#[lean_obj::lean_export("Lean.registerSimplePersistentEnvExtension._redArg._lam_3", boxed)]
pub fn rspe_no_entries_lam(_s: &Obj) -> Obj {
    RSPE_NO_ENTRIES.get().clone()
}

/// `registerSimplePersistentEnvExtension`'s `addImportedFn` (`_lam_4`, given the descriptor's and
/// `[]`, an `ImportM` action returning its `EST.Out` cell): `fun as => pure ([], descr.addImportedFn
/// as)`.
#[lean_obj::lean_export(
    "Lean.registerSimplePersistentEnvExtension._redArg._lam_4",
    world,
    boxed
)]
pub fn rspe_add_imported_lam(add_imported_fn: Obj, nil: Obj, as_: Obj, _ctx: &Obj) -> Obj {
    let st = Closure::from_obj(add_imported_fn).into_apply1(as_);
    lean_obj::closure::est_out(Ok(Prod::<Obj, Obj>::new(nil, st).into_obj()))
}

/// An extension's `addImportedFn := fun _ => pure s`, an `ImportM` action: whatever the modules' entries are, which nobody has to make
/// for it ([`looks_at_entries`]).
pub fn imports_as(s: Obj) -> Closure {
    Closure::always(lean_obj::closure::est_out(Ok(s)), 3)
}

/// An extension's `addImportedFn := fun _ => mkInitial`, whatever the modules' entries are ([`looks_at_entries`]). It runs `mkInitial` once more, which may give
/// something else by then: the builtin simprocs are there when a file's imports are, and most of them aren't yet when their extension is registered.
pub fn imports_as_at_first(mk_initial: &Closure) -> Closure {
    crate::compiler_ir::compiler::mod_pkg_ext::module_ext_add_imported(mk_initial.as_obj().clone())
}

/// What a function of [`hands_on`] holds, and nobody else: so it's known by that.
static HANDS_ON: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("hands on").into_obj());

/// A function of an extension's import, of so many arguments, that gets the modules' entries and doesn't look at them: it only gives them to
/// whoever reads the state it makes ([`looks_at_entries`]).
pub fn hands_on(arity: usize, f: impl Fn(Vec<Obj>) -> Obj + Send + Sync + 'static) -> Closure {
    Closure::from_fn_with([HANDS_ON.get().clone()], arity, move |_, args| f(args))
}

/// spec 017 FR59: whether the import of `ext` may look at the modules' entries. It doesn't where its function gives one thing whatever they
/// are ([`Closure::always`]), or only hands them on ([`hands_on`]), or hands them to such a function, as `registerSimplePersistentEnvExtension`'s
/// does, or runs `mkInitial` once more ([`imports_as_at_first`], `registerModuleEnvExtension`).
pub fn looks_at_entries(
    ext: &lean_types::lean::environment::PersistentEnvExtension<Obj, Obj, Obj>,
) -> bool {
    use lean_types::lean::environment::PersistentEnvExtensionApi as _;
    let is = |f: &Closure, of: Closure| {
        let code = |f: &Closure| f.parts().map(|(code, _)| code);
        code(f) == code(&of)
    };
    let (f, any) = (Closure::cast_ref(ext.add_imported_fn()), || Obj::boxed(0));
    let gets_them = match f.parts() {
        Some((_, [inner, _])) if is(f, rspe_add_imported_lam_pap(any(), any())) => {
            Closure::cast_ref(inner)
        }
        _ => f,
    };
    let held = |f: &Closure| {
        let of = f.parts().map_or(&[][..], |(_, held)| held);
        of.iter().any(|x| x.ptr_eq(HANDS_ON.get()))
    };
    !gets_them.is_always()
        && !held(gets_them)
        && !is(
            f,
            crate::compiler_ir::compiler::mod_pkg_ext::module_ext_add_imported(any()),
        )
}

/// What the import of `ext` makes of the modules' `entries`: its `addImportedFn` in the context `ctx`. Those that wait are built first, if it
/// may look at them.
pub fn imported_state(
    ext: &lean_types::lean::environment::PersistentEnvExtension<Obj, Obj, Obj>,
    entries: &LArray<LArray<Obj>>,
    ctx: Obj,
) -> Result<Obj, Obj> {
    use lean_types::lean::environment::PersistentEnvExtensionApi as _;
    if looks_at_entries(ext) {
        crate::env::pack_read::build_each(entries.iter());
    }
    let f = Closure::cast_ref(ext.add_imported_fn());
    lean_obj::closure::decode_est_out(f.apply3(entries.clone().into_obj(), ctx, Obj::boxed(0)))
}

/// `registerSimplePersistentEnvExtension`'s replay wrapper (`_lam_5`, given the descriptor's
/// `replay`): the entries `newState` adds over `oldState` replayed on `s`, in front of `s`'s own.
#[lean_obj::lean_export("Lean.registerSimplePersistentEnvExtension._redArg._lam_5", boxed)]
pub fn rspe_replay_lam(replay: Obj, old: &Obj, new: Obj, _consts: &Obj, s: Obj) -> Obj {
    type St = Prod<List<Obj>, Obj>;
    let s = St::from_obj(s);
    let new = St::from_obj(new);
    let new_entries =
        crate::env::environment::take_new_entries(new.fst().clone(), St::cast_ref(old).fst());
    let r = St::from_obj(Closure::from_obj(replay).into_apply3(
        new_entries.into_obj(),
        new.snd().clone(),
        s.snd().clone(),
    ));
    let all = List::from_vec_onto(r.fst().iter().cloned().collect(), s.fst().clone());
    Prod::new(all, r.snd().clone()).into_obj()
}

static RSPE_EMPTY_IMPORTS: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| LArray::<Obj>::new().into_obj());

lean_obj::import! {
    /// `pure a` in `EIO` (`instMonadEIO`'s pure, `_aux_5`), as the compiled code builds it.
    pap fn eio_pure_pap(a: Obj, b: Obj, x: Obj) -> Closure = "l_instMonadEIO___aux__5___boxed" / 4;
    pap fn rspe_add_entry_lam_pap(f: Obj) -> Closure =
        "l_Lean_registerSimplePersistentEnvExtension___redArg___lam__0" / 3;
    pap fn rspe_export_entries_lam_pap(e: Obj, t: Obj) -> Closure =
        "l_Lean_registerSimplePersistentEnvExtension___redArg___lam__1" / 4;
    pap fn rspe_stats_lam_pap() -> Closure =
        "l_Lean_registerSimplePersistentEnvExtension___redArg___lam__2" / 1;
    pap fn rspe_no_entries_lam_pap() -> Closure =
        "l_Lean_registerSimplePersistentEnvExtension___redArg___lam__3___boxed" / 1;
    pap fn rspe_add_imported_lam_pap(f: Obj, nil: Obj) -> Closure =
        "l_Lean_registerSimplePersistentEnvExtension___redArg___lam__4___boxed" / 5;
    pap fn rspe_replay_lam_pap(replay: Obj) -> Closure =
        "l_Lean_registerSimplePersistentEnvExtension___redArg___lam__5___boxed" / 5;
}

/// `registerSimplePersistentEnvExtension descr`: a persistent extension whose state pairs the
/// module's entries (newest first) with the descriptor's state.
#[lean_obj::lean_export("Lean.registerSimplePersistentEnvExtension", erased = [0, 1], io, boxed, red_arg(x3, void), red_arg_boxed)]
pub fn register_simple_persistent_env_extension(
    inst: &Inhabited<Obj>,
    descr: lean_types::lean::env_extension::SimplePersistentEnvExtensionDescr<Obj, Obj>,
) -> Result<
    lean_types::lean::environment::PersistentEnvExtension<Obj, Obj, Obj>,
    lean_types::init::system::io_error::Error,
> {
    use lean_types::lean::env_extension::SimplePersistentEnvExtensionDescrApi;
    use lean_types::lean::environment::{
        PersistentEnvExtensionDescr, PersistentEnvExtensionDescrApi,
    };
    let nil = List::<Obj>::nil().into_obj();
    let initial =
        Closure::cast_ref(descr.add_imported_fn()).apply1(RSPE_EMPTY_IMPORTS.get().clone());
    let mk_initial = eio_pure_pap(
        Obj::boxed(0),
        Obj::boxed(0),
        Prod::<Obj, Obj>::new(nil.clone(), initial).into_obj(),
    );
    let replay_q = match descr.replay_q().get() {
        None => lean_types::Option::none(),
        Some(r) => lean_types::Option::some(rspe_replay_lam_pap(r.clone()).into_obj()),
    };
    let log_writes = descr.log_writes();
    let core = lean_types::compat::persistent_env_ext_descr_core_mk::<Obj, Obj, Obj>(
        descr.name().clone(),
        mk_initial.into_obj(),
        rspe_add_imported_lam_pap(descr.add_imported_fn().clone(), nil).into_obj(),
        rspe_add_entry_lam_pap(descr.add_entry_fn().clone()).into_obj(),
        rspe_export_entries_lam_pap(
            descr.export_entries_fn_ex_q().clone().into_obj(),
            descr.to_array_fn().clone(),
        )
        .into_obj(),
        rspe_stats_lam_pap().into_obj(),
        descr.async_mode().clone(),
        replay_q,
        false,
        log_writes,
    );
    let d = PersistentEnvExtensionDescr::<Obj, Obj, Obj>::mk(
        core,
        rspe_no_entries_lam_pap().into_obj(),
    );
    let ext = crate::env::environment::register_persistent_env_extension_unsafe(inst, d)?;
    // (Lean's own: another thread may make its imported state)
    crate::env::parallel_import::note_step(&ext, crate::env::parallel_import::Step::Pure);
    Ok(ext)
}

// ----- `mkTagDeclarationExtension` (its closures paps of its exported lambdas) -----

/// `mkTagDeclarationExtension`'s `toArrayFn` (`_lam_1`): `fun es => es.toArray.qsort
/// Name.quickLt`.
#[lean_obj::lean_export("Lean.mkTagDeclarationExtension._lam_1")]
pub fn mtde_to_array_lam(es: Obj) -> Obj {
    let mut v: Vec<Name> = List::<Name>::from_obj(es).iter().cloned().collect();
    slean_base::sort::qsort(&mut v, |a, b| quick_cmp(a, b).is_lt());
    LArray::from_vec(v).into_obj()
}

/// `mkTagDeclarationExtension`'s replay filter (`_lam_2`): `fun s n => !s.contains n`.
#[lean_obj::lean_export("Lean.mkTagDeclarationExtension._lam_2", boxed)]
pub fn mtde_not_contains_lam(s: &Obj, n: &Obj) -> u8 {
    let s = TreeSet::<Name>::cast_ref(s);
    (!s.contains(quick_cmp, Name::cast_ref(n))) as u8
}

lean_obj::import! {
    pap fn name_set_insert_pap() -> Closure = "l_Lean_NameSet_insert" / 2;
    pap fn mtde_to_array_lam_pap() -> Closure = "l_Lean_mkTagDeclarationExtension___lam__1" / 1;
    pap fn mtde_not_contains_lam_pap() -> Closure = "l_Lean_mkTagDeclarationExtension___lam__2___boxed" / 2;
    pap fn replay_of_filter_pap(a: Obj, b: Obj, p: Obj, f: Obj) -> Closure =
        "l_Lean_SimplePersistentEnvExtension_replayOfFilter___boxed" / 7;
}

/// `mkTagDeclarationExtension name asyncMode logWrites`: a simple persistent extension of the
/// tagged declarations' names.
#[lean_obj::lean_export("Lean.mkTagDeclarationExtension", io, boxed)]
pub fn mk_tag_declaration_extension(
    name: Name,
    async_mode: lean_types::lean::environment::AsyncMode,
    log_writes: bool,
) -> Result<
    lean_types::lean::environment::PersistentEnvExtension<Obj, Obj, Obj>,
    lean_types::init::system::io_error::Error,
> {
    let replay = replay_of_filter_pap(
        Obj::boxed(0),
        Obj::boxed(0),
        mtde_not_contains_lam_pap().into_obj(),
        name_set_insert_pap().into_obj(),
    );
    let descr = lean_types::compat::simple_persistent_env_ext_descr_mk::<Obj, Obj>(
        name,
        name_set_insert_pap().into_obj(),
        // `fun _ => {}`
        Closure::always(TreeSet::<Name>::empty().into_obj(), 1).into_obj(),
        mtde_to_array_lam_pap().into_obj(),
        lean_types::Option::none(),
        async_mode,
        lean_types::Option::some(replay.into_obj()),
        log_writes,
    );
    let ext = register_simple_persistent_env_extension(&Inhabited::mk(Obj::boxed(0)), descr)?;
    crate::env::parallel_import::note_step(&ext, crate::env::parallel_import::Step::Ignores);
    Ok(ext)
}

// ----- `mkMapDeclarationExtension` (Lean/EnvExtension.lean; closures paps of its exported lambdas) -----

type DeclMap = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, Obj>;

static MMDE_NO_ENTRIES: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LArray::<Obj>::new().into_obj());

/// `mkMapDeclarationExtension`'s `addEntryFn` (`_lam_0`): `fun s (n, v) => s.insert n v`.
#[lean_obj::lean_export("Lean.mkMapDeclarationExtension._redArg._lam_0")]
pub fn mmde_add_entry_lam(s: Obj, p: Obj) -> Obj {
    use lean_types::ProdApi;
    use slean_rt::containers::TreeMapExt;
    let p = lean_types::Prod::<Name, Obj>::from_obj(p);
    DeclMap::from_obj(s)
        .insert(
            slean_rt::containers::name::quick_cmp,
            p.fst().clone(),
            p.snd().clone(),
        )
        .into_obj()
}

/// `mkMapDeclarationExtension`'s `exportEntriesFnEx` (`_lam_1`, given `exportEntriesFn`):
/// `exportEntriesFn env s`.
#[lean_obj::lean_export("Lean.mkMapDeclarationExtension._redArg._lam_1")]
pub fn mmde_export_entries_lam(export_entries_fn: Obj, env: Obj, s: Obj) -> Obj {
    lean_obj::closure::Closure::from_obj(export_entries_fn).into_apply2(env, s)
}

/// `mkMapDeclarationExtension`'s `exportEntriesFn` (`_lam_2`): `fun _ => #[]`.
#[lean_obj::lean_export("Lean.mkMapDeclarationExtension._redArg._lam_2", boxed)]
pub fn mmde_no_entries_lam(_s: &Obj) -> Obj {
    MMDE_NO_ENTRIES.get().clone()
}

/// `mkMapDeclarationExtension`'s `replay?` (`_lam_3`): the new constants' values in `newState`,
/// added to `s`.
#[lean_obj::lean_export("Lean.mkMapDeclarationExtension._redArg._lam_3", boxed)]
pub fn mmde_replay_lam(_old: &Obj, new: &Obj, consts: Obj, s: Obj) -> Obj {
    use slean_rt::containers::TreeMapExt;
    let new = DeclMap::cast_ref(new);
    lean_types::List::<Name>::from_obj(consts)
        .iter()
        .fold(DeclMap::from_obj(s), |s, c| {
            match new.get(slean_rt::containers::name::quick_cmp, c) {
                Some(a) => s.insert(slean_rt::containers::name::quick_cmp, c.clone(), a.clone()),
                None => s,
            }
        })
        .into_obj()
}

/// `mkMapDeclarationExtension`'s `mkInitial` (`_lam_4`, given `{}`; an `IO` action returning its
/// `EST.Out` cell).
#[lean_obj::lean_export("Lean.mkMapDeclarationExtension._redArg._lam_4", world, boxed)]
pub fn mmde_mk_initial_lam(empty: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(empty))
}

lean_obj::import! {
    pap fn mmde_add_entry_lam_pap() -> Closure =
        "l_Lean_mkMapDeclarationExtension___redArg___lam__0" / 2;
    pap fn mmde_export_entries_lam_pap(export_entries_fn: Obj) -> Closure =
        "l_Lean_mkMapDeclarationExtension___redArg___lam__1" / 3;
    pap fn mmde_no_entries_lam_pap() -> Closure =
        "l_Lean_mkMapDeclarationExtension___redArg___lam__2___boxed" / 1;
    pap fn mmde_replay_lam_pap() -> Closure =
        "l_Lean_mkMapDeclarationExtension___redArg___lam__3___boxed" / 4;
    pap fn mmde_mk_initial_lam_pap(empty: Obj) -> Closure =
        "l_Lean_mkMapDeclarationExtension___redArg___lam__4___boxed" / 2;
    // The descriptor's default `statsFn` (`fun _ => .nil`), as compiled: the `deriving
    // Inhabited` default's lambda, which Lean's compiled code shares. The ported lambda of the
    // same body (`TagDeclarationExtension`'s `Inhabited`) stands in for it: the derived
    // instance's own lambda has no Rust (spec 002 FR17).
    pap fn mmde_stats_pap() -> Closure =
        "l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__3___boxed" / 1;
}

/// `mkMapDeclarationExtension name asyncMode logWrites exportEntriesFn`: a persistent extension
/// of a value per declaration.
#[lean_obj::lean_export("Lean.mkMapDeclarationExtension", erased = [0], io, boxed, red_arg(x1, x2, x3, x4, void), red_arg_boxed)]
pub fn mk_map_declaration_extension(
    name: Name,
    async_mode: lean_types::lean::environment::AsyncMode,
    log_writes: bool,
    export_entries_fn: Obj,
) -> Result<
    lean_types::lean::env_extension::MapDeclarationExtension<Obj>,
    lean_types::init::system::io_error::Error,
> {
    use lean_types::lean::environment::{
        PersistentEnvExtensionDescr, PersistentEnvExtensionDescrApi,
    };
    use slean_rt::containers::TreeMapExt;
    let empty = || DeclMap::empty().into_obj();
    let core = lean_types::compat::persistent_env_ext_descr_core_mk::<Obj, Obj, Obj>(
        name,
        mmde_mk_initial_lam_pap(empty()).into_obj(),
        imports_as(empty()).into_obj(),
        mmde_add_entry_lam_pap().into_obj(),
        mmde_export_entries_lam_pap(export_entries_fn).into_obj(),
        mmde_stats_pap().into_obj(),
        async_mode,
        lean_types::Option::some(mmde_replay_lam_pap().into_obj()),
        false,
        log_writes,
    );
    let d = PersistentEnvExtensionDescr::<Obj, Obj, Obj>::mk(
        core,
        mmde_no_entries_lam_pap().into_obj(),
    );
    let ext = crate::env::environment::register_persistent_env_extension_unsafe(
        &lean_types::init::prelude::Inhabited::mk(Obj::boxed(0)),
        d,
    )?;
    crate::env::parallel_import::note_step(&ext, crate::env::parallel_import::Step::Ignores);
    Ok(lean_types::lean::env_extension::MapDeclarationExtension::from_obj(ext.into_obj()))
}

// ----- `instance : Inhabited TagDeclarationExtension` (src/Lean/EnvExtension.lean) -----
// `inferInstanceAs (Inhabited (SimplePersistentEnvExtension Name NameSet))`: the default
// descriptor's functions (compiled as `instInhabited._aux_1`'s lambdas), which its generated
// constant paps.

/// `_lam_0`, the default `addImportedFn`: `throw default` (``IO.userError "(`Inhabited.default`
/// for `IO.Error`)"``).
#[lean_obj::lean_export(
    "Lean.TagDeclarationExtension.instInhabited._aux_1._lam_0",
    world,
    boxed
)]
pub fn tde_inhabited_lam_0(_a: &Obj, _b: &Obj) -> Obj {
    use lean_types::init::system::io_error::{Error, ErrorApi as _};
    lean_obj::closure::est_out(Err(Error::user_error(lean_obj::LString::new(
        "(`Inhabited.default` for `IO.Error`)",
    ))
    .into_obj()))
}

/// `_lam_1`, the default `addEntryFn`: `fun s _ => s`.
#[lean_obj::lean_export("Lean.TagDeclarationExtension.instInhabited._aux_1._lam_1", boxed)]
pub fn tde_inhabited_lam_1(s: &Obj, _e: &Obj) -> Obj {
    s.clone()
}

/// `_lam_2`, the default `exportEntriesFn`: the empty `OLeanEntries`.
#[lean_obj::lean_export("Lean.TagDeclarationExtension.instInhabited._aux_1._lam_2", boxed)]
pub fn tde_inhabited_lam_2(_env: &Obj, _s: &Obj) -> Obj {
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    OLeanEntries::<Obj>::mk(
        LArray::<Obj>::new().into_obj(),
        LArray::<Obj>::new().into_obj(),
        LArray::<Obj>::new().into_obj(),
    )
    .into_obj()
}

/// `_lam_3`, the default `statsFn`: `fun _ => .nil`.
#[lean_obj::lean_export("Lean.TagDeclarationExtension.instInhabited._aux_1._lam_3", boxed)]
pub fn tde_inhabited_lam_3(_s: &Obj) -> Obj {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    Format::nil().into_obj()
}

/// `s.1.reverse.toArray`: what this module has added, the oldest first, of the state of an extension that keeps that in front (`List α × σ`).
pub(crate) fn own_entries(s: &Obj) -> LArray<Obj> {
    let new = List::<Obj>::cast_ref(Prod::<Obj, Obj>::cast_ref(s).fst());
    let mut all: Vec<Obj> = new.iter().cloned().collect();
    all.reverse();
    LArray::from_vec(all)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj};
    lean_obj::import! {
        fn f_l_lean_instinhabitedenvextension_default_redarg() -> lean_obj::Obj = "l_Lean_instInhabitedEnvExtension_default___redArg";
        pap fn p_l_lean_tagdeclarationextension_instinhabited_aux_1_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__0___boxed" / 3;
        pap fn p_l_lean_tagdeclarationextension_instinhabited_aux_1_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__1___boxed" / 2;
        pap fn p_l_lean_tagdeclarationextension_instinhabited_aux_1_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__2___boxed" / 2;
        pap fn p_l_lean_tagdeclarationextension_instinhabited_aux_1_lam_3_boxed_0() -> lean_obj::closure::Closure = "l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__3___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.TagDeclarationExtension.instInhabited._aux_1", module = "Lean.EnvExtension")] pub c_l_lean_tagdeclarationextension_instinhabited_aux_1 "Lean.TagDeclarationExtension.instInhabited._aux_1" = {
        let v1738_x_1 = obj(p_l_lean_tagdeclarationextension_instinhabited_aux_1_lam_3_boxed_0());
        let v1738_x_2 = obj(p_l_lean_tagdeclarationextension_instinhabited_aux_1_lam_2_boxed_0());
        let v1738_x_3 = obj(p_l_lean_tagdeclarationextension_instinhabited_aux_1_lam_1_boxed_0());
        let v1738_x_4 = obj(p_l_lean_tagdeclarationextension_instinhabited_aux_1_lam_0_boxed_0());
        let v1738_x_5 = boxed(0);
        let v1738_x_6 = f_l_lean_instinhabitedenvextension_default_redarg();
        ctor(0, [v1738_x_6.clone(), v1738_x_5.clone(), v1738_x_4.clone(), v1738_x_3.clone(), v1738_x_2.clone(), v1738_x_1.clone()], 0).finish()
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "env_extension/derived.rs"]
pub mod derived;
