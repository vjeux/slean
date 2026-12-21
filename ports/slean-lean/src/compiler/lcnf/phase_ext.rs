//! Port of `Lean.Compiler.LCNF.PhaseExt` (`src/Lean/Compiler/LCNF/PhaseExt.lean`): the lookups and
//! saves of the LCNF declaration extensions, recorded key by key for incremental reuse
//! (build's B2). Each entry records its read or write at the declaration's
//! key (`slean_record::keyed`, keyed by the extension's `EnvExtension` name, as olean/db's
//! EnvExtension port keys `getState`) and does the extension access itself with recording off, so
//! the whole-extension access underneath is not recorded.

use lean_obj::{Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{Decl, Purity, Signature};
use lean_types::lean::compiler::lcnf::compiler_m::Phase;
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::environment::{self as environment, LeanEnvironment};
use lean_types::lean::exception::Exception;
use lean_types::monad::{CompilerM, CoreM};
use lean_types::prelude::*;
use slean_record::{Fp, keyed, unrecorded};
use slean_rt::containers::phash_map::PersistentHashMapExt as _;

type LOption<T> = lean_types::Option<T>;
type CoreResult<T> = Result<T, Exception>;
/// `DeclExtState pu`: `PHashMap Name (Decl pu)`.
type DeclExtState = lean_types::lean::data::persistent_hash_map::PersistentHashMap<Name, Obj>;

/// `Inhabited (DeclExtState pu)`'s `{}`, the extension getters' default: a closed term in Lean,
/// built once here (an empty `PHashMap` is an allocation, and every declaration lookup passes it).
static EMPTY_DECL_EXT_STATE: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| DeclExtState::empty().into_obj());

/// [`EMPTY_DECL_EXT_STATE`] as the getters' `Inhabited` argument.
fn empty_state_inst() -> lean_types::init::prelude::Inhabited<Obj> {
    lean_types::init::prelude::Inhabited::<Obj>::from_obj(EMPTY_DECL_EXT_STATE.get().clone())
}

/// The recording key of a `DeclExt` or `SigExt` (a `PersistentEnvExtension`): the name of its
/// `toEnvExtension`.
fn persistent_fp(ext: &Obj) -> Fp {
    let ext = ext
        .downcast::<environment::kinds::PersistentEnvExtension<Obj, Obj, Obj>>()
        .expect("a DeclExt or SigExt is a PersistentEnvExtension");
    keyed::ext_fp(
        &lean_types::lean::environment::EnvExtensionApi::name(ext.to_env_extension()).clone(),
    )
}

/// `impureExt`'s recording key: the name of the `EnvExtension` it is.
fn impure_fp() -> Fp {
    let ext = crate::lean_globals::lean::compiler::lcnf::phase_ext::IMPURE_EXT
        .get()
        .as_obj()
        .downcast::<environment::kinds::EnvExtension<Obj>>()
        .expect("impureExt is an EnvExtension");
    keyed::ext_fp(&lean_types::lean::environment::EnvExtensionApi::name(ext).clone())
}

/// Whether `findExtEntry?` (Basic.lean) read the local state to find `decl_name`: the declaration
/// is not imported, or its module's entries lack it, which leaves the result `none` unless the
/// local state has it.
fn reads_state<T: Value>(env: &LeanEnvironment, decl_name: &Name, found: &LOption<T>) -> bool {
    crate::env::environment::get_module_idx_for_q(env, decl_name)
        .get()
        .is_none()
        || found.get().is_none()
}

/// The read of `ext` at `key` a lookup that found `found` made: of the file's own state, as a
/// frame records it (spec 031 FR99), or of an imported module's entries, sunk as a read of the
/// imports' state only (spec 043 FR13).
fn record_key<T: Value>(env: &LeanEnvironment, ext: &Obj, key: &Name, found: &LOption<T>) {
    if reads_state(env, key, found) {
        keyed::read_lazy(|| persistent_fp(ext), key);
    } else if slean_record::import_reads::on() {
        slean_record::import_reads::sink(slean_record::Read::ExtKey {
            ext: persistent_fp(ext),
            key: keyed::name_fp(key),
        });
    }
}

/// A declaration's name (`decl.name`, a field of the `Signature` it extends).
fn decl_name(decl: &Decl) -> &Name {
    decl.to_signature().name()
}

/// A name as a Rust hash-map key (Lean's `Hashable Name` and `BEq Name`).
struct NKey(Name);

impl PartialEq for NKey {
    fn eq(&self, other: &Self) -> bool {
        use slean_rt::containers::key::Key as _;
        self.0.key_eq(&other.0)
    }
}

impl Eq for NKey {}

impl std::hash::Hash for NKey {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        use slean_rt::containers::key::Key as _;
        h.write_u64(self.0.key_hash());
    }
}

/// What a name's imported lookup found: not an imported name, or its module's entry (`None`: the
/// module lacks it).
#[derive(Clone)]
enum Imported {
    No,
    Entry(Option<Obj>),
}

/// Imported lookups by environment header, extension and name. An environment's imports, and so
/// its imported entries and `getModuleIdxFor?`, are fixed for its header (every environment derived
/// from it shares the header object).
#[derive(Default)]
struct ImportedCache {
    map: rustc_hash::FxHashMap<(usize, usize, NKey), Imported>,
    /// The headers the keys name, kept alive so that no other header reuses an address.
    headers: Vec<Obj>,
}

thread_local! {
    /// Kept past its call: once regions are unmapped, its entries (which may lie there) are
    /// forgotten, never released (spec 003 FR17).
    static IMPORTED: std::cell::RefCell<slean_rt::containers::regions::Kept<ImportedCache>> =
        const { std::cell::RefCell::new(slean_rt::containers::regions::Kept::empty()) };
}

/// spec 010 FR24: releases this thread's [`IMPORTED`] cache, which holds the headers of the
/// environments it answered for, as a task manager worker goes idle: a worker otherwise added the
/// header of every import it looked entries up in, one per session of a `lake build` worker
/// (spec 044 OQ2).
fn release_imported_cache() {
    let old = IMPORTED
        .try_with(|c| c.try_borrow_mut().ok().map(|mut c| c.take()))
        .ok()
        .flatten();
    // released outside the borrow (`take` forgot a stale cache)
    drop(old);
}

/// `findExtEntry? env ext declName findAtSorted? (·.find?)` (Basic.lean) for a `DeclExt` or
/// `SigExt`, natively: the imported entry from its module's IR entries, else its module's entries
/// (sorted by name: `binSearch` with `Name.quickLt`), else the local state's `PersistentHashMap`,
/// always read. Imported lookups are cached ([`IMPORTED`]). The caller runs it unrecorded and
/// records the key, as with the original.
fn find_entry_native<T: Value>(
    env: &LeanEnvironment,
    ext: &Obj,
    n: &Name,
    find_sorted: impl Fn(&lean_obj::LArray<T>, Name) -> LOption<T>,
) -> LOption<T> {
    use lean_types::lean::environment::{
        EnvExtensionApi as _, KernelEnvironmentApi as _, LeanEnvironmentApi as _,
        PersistentEnvExtensionApi as _, VisibilityMapApi as _,
    };
    use slean_rt::containers::phash_map::PersistentHashMapExt as _;
    type State = lean_types::lean::data::persistent_hash_map::PersistentHashMap<Name, Obj>;
    let pext = environment::PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext);
    let inst = empty_state_inst();
    let header = env.base().private().header().as_obj();
    let key = (header.addr(), ext.addr(), NKey(n.clone()));
    let cached = IMPORTED.with(|c| c.borrow().current().and_then(|c| c.map.get(&key).cloned()));
    let imported = match cached {
        Some(i) => i,
        None => {
            let i = match crate::env::environment::get_module_idx_for_q(env, n).get() {
                None => Imported::No,
                Some(idx) => {
                    let ir = crate::env::environment::get_module_ir_entries(
                        inst.clone(),
                        pext,
                        env,
                        idx,
                    );
                    let mut r =
                        find_sorted(&lean_obj::LArray::<T>::from_obj(ir.into_obj()), n.clone());
                    if r.get().is_none() {
                        let entries = crate::env::environment::get_module_entries(
                            inst.clone(),
                            pext,
                            env,
                            idx,
                            environment::OLeanLevel::Exported,
                        );
                        r = find_sorted(
                            &lean_obj::LArray::<T>::from_obj(entries.into_obj()),
                            n.clone(),
                        );
                    }
                    Imported::Entry(r.get().map(|d| d.clone().into_obj()))
                }
            };
            let stale = IMPORTED.with(|c| {
                static IDLE: std::sync::Once = std::sync::Once::new();
                IDLE.call_once(|| slean_rt::task::on_worker_idle(release_imported_cache));
                let mut c = c.borrow_mut();
                let stale = c
                    .current()
                    .is_none()
                    .then(|| c.replace(ImportedCache::default()));
                if let Some(c) = c.get_mut() {
                    if !c.headers.iter().any(|x| x.ptr_eq(header)) {
                        c.headers.push(header.clone());
                    }
                    c.map.insert(key, i.clone());
                }
                stale
            });
            // an empty or forgotten cache, dropped outside the borrow
            drop(stale);
            i
        }
    };
    if let Imported::Entry(Some(e)) = imported {
        return LOption::some(T::from_obj(e));
    }
    let async_mode = pext.to_env_extension().async_mode().clone();
    let st = crate::env::environment::persistent_get_state(
        inst,
        pext,
        env.clone(),
        &async_mode,
        Name::anonymous(),
        false,
    );
    LOption::from_option(State::from_obj(st).find(n).cloned().map(T::from_obj))
}

/// `getDeclCore? env ext declName`
#[lean_obj::lean_export("Lean.Compiler.LCNF.getDeclCore?", boxed, red_arg(x1, x2 borrowed, x3), red_arg_boxed, repr(x0 = u8))]
pub fn get_decl_core(
    pu: Purity,
    env: LeanEnvironment,
    ext: &Obj,
    decl_name: Name,
) -> LOption<Decl> {
    let rec = slean_record::wants_reads().then(|| (env.clone(), decl_name.clone()));
    let found = unrecorded(|| {
        find_entry_native(&env, ext, &decl_name, |xs, k| {
            find_decl_at_sorted_q(pu, xs, k)
        })
    });
    if let Some((env2, key)) = &rec {
        record_key(env2, ext, key, &found);
    }
    found
}

/// `getSigCore? env ext declName`
#[lean_obj::lean_export("Lean.Compiler.LCNF.getSigCore?", boxed, red_arg(x1, x2 borrowed, x3), red_arg_boxed, repr(x0 = u8))]
pub fn get_sig_core(
    pu: Purity,
    env: LeanEnvironment,
    ext: &Obj,
    decl_name: Name,
) -> LOption<Signature> {
    let rec = slean_record::wants_reads().then(|| (env.clone(), decl_name.clone()));
    let found = unrecorded(|| {
        find_entry_native(&env, ext, &decl_name, |xs, k| {
            find_sig_at_sorted_q(pu, xs, k)
        })
    });
    if let Some((env2, key)) = &rec {
        record_key(env2, ext, key, &found);
    }
    found
}

/// `getBaseDecl? declName`: `getDeclCore? (← getEnv) baseExt declName`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.getBaseDecl?", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn get_base_decl(m: &mut CoreM<'_>, decl_name: Name) -> CoreResult<LOption<Decl>> {
    use crate::core::rt::core_m::CoreOps as _;
    Ok(get_decl_core(
        Purity::Pure,
        m.env(),
        crate::lean_globals::lean::compiler::lcnf::phase_ext::BASE_EXT
            .get()
            .as_obj(),
        decl_name,
    ))
}

/// `getMonoDecl? declName`: `getDeclCore? (← getEnv) monoExt declName`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.getMonoDecl?", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn get_mono_decl(m: &mut CoreM<'_>, decl_name: Name) -> CoreResult<LOption<Decl>> {
    use crate::core::rt::core_m::CoreOps as _;
    Ok(get_decl_core(
        Purity::Pure,
        m.env(),
        crate::lean_globals::lean::compiler::lcnf::phase_ext::MONO_EXT
            .get()
            .as_obj(),
        decl_name,
    ))
}

/// `getImpureSignature? declName`: `getSigCore? (← getEnv) impureSigExt declName`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.getImpureSignature?", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn get_impure_signature(m: &mut CoreM<'_>, decl_name: Name) -> CoreResult<LOption<Signature>> {
    use crate::core::rt::core_m::CoreOps as _;
    Ok(get_sig_core(
        Purity::Impure,
        m.env(),
        crate::lean_globals::lean::compiler::lcnf::phase_ext::IMPURE_SIG_EXT
            .get()
            .as_obj(),
        decl_name,
    ))
}

/// The local state of a declaration extension: `PersistentEnvExtension.getState` of `baseExt` or
/// `monoExt` (`Some(ext)`), or `EnvExtension.getState` of `impureExt` (`None`), each with its
/// defaults (the extension's asyncMode, no asyncDecl). Read unrecorded: the callers record the key
/// they look up.
fn local_state(env: &LeanEnvironment, ext: Option<&Obj>) -> DeclExtState {
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    let inst = empty_state_inst();
    let s = unrecorded(|| match ext {
        Some(ext) => {
            let pext = environment::PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext);
            let async_mode = pext.to_env_extension().async_mode().clone();
            crate::env::environment::persistent_get_state(
                inst,
                pext,
                env.clone(),
                &async_mode,
                Name::anonymous(),
                false,
            )
        }
        None => {
            let e = environment::EnvExtension::<Obj>::from_obj(
                crate::lean_globals::lean::compiler::lcnf::phase_ext::IMPURE_EXT
                    .get()
                    .as_obj()
                    .clone(),
            );
            crate::env::environment::get_state_unsafe(
                &inst,
                &e,
                env.clone(),
                e.async_mode(),
                Name::anonymous(),
                false,
            )
        }
    });
    DeclExtState::from_obj(s)
}

/// `s.find? declName` of a declaration extension's state.
fn find_local(s: &DeclExtState, decl_name: &Name) -> LOption<Decl> {
    use slean_rt::containers::phash_map::PersistentHashMapExt as _;
    LOption::from_option(s.find(decl_name).cloned().map(Decl::from_obj))
}

/// `getLocalImpureDecl? declName`: `impureExt.getState env |>.find? declName`, a read at the key.
#[lean_obj::lean_export("Lean.Compiler.LCNF.getLocalImpureDecl?", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn get_local_impure_decl(m: &mut CoreM<'_>, decl_name: &Name) -> CoreResult<LOption<Decl>> {
    use crate::core::rt::core_m::CoreOps as _;
    keyed::read_lazy(impure_fp, decl_name);
    Ok(find_local(&local_state(&m.env(), None), decl_name))
}

/// `getDeclAt? declName phase`: `getBaseDecl?`, `getMonoDecl?`, or the error of the impure phase.
#[lean_obj::lean_export("Lean.Compiler.LCNF.getDeclAt?", boxed, repr(x1 = u8))]
pub fn get_decl_at(m: &mut CoreM<'_>, decl_name: Name, phase: Phase) -> CoreResult<LOption<Decl>> {
    use crate::core::rt::message::ToMessageData as _;
    match phase {
        Phase::Base => get_base_decl(m, decl_name),
        Phase::Mono => get_mono_decl(m, decl_name),
        Phase::Impure => crate::core::rt::monad_env::throw_error(
            m,
            "Internal compiler error: getDecl? on impure is unsupported for now".to_message_data(),
        ),
    }
}

/// `getLocalDeclAt? declName phase`: the phase's extension's state, looked up at the key.
#[lean_obj::lean_export("Lean.Compiler.LCNF.getLocalDeclAt?", boxed, red_arg(x0 borrowed, x1, x5 borrowed, void), red_arg_boxed, repr(x1 = u8))]
pub fn get_local_decl_at(
    m: &mut CompilerM<'_>,
    decl_name: &Name,
    phase: Phase,
) -> CoreResult<LOption<Decl>> {
    use crate::core::rt::core_m::CoreOps as _;
    keyed::read_lazy(
        || match phase {
            Phase::Base => persistent_fp(
                crate::lean_globals::lean::compiler::lcnf::phase_ext::BASE_EXT
                    .get()
                    .as_obj(),
            ),
            Phase::Mono => persistent_fp(
                crate::lean_globals::lean::compiler::lcnf::phase_ext::MONO_EXT
                    .get()
                    .as_obj(),
            ),
            Phase::Impure => impure_fp(),
        },
        decl_name,
    );
    let env = m.inner().env();
    let state = match phase {
        Phase::Base => local_state(
            &env,
            Some(
                crate::lean_globals::lean::compiler::lcnf::phase_ext::BASE_EXT
                    .get()
                    .as_obj(),
            ),
        ),
        Phase::Mono => local_state(
            &env,
            Some(
                crate::lean_globals::lean::compiler::lcnf::phase_ext::MONO_EXT
                    .get()
                    .as_obj(),
            ),
        ),
        Phase::Impure => local_state(&env, None),
    };
    Ok(find_local(&state, decl_name))
}

type DeclWithPurity = lean_types::init::core::Sigma<lean_types::Boxed<Purity>, Obj>;

/// `⟨phase.toPurity, decl⟩`, a found declaration with its purity.
fn with_purity(phase: Phase, d: LOption<Decl>) -> LOption<DeclWithPurity> {
    let pu = match phase {
        Phase::Impure => Purity::Impure,
        Phase::Base | Phase::Mono => Purity::Pure,
    };
    match d.get() {
        Some(decl) => LOption::some(DeclWithPurity::mk(
            lean_types::Boxed::new(pu),
            decl.clone().into_obj(),
        )),
        None => LOption::none(),
    }
}

/// `getDecl? declName`: `getDeclAt? declName (← getPhase)` with the phase's purity.
#[lean_obj::lean_export("Lean.Compiler.LCNF.getDecl?", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn get_decl_q(m: &mut CompilerM<'_>, decl_name: Name) -> CoreResult<LOption<DeclWithPurity>> {
    let phase = m.ctx().phase();
    let d = get_decl_at(m.inner_mut(), decl_name, phase)?;
    Ok(with_purity(phase, d))
}

/// `getLocalDecl? declName`: `getLocalDeclAt? declName (← getPhase)` with the phase's purity.
#[lean_obj::lean_export("Lean.Compiler.LCNF.getLocalDecl?", boxed, red_arg(x0 borrowed, x1 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn get_local_decl_q(
    m: &mut CompilerM<'_>,
    decl_name: &Name,
) -> CoreResult<LOption<DeclWithPurity>> {
    let phase = m.ctx().phase();
    let d = get_local_decl_at(m, decl_name, phase)?;
    Ok(with_purity(phase, d))
}

/// The writes of saving `decl` in `phase`: its extension at its name (and, for the impure phase,
/// its signature in `impureSigExt`).
fn record_save(phase: Phase, decl: &Decl) {
    let name = decl_name(decl);
    match phase {
        Phase::Base => keyed::write_lazy(
            || {
                persistent_fp(
                    crate::lean_globals::lean::compiler::lcnf::phase_ext::BASE_EXT
                        .get()
                        .as_obj(),
                )
            },
            name,
            decl.as_obj(),
        ),
        Phase::Mono => keyed::write_lazy(
            || {
                persistent_fp(
                    crate::lean_globals::lean::compiler::lcnf::phase_ext::MONO_EXT
                        .get()
                        .as_obj(),
                )
            },
            name,
            decl.as_obj(),
        ),
        Phase::Impure => {
            keyed::write_lazy(impure_fp, name, decl.as_obj());
            keyed::write_lazy(
                || {
                    persistent_fp(
                        crate::lean_globals::lean::compiler::lcnf::phase_ext::IMPURE_SIG_EXT
                            .get()
                            .as_obj(),
                    )
                },
                name,
                decl.to_signature().as_obj(),
            );
        }
    }
}

/// `ext.addEntry env entry` for `baseExt`, `monoExt` or `impureSigExt`
/// (`PersistentEnvExtension.addEntry` with its defaults: the extension's asyncMode, no asyncDecl,
/// `log := .missing`).
fn add_entry(ext: &Obj, env: LeanEnvironment, entry: Obj) -> LeanEnvironment {
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    let pext = environment::PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(ext.clone());
    let async_mode = pext.to_env_extension().async_mode().clone();
    crate::env::environment::add_entry(
        pext,
        env,
        entry,
        &async_mode,
        Name::anonymous(),
        lean_types::lean::environment::WriteLog::missing(),
    )
}

/// `saveBaseDeclCore`, `saveMonoDeclCore` or `saveImpureDeclCore` by `phase`, unrecorded (the
/// callers record the key they write, [`record_save`]).
fn save_core(phase: Phase, env: LeanEnvironment, decl: Decl) -> LeanEnvironment {
    unrecorded(|| match phase {
        Phase::Base => add_entry(
            crate::lean_globals::lean::compiler::lcnf::phase_ext::BASE_EXT
                .get()
                .as_obj(),
            env,
            decl.into_obj(),
        ),
        Phase::Mono => add_entry(
            crate::lean_globals::lean::compiler::lcnf::phase_ext::MONO_EXT
                .get()
                .as_obj(),
            env,
            decl.into_obj(),
        ),
        Phase::Impure => {
            use lean_types::lean::environment::EnvExtensionApi as _;
            // `impureExt.modifyState env (fun s => s.insert decl.name decl)` (its defaults: the
            // extension's asyncMode, no asyncDecl, bumpGen, `log := .missing`), then
            // `impureSigExt.addEntry env decl.toSignature`.
            let sig = decl.to_signature().clone();
            let e = environment::EnvExtension::<Obj>::from_obj(
                crate::lean_globals::lean::compiler::lcnf::phase_ext::IMPURE_EXT
                    .get()
                    .as_obj()
                    .clone(),
            );
            let async_mode = e.async_mode().clone();
            let insert = lean_obj::closure::Closure::from_fn_with(
                vec![decl.into_obj()],
                1,
                |caps, mut s| {
                    use slean_rt::containers::phash_map::PersistentHashMapExt as _;
                    let s = DeclExtState::from_obj(s.pop().expect("the extension's state"));
                    let decl = &caps[0];
                    s.insert(decl_name(Decl::cast_ref(decl)).clone(), decl.clone())
                        .into_obj()
                },
            );
            let env = crate::env::environment::env_ext_modify_state(
                e,
                env,
                insert.into_obj(),
                &async_mode,
                Name::anonymous(),
                true,
                lean_types::lean::environment::WriteLog::missing(),
            );
            add_entry(
                crate::lean_globals::lean::compiler::lcnf::phase_ext::IMPURE_SIG_EXT
                    .get()
                    .as_obj(),
                env,
                sig.into_obj(),
            )
        }
    })
}

/// `saveBaseDeclCore env decl`: `baseExt.addEntry env decl`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.saveBaseDeclCore")]
pub fn save_base_decl_core(env: LeanEnvironment, decl: Decl) -> LeanEnvironment {
    record_save(Phase::Base, &decl);
    save_core(Phase::Base, env, decl)
}

/// `saveMonoDeclCore env decl`: `monoExt.addEntry env decl`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.saveMonoDeclCore")]
pub fn save_mono_decl_core(env: LeanEnvironment, decl: Decl) -> LeanEnvironment {
    record_save(Phase::Mono, &decl);
    save_core(Phase::Mono, env, decl)
}

/// `saveImpureDeclCore env decl`: the declaration in `impureExt`'s state, its signature added to
/// `impureSigExt`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.saveImpureDeclCore")]
pub fn save_impure_decl_core(env: LeanEnvironment, decl: Decl) -> LeanEnvironment {
    record_save(Phase::Impure, &decl);
    save_core(Phase::Impure, env, decl)
}

/// `Decl.saveBase`, `Decl.saveMono` or `Decl.saveImpure` by `phase`: `modifyEnv (save*DeclCore ·
/// decl)`.
fn decl_save_at(m: &mut CoreM<'_>, phase: Phase, decl: Decl) -> CoreResult<Obj> {
    // spec 001 DEC-9: with its free variables numbered from the start, its binder names Lean's
    // (`renumber_fvar_ids`). Compiled code calls the `___redArg` entry, which takes no context
    // (Lean's `Decl.saveBase` reads none): the renumbering, which runs the compiler's monad, needs
    // one, so that caller's declaration is saved as Lean saves it, with the ids it was made with
    // (tests/lean/compiler/phase_ext.lean's `#eval` aborted on the missing context).
    use crate::core::rt::core_m::CoreOps as _;
    use lean_obj::Value as _;
    let pu = crate::compiler::lcnf::compiler_m_ports::phase_to_purity(phase);
    let decl = if m.ctx().as_obj().is_scalar() {
        decl
    } else {
        crate::compiler::lcnf::internalize::renumber_fvar_ids(m, pu, decl)?
    };
    record_save(phase, &decl);
    m.modify_env(|env| save_core(phase, env, decl));
    Ok(Obj::boxed(0))
}

/// `decl` saved in `phase`'s extension normalized (`normalizeFVarIds`): the saved declaration, as
/// `Pass.saveBase`/`saveMono`/`saveImpure` save theirs. (Lean saves the declarations of
/// `extractClosed`, `reduceArity`, `toMono` and `specialize` with the fresh ids they were made
/// with, which follow everything the module's elaboration drew from the generator before: slean
/// draws a different number of them from run to run (caches, parallel realizations), and two
/// cold builds of Mathlib.Data.Matrix.Basic wrote `.olean.private` files differing in those ids
/// alone (`Lean.Compiler.LCNF.monoExt`'s `_uniq.1018139.373` against `_uniq.1018135.373`): 13
/// of 40 modules' pack content ids differed between two cold builds of one toolchain. Those
/// [`decl_save_at`] saves with their ids renumbered and their binder names kept, spec 001 DEC-9.)
pub(crate) fn save_normalized(m: &mut CoreM<'_>, phase: Phase, decl: Decl) -> CoreResult<Decl> {
    use crate::core::rt::core_m::CoreOps as _;
    let pu = crate::compiler::lcnf::compiler_m_ports::phase_to_purity(phase);
    let decl = crate::compiler::lcnf::internalize::normalize_fvar_ids(m, pu, decl)?;
    record_save(phase, &decl);
    m.modify_env(|env| save_core(phase, env, decl.clone()));
    Ok(decl)
}

/// `Decl.saveBase decl`
#[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.saveBase", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn decl_save_base(m: &mut CoreM<'_>, decl: Decl) -> CoreResult<Obj> {
    decl_save_at(m, Phase::Base, decl)
}

/// `Decl.saveMono decl`
#[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.saveMono", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn decl_save_mono(m: &mut CoreM<'_>, decl: Decl) -> CoreResult<Obj> {
    decl_save_at(m, Phase::Mono, decl)
}

/// `Decl.saveImpure decl`
#[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.saveImpure", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn decl_save_impure(m: &mut CoreM<'_>, decl: Decl) -> CoreResult<Obj> {
    decl_save_at(m, Phase::Impure, decl)
}

/// `Decl.save decl`: saved in the current phase's extension. A purity that does not match the
/// phase is `Phase.withPurityCheck`'s panic, after which the action is `instInhabitedOfMonad`'s
/// `pure default`: nothing saved (the write is still recorded, conservatively).
#[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.save", boxed, repr(x0 = u8), types(ret = "()"))]
pub fn decl_save(m: &mut CompilerM<'_>, pu: Purity, decl: Decl) -> CoreResult<Obj> {
    let phase = m.ctx().phase();
    if crate::compiler::lcnf::compiler_m_ports::phase_to_purity(phase) as u8 != pu as u8 {
        record_save(phase, &decl);
        let unit = lean_types::init::prelude::Inhabited::<Obj>::from_obj(Obj::boxed(0));
        let never = lean_obj::closure::Closure::from_fn_with(vec![], 1, |_, _| Obj::boxed(0));
        return Ok(
            crate::compiler::lcnf::pass_manager::pass_entries::with_purity_check(
                &unit,
                phase,
                pu,
                never.into_obj(),
            ),
        );
    }
    decl_save_at(m.inner_mut(), phase, decl)
}

/// The value of `mkDeclExt._auto_1` and `mkSigDeclExt._auto_1` (PhaseExt.lean): the tactic of
/// their `(name : Name := by exact decl_name%)` parameters, `exact` being `syntax (name := exact)
/// "exact " term : tactic` (Init/Tactics.lean) and `decl_name%` the builtin term parser
/// `Lean.Parser.Term.declName`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.mkSigDeclExt._auto_1",
    module = "Lean.Compiler.LCNF.PhaseExt"
)]
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.mkDeclExt._auto_1",
    module = "Lean.Compiler.LCNF.PhaseExt"
)]
pub fn exact_decl_name_auto() -> lean_types::init::prelude::Syntax {
    use crate::compiler::lcnf::basic::{auto_kind, auto_tactic_seq};
    use lean_obj::{LArray, LString};
    use lean_types::init::prelude::{SourceInfo, Syntax};
    let decl_name = Syntax::node(
        SourceInfo::none(),
        auto_kind(&["Lean", "Parser", "Term", "declName"]),
        LArray::from_vec(vec![Syntax::atom(
            SourceInfo::none(),
            LString::new("decl_name%"),
        )]),
    );
    auto_tactic_seq(Syntax::node(
        SourceInfo::none(),
        auto_kind(&["Lean", "Parser", "Tactic", "exact"]),
        LArray::from_vec(vec![
            Syntax::atom(SourceInfo::none(), LString::new("exact")),
            decl_name,
        ]),
    ))
}

lean_obj::global! {
    /// `baseTransparentDeclsExt : EnvExtension (List Name × NameSet)`.
    pub static BASE_TRANSPARENT_DECLS_EXT: Obj = "l___private_Lean_Compiler_LCNF_PhaseExt_0__Lean_Compiler_LCNF_baseTransparentDeclsExt";
    /// `monoTransparentDeclsExt : EnvExtension (List Name × NameSet)`.
    pub static MONO_TRANSPARENT_DECLS_EXT: Obj = "l___private_Lean_Compiler_LCNF_PhaseExt_0__Lean_Compiler_LCNF_monoTransparentDeclsExt";
    /// `impureTransparentDeclsExt : EnvExtension (List Name × NameSet)`.
    pub static IMPURE_TRANSPARENT_DECLS_EXT: Obj = "l___private_Lean_Compiler_LCNF_PhaseExt_0__Lean_Compiler_LCNF_impureTransparentDeclsExt";
}

/// `getTransparencyExt phase` as an untyped extension.
fn transparency_ext(phase: Phase) -> environment::EnvExtension<Obj> {
    let g = match phase {
        Phase::Base => BASE_TRANSPARENT_DECLS_EXT.get(),
        Phase::Mono => MONO_TRANSPARENT_DECLS_EXT.get(),
        Phase::Impure => IMPURE_TRANSPARENT_DECLS_EXT.get(),
    };
    environment::EnvExtension::<Obj>::from_obj(g.clone())
}

/// `getTransparencyExt phase`: the phase's set of declarations whose bodies are exported.
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.PhaseExt.0.Lean.Compiler.LCNF.getTransparencyExt", boxed, repr(x0 = u8))]
pub fn get_transparency_ext(
    phase: Phase,
) -> environment::EnvExtension<
    lean_types::Prod<
        lean_types::List<Name>,
        lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
    >,
> {
    environment::EnvExtension::from_obj(transparency_ext(phase).into_obj())
}

/// `isDeclTransparent env phase declName`: every declaration outside the module system, else the
/// phase's transparency set's membership.
#[lean_obj::lean_export("Lean.Compiler.LCNF.isDeclTransparent", boxed, repr(x1 = u8))]
pub fn is_decl_transparent(env: LeanEnvironment, phase: Phase, decl_name: &Name) -> bool {
    use lean_types::lean::environment::EnvironmentHeaderApi as _;
    if !crate::env::environment::header(&env).is_module() {
        return true;
    }
    crate::compiler_ir::compiler::lcnf::public_decls_ext::decl_set_contains(
        &env,
        &transparency_ext(phase),
        decl_name,
    )
}

/// `setDeclTransparent env phase declName`: the environment itself when the declaration is already
/// transparent, else the set's `(declName :: s.1, s.2.insert declName)`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.setDeclTransparent", boxed, repr(x1 = u8))]
pub fn set_decl_transparent(
    env: LeanEnvironment,
    phase: Phase,
    decl_name: Name,
) -> LeanEnvironment {
    if is_decl_transparent(env.clone(), phase, &decl_name) {
        return env;
    }
    crate::compiler_ir::compiler::lcnf::public_decls_ext::decl_set_insert(
        env,
        &transparency_ext(phase),
        decl_name,
    )
}

lean_obj::global! {
    /// `declOrderExt : EnvExtension (List Name × NameSet)` (`mkOrderedDeclSetExt`): the impure
    /// declarations in the order they were finalized.
    pub static DECL_ORDER_EXT: Obj = "l_Lean_Compiler_LCNF_declOrderExt";
}

/// `recordFinalImpureDecl env name`: `declOrderExt.modifyState env fun s => (name :: s.1,
/// s.2.insert name)`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.recordFinalImpureDecl")]
pub fn record_final_impure_decl(env: LeanEnvironment, name: Name) -> LeanEnvironment {
    let ext = environment::EnvExtension::<Obj>::from_obj(DECL_ORDER_EXT.get().clone());
    crate::compiler_ir::compiler::lcnf::public_decls_ext::decl_set_insert(env, &ext, name)
}

/// A `panic!` of `getImpureDeclIndices` (`mkPanicMessageWithDecl` at its line and column).
fn impure_decl_indices_panic(line: u32, col: u32, msg: &str) {
    let msg = format!(
        "PANIC at Lean.Compiler.LCNF.getImpureDeclIndices Lean.Compiler.LCNF.PhaseExt:{line}:{col}: {msg}"
    );
    let unit = lean_types::init::prelude::Inhabited::<Obj>::from_obj(Obj::boxed(0));
    let _ = lean_types::externs::init::prelude::panic_core(&unit, lean_obj::LString::new(&msg));
}

/// `getImpureDeclIndices env targets`: each target's index in `declOrderExt`'s order, the most
/// recently recorded declaration (the head of its list) `set.size`, the next one less. Its two
/// `assert!`s as compiled: a panic in the loop ends it with `ForInStep`'s default (`done (∅, 0)`),
/// the final one returns `Std.HashMap`'s default (`∅`).
#[lean_obj::lean_export("Lean.Compiler.LCNF.getImpureDeclIndices", boxed)]
pub fn get_impure_decl_indices(
    env: LeanEnvironment,
    targets: &lean_obj::LArray<Name>,
) -> lean_types::lean_std::data::hash_map::basic::HashMap<Name, lean_obj::Nat> {
    use lean_types::ListApi as _;
    use lean_types::lean::environment::EnvExtensionApi as _;
    use slean_rt::containers::HashMapExt as _;
    use slean_rt::containers::tree_set::TreeSetExt as _;
    type Indices = lean_types::lean_std::data::hash_map::basic::HashMap<Name, lean_obj::Nat>;
    // `let (names, set) := declOrderExt.getState env`, its default `([], {})`.
    let ext = environment::EnvExtension::<Obj>::from_obj(DECL_ORDER_EXT.get().clone());
    let inst = lean_types::init::prelude::Inhabited::<Obj>::from_obj(
        lean_types::Prod::<lean_types::List<Name>, Obj>::new(
            lean_types::List::nil(),
            Obj::boxed(1),
        )
        .into_obj(),
    );
    let st = crate::env::environment::get_state_unsafe(
        &inst,
        &ext,
        env,
        ext.async_mode(),
        Name::anonymous(),
        false,
    );
    let st = st.ctor().expect("declOrderExt's state is a pair");
    let names = lean_types::List::<Name>::cast_ref(st.field(0));
    let size =
        lean_types::lean_std::data::tree_set::basic::TreeSet::<Name>::cast_ref(st.field(1)).size();
    // `Std.HashSet.ofArray targets`: only its membership is read.
    let target_set: rustc_hash::FxHashSet<NKey> = targets.iter().map(|n| NKey(n.clone())).collect();
    let mut map = Indices::with_capacity(size);
    let mut i = size;
    for name in names.iter() {
        if target_set.contains(&NKey(name.clone())) {
            map = map.insert(name.clone(), lean_obj::Nat::small(i));
        }
        if i == 0 {
            impure_decl_indices_panic(234, 4, "assertion violation: i != 0\n    ");
            map = Indices::empty();
            break;
        }
        i -= 1;
    }
    if map.size() != targets.len() {
        impure_decl_indices_panic(236, 2, "assertion violation: map.size == targets.size\n  ");
        return Indices::empty();
    }
    map
}

/// `declLt a b`: `Name.quickLt a.name b.name`.
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.PhaseExt.0.Lean.Compiler.LCNF.declLt", boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed, repr(x0 = u8))]
pub fn decl_lt(_pu: Purity, a: &Decl, b: &Decl) -> bool {
    crate::data::data::name::quick_lt(decl_name(a), decl_name(b))
}

/// `sigLt a b`: `Name.quickLt a.name b.name`.
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.PhaseExt.0.Lean.Compiler.LCNF.sigLt", boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed, repr(x0 = u8))]
pub fn sig_lt(_pu: Purity, a: &Signature, b: &Signature) -> bool {
    crate::data::data::name::quick_lt(a.name(), b.name())
}

/// `as.binSearch k lt` (Init/Data/Array/BinSearch.lean, `binSearchAux` with its `lo`/`hi` steps and
/// its two `none` exits) for `lt` comparing names by `Name.quickLt` and a key `k` carrying `key`.
fn bin_search_by_name<T: Value>(
    xs: &lean_obj::LArray<T>,
    name_of: impl Fn(&T) -> &Name,
    key: &Name,
) -> LOption<T> {
    let n = xs.len();
    if n == 0 {
        return LOption::none();
    }
    let (mut lo, mut hi) = (0usize, n - 1);
    loop {
        let m = (lo + hi) / 2;
        let a = xs.get(m).expect("binSearchAux's midpoint is in bounds");
        if crate::data::data::name::quick_lt(name_of(a), key) {
            if m < hi {
                lo = m + 1;
            } else {
                return LOption::none();
            }
        } else if crate::data::data::name::quick_lt(key, name_of(a)) {
            if m == 0 || m - 1 < lo {
                return LOption::none();
            }
            hi = m - 1;
        } else {
            return LOption::some(a.clone());
        }
    }
}

/// `findDeclAtSorted? decls declName`: `decls.binSearch { default with name := declName } declLt`.
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.PhaseExt.0.Lean.Compiler.LCNF.findDeclAtSorted?", boxed, repr(x0 = u8))]
pub fn find_decl_at_sorted_q(
    _pu: Purity,
    decls: &lean_obj::LArray<Decl>,
    name: Name,
) -> LOption<Decl> {
    bin_search_by_name(decls, decl_name, &name)
}

/// `findSigAtSorted? sigs declName`: `sigs.binSearch { default with name := declName } sigLt`.
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.PhaseExt.0.Lean.Compiler.LCNF.findSigAtSorted?", boxed, repr(x0 = u8))]
pub fn find_sig_at_sorted_q(
    _pu: Purity,
    sigs: &lean_obj::LArray<Signature>,
    name: Name,
) -> LOption<Signature> {
    bin_search_by_name(sigs, |s| s.name(), &name)
}

/// `getLocalImpureDecls` (PhaseExt.lean): the names in impureExt's state (`getState` with its
/// defaults: the extension's asyncMode, no asyncDecl), in `PersistentHashMap.toArray`'s order (its
/// `foldl`).
#[lean_obj::lean_export("Lean.Compiler.LCNF.getLocalImpureDecls", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_local_impure_decls(m: &mut CoreM<'_>) -> CoreResult<lean_obj::LArray<Name>> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::environment::EnvExtensionApi as _;
    use slean_rt::containers::phash_map::PersistentHashMapExt as _;
    let e = environment::EnvExtension::<Obj>::from_obj(
        crate::lean_globals::lean::compiler::lcnf::phase_ext::IMPURE_EXT
            .get()
            .as_obj()
            .clone(),
    );
    let inst = empty_state_inst();
    let st = crate::env::environment::get_state_unsafe(
        &inst,
        &e,
        m.env(),
        e.async_mode(),
        Name::anonymous(),
        false,
    );
    let names = DeclExtState::from_obj(st).foldl(Vec::new(), |mut acc, k, _| {
        acc.push(k.clone());
        acc
    });
    Ok(lean_obj::LArray::from_vec(names))
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "phase_ext/derived.rs"]
pub mod derived;
