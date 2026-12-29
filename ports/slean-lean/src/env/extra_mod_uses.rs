//! Lean/ExtraModUses.lean: the per-module entries of the extra-dependency extensions
//! (`getIndirectModUses`, `getExtraModUses`, `isExtraRevModUse`), and `recordExtraModUseCore` and
//! `recordExtraModUseFromDecl` for Rust callers in any monad at or above `CoreM` (slean-core's
//! `TraceM`: `CoreM`, `MetaM` and the layers over it), its traces through that monad's
//! `addMessageContext` and its entries through its `modifyEnv` (spec 023 FR30).

use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Inhabited;
use lean_types::lean::environment::{LeanEnvironment, OLeanLevel, PersistentEnvExtension};

fn module_entries(ext: &Obj, env: &LeanEnvironment, idx: &Nat) -> LArray<Obj> {
    let ext = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext);
    crate::env::environment::get_module_entries(
        Inhabited::mk(Obj::boxed(0)),
        ext,
        env,
        idx,
        OLeanLevel::Exported,
    )
}
/// `getExtraModUses env modIdx`.
pub fn get_extra_mod_uses(
    env: &LeanEnvironment,
    mod_idx: &Nat,
) -> LArray<lean_types::lean::extra_mod_uses::ExtraModUse> {
    LArray::from_obj(
        module_entries(
            crate::lean_globals::lean::extra_mod_uses::EXTRA_MOD_USES.get(),
            env,
            mod_idx,
        )
        .into_obj(),
    )
}
/// `isExtraRevModUse env modIdx`: the module recorded a reverse use of itself.
pub fn is_extra_rev_mod_use(env: &LeanEnvironment, mod_idx: &Nat) -> bool {
    !module_entries(
        crate::lean_globals::lean::extra_mod_uses::IS_EXTRA_REV_MOD_USE_EXT.get(),
        env,
        mod_idx,
    )
    .is_empty()
}

// ----- Recording extra module uses, in any monad at or above `CoreM` -----

use lean_obj::LString;
use lean_types::init::prelude::Name;
use lean_types::lean::environment::{
    AsyncMode,
    AsyncModeApi,
    EffectiveImportApi,
    EnvironmentHeaderApi,
    LeanEnvironmentApi,
    // WriteLog omitted on <= v4.35; callers use lean_types::compat::write_log_missing().
};
use lean_types::lean::exception::Exception;
use lean_types::lean::extra_mod_uses::{ExtraModUse, ExtraModUseApi};
use lean_types::lean::message::MessageData;
use lean_types::prelude::*;

type CoreResult<T> = Result<T, Exception>;

lean_obj::global! {
    /// `instBEqExtraModUse` (derived).
    pub static INST_BEQ_EXTRA_MOD_USE: lean_types::init::prelude::BEq<ExtraModUse> =
        "l_Lean_instBEqExtraModUse";
}

fn env_of<'a>(m: &mut impl crate::core::rt::trace::TraceM<'a>) -> LeanEnvironment {
    use lean_types::lean::core_m::StateApi;
    m.trace_core_mut().with_state(|s| s.env().clone())
}

/// What `recordExtraModUseCore` and `recordExtraModUseFromDecl` use of their monad: `getEnv`,
/// `modifyEnv` and `trace[cls] msg` (the message made only when the class is traced). A monad
/// over `CoreM` ([`TraceHost`]) or `CommandElabM` (slean-elab's) provides them.
pub trait ExtraModUseHost {
    /// `getEnv`.
    fn host_env(&mut self) -> LeanEnvironment;
    /// `modifyEnv f`.
    fn host_modify_env(&mut self, f: &mut dyn FnMut(LeanEnvironment) -> LeanEnvironment);
    /// `isTracingEnabledFor cls`.
    fn host_traces(&mut self, cls: &Name) -> CoreResult<bool>;
    /// `trace[cls] msg`.
    fn host_trace(&mut self, cls: &Name, msg: &dyn Fn() -> MessageData) -> CoreResult<()>;
}

/// A monad at or above `CoreM` (slean-core's `TraceM`) as an [`ExtraModUseHost`].
pub struct TraceHost<'m, M>(pub &'m mut M);

impl<'a, M: crate::core::rt::trace::TraceM<'a>> ExtraModUseHost for TraceHost<'_, M> {
    fn host_env(&mut self) -> LeanEnvironment {
        env_of(self.0)
    }
    fn host_modify_env(&mut self, f: &mut dyn FnMut(LeanEnvironment) -> LeanEnvironment) {
        // the monad's `modifyEnv`: at and above `MetaM` it also clears `Meta.Cache`
        self.0.modify_env_m(f)
    }
    fn host_traces(&mut self, cls: &Name) -> CoreResult<bool> {
        let core = self.0.trace_core();
        Ok(crate::core::rt::trace::is_tracing_enabled_for(core, cls))
    }
    fn host_trace(&mut self, cls: &Name, msg: &dyn Fn() -> MessageData) -> CoreResult<()> {
        crate::core::rt::trace::trace(self.0, cls, msg)
    }
}

/// `ext.getState (asyncMode := .local) env` of a `SimplePersistentEnvExtension`.
fn simple_state_local(ext: &Obj, env: &LeanEnvironment, default: Obj) -> Obj {
    crate::env::env_extension::simple_state_ref(
        lean_types::init::prelude::Inhabited::from_obj(default),
        ext,
        &env,
        &AsyncMode::local(),
        &Name::anonymous(),
    )
}

use crate::core::rt::message::of_str as text;

names! {
    EXTRA_MOD_USES_CLS = "extraModUses";
}
/// The states' `Inhabited` defaults (closed terms): `extraModUses`' empty `PHashSet`,
/// `indirectModUseExt`'s empty `NameMap`.
static EMPTY_SET: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    use slean_rt::containers::PersistentHashMapExt;
    lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Name, Nat>::empty().into_obj()
});
static EMPTY_MAP: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    use slean_rt::containers::HashMapExt;
    lean_types::lean_std::data::hash_map::basic::HashMap::<Name, LArray<Nat>>::empty().into_obj()
});

/// `recordExtraModUseCore mod isMeta hint`: the use `{ module := mod, isExported :=
/// (← getEnv).isExporting, isMeta }` added to `extraModUses` unless already there (traced under
/// `extraModUses`).
pub fn record_extra_mod_use_core<'a>(
    m: &mut impl crate::core::rt::trace::TraceM<'a>,
    module: Name,
    is_meta: bool,
    hint: &Name,
) -> CoreResult<()> {
    record_extra_mod_use_core_in(&mut TraceHost(m), module, is_meta, hint)
}

/// [`record_extra_mod_use_core`] in any [`ExtraModUseHost`].
pub fn record_extra_mod_use_core_in(
    m: &mut impl ExtraModUseHost,
    module: Name,
    is_meta: bool,
    hint: &Name,
) -> CoreResult<()> {
    let env = m.host_env();
    let entry = ExtraModUse::mk(module.clone(), env.is_exporting(), is_meta);
    let ext = crate::lean_globals::lean::extra_mod_uses::EXTRA_MOD_USES
        .get()
        .clone();
    // spec 031 FR89: the check reads the one use, not the whole set (keyed by the use's content),
    // and adding it writes that key; the set's read and write underneath are not recorded.
    // (a trace says which uses are new, and the splice corrects no message)
    let key = match slean_record::active() && m.host_traces(EXTRA_MOD_USES_CLS.get())? {
        true => None,
        false => use_key(&ext, &entry),
    };
    if let Some((ext_fp, use_fp)) = key {
        slean_record::record_own_ext_key(ext_fp, use_fp);
    }
    let read_state = || simple_state_local(&ext, &env, EMPTY_SET.get().clone());
    let state = if key.is_some() {
        slean_record::unrecorded(read_state)
    } else {
        read_state()
    };
    let contains = crate::data::data::persistent_hash_set::contains(
        ::lean_obj::retype(INST_BEQ_EXTRA_MOD_USE.get().clone()),
        ::lean_obj::retype(
            crate::lean_globals::lean::extra_mod_uses::INST_HASHABLE_EXTRA_MOD_USE
                .get()
                .clone(),
        ),
        lean_types::lean::data::persistent_hash_set::PersistentHashSet::from_obj(state),
        ::lean_obj::retype(entry.clone()),
    );
    if contains {
        return Ok(());
    }
    let is_exported = entry.is_exported();
    m.host_trace(EXTRA_MOD_USES_CLS.get(), &|| {
        // m!"recording {public|private} {meta|regular} extra mod use {mod}{ of hint}"
        // `Name.anonymous` is the scalar `0`
        let of_hint = if hint.as_obj().is_scalar() {
            text("")
        } else {
            MessageData::compose(
                text(" of "),
                crate::data::vocab::message::message_of_name(hint.clone()),
            )
        };
        let parts = [
            text("recording "),
            text(if is_exported { "public" } else { "private" }),
            text(" "),
            text(if is_meta { "meta" } else { "regular" }),
            text(" extra mod use "),
            crate::data::vocab::message::message_of_name(module.clone()),
            of_hint,
            text(""),
        ];
        let mut it = parts.into_iter();
        let first = it.next().expect("parts");
        it.fold(first, MessageData::compose)
    })?;
    let pext = PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(ext);
    let mode = {
        use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
        pext.to_env_extension().async_mode().clone()
    };
    // the caller's `modifyEnv`
    m.host_modify_env(&mut |env| {
        let add = || {
            crate::env::environment::add_entry(
                pext.clone(),
                env,
                entry.clone().into_obj(),
                &mode,
                Name::anonymous(),
                lean_types::compat::write_log_missing(),
            )
        };
        if key.is_some() {
            slean_record::unrecorded(add)
        } else {
            add()
        }
    });
    if let Some((ext_fp, use_fp)) = key {
        slean_record::write_ext_key(ext_fp, use_fp, use_fp);
    }
    Ok(())
}

/// The recording key of a use in `extraModUses` while recording: the extension's fingerprint and the
/// use's structural one (`None` when recording is off, or for a use too large to fingerprint,
/// whose read and write then cover the whole set).
fn use_key(ext: &Obj, entry: &ExtraModUse) -> Option<(slean_record::Fp, slean_record::Fp)> {
    if !slean_record::recording_enabled() {
        return None;
    }
    use lean_types::lean::environment::PersistentEnvExtensionApi;
    let pext = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext);
    let ext_fp = crate::env::environment::ext_key(pext.to_env_extension());
    Some((ext_fp, key_of(entry.as_obj())?))
}

/// What a use is known by in the records.
fn key_of(entry: &Obj) -> Option<slean_record::Fp> {
    lean_obj::graph::Walk::new(1_000)
        .in_memory()
        .fingerprint(entry)
}

/// The uses in `state`, one of `extraModUses`' states, the newest first.
fn uses_in(state: &Obj) -> lean_types::List<Obj> {
    use lean_types::lean::environment::{
        PersistentEnvExtensionState, PersistentEnvExtensionStateApi as _,
    };
    let state = PersistentEnvExtensionState::<Obj, Obj>::cast_ref(state).state();
    lean_types::Prod::<lean_types::List<Obj>, Obj>::cast_ref(state)
        .fst()
        .clone()
}

/// The uses that `new`, one of these states, has and `old` before it hadn't, by their keys (`None` for one without).
fn noted_since(old: &Obj, new: &Obj) -> Vec<Option<slean_record::Fp>> {
    let (old, new) = (uses_in(old), uses_in(new));
    let more = new.iter().count().saturating_sub(old.iter().count());
    new.iter().take(more).map(key_of).collect()
}

/// Something was worked out for a constant, or aside, which noted the uses that `new` has and `old` hadn't. The extension's `replay?` asks the kernel's list for each of
/// them, and adds those that it has already once more. (The other extensions' `replay?`s add the ones that aren't there.)
pub(crate) fn asks_who_noted(ext_fp: slean_record::Fp, old: &Obj, new: &Obj) {
    for key in noted_since(old, new) {
        match key {
            Some(key) => slean_record::record_ext_key(ext_fp, key),
            None => slean_record::record_ext(ext_fp),
        }
    }
}

/// Whether the use `key` is in the kernel's list in either run, since a command between the edited ones, which left `edited`, and the one that finds `here` noted it. That command
/// doesn't in one of the runs if the file's branch has the use from the edited commands there: those are `own`, `None` where they aren't known.
pub(crate) fn noted_between(
    edited: &Obj,
    here: &Obj,
    key: slean_record::Fp,
    own: &Option<std::collections::HashSet<slean_record::Fp>>,
) -> bool {
    own.as_ref().is_some_and(|own| !own.contains(&key))
        && noted_since(edited, here).contains(&Some(key))
}

/// The uses that one of the states `a` and `b` has alone, by their keys. `None` where one has no key.
pub(crate) fn in_one_alone(
    a: &Obj,
    b: &Obj,
) -> Option<std::collections::HashSet<slean_record::Fp>> {
    type Keys = std::collections::HashSet<slean_record::Fp>;
    let keys = |s: &Obj| uses_in(s).iter().map(key_of).collect::<Option<Keys>>();
    Some(&keys(a)? ^ &keys(b)?)
}

/// `recordExtraModUseFromDecl declName isMeta`: the module the declaration is imported from
/// (unless it is the current one), as a regular use when the declaration is itself `meta`; then
/// every module recorded as an indirect use of it, as regular uses.
pub fn record_extra_mod_use_from_decl<'a>(
    m: &mut impl crate::core::rt::trace::TraceM<'a>,
    decl_name: &Name,
    is_meta: bool,
) -> CoreResult<()> {
    record_extra_mod_use_from_decl_in(&mut TraceHost(m), decl_name, is_meta)
}

/// [`record_extra_mod_use_from_decl`] in any [`ExtraModUseHost`].
pub fn record_extra_mod_use_from_decl_in(
    m: &mut impl ExtraModUseHost,
    decl_name: &Name,
    is_meta: bool,
) -> CoreResult<()> {
    let env = m.host_env();
    let Some((module, others)) = modules_of(&env, decl_name) else {
        return Ok(());
    };
    // `meta` declarations need no `meta` import
    let is_meta = is_meta
        && !crate::compiler_ir::compiler::meta_attr::is_marked_meta(
            m.host_env(),
            decl_name.clone(),
        );
    record_extra_mod_use_core_in(m, module, is_meta, decl_name)?;
    for module in others {
        record_extra_mod_use_core_in(m, module, false, decl_name)?;
    }
    Ok(())
}

/// The modules of which a use of the declaration `decl_name` is one, if it's imported: its own, and those of its indirect uses.
fn modules_of(env: &LeanEnvironment, decl_name: &Name) -> Option<(Name, Vec<Name>)> {
    use slean_rt::containers::HashMapExt;
    type Indirect = lean_types::lean_std::data::hash_map::basic::HashMap<Name, LArray<Nat>>;
    let header = crate::env::environment::header(env);
    let modules = header.modules();
    let idx = crate::env::environment::get_module_idx_for_q(env, decl_name);
    let idx = idx.get()?.to_u64()?;
    let module = modules.get(idx as usize)?.to_import().module().clone();
    let indirect = Indirect::from_obj(simple_state_local(
        crate::lean_globals::lean::extra_mod_uses::INDIRECT_MOD_USE_EXT.get(),
        env,
        EMPTY_MAP.get().clone(),
    ));
    let others = indirect.get(decl_name).into_iter().flat_map(LArray::iter);
    let others = others.map(|i| {
        // `env.header.modules[modIdx]!.module`
        let m_idx = i.to_u64().map_or(usize::MAX, |i| i as usize);
        match modules.get(m_idx) {
            Some(e) => e.to_import().module().clone(),
            None => {
                let d = lean_types::init::prelude::Inhabited::<
                    lean_types::lean::environment::EffectiveImport,
                >::from_obj(
                    crate::lean_globals::lean::environment::INST_INHABITED_EFFECTIVE_IMPORT_DEFAULT
                        .get()
                        .clone()
                        .into_obj(),
                );
                lean_types::externs::init::prelude::panic_core(
                    &d,
                    LString::new("Error: index out of bounds"),
                )
                .to_import()
                .module()
                .clone()
            }
        }
    });
    Some((module, others.collect()))
}

/// [`record_extra_mod_use_from_decl`] of each of `used` that `decl` says is the use of a declaration, not `meta`: a map's keys with their numbers, in its order.
///
/// spec 043 FR38: that order goes by the hashes of the keys, and some can be variables, whose names have other ones below an edit. The modules that these are
/// the first uses of are written down in that order. So it shows where the others would come in another one for those variables.
pub fn record_uses_of_a_map(
    m: &mut crate::meta::basic::MetaM<'_>,
    used: Vec<(Obj, Nat)>,
    decl: impl Fn(&mut crate::core::rt::core_m::CoreM<'_>, &Obj) -> CoreResult<Option<Name>>,
) -> CoreResult<()> {
    use lean_types::lean::meta::tactic::simp::simp_theorems::Origin;
    use slean_rt::containers::Key as _;
    let mut decls: Vec<Name> = Vec::new();
    // (of each key, the place of its declaration among these)
    let mut places: Vec<Option<usize>> = Vec::new();
    for (key, _) in &used {
        let decl = decl(m.inner_mut(), key)?;
        places.push(decl.as_ref().map(|_| decls.len()));
        decls.extend(decl);
    }
    if let Some(first) = slean_base::numbers::from().filter(|_| decls.len() > 1) {
        let keys = used.iter().zip(&places);
        let (own, known): (Vec<_>, Vec<_>) =
            keys.partition(|((key, _), _)| lean_obj::numbers::has_number(key, first));
        let env = m.inner().with_state(|s| s.env().clone());
        let its = |place: &Option<usize>, uses: &[Vec<u64>]| {
            place.map_or_else(Vec::new, |i| uses[i].clone())
        };
        let shows = !own.is_empty() && {
            let uses = first_uses(&env, &decls);
            let of = |((key, came), place): (&(Obj, Nat), &Option<usize>)| {
                let hash = Origin::cast_ref(key).key_hash();
                Some((hash, came.to_u64()?, its(place, &uses)))
            };
            let items: Option<Vec<(u64, u64, Vec<u64>)>> = known.into_iter().map(of).collect();
            items.is_none_or(|items| {
                use slean_rt::containers::phash_map::raw::order_whatever_else;
                order_whatever_else(&items, own.len()).is_none()
            })
        };
        if shows {
            slean_base::numbers::shows();
        }
    }
    for decl in &decls {
        record_extra_mod_use_from_decl(m, decl, false)?;
    }
    Ok(())
}

/// The modules, by their names' hashes, of which `decls`, each noted by [`record_extra_mod_use_from_decl`] as a use that isn't `meta`, would be the first uses
/// in `env`.
fn first_uses(env: &LeanEnvironment, decls: &[Name]) -> Vec<Vec<u64>> {
    use slean_rt::containers::PersistentHashSetExt as _;
    type Uses = lean_types::lean::data::persistent_hash_set::PersistentHashSet<ExtraModUse>;
    // (who notes them reads this, use by use)
    slean_record::unrecorded(|| {
        let ext = crate::lean_globals::lean::extra_mod_uses::EXTRA_MOD_USES.get();
        let noted = Uses::from_obj(simple_state_local(ext, env, EMPTY_SET.get().clone()));
        let is_new = |module: &Name| {
            !noted.contains(&ExtraModUse::mk(module.clone(), env.is_exporting(), false))
        };
        let of = |decl: &Name| {
            let all = modules_of(env, decl).into_iter();
            let all = all.flat_map(|(own, others)| std::iter::once(own).chain(others));
            all.filter(is_new).map(|module| module.hash()).collect()
        };
        decls.iter().map(of).collect()
    })
}

// The dictionary-passing entry points: `variable [Monad m] [MonadEnv m] [MonadTrace m]
// [MonadOptions m] [MonadRef m] [AddMessageContext m]`, each continuation's captures starting
// with those six instances (`I_*`) and the computations built through their `Monad m`.

use crate::data::monad::Dict;
use lean_obj::closure::Closure;
use lean_types::init::prelude::{Monad, MonadRef};
use lean_types::lean::data::options::MonadOptions;
use lean_types::lean::environment::MonadEnv;
use lean_types::lean::message::AddMessageContext;
use lean_types::lean::util::trace::MonadTrace;

const I_MONAD: usize = 0;
const I_ENV: usize = 1;
const I_TRACE: usize = 2;
const I_OPTIONS: usize = 3;
const I_REF: usize = 4;
const I_AMC: usize = 5;
const N_INSTS: usize = 6;

/// `getEnv` of the captured `MonadEnv m`.
fn get_env_m(c: &[Obj]) -> Obj {
    MonadEnv::<Obj>::cast_ref(&c[I_ENV]).get_env().clone()
}

/// `modifyEnv (ext.addEntry · entry)` of the captured `MonadEnv m`: the entry added in the
/// extension's own async mode, as `PersistentEnvExtension.addEntry` does.
fn modify_env_add_entry(c: &[Obj], ext: Obj, entry: Obj) -> Obj {
    let f = Closure::from_fn_with(vec![ext, entry], 1, |caps, args| {
        use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
        let pext = PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(caps[0].take());
        let mode = pext.to_env_extension().async_mode().clone();
        let env = LeanEnvironment::from_obj(args.into_iter().next().expect("an environment"));
        crate::env::environment::add_entry(
            pext,
            env,
            caps[1].take(),
            &mode,
            Name::anonymous(),
            lean_types::compat::write_log_missing(),
        )
        .into_obj()
    });
    Closure::cast_ref(MonadEnv::<Obj>::cast_ref(&c[I_ENV]).modify_env()).apply1(f.into_obj())
}

/// `trace[extraModUses] msg` followed by `then` (an `m Unit`): the message is built from the
/// captures only when the class is traced, as the `trace[…]` macro's `if` does.
fn trace_then(c: &[Obj], then: Obj, msg: fn(&[Obj]) -> MessageData) -> Obj {
    let d = Dict::of(&c[I_MONAD]);
    let enabled = crate::data::util::trace::is_tracing_enabled_for(
        Monad::from_obj(c[I_MONAD].clone()),
        MonadTrace::from_obj(c[I_TRACE].clone()),
        MonadOptions::from_obj(c[I_OPTIONS].clone()),
        EXTRA_MOD_USES_CLS.get().clone(),
    );
    let mut caps = c.to_vec();
    caps.push(then);
    d.bind_with(enabled, caps, move |c, b| {
        let then = c[c.len() - 1].clone();
        if b.unbox() != Some(1) {
            return then;
        }
        let t = crate::data::util::trace::add_trace(
            Monad::from_obj(c[I_MONAD].clone()),
            MonadTrace::from_obj(c[I_TRACE].clone()),
            MonadRef::from_obj(c[I_REF].clone()),
            AddMessageContext::from_obj(c[I_AMC].clone()),
            EXTRA_MOD_USES_CLS.get().clone(),
            msg(&c[..c.len() - 1]),
        );
        Dict::of(&c[I_MONAD]).bind_with(t, vec![then], |c, _| c[0].take())
    })
}

/// The six instances as continuation captures.
fn insts(
    inst_monad: Monad<Obj>,
    inst_env: MonadEnv<Obj>,
    inst_trace: MonadTrace<Obj>,
    inst_options: MonadOptions<Obj>,
    inst_ref: MonadRef<Obj>,
    inst_amc: AddMessageContext<Obj>,
) -> Vec<Obj> {
    vec![
        inst_monad.into_obj(),
        inst_env.into_obj(),
        inst_trace.into_obj(),
        inst_options.into_obj(),
        inst_ref.into_obj(),
        inst_amc.into_obj(),
    ]
}

/// `recordExtraModUseCore mod isMeta hint` in any monad with the module's instances (captures
/// `c`: the instances).
fn record_extra_mod_use_core_m(c: &[Obj], module: Name, is_meta: bool, hint: Name) -> Obj {
    let d = Dict::of(&c[I_MONAD]);
    let mut caps = c[..N_INSTS].to_vec();
    caps.push(module.into_obj());
    caps.push(Obj::boxed(usize::from(is_meta)));
    caps.push(hint.into_obj());
    // `let entry := { module := mod, isExported := (← getEnv).isExporting, isMeta }`
    d.bind_with(get_env_m(c), caps, |c, env| {
        let entry = ExtraModUse::mk(
            Name::from_obj(c[N_INSTS].clone()),
            LeanEnvironment::cast_ref(&env).is_exporting(),
            c[N_INSTS + 1].unbox() == Some(1),
        );
        let mut caps = c.to_vec();
        caps.push(entry.into_obj());
        // `if !(extraModUses.getState (asyncMode := .local) (← getEnv)).contains entry`
        Dict::of(&c[I_MONAD]).bind_with(get_env_m(c), caps, |c, env| {
            let entry = ExtraModUse::from_obj(c[N_INSTS + 3].clone());
            let ext = crate::lean_globals::lean::extra_mod_uses::EXTRA_MOD_USES
                .get()
                .clone();
            let state = simple_state_local(
                &ext,
                &LeanEnvironment::from_obj(env),
                EMPTY_SET.get().clone(),
            );
            let contains = crate::data::data::persistent_hash_set::contains(
                ::lean_obj::retype(INST_BEQ_EXTRA_MOD_USE.get().clone()),
                ::lean_obj::retype(
                    crate::lean_globals::lean::extra_mod_uses::INST_HASHABLE_EXTRA_MOD_USE
                        .get()
                        .clone(),
                ),
                lean_types::lean::data::persistent_hash_set::PersistentHashSet::from_obj(state),
                ::lean_obj::retype(entry.clone()),
            );
            if contains {
                return Dict::of(&c[I_MONAD]).pure(Obj::boxed(0));
            }
            let modify = modify_env_add_entry(c, ext, entry.into_obj());
            trace_then(c, modify, |c| {
                // m!"recording {public|private} {meta|regular} extra mod use {mod}{ of hint}"
                let entry = ExtraModUse::cast_ref(&c[N_INSTS + 3]);
                let hint = &c[N_INSTS + 2];
                let of_hint = if hint.is_scalar() {
                    text("")
                } else {
                    MessageData::compose(
                        text(" of "),
                        crate::data::vocab::message::message_of_name(Name::from_obj(hint.clone())),
                    )
                };
                let parts = [
                    text("recording "),
                    text(if entry.is_exported() {
                        "public"
                    } else {
                        "private"
                    }),
                    text(" "),
                    text(if entry.is_meta() { "meta" } else { "regular" }),
                    text(" extra mod use "),
                    crate::data::vocab::message::message_of_name(Name::from_obj(
                        c[N_INSTS].clone(),
                    )),
                    of_hint,
                    text(""),
                ];
                let mut it = parts.into_iter();
                let first = it.next().expect("parts");
                it.fold(first, MessageData::compose)
            })
        })
    })
}

/// `for m in modules do recordExtraModUseCore m false decl`: regular uses with the hint `decl` (captures `c`: the instances).
fn record_each_m(c: &[Obj], modules: LArray<Obj>, decl: Name) -> Obj {
    let d = Dict::of(&c[I_MONAD]);
    let mut caps = c[..N_INSTS].to_vec();
    caps.push(decl.into_obj());
    let all = d.for_with(modules, Obj::boxed(0), caps, |d, c, m, _| {
        let decl = Name::from_obj(c[N_INSTS].clone());
        let x = record_extra_mod_use_core_m(c, Name::from_obj(m), false, decl);
        d.bind_with(x, vec![d.inst()], |c, _| {
            Dict::of(&c[0]).pure(crate::data::monad::go_on(Obj::boxed(0)))
        })
    });
    d.bind_with(all, vec![d.inst()], |c, _| {
        Dict::of(&c[0]).pure(Obj::boxed(0))
    })
}

/// `recordExtraModUseFromDecl declName isMeta` (Lean/ExtraModUses.lean), in any monad with the
/// module's instances: the module the declaration is imported from (a regular use when the
/// declaration is itself `meta`), then every module recorded as an indirect use of it.
pub fn record_extra_mod_use_from_decl_m(
    inst_monad: Monad<Obj>,
    inst_env: MonadEnv<Obj>,
    inst_trace: MonadTrace<Obj>,
    inst_options: MonadOptions<Obj>,
    inst_ref: MonadRef<Obj>,
    inst_amc: AddMessageContext<Obj>,
    decl_name: Name,
    is_meta: bool,
) -> Obj {
    let mut c = insts(
        inst_monad,
        inst_env,
        inst_trace,
        inst_options,
        inst_ref,
        inst_amc,
    );
    let d = Dict::of(&c[I_MONAD]);
    let get = get_env_m(&c);
    c.push(decl_name.into_obj());
    c.push(Obj::boxed(usize::from(is_meta)));
    d.bind_with(get, c, |c, env| {
        let env = LeanEnvironment::from_obj(env);
        let decl = Name::from_obj(c[N_INSTS].clone());
        let header = crate::env::environment::header(&env);
        let modules = header.modules().clone();
        let found = crate::env::environment::get_module_idx_for_q(&env, &decl)
            .get()
            .cloned()
            .and_then(|idx| idx.to_u64().and_then(|i| modules.get(i as usize).cloned()));
        let Some(module) = found else {
            return Dict::of(&c[I_MONAD]).pure(Obj::boxed(0));
        };
        // the indirect uses, read from this `env` (`env.header.modules[modIdx]!.module`)
        use slean_rt::containers::HashMapExt;
        type Indirect = lean_types::lean_std::data::hash_map::basic::HashMap<Name, LArray<Nat>>;
        let indirect = Indirect::from_obj(simple_state_local(
            crate::lean_globals::lean::extra_mod_uses::INDIRECT_MOD_USE_EXT.get(),
            &env,
            EMPTY_MAP.get().clone(),
        ));
        let idxs: LArray<Nat> = indirect.get(&decl).cloned().unwrap_or_else(LArray::new);
        let others: Vec<Name> = idxs
            .iter()
            .map(|i| {
                let m_idx = i.to_u64().map_or(usize::MAX, |i| i as usize);
                match modules.get(m_idx) {
                    Some(e) => e.to_import().module().clone(),
                    None => {
                        let d = lean_types::init::prelude::Inhabited::<
                            lean_types::lean::environment::EffectiveImport,
                        >::from_obj(
                            crate::lean_globals::lean::environment::INST_INHABITED_EFFECTIVE_IMPORT_DEFAULT
                                .get()
                                .clone()
                                .into_obj(),
                        );
                        lean_types::externs::init::prelude::panic_core(
                            &d,
                            LString::new("Error: index out of bounds"),
                        )
                        .to_import()
                        .module()
                        .clone()
                    }
                }
            })
            .collect();
        let mut caps = c.to_vec();
        caps.push(module.to_import().module().clone().into_obj());
        caps.push(LArray::from_vec(others).into_obj());
        // `let isMeta := isMeta && !isMarkedMeta (← getEnv) declName`
        Dict::of(&c[I_MONAD]).bind_with(get_env_m(c), caps, |c, env| {
            let decl = Name::from_obj(c[N_INSTS].clone());
            let is_meta = c[N_INSTS + 1].unbox() == Some(1)
                && !crate::compiler_ir::compiler::meta_attr::is_marked_meta(
                    LeanEnvironment::from_obj(env),
                    decl.clone(),
                );
            let first = record_extra_mod_use_core_m(
                c,
                Name::from_obj(c[N_INSTS + 2].clone()),
                is_meta,
                decl,
            );
            let caps = c.to_vec();
            Dict::of(&c[I_MONAD]).bind_with(first, caps, |c, _| {
                record_each_m(
                    c,
                    LArray::from_obj(c[N_INSTS + 3].clone()),
                    Name::from_obj(c[N_INSTS].clone()),
                )
            })
        })
    })
}

/// `copyExtraModUses src dest` (Lean/ExtraModUses.lean): each `extraModUses` entry `src` recorded
/// (`.local`), in order, added to `dest` unless `dest`'s state has it already.
pub fn copy_extra_mod_uses(src: LeanEnvironment, dest: LeanEnvironment) -> LeanEnvironment {
    let ext = crate::lean_globals::lean::extra_mod_uses::EXTRA_MOD_USES
        .get()
        .clone();
    // Which of these are new there follows from what's there, and slean works that out again below an edit: it's no more read than a use that
    // a command records ([`record_extra_mod_use_core_in`]).
    let entries = slean_record::unrecorded(|| {
        crate::env::env_extension::simple_get_entries(
            lean_types::init::prelude::Inhabited::from_obj(EMPTY_SET.get().clone()),
            &ext,
            src,
            &AsyncMode::local(),
        )
    });
    let pext = PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(ext.clone());
    let mode = {
        use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
        pext.to_env_extension().async_mode().clone()
    };
    let mut env = dest;
    for entry in entries.iter() {
        let state =
            slean_record::unrecorded(|| simple_state_local(&ext, &env, EMPTY_SET.get().clone()));
        let contains = crate::data::data::persistent_hash_set::contains(
            ::lean_obj::retype(INST_BEQ_EXTRA_MOD_USE.get().clone()),
            ::lean_obj::retype(
                crate::lean_globals::lean::extra_mod_uses::INST_HASHABLE_EXTRA_MOD_USE
                    .get()
                    .clone(),
            ),
            lean_types::lean::data::persistent_hash_set::PersistentHashSet::from_obj(state),
            ::lean_obj::retype(ExtraModUse::cast_ref(entry).clone()),
        );
        if !contains {
            env = crate::env::environment::add_entry(
                pext.clone(),
                env,
                entry.clone(),
                &mode,
                Name::anonymous(),
                lean_types::compat::write_log_missing(),
            );
        }
    }
    env
}
