//! Lean/ExtraModUses.lean: the per-module entries of the extra-dependency extensions
//! (`getIndirectModUses`, `getExtraModUses`, `isExtraRevModUse`), and `recordExtraModUseCore` and
//! `recordExtraModUseFromDecl` for Rust callers in any monad at or above `CoreM` (slean-core's
//! `TraceM`: `CoreM`, `MetaM` and the layers over it), its traces through that monad's
//! `addMessageContext` and its entries through its `modifyEnv` (spec 023 FR30).

use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::{Inhabited, InhabitedApi};
use lean_types::lean::environment::WriteLogApi as _;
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
/// `getIndirectModUses env modIdx`.
#[lean_obj::lean_export("Lean.getIndirectModUses", boxed)]
pub fn get_indirect_mod_uses(
    env: &LeanEnvironment,
    mod_idx: &Nat,
) -> LArray<lean_types::lean::extra_mod_uses::IndirectModUse> {
    LArray::from_obj(
        module_entries(
            crate::lean_globals::lean::extra_mod_uses::INDIRECT_MOD_USE_EXT.get(),
            env,
            mod_idx,
        )
        .into_obj(),
    )
}
/// `getExtraModUses env modIdx`.
#[lean_obj::lean_export("Lean.getExtraModUses", boxed)]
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
#[lean_obj::lean_export("Lean.isExtraRevModUse", boxed)]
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
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::environment::{
    AsyncMode, AsyncModeApi, EffectiveImportApi, EnvironmentHeaderApi, LeanEnvironmentApi,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::extra_mod_uses::{ExtraModUse, ExtraModUseApi};
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::lean::setup::ImportApi;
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
    fn host_trace(&mut self, cls: &Name, msg: &dyn Fn() -> MessageData) -> CoreResult<()> {
        crate::core::rt::trace::trace(self.0, cls, msg)
    }
}

/// `ext.getState (asyncMode := .local) env` of a `SimplePersistentEnvExtension`.
fn simple_state_local(ext: &Obj, env: &LeanEnvironment, default: Obj) -> Obj {
    crate::env::env_extension::simple_get_state(
        lean_types::init::prelude::Inhabited::from_obj(default),
        ext,
        env.clone(),
        &AsyncMode::local(),
        Name::anonymous(),
    )
}

/// The uses this module recorded so far (its local `extraModUses` state), `module exported meta`
/// each, sorted: what spec 027 FR37's shadow compares between the two elaborators.
#[cfg(feature = "elab-shadow")]
pub(crate) fn local_uses(env: &LeanEnvironment) -> Vec<String> {
    let ext = crate::lean_globals::lean::extra_mod_uses::EXTRA_MOD_USES
        .get()
        .clone();
    let state = simple_state_local(&ext, env, EMPTY_SET.get().clone());
    let set =
        lean_types::lean::data::persistent_hash_set::PersistentHashSet::<Obj>::from_obj(state);
    let mut out: Vec<String> = crate::data::data::persistent_hash_set::to_list(
        &::lean_obj::retype(INST_BEQ_EXTRA_MOD_USE.get().clone()),
        &::lean_obj::retype(
            crate::lean_globals::lean::extra_mod_uses::INST_HASHABLE_EXTRA_MOD_USE
                .get()
                .clone(),
        ),
        set,
    )
    .iter()
    .map(|u| {
        let u = ExtraModUse::cast_ref(u);
        format!(
            "{} {} {}",
            slean_init::core_data::init::data::to_string::name::name_to_string(
                u.module().clone(),
                true
            )
            .as_str(),
            u.is_exported(),
            u.is_meta()
        )
    })
    .collect();
    out.sort();
    out
}

use crate::core::rt::message::of_str as text;

crate::static_name! {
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
    let key = use_key(&ext, &entry);
    if let Some((ext_fp, use_fp)) = key {
        slean_record::record_ext_key(ext_fp, use_fp);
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
                lean_types::lean::environment::WriteLog::missing(),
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
    let ext_fp = slean_record::keyed::ext_fp(
        &lean_types::lean::environment::EnvExtensionApi::name(pext.to_env_extension()).clone(),
    );
    let use_fp = lean_obj::graph::Walk::new(1_000)
        .in_memory()
        .fingerprint(entry.as_obj())?;
    Some((ext_fp, use_fp))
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
    let header = crate::env::environment::header(&env);
    let modules = header.modules().clone();
    let Some(idx) = crate::env::environment::get_module_idx_for_q(&env, decl_name)
        .get()
        .cloned()
    else {
        return Ok(());
    };
    let Some(module) = idx.to_u64().and_then(|i| modules.get(i as usize).cloned()) else {
        return Ok(());
    };
    // `meta` declarations need no `meta` import
    let is_meta = is_meta
        && !crate::compiler_ir::compiler::meta_attr::is_marked_meta(
            m.host_env(),
            decl_name.clone(),
        );
    record_extra_mod_use_core_in(m, module.to_import().module().clone(), is_meta, decl_name)?;
    use slean_rt::containers::HashMapExt;
    type Indirect = lean_types::lean_std::data::hash_map::basic::HashMap<Name, LArray<Nat>>;
    let indirect = Indirect::from_obj(simple_state_local(
        crate::lean_globals::lean::extra_mod_uses::INDIRECT_MOD_USE_EXT.get(),
        &env,
        EMPTY_MAP.get().clone(),
    ));
    let idxs: LArray<Nat> = indirect.get(decl_name).cloned().unwrap_or_else(LArray::new);
    for i in idxs.iter() {
        // `env.header.modules[modIdx]!.module`
        let m_idx = i.to_u64().map_or(usize::MAX, |i| i as usize);
        let module = match modules.get(m_idx) {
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
        };
        record_extra_mod_use_core_in(m, module, false, decl_name)?;
    }
    Ok(())
}

// The dictionary-passing entry points: `variable [Monad m] [MonadEnv m] [MonadTrace m]
// [MonadOptions m] [MonadRef m] [AddMessageContext m]`, each continuation's captures starting
// with those six instances (`I_*`) and the computations built through their `Monad m`.

use crate::data::monad::Dict;
use lean_obj::closure::Closure;
use lean_types::init::prelude::{Monad, MonadRef};
use lean_types::lean::data::options::MonadOptions;
use lean_types::lean::environment::MonadEnv;
use lean_types::lean::extra_mod_uses::IndirectModUse;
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
        let pext = PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(caps[0].clone());
        let mode = pext.to_env_extension().async_mode().clone();
        let env = LeanEnvironment::from_obj(args.into_iter().next().expect("an environment"));
        crate::env::environment::add_entry(
            pext,
            env,
            caps[1].clone(),
            &mode,
            Name::anonymous(),
            lean_types::lean::environment::WriteLog::missing(),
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
        Dict::of(&c[I_MONAD]).bind_with(t, vec![then], |c, _| c[0].clone())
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

/// `recordIndirectModUse kind declName` (Lean/ExtraModUses.lean), in any monad with the
/// module's instances: unless the current module recorded it already (`getEntries` in
/// `.mainOnly` mode), the use is traced and added to `indirectModUseExt`.
#[lean_obj::lean_export("Lean.recordIndirectModUse", erased = [0], red_arg(x1, x2, x3, x4, x5, x6, x7, x8))]
pub fn record_indirect_mod_use(
    inst_monad: Monad<Obj>,
    inst_env: MonadEnv<Obj>,
    inst_trace: MonadTrace<Obj>,
    inst_options: MonadOptions<Obj>,
    inst_ref: MonadRef<Obj>,
    inst_amc: AddMessageContext<Obj>,
    kind: LString,
    decl_name: Name,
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
    c.push(kind.into_obj());
    c.push(decl_name.into_obj());
    d.bind_with(get, c, |c, env| {
        let entry = IndirectModUse::mk(
            LString::from_obj(c[N_INSTS].clone()),
            Name::from_obj(c[N_INSTS + 1].clone()),
        );
        let ext = crate::lean_globals::lean::extra_mod_uses::INDIRECT_MOD_USE_EXT
            .get()
            .clone();
        let entries = crate::env::env_extension::simple_get_entries(
            lean_types::init::prelude::Inhabited::from_obj(EMPTY_MAP.get().clone()),
            &ext,
            LeanEnvironment::from_obj(env),
            &AsyncMode::main_only(),
        );
        // `instBEqIndirectModUse` (derived): `kind` and `declName` equal
        let recorded = entries.iter().any(|e| {
            let e = IndirectModUse::cast_ref(e);
            e.kind().as_str() == entry.kind().as_str()
                && lean_types::derive::BEq::beq(e.decl_name(), entry.decl_name())
        });
        if recorded {
            return Dict::of(&c[I_MONAD]).pure(Obj::boxed(0));
        }
        let modify = modify_env_add_entry(c, ext, entry.into_obj());
        trace_then(c, modify, |c| {
            // m!"recording indirect mod use of `{declName}` ({kind})"
            let parts = [
                text("recording indirect mod use of `"),
                crate::data::vocab::message::message_of_name(Name::from_obj(
                    c[N_INSTS + 1].clone(),
                )),
                text("` ("),
                text(LString::cast_ref(&c[N_INSTS]).as_str()),
                text(")"),
            ];
            let mut it = parts.into_iter();
            let first = it.next().expect("parts");
            it.fold(first, MessageData::compose)
        })
    })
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

/// `recordExtraModUseCore` for each of `modules` from `i` on, in order, regular uses with the
/// hint `decl` (captures `c`: the instances).
fn record_each_m(c: &[Obj], modules: LArray<Name>, i: usize, decl: Name) -> Obj {
    let Some(m) = modules.get(i).cloned() else {
        return Dict::of(&c[I_MONAD]).pure(Obj::boxed(0));
    };
    let x = record_extra_mod_use_core_m(c, m, false, decl.clone());
    let mut caps = c[..N_INSTS].to_vec();
    caps.push(modules.into_obj());
    caps.push(decl.into_obj());
    Dict::of(&c[I_MONAD]).bind_with(x, caps, move |c, _| {
        record_each_m(
            c,
            LArray::from_obj(c[N_INSTS].clone()),
            i + 1,
            Name::from_obj(c[N_INSTS + 1].clone()),
        )
    })
}

/// `recordExtraModUseFromDecl declName isMeta` (Lean/ExtraModUses.lean), in any monad with the
/// module's instances: the module the declaration is imported from (a regular use when the
/// declaration is itself `meta`), then every module recorded as an indirect use of it.
#[lean_obj::lean_export("Lean.recordExtraModUseFromDecl", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7, x8), red_arg_boxed)]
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
                    0,
                    Name::from_obj(c[N_INSTS].clone()),
                )
            })
        })
    })
}

/// `copyExtraModUses src dest` (Lean/ExtraModUses.lean): each `extraModUses` entry `src` recorded
/// (`.local`), in order, added to `dest` unless `dest`'s state has it already.
#[lean_obj::lean_export("Lean.copyExtraModUses")]
pub fn copy_extra_mod_uses(src: LeanEnvironment, dest: LeanEnvironment) -> LeanEnvironment {
    let ext = crate::lean_globals::lean::extra_mod_uses::EXTRA_MOD_USES
        .get()
        .clone();
    let entries = crate::env::env_extension::simple_get_entries(
        lean_types::init::prelude::Inhabited::from_obj(EMPTY_SET.get().clone()),
        &ext,
        src,
        &AsyncMode::local(),
    );
    let pext = PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(ext.clone());
    let mode = {
        use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
        pext.to_env_extension().async_mode().clone()
    };
    let mut env = dest;
    for entry in entries.iter() {
        let state = simple_state_local(&ext, &env, EMPTY_SET.get().clone());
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
                lean_types::lean::environment::WriteLog::missing(),
            );
        }
    }
    env
}
