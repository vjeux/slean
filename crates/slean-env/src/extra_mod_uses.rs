//! Lean/ExtraModUses.lean: the per-module entries of the extra-dependency extensions
//! (`getIndirectModUses`, `getExtraModUses`, `isExtraRevModUse`), and `recordExtraModUseCore` and
//! `recordExtraModUseFromDecl` for Rust callers in any monad at or above `CoreM` (slean-core's
//! `TraceM`: `CoreM`, `MetaM` and the layers over it), its traces through that monad's
//! `addMessageContext` and its entries through its `modifyEnv` (spec 021 FR20).

use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::{Inhabited, InhabitedApi};
use lean_types::lean::environment::{LeanEnvironment, OLeanLevel, PersistentEnvExtension};

fn module_entries(ext: &Obj, env: &LeanEnvironment, idx: &Nat) -> LArray<Obj> {
    let ext = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext);
    crate::environment::get_module_entries(
        Inhabited::mk(Obj::boxed(0)),
        ext,
        env,
        idx,
        OLeanLevel::Exported,
    )
}
/// `getIndirectModUses env modIdx`.
pub fn get_indirect_mod_uses(
    env: &LeanEnvironment,
    mod_idx: &Nat,
) -> LArray<lean_types::lean::extra_mod_uses::IndirectModUse> {
    LArray::from_obj(
        module_entries(
            lean_calls::lean::extra_mod_uses::INDIRECT_MOD_USE_EXT.get(),
            env,
            mod_idx,
        )
        .into_obj(),
    )
}
/// `getExtraModUses env modIdx`.
pub fn get_extra_mod_uses(
    env: &LeanEnvironment,
    mod_idx: &Nat,
) -> LArray<lean_types::lean::extra_mod_uses::ExtraModUse> {
    LArray::from_obj(
        module_entries(
            lean_calls::lean::extra_mod_uses::EXTRA_MOD_USES.get(),
            env,
            mod_idx,
        )
        .into_obj(),
    )
}
/// `isExtraRevModUse env modIdx`: the module recorded a reverse use of itself.
pub fn is_extra_rev_mod_use(env: &LeanEnvironment, mod_idx: &Nat) -> bool {
    !module_entries(
        lean_calls::lean::extra_mod_uses::IS_EXTRA_REV_MOD_USE_EXT.get(),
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
    WriteLog, WriteLogApi,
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

fn env_of<'a>(m: &mut impl slean_core::rt::trace::TraceM<'a>) -> LeanEnvironment {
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

impl<'a, M: slean_core::rt::trace::TraceM<'a>> ExtraModUseHost for TraceHost<'_, M> {
    fn host_env(&mut self) -> LeanEnvironment {
        env_of(self.0)
    }
    fn host_modify_env(&mut self, f: &mut dyn FnMut(LeanEnvironment) -> LeanEnvironment) {
        // the monad's `modifyEnv`: at and above `MetaM` it also clears `Meta.Cache`
        self.0.modify_env_m(f)
    }
    fn host_trace(&mut self, cls: &Name, msg: &dyn Fn() -> MessageData) -> CoreResult<()> {
        slean_core::rt::trace::trace(self.0, cls, msg)
    }
}

/// `ext.getState (asyncMode := .local) env` of a `SimplePersistentEnvExtension`.
fn simple_state_local(ext: &Obj, env: &LeanEnvironment, default: Obj) -> Obj {
    crate::env_extension::simple_get_state(
        lean_types::init::prelude::Inhabited::from_obj(default),
        ext,
        env.clone(),
        &AsyncMode::local(),
        Name::anonymous(),
    )
}

use slean_core::rt::message::of_str as text;

slean_core::static_name! {
    EXTRA_MOD_USES_CLS = "extraModUses";
}
/// The states' `Inhabited` defaults (closed terms): `extraModUses`' empty `PHashSet`,
/// `indirectModUseExt`'s empty `NameMap`.
static EMPTY_SET: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    use lean_containers::PersistentHashMapExt;
    lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Name, Nat>::empty().into_obj()
});
static EMPTY_MAP: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    use lean_containers::HashMapExt;
    lean_types::lean_std::data::hash_map::basic::HashMap::<Name, LArray<Nat>>::empty().into_obj()
});

/// `recordExtraModUseCore mod isMeta hint`: the use `{ module := mod, isExported :=
/// (← getEnv).isExporting, isMeta }` added to `extraModUses` unless already there (traced under
/// `extraModUses`).
pub fn record_extra_mod_use_core<'a>(
    m: &mut impl slean_core::rt::trace::TraceM<'a>,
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
    let ext = lean_calls::lean::extra_mod_uses::EXTRA_MOD_USES
        .get()
        .clone();
    // spec 030 FR3: the check reads the one use, not the whole set (keyed by the use's content),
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
    let contains = lean_calls::lean::data::persistent_hash_set::contains(
        INST_BEQ_EXTRA_MOD_USE.get().clone(),
        lean_calls::lean::extra_mod_uses::INST_HASHABLE_EXTRA_MOD_USE
            .get()
            .clone(),
        lean_types::lean::data::persistent_hash_set::PersistentHashSet::from_obj(state),
        entry.clone(),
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
                lean_calls::lean::message::of_name(hint.clone()),
            )
        };
        let parts = [
            text("recording "),
            text(if is_exported { "public" } else { "private" }),
            text(" "),
            text(if is_meta { "meta" } else { "regular" }),
            text(" extra mod use "),
            lean_calls::lean::message::of_name(module.clone()),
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
            crate::environment::add_entry(
                pext.clone(),
                env,
                entry.clone().into_obj(),
                &mode,
                Name::anonymous(),
                WriteLog::missing(),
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
    use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
    let pext = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext);
    let ext_fp = slean_record::keyed::ext_fp(pext.to_env_extension().name());
    let use_fp = lean_obj::graph::Walk::new(1_000).fingerprint(entry.as_obj())?;
    Some((ext_fp, use_fp))
}

/// `recordExtraModUseFromDecl declName isMeta`: the module the declaration is imported from
/// (unless it is the current one), as a regular use when the declaration is itself `meta`; then
/// every module recorded as an indirect use of it, as regular uses.
pub fn record_extra_mod_use_from_decl<'a>(
    m: &mut impl slean_core::rt::trace::TraceM<'a>,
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
    let header = crate::environment::header(&env);
    let modules = header.modules().clone();
    let Some(idx) = crate::environment::get_module_idx_for_q(&env, decl_name)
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
        && !lean_calls::lean::compiler::meta_attr::is_marked_meta(m.host_env(), decl_name.clone());
    record_extra_mod_use_core_in(m, module.to_import().module().clone(), is_meta, decl_name)?;
    use lean_containers::HashMapExt;
    type Indirect = lean_types::lean_std::data::hash_map::basic::HashMap<Name, LArray<Nat>>;
    let indirect = Indirect::from_obj(simple_state_local(
        lean_calls::lean::extra_mod_uses::INDIRECT_MOD_USE_EXT.get(),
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
                    lean_calls::lean::environment::INST_INHABITED_EFFECTIVE_IMPORT_DEFAULT
                        .get()
                        .clone()
                        .into_obj(),
                );
                lean_calls::init::prelude::panic_core(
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
