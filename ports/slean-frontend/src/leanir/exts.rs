//! The environment edits `leanir`'s `main` makes after the import (`src/LeanIR.lean`).

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::environment::{
    AsyncMode, AsyncModeApi as _, EnvExtension, LeanEnvironment as Environment,
    PersistentEnvExtension,
};
use lean_types::prelude::*;
use slean_rt::containers::phash_map::PersistentHashMapExt as _;

type IoError = lean_types::init::system::io_error::Error;
type IoResult<T> = Result<T, IoError>;

/// `ext.toEnvExtension`.
fn to_env_ext(ext: &Obj) -> EnvExtension<Obj> {
    EnvExtension::from_obj(
        ext.ctor()
            .expect("a PersistentEnvExtension")
            .field(0)
            .clone(),
    )
}

/// `ext.toEnvExtension.getState env` (its own async mode), over the state's `Inhabited`.
fn get_state(inst: &Obj, ext: &Obj, env: &Environment) -> Obj {
    use lean_types::lean::environment::EnvExtensionApi as _;
    let e = to_env_ext(ext);
    let mode = e.async_mode().clone();
    slean_lean::env::environment::get_state_unsafe(
        &lean_types::init::prelude::Inhabited::from_obj(inst.clone()),
        &e,
        env.clone(),
        &mode,
        Name::anonymous(),
        false,
    )
}

/// `ext.toEnvExtension.setState (asyncMode := .sync) (log := .unlogged) env s`.
fn set_state_sync(ext: &Obj, env: Environment, s: Obj) -> Environment {
    let s = lean_obj::Shared::new(s);
    let f = Closure::from_fn(1, move |_| s.get().clone()).into_obj();
    slean_lean::env::environment::modify_state_core(
        to_env_ext(ext),
        env,
        f,
        &AsyncMode::sync(),
        Name::anonymous(),
        true,
    )
}

/// `ext.toEnvExtension.setState (asyncMode := .sync) env s`, its write not logged (`log := .missing`):
/// an extension that logs its writes panics, as `modifyState` does.
fn set_state_sync_missing_log(ext: &Obj, env: Environment, s: Obj) -> Environment {
    use lean_types::lean::environment::EnvExtensionApi as _;
    let e = to_env_ext(ext);
    let env = if e.log_writes() {
        slean_lean::env::environment::panic_unlogged_write(e, &env)
    } else {
        env
    };
    set_state_sync(ext, env, s)
}

lean_obj::import! {
    fn inhabited_persistent_state(inst: Obj) -> Obj = "l_Lean_instInhabitedPersistentEnvExtensionState___redArg";
}

/// `initExt ext env`: the extension's state rebuilt from its imported entries (`addImportedFn`,
/// with `{ env, opts := {} }`), which `lean_initialize_minimal`'s startup leaves undone.
fn init_ext(ext: &Obj, inst: Obj, env: Environment) -> IoResult<Environment> {
    let inst = inhabited_persistent_state(inst);
    let s = get_state(&inst, ext, &env);
    let imported = s
        .ctor()
        .expect("a PersistentEnvExtensionState")
        .field(0)
        .clone();
    let add_imported = ext
        .ctor()
        .expect("a PersistentEnvExtension")
        .field(2)
        .clone();
    let ctx = Obj::new_ctor(
        0,
        [
            env.clone().into_obj(),
            slean_lean::lean_globals::lean::data::options::EMPTY
                .get()
                .clone()
                .into_obj(),
        ],
        0,
    )
    .finish();
    let r = Closure::from_obj(add_imported).apply(vec![imported, ctx, Obj::boxed(0)]);
    let new_state = lean_obj::closure::decode_est_out(r).map_err(IoError::from_obj)?;
    let mut s = s;
    s.make_mut()
        .expect("a PersistentEnvExtensionState")
        .set(1, new_state);
    Ok(set_state_sync(ext, env, s))
}

lean_obj::global! {
    pub static CSIMP_STATE_DEFAULT: Obj = "l_Lean_Compiler_CSimp_instInhabitedState_default";
    pub static INSTANCES_DEFAULT: Obj = "l_Lean_Meta_instInhabitedInstances_default";
    pub static CLASS_STATE_DEFAULT: Obj = "l_Lean_instInhabitedClassState_default";
    pub static MATCH_EXT_STATE: Obj = "l_Lean_Meta_Match_Extension_instInhabitedState";
    pub static MATCH_EXTENSION: Obj = "l_Lean_Meta_Match_Extension_extension";
}

/// The four extensions `initExt` rebuilds: `CSimp.ext.ext`, `instanceExtension.ext`,
/// `classExtension` and `Match.Extension.extension`.
pub(crate) fn init_extensions(env: Environment) -> IoResult<Environment> {
    let csimp = slean_lean::lean_globals::lean::compiler::c_simp_attr::EXT
        .get()
        .ctor()
        .expect("a ScopedEnvExtension")
        .field(1)
        .clone();
    let env = init_ext(&csimp, CSIMP_STATE_DEFAULT.get().clone(), env)?;
    let inst = slean_lean::lean_globals::lean::meta::instances::INSTANCE_EXTENSION
        .get()
        .ctor()
        .expect("a ScopedEnvExtension")
        .field(1)
        .clone();
    let env = init_ext(&inst, INSTANCES_DEFAULT.get().clone(), env)?;
    let env = init_ext(
        slean_lean::lean_globals::lean::class::CLASS_EXTENSION.get(),
        CLASS_STATE_DEFAULT.get().clone(),
        env,
    )?;
    init_ext(MATCH_EXTENSION.get(), MATCH_EXT_STATE.get().clone(), env)
}

/// The module's `@[extern]` signatures (`impureSigExt`) added again and made public.
pub(crate) fn add_extern_sigs(env: Environment, mod_idx: &Nat) -> Environment {
    use lean_types::lean::compiler::lcnf::basic::SignatureApi as _;
    let ext = PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(
        slean_lean::lean_globals::lean::compiler::lcnf::phase_ext::IMPURE_SIG_EXT
            .get()
            .clone(),
    );
    let inst = lean_types::init::prelude::Inhabited::from_obj(Obj::boxed(0));
    let decls = slean_lean::env::environment::get_module_entries(
        inst,
        &ext,
        &env,
        mod_idx,
        lean_types::lean::environment::OLeanLevel::from_repr(OLEAN_EXPORTED),
    );
    let decls: Vec<lean_types::lean::compiler::lcnf::basic::Signature> = decls
        .iter()
        .map(|d| lean_types::lean::compiler::lcnf::basic::Signature::cast_ref(d).clone())
        .filter(|d| {
            slean_lean::compiler_ir::compiler::extern_attr::is_extern(env.clone(), d.name().clone())
        })
        .collect();
    let mode = {
        use lean_types::lean::environment::EnvExtensionApi as _;
        ext.to_env_extension().async_mode().clone()
    };
    let mut env = env;
    for d in &decls {
        env = slean_lean::env::environment::add_entry(
            ext.clone(),
            env,
            d.clone().into_obj(),
            &mode,
            Name::anonymous(),
            lean_types::lean::environment::WriteLog::missing(),
        );
    }
    for d in &decls {
        env = slean_lean::compiler_ir::compiler::lcnf::public_decls_ext::entries::set_decl_public(
            env,
            d.name().clone(),
        );
    }
    env
}

/// `getModuleEntries`' default level: `OLeanLevel.exported`.
const OLEAN_EXPORTED: u8 = 0;

/// `declMapExt` filled with the module's IR declarations of `@[extern]` functions (boxed forms
/// by their unboxed name), so the set of local declarations is the one `lean` compiled.
pub(crate) fn fill_decl_map(env: Environment, mod_idx: &Nat) -> Environment {
    let ext = slean_lean::lean_globals::lean::compiler::ir::compiler_m::DECL_MAP_EXT
        .get()
        .clone();
    let inst = inhabited_persistent_state(Obj::boxed(0));
    let is = get_state(&inst, &ext, &env);
    let c = is.ctor().expect("a PersistentEnvExtensionState");
    let imported = LArray::<LArray<Obj>>::cast_ref(c.field(0)).clone();
    let state = c.field(1).clone();
    let i = usize::try_from(mod_idx.to_u64().unwrap_or(u64::MAX)).unwrap_or(usize::MAX);
    let entries = imported
        .get(i)
        .cloned()
        .unwrap_or_else(|| LArray::from_vec(Vec::new()));
    let sc = state.ctor().expect("a pair");
    let mut decls = sc.field(0).clone();
    let mut map =
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Name, Obj>::from_obj(
            sc.field(1).clone(),
        );
    for d in entries.iter() {
        let name = Name::cast_ref(ir_decl_name(d)).clone();
        if slean_lean::compiler_ir::compiler::extern_attr::is_extern(env.clone(), unbox_name(&name))
        {
            decls = Obj::new_ctor(1, [d.clone(), decls], 0).finish();
            map = map.insert(name, d.clone());
        }
    }
    let new_state = Obj::new_ctor(0, [decls, map.into_obj()], 0).finish();
    let mut is = is;
    is.make_mut()
        .expect("a PersistentEnvExtensionState")
        .set(1, new_state);
    set_state_sync_missing_log(&ext, env, is)
}

/// `Decl.name` of an IR declaration (`fdecl`/`extern`, its first field).
fn ir_decl_name(d: &Obj) -> &Obj {
    d.ctor().expect("an IR Decl").field(0)
}

/// `.str f "_boxed"` to `f`.
fn unbox_name(n: &Name) -> Name {
    use lean_types::init::prelude::NameView;
    match n.view() {
        NameView::Str { pre, str } if str.as_str() == "_boxed" => pre.clone(),
        _ => n.clone(),
    }
}

/// `{ env with base.private.header.imports := mod.imports }`: the module's own imports, so the
/// IR's dependencies are recorded rather than the module itself.
pub(crate) fn with_module_imports(env: Environment, mod_idx: &Nat) -> Environment {
    use lean_types::lean::environment::{
        EnvironmentHeaderApi as _, KernelEnvironmentApi as _, LeanEnvironmentApi as _,
        ModuleDataApi as _, VisibilityMapApi as _,
    };
    let header = slean_lean::env::environment::header(&env);
    let i = usize::try_from(mod_idx.to_u64().unwrap_or(u64::MAX)).unwrap_or(usize::MAX);
    let Some(m) = header.module_data().get(i).cloned() else {
        unreachable!("the module's index is in the header")
    };
    let base = env.base().clone();
    let private = base.private().clone();
    let h = private.header().clone().with_imports(m.imports().clone());
    env.with_base(base.with_private(private.with_header(h)))
}

/// `{ env }`: a `Core.State` with every other field at its default.
pub(crate) fn core_state_of_env(env: Environment) -> lean_types::lean::core_m::State {
    use lean_types::lean::core_m::{State, StateApi as _};
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    let parray_empty = || lean_types::lean::data::persistent_array::PersistentArray::<Obj>::empty();
    let phmap_empty = || Obj::new_ctor(0, [mk_empty_entries_array()], 0).finish();
    let ngen = lean_types::init::meta_types::NameGenerator::mk(
        Name::str(Name::anonymous(), LString::new("_uniq")),
        Nat::from_u64(1),
    );
    let aux = lean_types::lean::core_m::DeclNameGenerator::mk(
        Name::anonymous(),
        Nat::from_u64(1),
        lean_types::List::from_vec(Vec::new()),
    );
    let trace = lean_types::lean::util::trace::TraceState::mk(
        0,
        lean_types::lean::data::persistent_array::PersistentArray::from_obj(
            parray_empty().into_obj(),
        ),
    );
    let cache = slean_lean::core::rt::imports::core_cache_default();
    // `RecordedDeps`' default (`{}`), through lean-types' derived default: v4.37 added
    // `localInstClasses` and `instClassChanges` to v4.36's six fields.
    let deps =
        <lean_types::lean::core_m::RecordedDeps as lean_types::derive::Inhabited>::default_value();
    let messages = Obj::new_ctor(
        0,
        [
            parray_empty().into_obj(),
            parray_empty().into_obj(),
            slean_lean::lean_globals::lean::data::name_map::basic::NAME_SET_EMPTY
                .get()
                .clone()
                .into_obj(),
        ],
        0,
    )
    .finish();
    let info = Obj::new_ctor(
        0,
        [phmap_empty(), phmap_empty(), parray_empty().into_obj()],
        1,
    )
    .u8(0, 1)
    .finish();
    let next = slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
        .get()
        .clone()
        .add(&Nat::from_u64(1));

    State::mk(
        env,
        next,
        ngen,
        aux,
        trace,
        cache,
        deps,
        lean_types::lean::message::MessageLog::from_obj(messages),
        lean_types::lean::elab::info_tree::types::InfoState::from_obj(info),
        LArray::from_vec(Vec::new()),
    )
}

/// `{ s with moduleNameMap := s.moduleNameMap.modify modName fun m => { m with irPhases :=
/// .runtime } }`: the main module's IR is for the runtime only.
pub(crate) fn set_ir_phases_runtime(
    s: lean_types::lean::environment::ImportState,
    mod_name: &Name,
) -> lean_types::lean::environment::ImportState {
    use lean_types::lean::environment::{
        EffectiveImportApi as _, ImportStateApi as _, ImportedModuleApi as _,
    };
    use slean_rt::containers::hash_map::HashMapExt as _;
    let map = s.module_name_map().clone();
    let Some(m) = map.get(mod_name).cloned() else {
        return s;
    };
    let eff = m
        .to_effective_import()
        .clone()
        .with_ir_phases(lean_types::lean::setup::IRPhases::Runtime);
    let map = map.insert(mod_name.clone(), m.with_to_effective_import(eff));
    s.with_module_name_map(map)
}

fn mk_empty_entries_array() -> Obj {
    slean_lean::data::data::persistent_hash_map::mk_empty_entries_array().into_obj()
}

#[cfg(test)]
mod tests {
    /// spec 016 FR2: `{ env }`'s recorded dependencies are v4.37's `RecordedDeps`: eight object
    /// fields, `localInstClasses` and `instClassChanges` included, the shape its view checks. The
    /// state's environment is stored and never read here.
    #[test]
    fn core_state_of_env_records_v4_37_s_deps() {
        use lean_types::lean::core_m::{RecordedDepsApi as _, StateApi as _};
        let s = super::core_state_of_env(<super::Environment as lean_obj::Value>::from_obj(
            lean_obj::Obj::boxed(0),
        ));
        let deps = s.recorded_deps();
        let c = lean_obj::Value::as_obj(deps).ctor().expect("RecordedDeps");
        assert!(c.has_shape(8, 0), "RecordedDeps: {} objects", c.num_objs());
        assert!(deps.local_inst_classes().is_empty() && deps.inst_class_changes().is_empty());
    }
}
