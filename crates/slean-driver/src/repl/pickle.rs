//! Pickling in `slean repl` (spec 034 FR1, FR3): environments written to `.olean` files and read
//! back as the reference REPL does, so that its pickles and `slean repl`'s are interchangeable
//! (`CommandSnapshot.pickle`/`unpickle` in REPL/Snapshots.lean, `pickle`/`unpickle` in
//! REPL/Util/Pickle.lean, `Environment.replayToElabEnv` in REPL/Lean/Replay.lean; Copyright (c)
//! 2023 Scott Morrison and 2026 Lean FRO, Apache 2.0). A pickle is `saveModuleData` of a tuple:
//! the environment's imports and constants beyond them, the rest of the state (its closures and
//! caches left out) and the context.

use super::command::CommandSnapshot;
use lean_containers::{HashMapExt as _, PersistentHashMapExt as _};
use lean_obj::monad::Layer;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::init::system::file_path::FilePath;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::open_decl::OpenDeclView;
use lean_types::lean::declaration::{
    ConstantInfo, ConstantInfoView, DefinitionSafety, DefinitionValApi as _,
};
use lean_types::lean::elab::command::scope::ScopeApi as _;
use lean_types::lean::elab::command::{Context as CommandContext, ContextApi as _, StateApi as _};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::prelude::*;

/// A dotted name.
fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |n, p| Name::str(n, LString::new(p)))
}

/// `{ fileName := "", fileMap := default, snap? := none, cancelTk? := none }`: the context
/// `runCommand` gives an environment made without one.
pub fn default_command_context() -> CommandContext {
    let file_map = slean_lean::lean_globals::lean::data::position::INST_INHABITED_FILE_MAP_DEFAULT
        .get()
        .clone();
    let pos = <lean_types::init::prelude::PosRaw as lean_types::init::prelude::PosRawApi>::mk(
        Nat::small(0),
    );
    let scope = slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
        .get()
        .clone();
    // v4.37 adds `checkDeprecated := .all`, the field's default.
    slean_version::if_else_ge_4_37!({
        CommandContext::mk(
            LString::new(""),
            file_map,
            Nat::small(0),
            pos,
            lean_types::List::nil(),
            lean_types::Option::none(),
            scope,
            Syntax::missing(),
            lean_types::Option::none(),
            lean_types::Option::none(),
            false,
            lean_types::lean::core_m::DeprecationCheck::All,
        )
    } else {
        CommandContext::mk(
            LString::new(""),
            file_map,
            Nat::small(0),
            pos,
            lean_types::List::nil(),
            lean_types::Option::none(),
            scope,
            Syntax::missing(),
            lean_types::Option::none(),
            lean_types::Option::none(),
            false,
        )
    })
}

/// `env.constants.map₂`: the constants added on top of the imports.
fn constants_map2(env: &LeanEnvironment) -> Obj {
    use lean_types::lean::data::s_map::SMapApi as _;
    slean_lean::env::environment::constants(env.clone())
        .map2()
        .clone()
}

/// `ConstantInfo.isPartial`.
fn is_partial(ci: &ConstantInfo) -> bool {
    matches!(ci.view(), ConstantInfoView::DefnInfo { val } if val.safety() == DefinitionSafety::Partial)
}

/// `Environment.replayToElabEnv env (Std.HashMap.ofList map₂.toList)`: each constant that is
/// neither unsafe nor partial added unchecked (`lake_environment_add`), in the order the hash
/// map folds them.
fn replay_to_elab_env(env: LeanEnvironment, map2: &Obj) -> LeanEnvironment {
    type PMap = lean_types::lean::data::persistent_hash_map::PersistentHashMap<Name, ConstantInfo>;
    type HMap = lean_types::lean_std::data::hash_map::basic::HashMap<Name, ConstantInfo>;
    // `toList` conses each entry of the fold: the list is the fold reversed.
    let mut list: Vec<(Name, ConstantInfo)> =
        PMap::cast_ref(map2).foldl(vec![], |mut acc, k, v| {
            acc.push((k.clone(), v.clone()));
            acc
        });
    list.reverse();
    let map = list
        .into_iter()
        .fold(HMap::empty(), |m, (k, v)| m.insert(k, v));
    map.fold(env, |env, _, ci| {
        if slean_lean::data::vocab::declaration::is_unsafe(ci) || is_partial(ci) {
            env
        } else {
            slean_lean::env::environment::lake_add(env, ci.clone())
        }
    })
}

/// `importModules imports {} 0 (loadExts := true)`.
fn import_modules(
    imports: LArray<lean_types::lean::setup::Import>,
) -> Result<LeanEnvironment, IoError> {
    slean_lean::data::util::importing_flag::enable_initializers_execution();
    slean_lean::env::module_data::import_modules(
        imports,
        slean_lean::lean_globals::lean::data::options::EMPTY
            .get()
            .clone(),
        0,
        LArray::new(),
        false,
        true,
        lean_types::lean::environment::OLeanLevel::from_repr(2),
        Obj::boxed(1),
    )
}

/// `activateScoped` for each namespace the state's scope opens (`unpickle`'s last step, in
/// `CommandElabM`).
fn activate_open_scopes(
    ctx: &CommandContext,
    state: lean_types::lean::elab::command::State,
) -> lean_types::lean::elab::command::State {
    let opens: Vec<Name> = state
        .scopes()
        .iter()
        .next()
        .map(|s| {
            s.open_decls()
                .iter()
                .filter_map(|o| match o.view() {
                    OpenDeclView::Simple { ns, .. } => Some(ns.clone()),
                    _ => None,
                })
                .collect()
        })
        .unwrap_or_default();
    let ((), state) = Layer::run_io(ctx, state, |cm| {
        for ns in &opens {
            slean_lean::elab::log::activate_scoped(cm, ns);
        }
    });
    state
}

/// `CommandSnapshot.pickle p path`.
pub fn pickle_command(p: &CommandSnapshot, path: &str) -> Result<(), IoError> {
    let st = &p.cmd_state;
    let env = st.env();
    // `CompactableCommandSnapshot` from the state: `nextInstIdx` is not a field of
    // `Command.State`, so it keeps its default.
    let compact = Obj::new_ctor(
        0,
        [
            st.scopes().clone().into_obj(),
            st.next_macro_scope().clone().into_obj(),
            st.max_rec_depth().clone().into_obj(),
            Nat::small(1).into_obj(),
            st.ngen().clone().into_obj(),
        ],
        0,
    )
    .finish();
    let data = lean_types::Prod::new(
        slean_lean::env::environment::imports(env).into_obj(),
        lean_types::Prod::new(
            constants_map2(env),
            lean_types::Prod::new(compact, p.cmd_context.clone().into_obj()),
        ),
    );
    save_pickle(
        path,
        &name(&["REPL", "CommandSnapshot", "pickle"]),
        &lean_types::lean::environment::ModuleData::from_obj(data.into_obj()),
    )?;
    Ok(())
}

/// The fields of a tuple `(a, b, c, …)` (nested `Prod`s), `n` of them.
/// A malformed pickle (not of this kind, or damaged) is an error, never a panic.
fn tuple(o: Obj, n: usize) -> Result<Vec<Obj>, IoError> {
    let mut out = vec![];
    let mut cur = o;
    for _ in 1..n {
        let c = cur.ctor().ok_or_else(|| not_a_pickle("a tuple"))?;
        out.push(c.field(0).clone());
        let next = c.field(1).clone();
        cur = next;
    }
    out.push(cur);
    Ok(out)
}

/// The error of a pickle file whose contents are not what this kind of pickle holds (`what`).
fn not_a_pickle(what: &str) -> IoError {
    slean_init::system::init::system::io_error::user_error(LString::new(&format!(
        "not a pickle of this kind: expected {what}"
    )))
}

/// `CommandSnapshot.unpickle path`: the imports imported, the constants replayed, the state's
/// pickled fields over `Command.mkState env`, the scopes the state opens activated.
pub fn unpickle_command(path: &str) -> Result<CommandSnapshot, IoError> {
    let r = read_pickle(path)?;
    // The compacted region is never freed, as the reference REPL ignores it.
    let parts = tuple(r.fst().clone().into_obj(), 4)?;
    let imports = LArray::<lean_types::lean::setup::Import>::from_obj(parts[0].clone());
    let env = import_modules(imports)?;
    let env = replay_to_elab_env(env, &parts[1]);
    let compact = parts[2]
        .ctor()
        .ok_or_else(|| not_a_pickle("a command snapshot"))?;
    let state = slean_lean::elab::command::mk_state(
        env,
        slean_lean::lean_globals::lean::message::EMPTY.get().clone(),
        slean_lean::lean_globals::lean::data::options::EMPTY
            .get()
            .clone(),
    )
    .with_scopes(lean_types::List::from_obj(compact.field(0).clone()))
    .with_next_macro_scope(Nat::from_obj(compact.field(1).clone()))
    .with_max_rec_depth(Nat::from_obj(compact.field(2).clone()))
    .with_ngen(lean_types::init::meta_types::NameGenerator::from_obj(
        compact.field(4).clone(),
    ));
    let ctx = CommandContext::from_obj(parts[3].clone());
    let state = activate_open_scopes(&ctx, state);
    Ok(CommandSnapshot {
        cmd_state: state,
        cmd_context: ctx,
    })
}

/// `activateScoped ns` on an environment: each scoped extension's `activateScoped`.
fn activate_scoped_env(env: LeanEnvironment, ns: &Name) -> LeanEnvironment {
    type AnyScopedExt = lean_types::lean::scoped_env_extension::ScopedEnvExtension<Obj, Obj, Obj>;
    let r = lean_obj::monad::LeanRef::<LArray<Obj>>::new(
        slean_lean::lean_globals::lean::scoped_env_extension::SCOPED_ENV_EXTENSIONS_REF
            .get()
            .clone(),
    )
    .expect("scopedEnvExtensionsRef is a reference");
    let mut env = env;
    for ext in r.get().iter() {
        env = slean_lean::env::scoped_env_extension::activate_scoped(
            AnyScopedExt::from_obj(ext.clone()),
            env,
            ns.clone(),
        );
    }
    env
}

/// The namespaces opened simply (`.simple ns _`) among `opens`.
fn simple_opens(
    opens: &lean_types::List<lean_types::lean::data::open_decl::OpenDecl>,
) -> Vec<Name> {
    opens
        .iter()
        .filter_map(|o| match o.view() {
            OpenDeclView::Simple { ns, .. } => Some(ns.clone()),
            _ => None,
        })
        .collect()
}

/// `{ env, nextMacroScope, ngen }` as a `Core.State`: every other field at its default (as
/// slean-elab's `ContextInfo.runCoreM` builds its state).
fn core_state_with(
    env: LeanEnvironment,
    next_macro_scope: Nat,
    ngen: lean_types::init::meta_types::NameGenerator,
) -> lean_types::lean::core_m::State {
    use lean_containers::persistent_array::PersistentArrayExt as _;
    use lean_types::lean::core_m::{CacheApi as _, DeclNameGeneratorApi as _};
    let empty_cache_map =
        || lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty();
    let dng = lean_types::lean::core_m::DeclNameGenerator::mk(
        Name::anonymous(),
        Nat::small(1),
        lean_types::List::nil(),
    );
    let trace = <lean_types::lean::util::trace::TraceState as lean_types::lean::util::trace::TraceStateApi>::mk(
        0,
        lean_types::lean::data::persistent_array::PersistentArray::empty(),
    );
    let cache = lean_types::lean::core_m::Cache::mk(empty_cache_map(), empty_cache_map());
    let messages = slean_lean::lean_globals::lean::message::EMPTY.get().clone();
    let info = <lean_types::lean::elab::info_tree::types::InfoState as lean_types::lean::elab::info_tree::types::InfoStateApi>::mk(
        true,
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
        lean_types::lean::data::persistent_array::PersistentArray::empty(),
    );
    slean_version::if_else_ge_4_36!({
        {
            use lean_types::lean::core_m::RecordedDepsApi as _;
            <lean_types::lean::core_m::State as lean_types::lean::core_m::StateApi>::mk(
                env,
                next_macro_scope,
                ngen,
                dng,
                trace,
                cache,
                lean_types::compat::recorded_deps_mk(
                    LArray::new(),
                    slean_lean::lean_globals::lean::data::options::EMPTY.get().clone(),
                    LArray::new(),
                    Nat::small(0),
                    Nat::small(0),
                    Nat::small(0),
                ),
                messages,
                info,
                LArray::new(),
            )
        }
    } else {
        <lean_types::lean::core_m::State as lean_types::lean::core_m::StateApi>::mk(
            env,
            next_macro_scope,
            ngen,
            dng,
            trace,
            cache,
            messages,
            info,
            LArray::new(),
        )
    })
}

/// `ProofSnapshot.pickle p path`: the imports and constants, `CompactableCoreState`, the core
/// context, the meta state, `CompactableMetaContext` (the configuration from `getConfig`),
/// the term state, `CompactableTermContext` (of `{}`: what `Term.Context` lacks at its
/// default), the tactic state and context, and the root goals.
pub fn pickle_proof(p: &super::snapshots::ProofSnapshot, path: &str) -> Result<(), IoError> {
    use lean_containers::persistent_array::PersistentArrayExt as _;
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::meta::basic::ContextApi as _;
    let env = p.core_state.env();
    let compact_core = Obj::new_ctor(
        0,
        [
            p.core_state.next_macro_scope().clone().into_obj(),
            p.core_state.ngen().clone().into_obj(),
        ],
        0,
    )
    .finish();
    let mc = &p.meta_context;
    let compact_meta = Obj::new_ctor(
        0,
        [
            slean_lean::meta::basic_state::exports::context_config(mc).into_obj(),
            mc.lctx().clone().into_obj(),
            mc.local_instances().clone().into_obj(),
            mc.def_eq_ctx_q().clone().into_obj(),
            mc.synth_pending_depth().clone().into_obj(),
        ],
        0,
    )
    .finish();
    // `{ termContext with }`, from the fields `Term.Context` has (REPL/Snapshots.lean); the
    // others at `CompactableTermContext`'s defaults.
    let tc = slean_lean::elab::term::term_elab_m::default_term_context().into_obj();
    let c = tc.ctor().expect("Term.Context");
    let compact_term = Obj::new_ctor(
        0,
        [
            c.field(0).clone(),
            Obj::boxed(1),
            c.field(1).clone(),
            lean_types::lean::data::persistent_array::PersistentArray::<Obj>::empty().into_obj(),
            c.field(4).clone(),
            c.field(5).clone(),
        ],
        9,
    )
    .u8(0, c.u8(0))
    .u8(1, c.u8(1))
    .u8(2, 0)
    .u8(3, c.u8(2))
    .u8(4, c.u8(4))
    .u8(5, c.u8(6))
    .u8(6, c.u8(7))
    .u8(7, c.u8(8))
    .u8(8, c.u8(9))
    .finish();
    let tactic_state = <lean_types::lean::elab::term::term_elab_m::TacticState as lean_types::lean::elab::term::term_elab_m::TacticStateApi>::mk(
        lean_types::List::from_vec(p.goals.clone()),
    );
    let tactic_context = <lean_types::lean::elab::tactic::basic::Context as lean_types::lean::elab::tactic::basic::ContextApi>::mk(
        Name::anonymous(),
        true,
    );
    let items: Vec<Obj> = vec![
        slean_lean::env::environment::imports(env).into_obj(),
        constants_map2(env),
        compact_core,
        p.core_context.clone().into_obj(),
        p.meta_state.clone().into_obj(),
        compact_meta,
        p.term_state.clone().into_obj(),
        compact_term,
        tactic_state.into_obj(),
        tactic_context.into_obj(),
        lean_types::List::from_vec(p.root_goals.clone()).into_obj(),
    ];
    let data = items
        .into_iter()
        .rev()
        .reduce(|acc, x| lean_types::Prod::new(x, acc).into_obj())
        .expect("eleven items");
    save_pickle(
        path,
        &name(&["REPL", "ProofSnapshot", "pickle"]),
        &lean_types::lean::environment::ModuleData::from_obj(data),
    )?;
    Ok(())
}

/// `ProofSnapshot.unpickle path cmd?`: the constants replayed on the given environment's (else
/// on the imports, imported), the states and contexts rebuilt from their pickled parts
/// (`{ coreState with env }`, `{ metaContext with }`, `{ termContext with }`: the other fields at
/// their defaults), the namespaces the core context opens activated.
pub fn unpickle_proof(
    path: &str,
    cmd: Option<&CommandSnapshot>,
) -> Result<super::snapshots::ProofSnapshot, IoError> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    use lean_types::lean::meta::basic::ContextApi as _;
    let r = read_pickle(path)?;
    let parts = tuple(r.fst().clone().into_obj(), 11)?;
    let env = match cmd {
        None => import_modules(LArray::from_obj(parts[0].clone()))?,
        Some(c) => c.cmd_state.env().clone(),
    };
    let env = replay_to_elab_env(env, &parts[1]);
    let core = parts[2]
        .ctor()
        .ok_or_else(|| not_a_pickle("a core state"))?;
    let core_context = lean_types::lean::core_m::Context::from_obj(parts[3].clone());
    let mut env = env;
    for ns in simple_opens(core_context.to_cold().open_decls()) {
        env = activate_scoped_env(env, &ns);
    }
    let core_state = core_state_with(
        env,
        Nat::from_obj(core.field(0).clone()),
        lean_types::init::meta_types::NameGenerator::from_obj(core.field(1).clone()),
    );
    let meta = parts[5]
        .ctor()
        .ok_or_else(|| not_a_pickle("a meta context"))?;
    let meta_context = slean_lean::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
        .get()
        .clone()
        .with_lctx(lean_types::lean::local_context::LocalContext::from_obj(
            meta.field(1).clone(),
        ))
        .with_local_instances(LArray::from_obj(meta.field(2).clone()))
        .with_def_eq_ctx_q(lean_types::Option::from_obj(meta.field(3).clone()))
        .with_synth_pending_depth(Nat::from_obj(meta.field(4).clone()));
    use lean_types::lean::elab::term::term_elab_m::TacticStateApi as _;
    let tactic_state =
        lean_types::lean::elab::term::term_elab_m::TacticState::from_obj(parts[8].clone());
    Ok(super::snapshots::ProofSnapshot {
        core_state,
        core_context,
        meta_state: lean_types::lean::meta::basic::State::from_obj(parts[4].clone()),
        meta_context,
        term_state: lean_types::lean::elab::term::term_elab_m::TermState::from_obj(
            parts[6].clone(),
        ),
        goals: tactic_state.goals().iter().cloned().collect(),
        root_goals: lean_types::List::<lean_types::lean::expr::MVarId>::from_obj(parts[10].clone())
            .iter()
            .cloned()
            .collect(),
    })
}

/// spec 038 FR3: a pickle's file. A path ending in `.olean`, or `SLEAN_OLEAN=1` (`.olean`
/// compatibility mode), gets `saveModuleData`'s stock `.olean`, byte for byte the reference
/// REPL's; any other path gets a `.slean`, the same region as a one-part, one-module value store in
/// the local profile (`native_slean::save_object`).
fn save_pickle(
    path: &str,
    key: &Name,
    data: &lean_types::lean::environment::ModuleData,
) -> Result<(), IoError> {
    if path.ends_with(".olean") || slean_lean::env::module_data::olean_forced() {
        slean_lean::env::module_data::save_module_data(&FilePath::mk(LString::new(path)), key, data)
            .map(|_| ())
    } else {
        slean_lean::env::native_slean::save_object(std::path::Path::new(path), key, data)
    }
}

/// spec 038 FR3: a pickle read in the format its first bytes name, `.slean` (`SLEANDB1`) or
/// `.olean`, whatever its file name.
fn read_pickle(
    path: &str,
) -> Result<
    lean_types::Prod<
        lean_types::lean::environment::ModuleData,
        lean_types::lean::compacted_region::CompactedRegion,
    >,
    IoError,
> {
    use std::io::Read as _;
    let mut magic = [0u8; 8];
    let slean = std::fs::File::open(path)
        .and_then(|mut f| f.read_exact(&mut magic))
        .is_ok()
        && &magic == slean_db::format::MAGIC;
    if slean {
        slean_lean::env::native_slean::read_object(std::path::Path::new(path))
    } else {
        slean_lean::env::module_data::read_module_data(&FilePath::mk(LString::new(path)))
    }
}
