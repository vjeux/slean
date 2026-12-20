//! Port of `LeanExport.initState`, `LeanExport.M.run` and `LeanExport.dumpEnv` from lean4
//! `src/LeanExport/Basic.lean` (v4.37.0; Copyright (c) 2025 Lean FRO, LLC, Apache 2.0): the
//! exporter's state, and the export of an environment.

use crate::basic::{IoError, M};
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{ConstantInfo, ConstantInfoView};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean_export::basic::{Context, ContextApi, State, StateApi};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::prelude::*;
use slean_rt::containers::smap::SMapExt;
use slean_rt::containers::tree_map::TreeMapExt;
use slean_rt::containers::tree_set::TreeSetExt;
use slean_rt::containers::{HashMapExt, HashSetExt};

// `NameSet := Std.TreeSet Name Name.quickCmp`, `NameMap α := Std.TreeMap Name α Name.quickCmp`.
pub(crate) type NameSet = lean_types::lean_std::data::tree_set::basic::TreeSet<Name>;
pub(crate) type RecursorMap = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, NameSet>;

fn cmp(a: &Name, b: &Name) -> std::cmp::Ordering {
    slean_rt::containers::name::quick_cmp(a, b)
}

/// The structure-instance default `{}` of `State`.
pub(crate) fn default_state() -> State {
    use lean_types::init::prelude::NameApi;
    use lean_types::lean::level::{Level, LevelApi};
    let names: HashMap<Name, Nat> =
        HashMap::with_capacity(200000).insert(Name::anonymous(), Nat::from_u64(0));
    let levels: HashMap<lean_types::lean::level::Level, Nat> =
        HashMap::with_capacity(1000).insert(Level::zero(), Nat::from_u64(0));
    let exprs: HashMap<lean_types::lean::expr::Expr, Nat> = HashMap::with_capacity(10000000);
    let no_m_data: HashMap<lean_types::lean::expr::Expr, lean_types::lean::expr::Expr> =
        HashMap::with_capacity(100000);
    let recursor_map: RecursorMap = TreeMapExt::empty();
    State::mk(
        names,
        levels,
        exprs,
        HashSetExt::empty(),
        no_m_data,
        false,
        false,
        false,
        recursor_map.into_obj(),
    )
}

/// `initState env cliOptions` on a state.
fn init_state_go(
    env: &LeanEnvironment,
    cli_options: &lean_types::List<LString>,
    s: State,
) -> State {
    let consts = slean_lean::env::environment::constants(env.clone());
    let recursor_map: RecursorMap = slean_rt::containers::const_map::ConstMapExt::fold(
        &consts,
        TreeMapExt::empty(),
        |m: RecursorMap, _k: &Name, info: &ConstantInfo| {
            let ConstantInfoView::RecInfo { val } = info.view() else {
                return m;
            };
            let rec_name = val.to_constant_val().name().clone();
            let mut m = m;
            // `recursorMap.alter indName`: the recursor added to the inductive's set.
            for ind in val.all().iter() {
                let set: NameSet = match m.get(cmp, ind) {
                    None => TreeSetExt::empty(),
                    Some(ns) => ns.clone(),
                };
                let set = set.insert(cmp, rec_name.clone());
                m = m.insert(cmp, ind.clone(), set);
            }
            m
        },
    );
    let has = |flag: &str| cli_options.iter().any(|o| o.as_str() == flag);
    s.with_export_m_data(has("--export-mdata"))
        .with_export_unsafe(has("--export-unsafe"))
        .with_ignore_missing(has("--ignore-missing"))
        .with_recursor_map(recursor_map.into_obj())
}

/// `initState env cliOptions`.
#[lean_obj::lean_export("LeanExport.initState", io, boxed)]
pub fn init_state(
    env: LeanEnvironment,
    cli_options: &lean_types::List<LString>,
    _ctx: &Context,
    s: State,
) -> M<Obj> {
    let s = init_state_go(&env, cli_options, s);
    Ok(lean_types::Prod::new(Obj::boxed(0), s))
}

/// `M.run env act`: `act` with the context `{ env, out }` and the state `{}`.
#[lean_obj::lean_export("LeanExport.M.run", erased = [0], io, boxed, red_arg(x1, x2, void), red_arg_boxed)]
pub fn m_run(env: LeanEnvironment, act: Obj) -> Result<Obj, IoError> {
    let out = lean_types::externs::init::system::io::get_stdout().into_obj();
    let ctx = Context::mk(env, out);
    let f = lean_obj::closure::Closure::from_obj(act);
    let r = f.apply3(ctx.into_obj(), default_state().into_obj(), Obj::boxed(0));
    match lean_obj::closure::decode_est_out(r) {
        Ok(p) => Ok(lean_types::Prod::<Obj, State>::from_obj(p).fst().clone()),
        Err(e) => Err(IoError::from_obj(e)),
    }
}

/// `dumpEnv env constants? cliOptions`: the metadata line, then each constant (every
/// non-internal one of `env.constants.toList` when none are given) with its dependencies.
#[lean_obj::lean_export("LeanExport.dumpEnv", io, boxed)]
pub fn dump_env(
    env: LeanEnvironment,
    constants_q: lean_types::Option<lean_types::List<Name>>,
    cli_options: lean_types::List<LString>,
) -> Result<(), IoError> {
    let constants: Vec<Name> = match constants_q.get() {
        Some(cs) => cs.iter().cloned().collect(),
        None => {
            // `env.constants.toList`: consed while folding, so the fold order reversed.
            let consts = slean_lean::env::environment::constants(env.clone());
            let mut all: Vec<Name> = slean_rt::containers::const_map::ConstMapExt::fold(
                &consts,
                Vec::new(),
                |mut v, k: &Name, _: &ConstantInfo| {
                    v.push(k.clone());
                    v
                },
            );
            all.reverse();
            all
        }
    };
    let out = lean_types::externs::init::system::io::get_stdout().into_obj();
    let ctx = Context::mk(env.clone(), out);
    // The whole export runs here, so its indices are kept in Rust (crate::visited) and the
    // state's maps, which nothing reads meanwhile, start empty.
    crate::visited::with_session(|| {
        let s = init_state_go(&env, &cli_options, session_state());
        let version = slean_init::lean_globals::init::meta::defs::VERSION_STRING
            .get()
            .clone();
        let githash = slean_init::lean_globals::init::meta::defs::GITHASH
            .get()
            .clone();
        crate::basic::print_with(|o| {
            slean_olean::ndjson::write::meta(o, version.as_str(), githash.as_str())
        })?;
        let mut s = s;
        for c in &constants {
            s = s.with_no_m_data_exprs(HashMapExt::empty());
            s = crate::constant::dump_constant_go(c, &ctx, s)?;
        }
        Ok(())
    })
}

/// [`default_state`] with empty visited maps, for a [`crate::visited`] session (which holds the
/// indices instead): `{}`'s maps are allocated for millions of entries.
fn session_state() -> State {
    let s = default_state();
    s.with_visited_names(HashMapExt::empty())
        .with_visited_levels(HashMapExt::empty())
        .with_visited_exprs(HashMapExt::empty())
}
