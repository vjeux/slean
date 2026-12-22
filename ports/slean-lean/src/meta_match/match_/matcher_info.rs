//! `Lean.Meta.Match.MatcherInfo` (`Lean/Meta/Match/MatcherInfo.lean`): the structure of a matcher
//! declaration, the overlap relation of its alternatives, and the queries on matcher
//! applications. The environment extensions (`Extension.extension`, `matcherLikeExt`) and their
//! accessors stay compiled.

use crate::meta_match::util::*;
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::data::s_map::SMap;
use lean_types::lean::environment::LeanEnvironment as Environment;
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::r#match::matcher_info::{
    AltParamInfo, AltParamInfoApi, DiscrInfo, DiscrInfoApi, Entry, EntryApi, MatcherInfo,
    MatcherInfoApi, Overlaps, OverlapsApi, State, StateApi,
};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use slean_rt::containers::{HashMapExt, SMapExt, TreeSetExt};
use std::cmp::Ordering;

fn nat_cmp(a: &Nat, b: &Nat) -> Ordering {
    a.cmp(b)
}

// ----- Overlaps -----

/// `o.isEmpty`.
pub fn overlaps_is_empty(o: &Overlaps) -> bool {
    o.map().is_empty()
}

/// `o.insert overlapping overlapped`: records that `overlapping` overlaps `overlapped`.
pub fn overlaps_insert(o: Overlaps, overlapping: Nat, overlapped: Nat) -> Overlaps {
    // `o.map.alter overlapped fun s? => some ((s?.getD {}).insert overlapping)`.
    let map: HashMap<Nat, TreeSet<Nat>> = HashMap::from_obj(o.into_obj());
    let s = map
        .get(&overlapped)
        .cloned()
        .unwrap_or_else(TreeSet::empty)
        .insert(nat_cmp, overlapping);
    Overlaps::mk(map.insert(overlapped, s))
}

/// `o.overlapping overlapped`: the alternatives overlapping `overlapped`, in increasing order.
pub fn overlaps_overlapping(o: &Overlaps, overlapped: &Nat) -> Vec<Nat> {
    match o.map().get(overlapped) {
        Some(s) => s.foldl(Vec::new(), |mut v, k| {
            v.push(k.clone());
            v
        }),
        None => Vec::new(),
    }
}

/// `{} : Overlaps`.
pub fn overlaps_empty() -> Overlaps {
    Overlaps::mk(HashMap::empty())
}

// ----- MatcherInfo -----
//
// Nothing keeps the numbers of a `MatcherInfo` small: a program may make one of any numbers. The
// compiled entries ([`exports`]) compute with them as they are; the functions here give a count or a
// position among a term's arguments, past them all when the number is ([`small`]).

/// `info.numAlts`.
pub fn num_alts(info: &MatcherInfo) -> usize {
    info.alt_infos().len()
}

/// `info.arity`.
pub fn arity(info: &MatcherInfo) -> usize {
    small(&exports::arity(info))
}

/// `info.getFirstDiscrPos`.
pub fn get_first_discr_pos(info: &MatcherInfo) -> usize {
    small(&exports::get_first_discr_pos(info))
}

/// `info.getFirstAltPos`.
pub fn get_first_alt_pos(info: &MatcherInfo) -> usize {
    small(&exports::get_first_alt_pos(info))
}

/// `info.getMotivePos`.
pub fn get_motive_pos(info: &MatcherInfo) -> usize {
    small(info.num_params())
}

/// `getNumEqsFromDiscrInfos infos`.
pub fn get_num_eqs_from_discr_infos(infos: &LArray<DiscrInfo>) -> usize {
    infos
        .iter()
        .filter(|i| i.h_name_q().get().is_some())
        .count()
}

/// `info.getNumDiscrEqs`.
pub fn get_num_discr_eqs(info: &MatcherInfo) -> usize {
    get_num_eqs_from_discr_infos(info.discr_infos())
}

/// `info.altNumParams`.
pub fn alt_num_params(info: &MatcherInfo) -> Vec<usize> {
    exports::alt_num_params(info.clone())
        .iter()
        .map(small)
        .collect()
}

// ----- Extension -----

/// `Extension.State.addEntry s e`.
pub fn state_add_entry(s: State, e: &Entry) -> State {
    let map: SMap<Name, MatcherInfo> = SMap::from_obj(s.into_obj());
    State::mk(map.insert(e.name().clone(), e.info().clone()))
}

/// `Extension.State.switch s`.
pub fn state_switch(s: State) -> State {
    let map: SMap<Name, MatcherInfo> = SMap::from_obj(s.into_obj());
    State::mk(map.switch())
}

// ----- queries -----

/// An extension's own async mode (`ext.toEnvExtension.asyncMode`, the default of its queries).
fn ext_async_mode(ext: &lean_obj::Obj) -> lean_types::lean::environment::AsyncMode {
    use lean_types::lean::environment::{
        EnvExtensionApi, PersistentEnvExtension, PersistentEnvExtensionApi,
    };
    PersistentEnvExtension::<lean_obj::Obj, lean_obj::Obj, lean_obj::Obj>::from_obj(ext.clone())
        .to_env_extension()
        .async_mode()
        .clone()
}

/// `Extension.getMatcherInfo? env declName`: only for names whose last component starts with
/// `match_` (so as not to block on unrelated async declarations), the extension's state at
/// `declName`.
pub fn extension_get_matcher_info_q(env: &Environment, decl_name: &Name) -> Option<MatcherInfo> {
    use lean_types::init::prelude::NameView;
    let erased = erase_macro_scopes(decl_name);
    let NameView::Str { str: s, .. } = erased.view() else {
        return None;
    };
    if !s.as_str().starts_with("match_") {
        return None;
    }
    let ext = crate::lean_globals::lean::meta::r#match::matcher_info::EXTENSION.get();
    let async_mode = ext_async_mode(ext);
    // spec 031 FR99: a read of the matcher's key only (the state is a map keyed by matcher names).
    let st: State = ::lean_obj::retype(crate::env::env_extension::simple_get_state_keyed(
        lean_obj::Value::from_obj(
            crate::lean_globals::lean::meta::r#match::matcher_info::INST_INHABITED_STATE
                .get()
                .clone()
                .into_obj(),
        ),
        ext,
        env.clone(),
        &async_mode,
        decl_name.clone(),
    ));
    let map: SMap<Name, MatcherInfo> = SMap::from_obj(st.into_obj());
    map.find(decl_name).cloned()
}

/// `Extension.addMatcherInfo env matcherName info`: the entry added for `matcherName` (its async
/// declaration), logged as a change of `matcherName`.
pub fn extension_add_matcher_info(
    env: Environment,
    matcher_name: &Name,
    info: MatcherInfo,
) -> Environment {
    use lean_types::lean::environment::PersistentEnvExtension;
    let ext = crate::lean_globals::lean::meta::r#match::matcher_info::EXTENSION.get();
    let async_mode = ext_async_mode(ext);
    crate::env::typed::persistent_ext_add_entry(
        PersistentEnvExtension::<lean_obj::Obj, Entry, lean_obj::Obj>::from_obj(ext.clone()),
        env,
        Entry::mk(matcher_name.clone(), info),
        &async_mode,
        matcher_name.clone(),
        lean_types::lean::environment::WriteLog::decl(matcher_name.clone()),
    )
}

/// `getMatcherInfoCore? env declName` (`Match.Extension.getMatcherInfo?`).
pub fn get_matcher_info_core_q(env: &Environment, decl_name: &Name) -> Option<MatcherInfo> {
    extension_get_matcher_info_q(env, decl_name)
}

/// `markMatcherLike env declName`: `matcherLikeExt.tag env declName`.
pub fn mark_matcher_like(env: Environment, decl_name: &Name) -> Environment {
    crate::env::env_extension::tag(
        crate::lean_globals::lean::meta::r#match::matcher_info::MATCHER_LIKE_EXT
            .get()
            .clone(),
        env,
        decl_name.clone(),
    )
}

/// `isMatcherLikeCore env declName`: `matcherLikeExt.isTagged env declName` (at the extension's
/// async mode).
pub fn is_matcher_like_core(env: &Environment, decl_name: &Name) -> bool {
    let ext = crate::lean_globals::lean::meta::r#match::matcher_info::MATCHER_LIKE_EXT.get();
    let async_mode = ext_async_mode(ext);
    crate::env::env_extension::is_tagged(ext, env.clone(), decl_name.clone(), &async_mode)
}

/// `isMatcherCore env declName`.
pub fn is_matcher_core(env: &Environment, decl_name: &Name) -> bool {
    get_matcher_info_core_q(env, decl_name).is_some()
}

/// `isMatcherAppCore? env e`.
pub fn is_matcher_app_core_q(env: &Environment, e: &Expr) -> Option<MatcherInfo> {
    let f = get_app_fn(e);
    let c = const_name(f)?;
    let info = get_matcher_info_core_q(env, c)?;
    if get_app_num_args(e) >= arity(&info) {
        Some(info)
    } else {
        None
    }
}

/// `isMatcherAppCore env e`.
pub fn is_matcher_app_core(env: &Environment, e: &Expr) -> bool {
    is_matcher_app_core_q(env, e).is_some()
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.Match.Overlaps.isEmpty", boxed)]
    pub fn overlaps_is_empty(o: &Overlaps) -> bool {
        super::overlaps_is_empty(o)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.Overlaps.insert")]
    pub fn overlaps_insert(o: Overlaps, overlapping: Nat, overlapped: Nat) -> Overlaps {
        super::overlaps_insert(o, overlapping, overlapped)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.Overlaps.overlapping", boxed)]
    pub fn overlaps_overlapping(o: &Overlaps, overlapped: &Nat) -> LArray<Nat> {
        LArray::from_vec(super::overlaps_overlapping(o, overlapped))
    }

    #[lean_obj::lean_export("Lean.Meta.Match.MatcherInfo.numAlts", boxed)]
    pub fn num_alts(info: &MatcherInfo) -> Nat {
        nat(super::num_alts(info))
    }

    #[lean_obj::lean_export("Lean.Meta.Match.MatcherInfo.arity", boxed)]
    pub fn arity(info: &MatcherInfo) -> Nat {
        get_first_alt_pos(info).add(&num_alts(info))
    }

    #[lean_obj::lean_export("Lean.Meta.Match.MatcherInfo.getFirstDiscrPos", boxed)]
    pub fn get_first_discr_pos(info: &MatcherInfo) -> Nat {
        info.num_params().add(&nat(1))
    }

    #[lean_obj::lean_export("Lean.Meta.Match.MatcherInfo.getFirstAltPos", boxed)]
    pub fn get_first_alt_pos(info: &MatcherInfo) -> Nat {
        get_first_discr_pos(info).add(info.num_discrs())
    }

    #[lean_obj::lean_export("Lean.Meta.Match.MatcherInfo.getMotivePos", boxed)]
    pub fn get_motive_pos(info: &MatcherInfo) -> Nat {
        info.num_params().clone()
    }

    #[lean_obj::lean_export("Lean.Meta.Match.getNumEqsFromDiscrInfos", boxed)]
    pub fn get_num_eqs_from_discr_infos(infos: &LArray<DiscrInfo>) -> Nat {
        nat(super::get_num_eqs_from_discr_infos(infos))
    }

    #[lean_obj::lean_export("Lean.Meta.Match.MatcherInfo.getNumDiscrEqs", boxed)]
    pub fn get_num_discr_eqs(info: &MatcherInfo) -> Nat {
        nat(super::get_num_discr_eqs(info))
    }

    #[lean_obj::lean_export("Lean.Meta.Match.MatcherInfo.altNumParams")]
    pub fn alt_num_params(info: MatcherInfo) -> LArray<Nat> {
        let eqs = get_num_discr_eqs(&info);
        let params = |a: &AltParamInfo| {
            let thunk = nat(a.has_unit_thunk().into());
            a.num_fields().add(a.num_overlaps()).add(&thunk).add(&eqs)
        };
        LArray::from_vec(info.alt_infos().iter().map(params).collect())
    }

    #[lean_obj::lean_export("Lean.Meta.Match.Extension.State.addEntry")]
    pub fn state_add_entry(s: State, e: Entry) -> State {
        super::state_add_entry(s, &e)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.Extension.State.switch")]
    pub fn state_switch(s: State) -> State {
        super::state_switch(s)
    }

    #[lean_obj::lean_export("Lean.Meta.isMatcherCore", boxed)]
    pub fn is_matcher_core(env: Environment, decl_name: Name) -> bool {
        super::is_matcher_core(&env, &decl_name)
    }

    #[lean_obj::lean_export("Lean.Meta.isMatcherAppCore?", boxed)]
    pub fn is_matcher_app_core_q(env: Environment, e: &Expr) -> lean_types::Option<MatcherInfo> {
        lean_types::Option::from_option(super::is_matcher_app_core_q(&env, e))
    }

    #[lean_obj::lean_export("Lean.Meta.isMatcherAppCore", boxed)]
    pub fn is_matcher_app_core(env: Environment, e: &Expr) -> bool {
        super::is_matcher_app_core(&env, e)
    }
}

/// The closed terms of `Lean.Meta.Match.MatcherInfo` (spec 002 FR16), built once and shared.
pub mod consts {
    use lean_obj::{LeanLazy, Obj, Value};
    use lean_types::lean::data::s_map::SMapApi;

    /// `instance : Inhabited State := ⟨{}⟩`: an empty `SMap` (stage 1, an empty `Std.HashMap`
    /// and an empty `PersistentHashMap`).
    static STATE: LeanLazy<Obj> = LeanLazy::new(|| {
        lean_types::lean::data::s_map::SMap::<Obj, Obj>::mk(
            true,
            Value::from_obj(slean_rt::containers::hash_map::raw::empty(8)),
            slean_rt::containers::phash_map::raw::mk_empty_entries(),
        )
        .into_obj()
    });

    /// `Extension.instInhabitedState`.
    #[lean_obj::lean_export(
        "Lean.Meta.Match.Extension.instInhabitedState",
        module = "Lean.Meta.Match.MatcherInfo"
    )]
    pub fn extension_inst_inhabited_state() -> Obj {
        STATE.get().clone()
    }
}

// ----- the monad-generic queries, over the caller's dictionaries -----

/// The monad-generic definitions (plain Rust over the caller's `Monad` and `MonadEnv`
/// dictionaries).
pub mod generic {
    use super::*;
    use crate::data::monad::Dict;
    use lean_obj::{Obj, Value};
    use lean_types::init::prelude::Monad;
    use lean_types::lean::environment::{MonadEnv, MonadEnvApi};

    /// `return f (← getEnv)`.
    /// `f` gets `x` (the continuation's Lean value, spec 003 FR13) and the environment.
    fn with_env(
        inst_monad: &Monad<Obj>,
        inst_env: &MonadEnv<Obj>,
        x: Obj,
        f: fn(&Obj, &Environment) -> Obj,
    ) -> Obj {
        let d = Dict::new(inst_monad);
        d.bind_with(
            inst_env.get_env().clone(),
            vec![d.inst(), x],
            move |c, env| Dict::of(&c[0]).pure(f(&c[1], &Environment::from_obj(env))),
        )
    }

    /// `getMatcherInfo? declName`: `return getMatcherInfoCore? (← getEnv) declName`.
    #[lean_obj::lean_export("Lean.Meta.getMatcherInfo?", erased = [0], red_arg(x1, x2, x3))]
    pub fn get_matcher_info_q(
        inst_monad: Monad<Obj>,
        inst_env: MonadEnv<Obj>,
        decl_name: Name,
    ) -> Obj {
        with_env(&inst_monad, &inst_env, decl_name.into_obj(), |n, env| {
            lean_types::Option::from_option(get_matcher_info_core_q(env, Name::cast_ref(n)))
                .into_obj()
        })
    }

    /// `isMatcher declName`: `return isMatcherCore (← getEnv) declName`.
    #[lean_obj::lean_export("Lean.Meta.isMatcher", erased = [0], red_arg(x1, x2, x3))]
    pub fn is_matcher(inst_monad: Monad<Obj>, inst_env: MonadEnv<Obj>, decl_name: Name) -> Obj {
        with_env(&inst_monad, &inst_env, decl_name.into_obj(), |n, env| {
            Obj::boxed(is_matcher_core(env, Name::cast_ref(n)) as usize)
        })
    }

    /// `isMatcherApp e`: `return isMatcherAppCore (← getEnv) e`.
    #[lean_obj::lean_export("Lean.Meta.isMatcherApp", erased = [0], red_arg(x1, x2, x3))]
    pub fn is_matcher_app(inst_monad: Monad<Obj>, inst_env: MonadEnv<Obj>, e: Expr) -> Obj {
        with_env(&inst_monad, &inst_env, e.into_obj(), |e, env| {
            Obj::boxed(is_matcher_app_core(env, Expr::cast_ref(e)) as usize)
        })
    }

    /// `isMatcherLike declName`: `return isMatcherLikeCore (← getEnv) declName`.
    #[lean_obj::lean_export("Lean.Meta.isMatcherLike", erased = [0], red_arg(x1, x2, x3))]
    pub fn is_matcher_like(
        inst_monad: Monad<Obj>,
        inst_env: MonadEnv<Obj>,
        decl_name: Name,
    ) -> Obj {
        with_env(&inst_monad, &inst_env, decl_name.into_obj(), |n, env| {
            Obj::boxed(is_matcher_like_core(env, Name::cast_ref(n)) as usize)
        })
    }

    /// `Match.addMatcherInfo matcherName info`: `modifyEnv fun env => Extension.addMatcherInfo env
    /// matcherName info`.
    #[lean_obj::lean_export("Lean.Meta.Match.addMatcherInfo", erased = [0], boxed, red_arg(x2, x3, x4))]
    pub fn add_matcher_info(
        _inst_monad: &Monad<Obj>,
        inst_env: MonadEnv<Obj>,
        matcher_name: Name,
        info: MatcherInfo,
    ) -> Obj {
        // The name and the info are the closure's captures (spec 003 FR13).
        let f = lean_obj::closure::Closure::from_fn_with(
            vec![matcher_name.into_obj(), info.into_obj()],
            1,
            |caps, mut a| {
                let env = Environment::from_obj(a.remove(0));
                extension_add_matcher_info(
                    env,
                    Name::cast_ref(&caps[0]),
                    MatcherInfo::cast_ref(&caps[1]).clone(),
                )
                .into_obj()
            },
        );
        lean_obj::closure::Closure::cast_ref(inst_env.modify_env()).apply1(f.into_obj())
    }
}

/// The entries of the ranges.
pub mod ranges {
    use super::*;
    use lean_types::init::data::range::polymorphic::p_range::{Rco, RcoApi};

    /// `info.getDiscrRange`: `getFirstDiscrPos...(getFirstDiscrPos + numDiscrs)`.
    #[lean_obj::lean_export("Lean.Meta.Match.MatcherInfo.getDiscrRange", boxed)]
    pub fn get_discr_range(info: &MatcherInfo) -> Rco<Nat> {
        Rco::mk(
            exports::get_first_discr_pos(info),
            exports::get_first_alt_pos(info),
        )
    }

    /// `info.getAltRange`: `getFirstAltPos...(getFirstAltPos + numAlts)`.
    #[lean_obj::lean_export("Lean.Meta.Match.MatcherInfo.getAltRange", boxed)]
    pub fn get_alt_range(info: &MatcherInfo) -> Rco<Nat> {
        Rco::mk(exports::get_first_alt_pos(info), exports::arity(info))
    }
}

/// The entries of the environment-extension queries.
pub mod env_entries {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.Match.Extension.getMatcherInfo?")]
    pub fn extension_get_matcher_info_q(
        env: Environment,
        decl_name: Name,
    ) -> lean_types::Option<MatcherInfo> {
        lean_types::Option::from_option(super::extension_get_matcher_info_q(&env, &decl_name))
    }

    #[lean_obj::lean_export("Lean.Meta.Match.Extension.addMatcherInfo")]
    pub fn extension_add_matcher_info(
        env: Environment,
        matcher_name: Name,
        info: MatcherInfo,
    ) -> Environment {
        super::extension_add_matcher_info(env, &matcher_name, info)
    }

    #[lean_obj::lean_export("Lean.Meta.getMatcherInfoCore?")]
    pub fn get_matcher_info_core_q(
        env: Environment,
        decl_name: Name,
    ) -> lean_types::Option<MatcherInfo> {
        lean_types::Option::from_option(super::get_matcher_info_core_q(&env, &decl_name))
    }

    #[lean_obj::lean_export("Lean.Meta.markMatcherLike")]
    pub fn mark_matcher_like(env: Environment, decl_name: Name) -> Environment {
        super::mark_matcher_like(env, &decl_name)
    }

    #[lean_obj::lean_export("Lean.Meta.isMatcherLikeCore", boxed)]
    pub fn is_matcher_like_core(env: Environment, decl_name: Name) -> bool {
        super::is_matcher_like_core(&env, &decl_name)
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "matcher_info/derived.rs"]
pub mod derived;
