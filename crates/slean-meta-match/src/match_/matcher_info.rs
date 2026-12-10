//! `Lean.Meta.Match.MatcherInfo` (`Lean/Meta/Match/MatcherInfo.lean`): the structure of a matcher
//! declaration, the overlap relation of its alternatives, and the queries on matcher
//! applications. The environment extensions (`Extension.extension`, `matcherLikeExt`) and their
//! accessors stay compiled.

use crate::util::*;
use lean_containers::{HashMapExt, SMapExt, TreeSetExt};
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::data::s_map::SMap;
use lean_types::lean::environment::LeanEnvironment as Environment;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::r#match::matcher_info::{
    AltParamInfoApi, DiscrInfo, DiscrInfoApi, Entry, EntryApi, MatcherInfo, MatcherInfoApi,
    Overlaps, OverlapsApi, State, StateApi,
};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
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

/// `info.numAlts`.
pub fn num_alts(info: &MatcherInfo) -> usize {
    info.alt_infos().len()
}

/// `info.arity`.
pub fn arity(info: &MatcherInfo) -> usize {
    small(info.num_params()) + 1 + small(info.num_discrs()) + num_alts(info)
}

/// `info.getFirstDiscrPos`.
pub fn get_first_discr_pos(info: &MatcherInfo) -> usize {
    small(info.num_params()) + 1
}

/// `info.getFirstAltPos`.
pub fn get_first_alt_pos(info: &MatcherInfo) -> usize {
    small(info.num_params()) + 1 + small(info.num_discrs())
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
    let eqs = get_num_discr_eqs(info);
    info.alt_infos()
        .iter()
        .map(|a| {
            small(a.num_fields())
                + small(a.num_overlaps())
                + if a.has_unit_thunk() { 1 } else { 0 }
                + eqs
        })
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

/// `getMatcherInfoCore? env declName` (the compiled extension lookup).
pub fn get_matcher_info_core_q(env: &Environment, decl_name: &Name) -> Option<MatcherInfo> {
    lean_calls::lean::meta::r#match::matcher_info::get_matcher_info_core_q(
        env.clone(),
        decl_name.clone(),
    )
    .get()
    .cloned()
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

    pub fn overlaps_is_empty(o: &Overlaps) -> bool {
        super::overlaps_is_empty(o)
    }

    pub fn overlaps_insert(o: Overlaps, overlapping: Nat, overlapped: Nat) -> Overlaps {
        super::overlaps_insert(o, overlapping, overlapped)
    }

    pub fn overlaps_overlapping(o: &Overlaps, overlapped: &Nat) -> LArray<Nat> {
        LArray::from_vec(super::overlaps_overlapping(o, overlapped))
    }

    pub fn num_alts(info: &MatcherInfo) -> Nat {
        nat(super::num_alts(info))
    }

    pub fn arity(info: &MatcherInfo) -> Nat {
        nat(super::arity(info))
    }

    pub fn get_first_discr_pos(info: &MatcherInfo) -> Nat {
        nat(super::get_first_discr_pos(info))
    }

    pub fn get_first_alt_pos(info: &MatcherInfo) -> Nat {
        nat(super::get_first_alt_pos(info))
    }

    pub fn get_motive_pos(info: &MatcherInfo) -> Nat {
        nat(super::get_motive_pos(info))
    }

    pub fn get_num_eqs_from_discr_infos(infos: &LArray<DiscrInfo>) -> Nat {
        nat(super::get_num_eqs_from_discr_infos(infos))
    }

    pub fn get_num_discr_eqs(info: &MatcherInfo) -> Nat {
        nat(super::get_num_discr_eqs(info))
    }

    pub fn alt_num_params(info: MatcherInfo) -> LArray<Nat> {
        LArray::from_vec(super::alt_num_params(&info).into_iter().map(nat).collect())
    }

    pub fn state_add_entry(s: State, e: Entry) -> State {
        super::state_add_entry(s, &e)
    }

    pub fn state_switch(s: State) -> State {
        super::state_switch(s)
    }

    pub fn is_matcher_core(env: Environment, decl_name: Name) -> bool {
        super::is_matcher_core(&env, &decl_name)
    }

    pub fn is_matcher_app_core_q(env: Environment, e: &Expr) -> lean_types::Option<MatcherInfo> {
        lean_types::Option::from_option(super::is_matcher_app_core_q(&env, e))
    }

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
            Value::from_obj(lean_containers::hash_map::raw::empty(8)),
            lean_containers::phash_map::raw::mk_empty_entries(),
        )
        .into_obj()
    });

    /// `Extension.instInhabitedState`.
    pub fn extension_inst_inhabited_state() -> Obj {
        STATE.get().clone()
    }
}
