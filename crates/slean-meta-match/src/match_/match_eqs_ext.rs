//! `Lean.Meta.Match.MatchEqsExt` (`Lean/Meta/Match/MatchEqsExt.lean`): the environment extension
//! recording the equation theorems of matchers.

use crate::util::*;
use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
use lean_types::lean::environment::{AsyncBranch, AsyncMode, AsyncModeApi, LeanEnvironment};
use lean_types::lean::meta::r#match::match_eqs_ext::{
    MatchEqns, MatchEqnsApi, MatchEqnsExtState, MatchEqnsExtStateApi,
};
use lean_types::prelude::*;

fn name_beq() -> lean_types::init::prelude::BEq<Name> {
    lean_calls::init::prelude::INST_B_EQ.get().clone()
}

fn name_hash() -> lean_types::init::prelude::Hashable<Name> {
    lean_calls::init::prelude::INST_HASHABLE_NAME.get().clone()
}

/// `MatchEqns.size e`.
pub fn match_eqns_size(e: &MatchEqns) -> usize {
    e.eqn_names().len()
}

/// `isMatchEqnTheorem env declName`.
pub fn is_match_eqn_theorem(env: &LeanEnvironment, decl_name: &Name) -> bool {
    use lean_types::init::prelude::NameView;
    let n = erase_macro_scopes(decl_name);
    let NameView::Str { str, .. } = n.view() else {
        return false;
    };
    if !slean_meta::eqns::exports::is_eqn_like_suffix(str.clone()) {
        return false;
    }
    let ext = crate::lean_globals::lean::meta::r#match::match_eqs_ext::MATCH_EQNS_EXT.get();
    let inst =
        crate::lean_globals::lean::meta::r#match::match_eqs_ext::INST_INHABITED_MATCH_EQNS_EXT_STATE.get();
    let mode = AsyncMode::r#async(AsyncBranch::AsyncEnv);
    let s: MatchEqnsExtState = slean_core::rt::compat::env_ext_get_state_unsafe(
        inst,
        ext,
        env.clone(),
        &mode,
        decl_name.clone(),
        false,
    );
    let eqns: PersistentHashSet<Name> = Value::from_obj(s.eqns().clone());
    slean_data::data::persistent_hash_set::contains(
        ::lean_obj::retype(name_beq()),
        ::lean_obj::retype(name_hash()),
        ::lean_obj::retype(eqns),
        ::lean_obj::retype(decl_name.clone()),
    )
}

/// The compiled entries.
pub mod exports {
    use super::*;

    pub fn size(e: &MatchEqns) -> Nat {
        nat(super::match_eqns_size(e))
    }

    pub fn register_match_eqns(
        m: &mut lean_types::monad::CoreM<'_>,
        match_decl_name: Name,
        match_eqns: MatchEqns,
    ) -> R<()> {
        // The state update is the compiled code's `_lam_0` over the equations and the name: an
        // async extension may run it on another thread, where only a Lean closure's captures
        // are marked shared.
        let f = register_lam_0_pap(match_eqns.into_obj(), match_decl_name.into_obj());
        let ext = crate::lean_globals::lean::meta::r#match::match_eqs_ext::MATCH_EQNS_EXT
            .get()
            .clone();
        use slean_core::rt::core_m::CoreOps as _;
        m.modify_env(|env| {
            use lean_types::lean::environment::EnvExtensionApi;
            let mode = ext.async_mode().clone();
            slean_env::environment::env_ext_modify_state(
                ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(ext)),
                env,
                f.into_obj(),
                &mode,
                crate::names::anonymous(),
                true,
                lean_types::compat::write_log_unlogged(),
            )
        });
        Ok(())
    }

    pub fn is_match_eqn_theorem(env: LeanEnvironment, decl_name: Name) -> bool {
        super::is_match_eqn_theorem(&env, &decl_name)
    }
}

/// The state update of `registerMatchEqns`.
fn register_state(s: MatchEqnsExtState, n: &Name, me: &MatchEqns) -> MatchEqnsExtState {
    let map: PersistentHashMap<Name, MatchEqns> = Value::from_obj(s.map().clone());
    let mut eqns: PersistentHashSet<Name> = Value::from_obj(s.eqns().clone());
    for eqn in me.eqn_names().iter() {
        eqns = ::lean_obj::retype(slean_data::data::persistent_hash_set::insert(
            ::lean_obj::retype(name_beq()),
            ::lean_obj::retype(name_hash()),
            ::lean_obj::retype(eqns),
            ::lean_obj::retype(eqn.clone()),
        ));
    }
    let map = match lean_calls::lean::data::persistent_hash_map::find_q(
        name_beq(),
        name_hash(),
        &map,
        n.clone(),
    )
    .get()
    {
        Some(prev) => {
            let same = prev.eqn_names().len() == me.eqn_names().len()
                && prev
                    .eqn_names()
                    .iter()
                    .zip(me.eqn_names().iter())
                    .all(|(a, b)| a == b);
            if !same {
                let msg = format!(
                    "match equations for `{}` are already registered",
                    name_to_string(n)
                );
                lean_panic(
                    map,
                    "Lean.Meta.Match.MatchEqsExt",
                    "Lean.Meta.Match.registerMatchEqns",
                    49,
                    10,
                    &msg,
                )
            } else {
                map
            }
        }
        None => ::lean_obj::retype(slean_data::data::persistent_hash_map::insert(
            ::lean_obj::retype(name_beq()),
            ::lean_obj::retype(name_hash()),
            ::lean_obj::retype(map),
            ::lean_obj::retype(n.clone()),
            ::lean_obj::retype(me.clone()),
        )),
    };
    MatchEqnsExtState::mk(map.into_obj(), eqns.into_obj())
}

lean_obj::import! {
    /// `registerMatchEqns`'s state update, over the equations and the matcher's name.
    pap fn register_lam_0_pap(match_eqns: Obj, match_decl_name: Obj) -> Closure = "l_Lean_Meta_Match_registerMatchEqns___redArg___lam__0" / 3;
}

/// `registerMatchEqns`'s `_lam_0`: the state with the matcher's equations registered.
pub fn register_lam_0(match_eqns: Obj, match_decl_name: Obj, s: Obj) -> Obj {
    register_state(
        MatchEqnsExtState::from_obj(s),
        Name::cast_ref(&match_decl_name),
        MatchEqns::cast_ref(&match_eqns),
    )
    .into_obj()
}
