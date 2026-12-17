//! `Lean.Meta.Tactic.Cbv.TheoremsLookup` (`Lean/Meta/Tactic/Cbv/TheoremsLookup.lean`): a per-function
//! cache of the `Sym.Simp.Theorem`s of equation theorems, unfold equations and match equations,
//! in an environment extension (it avoids repeated `mkTheoremFromDecl` calls).

use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::sym::simp::theorems::mk_theorem_from_decl;
use lean_obj::{LArray, Obj, Value as _};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::environment::EnvExtension;
use lean_types::lean::meta::sym::simp::theorems::{Theorem, Theorems};
use lean_types::lean::meta::tactic::cbv::theorems_lookup::{
    CbvTheoremsLookupState, CbvTheoremsLookupStateApi,
};
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_rt::containers::PersistentHashMapExt;

/// `Theorems.insertMany thms toInsert`.
pub fn theorems_insert_many(thms: Theorems, to_insert: &[Theorem]) -> Theorems {
    to_insert.iter().fold(thms, |thms, t| {
        crate::sym::simp::theorems::theorems_insert(thms, t.clone())
    })
}

/// `{}` for `Theorems` (`Inhabited`'s default: both trees empty).
fn empty_theorems() -> Theorems {
    crate::lean_globals::lean::meta::sym::simp::theorems::INST_INHABITED_THEOREMS_DEFAULT
        .get()
        .clone()
}

fn ext() -> EnvExtension<CbvTheoremsLookupState> {
    crate::lean_globals::lean::meta::tactic::cbv::theorems_lookup::CBV_THEOREMS_LOOKUP
        .get()
        .clone()
}

fn get_cache(m: &mut MetaM<'_>) -> CbvTheoremsLookupState {
    crate::tactic_meta::ext::env_ext_get_state(
        crate::lean_globals::lean::meta::tactic::cbv::theorems_lookup::INST_INHABITED_CBV_THEOREMS_LOOKUP_STATE.get(),
        &ext(),
        m.env(),
    )
}

/// The cache updated by `f`, over the key and value it records (`captures`).
fn modify_cache(
    m: &mut MetaM<'_>,
    captures: Vec<lean_obj::Obj>,
    f: fn(&[lean_obj::Obj], CbvTheoremsLookupState) -> CbvTheoremsLookupState,
) {
    // MetaM's `modifyEnv`: the Meta cache is reset too.
    crate::meta::imports::meta_modify_env(m, |env| {
        crate::tactic_meta::ext::env_ext_modify_state(&ext(), env, captures, f)
    });
}

type NameMap<V> = PersistentHashMap<Name, V>;

/// `getEqnTheorems fnName`: the equation theorems of `fnName`, cached.
pub fn get_eqn_theorems(m: &mut MetaM<'_>, fn_name: &Name) -> MetaResult<Theorems> {
    let cache = get_cache(m);
    let eqns = NameMap::<Theorems>::from_obj(cache.eqn_theorems().clone());
    if let Some(thms) = eqns.find(fn_name) {
        return Ok(thms.clone());
    }
    let Some(eqn_names) = crate::meta::eqns::exports::get_eqns_for_q(m, fn_name.clone())?
        .get()
        .cloned()
    else {
        return Ok(empty_theorems());
    };
    let mut ts = Vec::with_capacity(eqn_names.len());
    for n in eqn_names.iter() {
        ts.push(mk_theorem_from_decl(m, n)?);
    }
    let thms = theorems_insert_many(empty_theorems(), &ts);
    let (k, v) = (fn_name.clone(), thms.clone());
    modify_cache(m, vec![k.into_obj(), v.into_obj()], |caps, cache| {
        let (k, v) = (Name::cast_ref(&caps[0]), Theorems::cast_ref(&caps[1]));
        let eqns = NameMap::<Theorems>::from_obj(cache.eqn_theorems().clone());
        let eqns = eqns.insert(k.clone(), v.clone());
        cache.with_eqn_theorems(eqns.into_obj())
    });
    Ok(thms)
}

/// `getUnfoldTheorem fnName`: the unfold equation of `fnName` as a theorem, cached.
pub fn get_unfold_theorem(m: &mut MetaM<'_>, fn_name: &Name) -> MetaResult<Option<Theorem>> {
    let cache = get_cache(m);
    let unfolds = NameMap::<Theorem>::from_obj(cache.unfold_theorems().clone());
    if let Some(thm) = unfolds.find(fn_name) {
        return Ok(Some(thm.clone()));
    }
    let Some(unfold_eqn) =
        crate::meta::eqns::exports::get_unfold_eqn_for_q(m, fn_name.clone(), true)?
            .get()
            .cloned()
    else {
        return Ok(None);
    };
    let thm = mk_theorem_from_decl(m, &unfold_eqn)?;
    let (k, v) = (fn_name.clone(), thm.clone());
    modify_cache(m, vec![k.into_obj(), v.into_obj()], |caps, cache| {
        let (k, v) = (Name::cast_ref(&caps[0]), Theorem::cast_ref(&caps[1]));
        let unfolds = NameMap::<Theorem>::from_obj(cache.unfold_theorems().clone());
        let unfolds = unfolds.insert(k.clone(), v.clone());
        cache.with_unfold_theorems(unfolds.into_obj())
    });
    Ok(Some(thm))
}

/// `getMatchTheorems matcherName`: the match equations of `matcherName` as theorems, cached.
pub fn get_match_theorems(m: &mut MetaM<'_>, matcher_name: &Name) -> MetaResult<Theorems> {
    use lean_types::lean::meta::r#match::match_eqs_ext::MatchEqnsApi;
    let cache = get_cache(m);
    let matches = NameMap::<Theorems>::from_obj(cache.match_theorems().clone());
    if let Some(thms) = matches.find(matcher_name) {
        return Ok(thms.clone());
    }
    let eqns = crate::meta_match::match_::match_eqs::exports::get_equations_for_impl(
        m,
        matcher_name.clone(),
    )?;
    let mut ts = Vec::with_capacity(eqns.eqn_names().len());
    for n in eqns.eqn_names().iter() {
        ts.push(mk_theorem_from_decl(m, n)?);
    }
    let thms = theorems_insert_many(empty_theorems(), &ts);
    let (k, v) = (matcher_name.clone(), thms.clone());
    modify_cache(m, vec![k.into_obj(), v.into_obj()], |caps, cache| {
        let (k, v) = (Name::cast_ref(&caps[0]), Theorems::cast_ref(&caps[1]));
        let matches = NameMap::<Theorems>::from_obj(cache.match_theorems().clone());
        let matches = matches.insert(k.clone(), v.clone());
        cache.with_match_theorems(matches.into_obj())
    });
    Ok(thms)
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Cbv.TheoremsLookup.0.Lean.Meta.Sym.Simp.Theorems.insertMany",
        boxed
    )]
    pub fn theorems_insert_many(thms: Theorems, to_insert: &LArray<Theorem>) -> Theorems {
        let ts: Vec<Theorem> = to_insert.iter().cloned().collect();
        super::theorems_insert_many(thms, &ts)
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.getEqnTheorems", boxed)]
    pub fn get_eqn_theorems(m: &mut MetaM<'_>, fn_name: Name) -> MetaResult<Theorems> {
        crate::tactic_meta::init_ports();
        super::get_eqn_theorems(m, &fn_name)
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.getUnfoldTheorem", boxed)]
    pub fn get_unfold_theorem(
        m: &mut MetaM<'_>,
        fn_name: Name,
    ) -> MetaResult<lean_types::Option<Theorem>> {
        crate::tactic_meta::init_ports();
        super::get_unfold_theorem(m, &fn_name).map(lean_types::Option::from_option)
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.getMatchTheorems", boxed)]
    pub fn get_match_theorems(m: &mut MetaM<'_>, matcher_name: Name) -> MetaResult<Theorems> {
        crate::tactic_meta::init_ports();
        super::get_match_theorems(m, &matcher_name)
    }

    #[allow(dead_code)]
    fn _unused(o: Obj) -> Obj {
        o
    }
}
