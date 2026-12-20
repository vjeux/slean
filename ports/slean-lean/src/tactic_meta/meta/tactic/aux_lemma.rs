//! Port of Lean v4.37.0's `Lean.Meta.Tactic.AuxLemma` (Lean/Meta/Tactic/AuxLemma.lean):
//! `mkAuxLemma`, auxiliary lemmas cached by type in the (local, not persisted) `auxLemmasExt`.
//! The key's hash and equality are the module's derived instances, reached through its
//! `PersistentHashMap` specializations.

use crate::core::rt::core_m::CoreOps as _;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{
    ConstantVal, ConstantValApi as _, Declaration, DeclarationApi as _, DefinitionSafety,
    DefinitionVal, DefinitionValApi as _, ReducibilityHints, ReducibilityHintsApi as _, TheoremVal,
    TheoremValApi as _,
};
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::environment::{EnvExtensionApi as _, LeanEnvironmentApi as _};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::aux_lemma::{
    AuxLemmaKey, AuxLemmaKeyApi as _, AuxLemmas, AuxLemmasApi as _,
};
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};

type Res<T> = Result<T, Exception>;

crate::name! {
    N_PROOF = "_proof",
}

/// `auxLemmasExt.getState env`.
fn state(env: &lean_types::lean::environment::LeanEnvironment) -> AuxLemmas {
    let ext = crate::lean_globals::lean::meta::tactic::aux_lemma::AUX_LEMMAS_EXT.get();
    let inst = lean_types::init::prelude::Inhabited::<Obj>::from_obj(
        crate::lean_globals::lean::meta::tactic::aux_lemma::INST_INHABITED_AUX_LEMMAS
            .get()
            .clone()
            .into_obj(),
    );
    let ext_obj =
        lean_types::lean::environment::EnvExtension::<Obj>::from_obj(ext.clone().into_obj());
    AuxLemmas::from_obj(crate::env::environment::get_state_unsafe(
        &inst,
        &ext_obj,
        env.clone(),
        &ext.async_mode().clone(),
        Name::anonymous(),
        false,
    ))
}

/// `List.beq` on universe parameter names.
fn names_beq(a: &List<Name>, b: &List<Name>) -> bool {
    let (a, b): (Vec<&Name>, Vec<&Name>) = (a.iter().collect(), b.iter().collect());
    a.len() == b.len()
        && a.iter()
            .zip(b.iter())
            .all(|(x, y)| slean_rt::containers::name::quick_cmp(x, y) == std::cmp::Ordering::Equal)
}

/// The cached lemma for `key`, when its universe parameters are `level_params`.
fn cached(s: &AuxLemmas, key: &AuxLemmaKey, level_params: &List<Name>) -> Option<Name> {
    use slean_rt::containers::PersistentHashMapExt as _;
    let lemmas = lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
        AuxLemmaKey,
        Prod<Name, List<Name>>,
    >::cast_ref(s.lemmas());
    let (name, lps) = lemmas
        .find(key)
        .map(|p| (p.fst().clone(), p.snd().clone()))?;
    names_beq(&lps, level_params).then_some(name)
}

/// `mkAuxLemma levelParams type value kind? cache inferRfl forceExpose defeq`.
#[allow(clippy::too_many_arguments)]
pub fn mk_aux_lemma(
    m: &mut MetaM<'_>,
    level_params: List<Name>,
    ty: Expr,
    value: Expr,
    kind_q: LOption<Name>,
    cache: bool,
    infer_rfl: bool,
    force_expose: bool,
    defeq: bool,
) -> Res<Name> {
    let env = m.inner().env();
    let key = AuxLemmaKey::mk(ty.clone(), !env.is_exporting(), defeq);
    // Lean v4.38 (`AuxLemma.lean`): bypass the cache when `value` uses a local native computation
    // axiom so `checkTrustEvalAsAxioms` checks every use independently.
    let uses_native = crate::env::add_decl::value_uses_native_computation_ref(&env, &value);
    if cache && !uses_native {
        // spec 031 FR99: reads of the keys looked up only (the state is a map by key), when they
        // can be fingerprinted; else of the whole state.
        let public = key.clone().with_is_private(false);
        let looked_up: Vec<&AuxLemmaKey> = if key.is_private() {
            vec![&key, &public]
        } else {
            vec![&key]
        };
        let ext_fp = slean_record::keyed::ext_fp(
            &lean_types::lean::environment::EnvExtensionApi::name(
                &lean_types::lean::environment::EnvExtension::<Obj>::from_obj(
                    crate::lean_globals::lean::meta::tactic::aux_lemma::AUX_LEMMAS_EXT
                        .get()
                        .clone()
                        .into_obj(),
                ),
            )
            .clone(),
        );
        let keyed = looked_up
            .iter()
            .all(|k| slean_record::keyed::read_obj(ext_fp, k.as_obj()));
        let s = if keyed {
            slean_record::unrecorded(|| state(&env))
        } else {
            state(&env)
        };
        if let Some(name) = cached(&s, &key, &level_params) {
            return Ok(name);
        }
        if key.is_private() {
            if let Some(name) = cached(&s, &public, &level_params) {
                return Ok(name);
            }
        }
    }
    // `mkNewAuxLemma`.
    let kind = kind_q
        .get()
        .cloned()
        .unwrap_or_else(|| N_PROOF.get().clone());
    let aux_name = crate::meta_match::ind_pred_below::mk_aux_decl_name(m, &kind)?;
    let all = List::from_vec(vec![aux_name.clone()]);
    let cval = ConstantVal::mk(aux_name.clone(), level_params.clone(), ty.clone());
    let decl = if crate::env::environment::has_unsafe(env.clone(), &ty)
        || crate::env::environment::has_unsafe(env.clone(), &value)
    {
        Declaration::defn_decl(DefinitionVal::mk(
            cval,
            value,
            ReducibilityHints::opaque(),
            DefinitionSafety::Unsafe,
            all,
        ))
    } else {
        Declaration::thm_decl(TheoremVal::mk(cval, value, all))
    };
    crate::env::add_decl::add_decl(m.inner_mut(), decl, force_expose)?;
    if defeq {
        // `defeqAttr.setTag auxName` (MetaM's `modifyEnv`: the Meta cache reset).
        let attr = crate::lean_globals::lean::def_eq_attrib::DEFEQ_ATTR
            .get()
            .clone();
        crate::env::attributes::tag_attribute_set_tag_check(m.inner_mut(), &attr, &aux_name)?;
        crate::meta::imports::meta_modify_env(m, |env| {
            crate::env::attributes::tag_attribute_set_tag_entry(&attr, env, &aux_name)
        });
    }
    if infer_rfl {
        crate::meta::def_eq_attrib::infer_def_eq_attr(m, aux_name.clone())?;
    }
    if uses_native {
        return Ok(aux_name);
    }
    // `modifyEnv fun env => auxLemmasExt.modifyState env fun ⟨lemmas⟩ => ⟨lemmas.insert key …⟩`
    // (`MonadEnv MetaM`: the core and `MetaM` caches reset). The extension may apply the
    // function on another thread: its captures are shared.
    let captured = lean_obj::Shared::new(
        Prod::<AuxLemmaKey, Prod<Name, List<Name>>>::new(
            key,
            Prod::new(aux_name.clone(), level_params),
        )
        .into_obj(),
    );
    let f = lean_obj::closure::Closure::from_fn(1, move |mut args| {
        let s = AuxLemmas::from_obj(args.pop().expect("one argument"));
        let p = Prod::<AuxLemmaKey, Prod<Name, List<Name>>>::from_obj(captured.get().clone());
        use slean_rt::containers::PersistentHashMapExt as _;
        let lemmas = lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
            AuxLemmaKey,
            Prod<Name, List<Name>>,
        >::from_obj(s.lemmas().clone())
        .insert(p.fst().clone(), p.snd().clone());
        AuxLemmas::mk(lemmas.into_obj()).into_obj()
    });
    let ext = crate::lean_globals::lean::meta::tactic::aux_lemma::AUX_LEMMAS_EXT
        .get()
        .clone();
    let async_mode = ext.async_mode().clone();
    // `modifyEnv` at `MetaM` (mkAuxLemma's monad): the meta cache is reset with the core one.
    crate::meta::imports::meta_modify_env(m, |env| {
        crate::env::environment::env_ext_modify_state(
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(ext)),
            env,
            f.into_obj(),
            &async_mode,
            Name::anonymous(),
            true,
            lean_types::lean::environment::WriteLog::missing(),
        )
    });
    m.state().update(|ms| {
        ms.with_cache(
            crate::lean_globals::lean::meta::basic::INST_INHABITED_CACHE_DEFAULT
                .get()
                .clone(),
        )
    });
    Ok(aux_name)
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Meta.mkAuxLemma", boxed)]
    pub fn mk_aux_lemma(
        m: &mut MetaM<'_>,
        level_params: List<Name>,
        ty: Expr,
        value: Expr,
        kind_q: LOption<Name>,
        cache: bool,
        infer_rfl: bool,
        force_expose: bool,
        defeq: bool,
    ) -> Res<Name> {
        super::mk_aux_lemma(
            m,
            level_params,
            ty,
            value,
            kind_q,
            cache,
            infer_rfl,
            force_expose,
            defeq,
        )
    }
}
