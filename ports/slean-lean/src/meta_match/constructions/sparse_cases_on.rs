//! `Lean.Meta.Constructions.SparseCasesOn` (`Lean/Meta/Constructions/SparseCasesOn.lean`): sparse
//! `casesOn` combinators, with the listed constructors and one catch-all alternative.

use super::*;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::declaration::{ConstantValApi, ConstructorValApi, InductiveValApi};
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::environment::{
    EnvExtensionApi, EnvironmentHeaderApi as _, LeanEnvironmentApi as _,
};
use lean_types::lean::expr::BinderInfo;
use lean_types::lean::level::Level;
use lean_types::lean::meta::constructions::sparse_cases_on::{
    SparseCasesOnInfo, SparseCasesOnInfoApi, SparseCasesOnKey, SparseCasesOnKeyApi,
};

crate::meta_match_name! {
    SPARSE_CASES_ON = "_sparseCasesOn",
    H = "h",
    ELSE = "else",
}

type Cache = PersistentHashMap<SparseCasesOnKey, Name>;

fn cache_find(s: &Cache, key: &SparseCasesOnKey) -> Option<Name> {
    crate::data::data::persistent_hash_map::find_q(
        crate::lean_globals::lean::meta::constructions::sparse_cases_on::INST_B_EQ_SPARSE_CASES_ON_KEY.get().clone(),
        crate::lean_globals::lean::meta::constructions::sparse_cases_on::INST_HASHABLE_SPARSE_CASES_ON_KEY.get().clone(),
        s,
        key.clone(),
    )
    .get()
    .cloned()
}

fn cache_state(env: &lean_types::lean::environment::LeanEnvironment) -> Cache {
    let ext =
        crate::lean_globals::lean::meta::constructions::sparse_cases_on::SPARSE_CASES_ON_CACHE_EXT
            .get();
    let empty: Cache = ::lean_obj::retype(crate::data::data::persistent_hash_map::empty(
        ::lean_obj::retype_ref(crate::lean_globals::lean::meta::constructions::sparse_cases_on::INST_B_EQ_SPARSE_CASES_ON_KEY.get()),
        ::lean_obj::retype_ref(crate::lean_globals::lean::meta::constructions::sparse_cases_on::INST_HASHABLE_SPARSE_CASES_ON_KEY.get()),
    ));
    let inst: lean_types::init::prelude::Inhabited<Obj> = Value::from_obj(empty.into_obj());
    let s: Obj = crate::env::environment::get_state_unsafe(
        &inst,
        ext,
        env.clone(),
        ext.async_mode(),
        crate::meta_match::names::anonymous(),
        false,
    );
    Cache::from_obj(s)
}

/// `findSparseCasesOn? indName ctors`: lookup cached sparse `casesOn` name without creating one.
pub fn find_sparse_cases_on_q(
    m: &mut MetaM<'_>,
    ind_name: &Name,
    ctors: &[Name],
) -> R<Option<Name>> {
    let env = m.env().clone();
    let is_private = crate::env::environment::header(&env).is_module() && !env.is_exporting();
    let key = SparseCasesOnKey::mk(
        ind_name.clone(),
        LArray::from_vec(ctors.to_vec()),
        is_private,
    );
    Ok(cache_find(&cache_state(&env), &key))
}

/// `mkSparseCasesOn indName ctors`: the sparse `casesOn` for `ctors` (cached per key).
pub fn mk_sparse_cases_on(m: &mut MetaM<'_>, ind_name: &Name, ctors: &[Name]) -> R<Name> {
    let env = m.env().clone();
    let is_private = crate::env::environment::header(&env).is_module() && !env.is_exporting();
    let key = SparseCasesOnKey::mk(
        ind_name.clone(),
        LArray::from_vec(ctors.to_vec()),
        is_private,
    );
    if let Some(name) = cache_find(&cache_state(&env), &key) {
        return Ok(name);
    }
    let decl_name = crate::meta_match::ind_pred_below::mk_aux_decl_name(m, SPARSE_CASES_ON.get())?;
    let ind_info = get_const_info_induct(m, ind_name)?;
    let ind_ctors = vec_of(ind_info.ctors());
    for ctor in ctors {
        if !ind_ctors.contains(ctor) {
            return throw_error(
                m,
                m!(
                    "mkSparseCasesOn: constructor ",
                    ctor,
                    " is not a constructor of ",
                    ind_name
                ),
            );
        }
    }
    if ctors.len() == ind_ctors.len() {
        return throw_error(
            m,
            m!("mkSparseCasesOn: requested casesOn combinator is not sparse"),
        );
    }
    let cases_on_name = crate::core::aux_recursor::mk_cases_on_name(ind_name.clone());
    let cases_on_info = crate::core::rt::monad_env::get_const_info(m, (&cases_on_name).clone())?;
    let cases_on_cval = crate::data::vocab::declaration::to_constant_val(&cases_on_info);
    let ctor_idx_name = super::ctor_idx_name(ind_name);
    if cases_on_cval.level_params().len() != ind_info.to_constant_val().level_params().len() + 1 {
        return throw_error(
            m,
            m!(
                "mkSparseCasesOn: unexpected number of universe parameters in `",
                of_const_name(&cases_on_name),
                "`"
            ),
        );
    }
    let lps: Vec<Name> = vec_of(cases_on_cval.level_params())
        .into_iter()
        .skip(1)
        .collect();
    let us = list(lps.into_iter().map(Level::param).collect());
    let np = small(ind_info.num_params());
    let ni = small(ind_info.num_indices());
    let value = m.forall_telescope(cases_on_cval.r#type().clone(), false, |m, xs, _| {
        if xs.len() != np + 1 + ni + 1 + ind_ctors.len() {
            return throw_error(
                m,
                m!(
                    "mkSparseCasesOn: unexpected number of parameters in type of `",
                    of_const_name(&cases_on_name),
                    "`"
                ),
            );
        }
        let params = xs[..np].to_vec();
        let motive = xs[np].clone();
        let indices = xs[np + 1..np + 1 + ni].to_vec();
        let major = xs[np + 1 + ni].clone();
        let mut ism = indices.clone();
        ism.push(major.clone());
        let minors = xs[np + 1 + ni + 1..].to_vec();
        let mut minors2 = Vec::new();
        for ctor in ctors {
            let ctor_info = get_const_info_ctor(m, ctor)?;
            minors2.push(
                minors
                    .get(small(ctor_info.cidx()))
                    .cloned()
                    .unwrap_or_else(default_expr),
            );
        }
        let mut overlapping_idxs = Vec::new();
        for ctor in ctors {
            overlapping_idxs.push(get_const_info_ctor(m, ctor)?.cidx().clone());
        }
        let overlapping_idxs = LArray::from_vec(overlapping_idxs);
        let catch_all_type = {
            let mut a = params.clone();
            a.extend(indices.iter().cloned());
            a.push(major.clone());
            let ctor_idx_app = mk_app_n(mk_const(ctor_idx_name.clone(), us.clone()), &a);
            let hyp =
                crate::meta::small_utils::exports::mk_has_not_bit(ctor_idx_app, &overlapping_idxs);
            with_local_decl_d(m, H.get().clone(), hyp, |m, h| {
                mk_forall_fvars(m, &[h], mk_app_n(motive.clone(), &ism))
            })?
        };
        let e = crate::data::vocab::declaration::value_bang(&cases_on_info, false);
        let e = mk_app_n(e, &params);
        let motive2 = {
            let n = crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut(), ELSE.get().clone())?;
            let body = Expr::forall_e(
                n,
                catch_all_type,
                mk_app_n(motive.clone(), &ism),
                BinderInfo::Default,
            );
            mk_lambda_fvars(m, &ism, body)?
        };
        let e = Expr::app(e, motive2);
        let e = mk_app_n(e, &indices);
        let e = Expr::app(e, major.clone());
        let alt_types = vec_of_array(&crate::meta::infer_type::exports::infer_argument_types_n(
            m,
            nat(ind_ctors.len()),
            e.clone(),
        )?);
        let mut alts = Vec::new();
        for (ctor, t) in ind_ctors.iter().zip(alt_types.iter()) {
            alts.push(m.forall_telescope(t.clone(), false, |m, ys, _| {
                let fields = ys[..ys.len().saturating_sub(1)].to_vec();
                let else_minor = ys.last().cloned().unwrap_or_else(default_expr);
                if let Some(idx) = ctors.iter().position(|c| c == ctor) {
                    mk_lambda_fvars(m, ys, mk_app_n(minors2[idx].clone(), &fields))
                } else {
                    let ctor_info = get_const_info_ctor(m, ctor)?;
                    let idx = ctor_info.cidx().clone();
                    let p = crate::meta::small_utils::exports::mk_has_not_bit_proof(
                        m,
                        Expr::lit(lean_types::lean::expr::Literal::nat_val(idx)),
                        &overlapping_idxs,
                    )?;
                    mk_lambda_fvars(m, ys, Expr::app(else_minor, p))
                }
            })?);
        }
        let e = mk_app_n(e, &alts);
        let e = crate::meta::transform::exports::beta_reduce(m.inner_mut(), e)?;
        let mut fv = params.clone();
        fv.push(motive.clone());
        fv.extend(indices.iter().cloned());
        fv.push(major.clone());
        fv.extend(minors2.iter().cloned());
        mk_lambda_fvars(m, &fv, e)
    })?;
    let ty = infer_type(m, &value)?;
    let decl = mk_definition_val_inferring_unsafe(
        m,
        decl_name.clone(),
        cases_on_cval.level_params().clone(),
        ty,
        value,
        ReducibilityHints::abbrev(),
    );
    add_decl(m, Declaration::defn_decl(decl))?;
    {
        // The state update is the compiled code's `_lam_0` over the key and the name: an async
        // extension may run it on another thread, where only a Lean closure's captures are
        // marked shared.
        let f = cache_lam_0_pap(key.clone().into_obj(), decl_name.clone().into_obj());
        let ext = crate::lean_globals::lean::meta::constructions::sparse_cases_on::SPARSE_CASES_ON_CACHE_EXT.get().clone();
        modify_env(m, |env| {
            let mode = ext.async_mode().clone();
            crate::env::environment::env_ext_modify_state(
                ext,
                env,
                f.into_obj(),
                &mode,
                crate::meta_match::names::anonymous(),
                true,
                lean_types::lean::environment::WriteLog::unlogged(),
            )
        });
    }
    set_reducible_attribute(m, &decl_name);
    let dn = decl_name.clone();
    modify_env(m, |env| {
        crate::core::aux_recursor::mark_sparse_cases_on(env, dn)
    });
    let info = SparseCasesOnInfo::mk(
        ind_name.clone(),
        nat(np + 1 + ni),
        nat(np + 1 + ni + 1 + ctors.len() + 1),
        LArray::from_vec(ctors.to_vec()),
    );
    let dn = decl_name.clone();
    modify_env(m, |env| {
        crate::env::typed::map_ext_insert(
            crate::lean_globals::lean::meta::constructions::sparse_cases_on::SPARSE_CASES_ON_INFO_EXT.get().clone(),
            env,
            dn,
            info,
            false,
        )
    });
    enable_realizations_for_const(m, &decl_name)?;
    Ok(decl_name)
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.mkSparseCasesOn", boxed)]
    pub fn mk_sparse_cases_on(m: &mut MetaM<'_>, ind_name: Name, ctors: LArray<Name>) -> R<Name> {
        super::mk_sparse_cases_on(m, &ind_name, &vec_of_array(&ctors))
    }
}

/// `getSparseCasesOnInfoCore env sparseCasesOnName`: `sparseCasesOnInfoExt.find? env name` (its
/// defaults: the extension's async mode, the exported level).
pub fn get_sparse_cases_on_info_core(
    env: &lean_types::lean::environment::LeanEnvironment,
    name: &Name,
) -> Option<lean_types::lean::meta::constructions::sparse_cases_on::SparseCasesOnInfo> {
    use lean_types::lean::environment::{
        EnvExtensionApi, PersistentEnvExtension, PersistentEnvExtensionApi,
    };
    let ext =
        crate::lean_globals::lean::meta::constructions::sparse_cases_on::SPARSE_CASES_ON_INFO_EXT
            .get();
    let pext = PersistentEnvExtension::<lean_obj::Obj, lean_obj::Obj, lean_obj::Obj>::from_obj(
        ext.clone().into_obj(),
    );
    let async_mode = pext.to_env_extension().async_mode().clone();
    let inhabited =
        crate::lean_globals::lean::meta::constructions::sparse_cases_on::INST_INHABITED_SPARSE_CASES_ON_INFO
            .get()
            .clone();
    crate::env::env_extension::map_find(
        // v4.37's compiled `MapDeclarationExtension.find?` borrows the instance.
        &inhabited,
        ext,
        env.clone(),
        name.clone(),
        &async_mode,
        lean_types::lean::environment::OLeanLevel::from_repr(0),
    )
    .get()
    .cloned()
}

/// The entries of the environment queries.
pub mod queries {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.getSparseCasesOnInfoCore")]
    pub fn get_sparse_cases_on_info_core(
        env: lean_types::lean::environment::LeanEnvironment,
        name: Name,
    ) -> lean_types::Option<lean_types::lean::meta::constructions::sparse_cases_on::SparseCasesOnInfo>
    {
        lean_types::Option::from_option(super::get_sparse_cases_on_info_core(&env, &name))
    }

    /// `getSparseCasesOnInfo sparseCasesOnName` (CoreM): `sparseCasesOnInfoExt.find? (← getEnv)
    /// name`.
    #[lean_obj::lean_export("Lean.Meta.getSparseCasesOnInfo", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn get_sparse_cases_on_info(
        m: &mut lean_types::monad::CoreM<'_>,
        name: Name,
    ) -> Result<
        lean_types::Option<
            lean_types::lean::meta::constructions::sparse_cases_on::SparseCasesOnInfo,
        >,
        lean_types::lean::exception::Exception,
    > {
        use lean_types::lean::core_m::StateApi;
        let env = m.get_state().env().clone();
        Ok(lean_types::Option::from_option(
            super::get_sparse_cases_on_info_core(&env, &name),
        ))
    }
}

lean_obj::import! {
    /// `mkSparseCasesOn`'s cache update, over the key and the declaration name.
    pap fn cache_lam_0_pap(key: Obj, decl_name: Obj) -> Closure = "l_Lean_Meta_mkSparseCasesOn___lam__0" / 3;
}

/// `mkSparseCasesOn`'s `_lam_0`: the cache with `key ↦ declName`; a different name already there
/// panics.
#[lean_obj::lean_export("Lean.Meta.mkSparseCasesOn._lam_0")]
pub fn cache_lam_0(key: Obj, decl_name: Obj, s: Obj) -> Obj {
    let (k, dn) = (Value::from_obj(key), Name::from_obj(decl_name));
    let s = Cache::from_obj(s);
    match cache_find(&s, &k) {
        Some(prev) => {
            if prev != dn {
                let msg = format!(
                    "sparse `casesOn` for `{}` is already registered as `{}`",
                    name_to_string(&dn),
                    name_to_string(&prev)
                );
                return lean_panic(
                    s,
                    "Lean.Meta.Constructions.SparseCasesOn",
                    "Lean.Meta.mkSparseCasesOn",
                    144,
                    8,
                    &msg,
                )
                .into_obj();
            }
            s.into_obj()
        }
        None => crate::data::data::persistent_hash_map::insert(
            crate::lean_globals::lean::meta::constructions::sparse_cases_on::INST_B_EQ_SPARSE_CASES_ON_KEY.get().clone(),
            crate::lean_globals::lean::meta::constructions::sparse_cases_on::INST_HASHABLE_SPARSE_CASES_ON_KEY.get().clone(),
            s,
            k,
            dn,
        )
        .into_obj(),
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "sparse_cases_on/derived.rs"]
pub mod derived;
