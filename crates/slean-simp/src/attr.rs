//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/Attr.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on SAFETY.md's safe API: `addDeclToUnfold`, what `@[simp]` on a
//! definition adds to a simp set (its equation lemmas and the declarations to unfold). The
//! attribute registration (`mkSimpAttr`) stays compiled.

#![forbid(unsafe_code)]

use lean_calls::lean as lc;
use lean_obj::{LArray, Nat};
use lean_types::lean::environment::ConstantKind;
use lean_types::lean::meta::tactic::simp::simp_theorems::{SimpEntry, SimpEntryApi as _};
use lean_types::monad::MetaM;
use slean_core::m;
use slean_core::rt::views::*;
use slean_meta::basic::MetaOps;

type R<T> = slean_meta::imports::MetaResult<T>;

/// `ext.add entry attrKind` in `MetaM` (`ScopedEnvExtension.add`; `modifyEnv` resets the caches).
pub(crate) fn ext_add(m: &mut MetaM<'_>, ext: &lean_obj::Obj, entry: SimpEntry, attr_kind: u8) {
    ext_add_entry(m, ext, entry, attr_kind)
}

/// `ext.add entry attrKind` for any scoped extension and entry type: a global, local or scoped
/// (current namespace) entry.
pub(crate) fn ext_add_entry<E: lean_obj::Value>(
    m: &mut MetaM<'_>,
    ext: &lean_obj::Obj,
    entry: E,
    attr_kind: u8,
) {
    use lean_types::lean::scoped_env_extension::ScopedEnvExtension;
    let ext: ScopedEnvExtension<lean_obj::Obj, E, lean_obj::Obj> =
        ScopedEnvExtension::from_obj(ext.clone());
    match attr_kind {
        0 => slean_meta::imports::meta_modify_env(m, |env| {
            lc::scoped_env_extension::add_entry(ext, env, entry)
        }),
        1 => slean_meta::imports::meta_modify_env(m, |env| {
            lc::scoped_env_extension::add_local_entry(ext, env, entry)
        }),
        _ => {
            use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
            let ns = m.inner().ctx().to_cold().curr_namespace().clone();
            slean_meta::imports::meta_modify_env(m, |env| {
                lc::scoped_env_extension::add_scoped_entry(ext, env, ns, entry)
            })
        }
    }
}

/// `addDeclToUnfold ext declName post inv prio attrKind`.
pub fn add_decl_to_unfold(
    m: &mut MetaM<'_>,
    ext: &lean_obj::Obj,
    decl_name: &Name,
    post: bool,
    inv: bool,
    prio: &Nat,
    attr_kind: u8,
) -> R<bool> {
    let kind = lc::original_const_kind::get_original_const_kind_q(m.env(), decl_name.clone());
    if !matches!(kind.get().map(|k| k.get()), Some(ConstantKind::Defn)) {
        return Ok(false);
    }
    if inv {
        let msg = m!(
            "Invalid `←` modifier: `",
            lc::message::of_const_name(decl_name.clone(), false),
            "` is a declaration name to be unfolded"
        );
        let note = lc::message::note(m!(
            "The simplifier will automatically unfold definitions marked with the `[simp]` attribute, but it will not \"refold\" them"
        ));
        return slean_meta::imports::throw_error_meta(m, m!(msg, note));
    }
    if lc::meta::tactic::simp::simp_theorems::ignore_equations(m.core_mut(), decl_name.clone())? {
        ext_add(m, ext, SimpEntry::to_unfold(decl_name.clone()), attr_kind);
    } else if let Some(eqns) = lc::meta::eqns::get_eqns_for_q(m, decl_name.clone())?
        .get()
        .cloned()
    {
        for eqn in eqns.iter() {
            lc::meta::tactic::simp::simp_theorems::meta_add_simp_theorem(
                m,
                ext.clone(),
                eqn.clone(),
                post,
                false,
                attr_kind,
                prio.clone(),
            )?;
        }
        ext_add(
            m,
            ext,
            SimpEntry::to_unfold_thms(decl_name.clone(), eqns.clone()),
            attr_kind,
        );
        if lc::meta::tactic::simp::simp_theorems::unfold_even_with_eqns(
            m.core_mut(),
            decl_name.clone(),
        )? {
            ext_add(m, ext, SimpEntry::to_unfold(decl_name.clone()), attr_kind);
        }
    } else {
        ext_add(m, ext, SimpEntry::to_unfold(decl_name.clone()), attr_kind);
    }
    Ok(true)
}

/// The compiled entries.
/// `getSimpTheorems`.
pub fn get_simp_theorems(
    m: &mut slean_core::rt::core_m::CoreM<'_>,
) -> slean_core::rt::core_m::CoreResult<
    lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems,
> {
    use slean_core::rt::core_m::CoreOps as _;
    Ok(crate::simp_theorems::simp_extension_state(
        lc::meta::tactic::simp::attr::SIMP_EXTENSION.get(),
        m.env(),
    ))
}

/// `getSEvalTheorems`.
pub fn get_s_eval_theorems(
    m: &mut slean_core::rt::core_m::CoreM<'_>,
) -> slean_core::rt::core_m::CoreResult<
    lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems,
> {
    use slean_core::rt::core_m::CoreOps as _;
    Ok(crate::simp_theorems::simp_extension_state(
        lc::meta::tactic::simp::attr::SEVAL_SIMP_EXTENSION.get(),
        m.env(),
    ))
}

/// `Simp.Context.mkDefault`.
pub fn context_mk_default(
    m: &mut MetaM<'_>,
) -> slean_meta::imports::MetaResult<lean_types::lean::meta::tactic::simp::types::Context> {
    let thms = get_simp_theorems(m.core_mut())?;
    let congr = lc::meta::tactic::simp::simp_congr_theorems::get_simp_congr_theorems(m.core_mut())?;
    let config = lean_calls::init::meta_types::INST_INHABITED_CONFIG_DEFAULT
        .get()
        .clone();
    lc::meta::tactic::simp::types::mk_context(
        m,
        config,
        LArray::from_vec(vec![thms]),
        congr,
        lc::data::options::EMPTY.get().clone(),
    )
}

pub mod exports {

    pub fn get_simp_theorems(
        m: &mut slean_core::rt::core_m::CoreM<'_>,
    ) -> slean_core::rt::core_m::CoreResult<
        lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems,
    > {
        super::get_simp_theorems(m)
    }
    pub fn get_s_eval_theorems(
        m: &mut slean_core::rt::core_m::CoreM<'_>,
    ) -> slean_core::rt::core_m::CoreResult<
        lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems,
    > {
        super::get_s_eval_theorems(m)
    }
    pub fn context_mk_default(
        m: &mut MetaM<'_>,
    ) -> slean_meta::imports::MetaResult<lean_types::lean::meta::tactic::simp::types::Context> {
        super::context_mk_default(m)
    }
    use super::*;

    pub fn add_decl_to_unfold(
        m: &mut MetaM<'_>,
        ext: lean_obj::Obj,
        decl_name: Name,
        post: bool,
        inv: bool,
        prio: Nat,
        attr_kind: lean_types::lean::attributes::AttributeKind,
    ) -> R<bool> {
        let attr_kind = attr_kind as u8;
        super::add_decl_to_unfold(m, &ext, &decl_name, post, inv, &prio, attr_kind)
    }
}

#[allow(dead_code)]
fn _unused(_: LArray<Name>) {}
