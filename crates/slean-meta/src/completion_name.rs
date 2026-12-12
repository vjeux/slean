//! Ports of Lean v4.36.0's `src/Lean/Meta/CompletionName.lean` and `src/Lean/Meta/RecExt.lean`
//! (Copyright Lean FRO and Microsoft Corporation, Apache 2.0) on SAFETY.md's safe API: the
//! declarations completion hides (`allowCompletion`) and the recursive-definition tags
//! (`markAsRecursive`, `isRecursiveDefinition`), both tag extensions.

#![forbid(unsafe_code)]

use crate::basic::MetaOps;
use lean_calls::lean as lc;
use lean_obj::Obj;
use lean_types::lean::environment::{
    AsyncMode, EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
};
use slean_core::rt::core_m::{CoreM, CoreOps as _, CoreResult};
use slean_core::rt::views::*;

fn ext_async_mode(ext: &Obj) -> AsyncMode {
    PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext)
        .to_env_extension()
        .async_mode()
        .clone()
}

fn is_tagged(ext: &Obj, env: &Environment, n: &Name) -> bool {
    let mode = ext_async_mode(ext);
    lc::env_extension::is_tagged(ext, env.clone(), n.clone(), &mode)
}

/// `addToCompletionBlackList env declName`.
pub fn add_to_completion_black_list(env: Environment, decl_name: Name) -> Environment {
    lc::env_extension::tag(
        lc::meta::completion_name::COMPLETION_BLACK_LIST_EXT
            .get()
            .clone(),
        env,
        decl_name,
    )
}

/// `isInternalNameModuloPrivate n`.
fn is_internal_name_modulo_private(n: &Name) -> bool {
    let mut n = n.clone();
    loop {
        match n.view() {
            NameView::Str { pre, str: s } => {
                if s.as_str().starts_with('_') && n != *lc::private_name::PRIVATE_HEADER.get() {
                    return true;
                }
                let p = pre.clone();
                n = p;
            }
            NameView::Num { pre, .. } => {
                let p = pre.clone();
                n = p;
            }
            _ => return false,
        }
    }
}

/// `isBlacklisted env declName`.
fn is_blacklisted(env: &Environment, decl_name: &Name) -> bool {
    is_internal_name_modulo_private(decl_name)
        || lc::aux_recursor::is_aux_recursor(env.clone(), decl_name.clone())
        || lc::aux_recursor::is_no_confusion(env.clone(), decl_name.clone())
        || lc::monad_env::is_rec_core(env.clone(), decl_name.clone())
        || is_tagged(
            lc::meta::completion_name::COMPLETION_BLACK_LIST_EXT.get(),
            env,
            decl_name,
        )
        || lc::meta::r#match::matcher_info::is_matcher_core(env.clone(), decl_name.clone())
}

/// `allowCompletion env declName`.
pub fn allow_completion(env: &Environment, decl_name: &Name) -> bool {
    !is_blacklisted(env, decl_name)
}

/// `markAsRecursive declName`.
pub fn mark_as_recursive(m: &mut CoreM<'_>, decl_name: &Name) {
    let n = decl_name.clone();
    m.modify_env(|env| lc::env_extension::tag(lc::meta::rec_ext::REC_EXT.get().clone(), env, n));
}

/// `isRecursiveDefinition declName`.
pub fn is_recursive_definition(m: &CoreM<'_>, decl_name: &Name) -> bool {
    let env = m.with_state(|s| lean_types::lean::core_m::StateApi::env(s).clone());
    is_tagged(lc::meta::rec_ext::REC_EXT.get(), &env, decl_name)
}

/// The compiled entries.
pub mod exports {
    use super::*;

    pub fn add_to_completion_black_list(env: Environment, decl_name: Name) -> Environment {
        super::add_to_completion_black_list(env, decl_name)
    }
    pub fn is_internal_name_modulo_private(n: &Name) -> bool {
        super::is_internal_name_modulo_private(n)
    }
    pub fn is_blacklisted(env: Environment, decl_name: Name) -> bool {
        super::is_blacklisted(&env, &decl_name)
    }
    pub fn allow_completion(env: Environment, decl_name: Name) -> bool {
        super::allow_completion(&env, &decl_name)
    }
    pub fn mark_as_recursive(m: &mut CoreM<'_>, decl_name: Name) -> CoreResult<()> {
        super::mark_as_recursive(m, &decl_name);
        Ok(())
    }
    pub fn is_recursive_definition(m: &mut CoreM<'_>, decl_name: Name) -> CoreResult<bool> {
        Ok(super::is_recursive_definition(m, &decl_name))
    }
}

#[allow(dead_code)]
fn _unused(m: &mut crate::basic::MetaM<'_>) -> Environment {
    m.env()
}
