//! Ports of Lean v4.36.0's `src/Lean/Meta/CompletionName.lean` and `src/Lean/Meta/RecExt.lean`
//! (Copyright Lean FRO and Microsoft Corporation, Apache 2.0) on SAFETY.md's safe API: the
//! declarations completion hides (`allowCompletion`) and the recursive-definition tags
//! (`markAsRecursive`, `isRecursiveDefinition`), both tag extensions.

#![forbid(unsafe_code)]

use crate::core::rt::core_m::{CoreM, CoreOps as _, CoreResult};
use crate::core::rt::views::*;
use crate::meta::basic::MetaOps;
use lean_obj::Obj;
use lean_types::lean::environment::{
    AsyncMode, EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
};

fn ext_async_mode(ext: &Obj) -> AsyncMode {
    PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext)
        .to_env_extension()
        .async_mode()
        .clone()
}

fn is_tagged(ext: &Obj, env: &Environment, n: &Name) -> bool {
    let mode = ext_async_mode(ext);
    crate::env::env_extension::is_tagged_ref(ext, env, n, &mode)
}

/// `addToCompletionBlackList env declName`.
pub fn add_to_completion_black_list(env: Environment, decl_name: Name) -> Environment {
    crate::env::env_extension::tag(
        crate::lean_globals::lean::meta::completion_name::COMPLETION_BLACK_LIST_EXT
            .get()
            .clone(),
        env,
        decl_name,
    )
}

/// `isInternalNameModuloPrivate n`, walking the borrowed name.
fn is_internal_name_modulo_private(n: &Name) -> bool {
    let mut n = n;
    loop {
        match n.view() {
            NameView::Str { pre, str: s } => {
                if s.as_str().starts_with('_')
                    && *n != *crate::lean_globals::lean::private_name::PRIVATE_HEADER.get()
                {
                    return true;
                }
                n = pre;
            }
            NameView::Num { pre, .. } => n = pre,
            _ => return false,
        }
    }
}

fn eq_name(s: &str) -> Name {
    Name::str(
        Name::str(Name::anonymous(), lean_obj::LString::new("Eq")),
        lean_obj::LString::new(s),
    )
}

static EQ_NDREC: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| eq_name("ndrec"));
static EQ_NDREC_SYMM: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| eq_name("ndrec_symm"));
static EQ_NDREC_ON: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| eq_name("ndrecOn"));

/// `isAuxRecursor env declName` (Lean/AuxRecursor.lean), the environment borrowed: tagged, or
/// ``Eq.ndrec``, ``Eq.ndrec_symm``, ``Eq.ndrecOn``.
pub(crate) fn is_aux_recursor(env: &Environment, n: &Name) -> bool {
    is_tagged(
        crate::lean_globals::lean::aux_recursor::AUX_REC_EXT.get(),
        env,
        n,
    ) || *n == *EQ_NDREC.get()
        || *n == *EQ_NDREC_SYMM.get()
        || *n == *EQ_NDREC_ON.get()
}

/// `isNoConfusion env n := noConfusionExt.contains env n` (Lean/AuxRecursor.lean), the
/// environment borrowed.
fn is_no_confusion(env: &Environment, n: &Name) -> bool {
    use lean_types::lean::env_extension::MapDeclarationExtension;
    let ext = MapDeclarationExtension::<Obj>::cast_ref(
        crate::lean_globals::lean::aux_recursor::NO_CONFUSION_EXT
            .get()
            .obj(),
    );
    let mode = ext
        .to_persistent_env_extension()
        .to_env_extension()
        .async_mode()
        .clone();
    crate::env::env_extension::map_contains_ref(ext, env, n, &mode)
}

/// `isRecCore env declName := env.findAsync? declName matches some { kind := .recursor, .. }`
/// (Lean/MonadEnv.lean), the environment borrowed (the same recorded read).
fn is_rec_core(env: &Environment, n: &Name) -> bool {
    use lean_types::lean::environment::{AsyncConstantInfoApi as _, ConstantKind};
    crate::env::environment::find_async_info(env, n, false)
        .is_some_and(|c| c.kind() == ConstantKind::Recursor)
}

/// `Name.hasMacroScopes n`.
fn has_macro_scopes(n: &Name) -> bool {
    let mut n = n;
    loop {
        match n.view() {
            NameView::Str { str: s, .. } => return s.as_str() == "_hyg",
            NameView::Num { pre, .. } => n = pre,
            _ => return false,
        }
    }
}

/// `isMatcherCore env declName`: `getMatcherInfo?` answers `none` without reading the
/// environment for a name whose last string component (macro scopes erased) does not start with
/// `match_`, which this checks first on the borrowed name (a name with macro scopes goes to the
/// port as it is).
fn is_matcher_core(env: &Environment, n: &Name) -> bool {
    if !has_macro_scopes(n) {
        match n.view() {
            NameView::Str { str: s, .. } if s.as_str().starts_with("match_") => {}
            _ => return false,
        }
    }
    crate::meta_match::match_::matcher_info::exports::is_matcher_core(env.clone(), n.clone())
}

/// `isBlacklisted env declName`: each test on the borrowed environment (a lookup per imported
/// constant in `exact?`'s parallel tree building, whose environment is shared by every thread).
fn is_blacklisted(env: &Environment, decl_name: &Name) -> bool {
    is_internal_name_modulo_private(decl_name)
        || is_aux_recursor(env, decl_name)
        || is_no_confusion(env, decl_name)
        || is_rec_core(env, decl_name)
        || is_tagged(
            crate::lean_globals::lean::meta::completion_name::COMPLETION_BLACK_LIST_EXT.get(),
            env,
            decl_name,
        )
        || is_matcher_core(env, decl_name)
}

/// `allowCompletion env declName`.
pub fn allow_completion(env: &Environment, decl_name: &Name) -> bool {
    !is_blacklisted(env, decl_name)
}

/// `markAsRecursive declName`.
pub fn mark_as_recursive(m: &mut CoreM<'_>, decl_name: &Name) {
    let n = decl_name.clone();
    m.modify_env(|env| {
        crate::env::env_extension::tag(
            crate::lean_globals::lean::meta::rec_ext::REC_EXT
                .get()
                .clone(),
            env,
            n,
        )
    });
}

/// `isRecursiveDefinition declName`.
pub fn is_recursive_definition(m: &CoreM<'_>, decl_name: &Name) -> bool {
    let env = m.with_state(|s| lean_types::lean::core_m::StateApi::env(s).clone());
    is_tagged(
        crate::lean_globals::lean::meta::rec_ext::REC_EXT.get(),
        &env,
        decl_name,
    )
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.addToCompletionBlackList")]
    pub fn add_to_completion_black_list(env: Environment, decl_name: Name) -> Environment {
        super::add_to_completion_black_list(env, decl_name)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.CompletionName.0.Lean.Meta.isInternalNameModuloPrivate",
        boxed
    )]
    pub fn is_internal_name_modulo_private(n: &Name) -> bool {
        super::is_internal_name_modulo_private(n)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.CompletionName.0.Lean.Meta.isBlacklisted", boxed)]
    pub fn is_blacklisted(env: Environment, decl_name: Name) -> bool {
        super::is_blacklisted(&env, &decl_name)
    }
    #[lean_obj::lean_export("Lean.Meta.allowCompletion", boxed)]
    pub fn allow_completion(env: Environment, decl_name: Name) -> bool {
        super::allow_completion(&env, &decl_name)
    }
    #[lean_obj::lean_export("Lean.Meta.markAsRecursive", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn mark_as_recursive(m: &mut CoreM<'_>, decl_name: Name) -> CoreResult<()> {
        super::mark_as_recursive(m, &decl_name);
        Ok(())
    }
    #[lean_obj::lean_export("Lean.Meta.isRecursiveDefinition", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn is_recursive_definition(m: &mut CoreM<'_>, decl_name: Name) -> CoreResult<bool> {
        Ok(super::is_recursive_definition(m, &decl_name))
    }
}

#[allow(dead_code)]
fn _unused(m: &mut crate::meta::basic::MetaM<'_>) -> Environment {
    m.env()
}
