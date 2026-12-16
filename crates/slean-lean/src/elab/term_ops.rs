//! `TermElabM` forms of monad-generic declarations that read or throw through the environment
//! (`resolveNameUsingNamespacesCore`, `recordExtraModUseFromDecl`, `throwUnknownConstantAt`,
//! `getConstInfo`), run directly on the term handle with `TermElabM`'s `AddErrorMessageContext`
//! (the macro stack's better reference and expansions; `log::term_add_error_message_context`).
#![forbid(unsafe_code)]

use lean_types::lean::exception::Exception;
use lean_types::monad::TermM;

type R<T> = Result<T, Exception>;

/// `OpenDecl.resolveNameUsingNamespacesCore nss idStx` at `TermElabM`: Open's Rust port under
/// `TermElabM`'s own name resolution state (its `MonadResolveName`).
pub fn resolve_name_using_namespaces_core(
    t: &mut TermM<'_>,
    nss: lean_types::List<lean_types::init::prelude::Name>,
    id_stx: lean_types::init::prelude::Syntax,
) -> R<lean_types::init::prelude::Name> {
    crate::elab::open::resolve_name_using_namespaces(t, &nss, &id_stx)
}

/// `recordExtraModUseFromDecl declName isMeta` at `TermElabM`: slean-env's, whose environment
/// updates go through the monad's `modifyEnv` (`TraceM::modify_env_m`: `Meta.Cache` cleared
/// as TermElabM's instance does; spec 021 FR19).
pub fn record_extra_mod_use_from_decl(
    t: &mut TermM<'_>,
    decl_name: lean_types::init::prelude::Name,
    is_meta: bool,
) -> R<()> {
    crate::env::extra_mod_uses::record_extra_mod_use_from_decl(t, &decl_name, is_meta)
}

/// `throwUnknownConstantAt ref constName` at `TermElabM`: `withRef ref` around runtime's
/// `throwUnknownConstant` (`crate::core::rt::monad_env`) with `TermElabM`'s error context.
pub fn throw_unknown_constant_at<T>(
    t: &mut TermM<'_>,
    r: lean_types::init::prelude::Syntax,
    n: lean_types::init::prelude::Name,
) -> R<T> {
    crate::elab::term::term_elab_m::with_ref(t, &r, |t| {
        crate::core::rt::monad_env::throw_unknown_constant_with(
            t,
            n,
            &mut crate::elab::log::term_add_error_message_context,
        )
    })
}

/// `getConstInfo constName` at `TermElabM`: runtime's (`crate::core::rt::monad_env`) with
/// `TermElabM`'s error context.
pub fn get_const_info(
    t: &mut TermM<'_>,
    n: lean_types::init::prelude::Name,
) -> R<lean_types::lean::declaration::ConstantInfo> {
    crate::core::rt::monad_env::get_const_info_with(
        t,
        n,
        &mut crate::elab::log::term_add_error_message_context,
    )
}
