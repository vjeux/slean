<<<<<<< branch
//! Port of Lean v4.37.0's `checkNotAlreadyDeclared` and `applyVisibility`
//! (`src/Lean/Elab/DeclModifiers.lean`, Copyright Microsoft Corporation, Apache 2.0) at `MetaM`
//! (and the `TermElabM` above it), for the declaration elaborators' ports, in place of the
//! compiled call-site specializations they called (oracle's aux tracking, Dec 11). Added by
//! elab-decl.
||||||| base
//! Port of Lean v4.36.0's `checkNotAlreadyDeclared` and `applyVisibility`
//! (`src/Lean/Elab/DeclModifiers.lean`, Copyright Microsoft Corporation, Apache 2.0) at `MetaM`
//! (and the `TermElabM` above it), for the declaration elaborators' ports, in place of the
//! compiled call-site specializations they called (oracle's aux tracking, Dec 11). Added by
//! elab-decl.
=======
//! Port of Lean v4.36.0's `checkNotAlreadyDeclared` and `applyVisibility`
//! (`src/Lean/Elab/DeclModifiers.lean`, Copyright Microsoft Corporation, Apache 2.0) at `MetaM` and
//! the layers above it, for the declaration elaborators' ports, in place of the compiled call-site
//! specializations they called.
>>>>>>> main

use crate::core::rt::CoreOps as _;
use crate::core::rt::monad_env::throw_error;
use crate::core::rt::trace::TraceM;
use lean_types::OptionApi as _;
use lean_types::init::prelude::Name;
use lean_types::lean::elab::decl_modifiers::{Modifiers, ModifiersApi as _};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::Exception;
use lean_types::lean::message::MessageData;

type Result<T> = core::result::Result<T, Exception>;

fn of_const_name(n: &Name, full_names: bool) -> MessageData {
    crate::data::vocab::message_format::of_const_name_port(n.clone(), full_names)
}

/// `addInfo declName`: a term info leaf for the constant at the current reference.
fn add_info<'a, H: TraceM<'a>>(h: &mut H, n: &Name) -> Result<()> {
    let r = h.trace_core().ref_();
    crate::elab::info_tree::main::add_const_info(h.trace_core_mut(), &r, n, None)
}

/// `checkNotAlreadyDeclared declName`: under the environment with `isExporting` off (also the
/// context of its errors), an error when the name, its private version or its public version is
/// declared, or when it is reserved.
pub fn check_not_already_declared<'a, H: TraceM<'a>>(h: &mut H, decl_name: &Name) -> Result<()> {
    let saved = h.trace_core().env();
    let env = crate::env::environment::set_exporting(saved.clone(), false);
    h.modify_env_m(|_| env.clone());
    let r = check_not_already_declared_body(h, &env, decl_name);
    h.modify_env_m(|_| saved);
    r
}

fn check_not_already_declared_body<'a, H: TraceM<'a>>(
    h: &mut H,
    env: &LeanEnvironment,
    decl_name: &Name,
) -> Result<()> {
    if crate::env::environment::contains(env.clone(), decl_name.clone(), true) {
        add_info(h, decl_name)?;
        let msg = match crate::core::private_name::private_to_user_name_q(decl_name.clone()).get() {
            None => crate::m!(
                "`",
                of_const_name(decl_name, true),
                "` has already been declared"
            ),
            Some(n) => crate::m!(
                "private declaration `",
                of_const_name(n, true),
                "` has already been declared"
            ),
        };
        return throw_error(h, msg);
    }
    let private = crate::core::modifiers::mk_private_name(env, decl_name.clone());
    if crate::env::resolve_name::is_reserved_name(
        env.clone(),
        crate::core::private_name::private_to_user_name(decl_name.clone()),
    ) || crate::env::resolve_name::is_reserved_name(env.clone(), private.clone())
    {
        let msg = crate::m!("`", of_const_name(decl_name, false), "` is a reserved name");
        return throw_error(h, msg);
    }
    if crate::env::environment::contains(env.clone(), private.clone(), true) {
        add_info(h, &private)?;
        let msg = crate::m!(
            "a private declaration `",
            of_const_name(decl_name, true),
            "` has already been declared"
        );
        return throw_error(h, msg);
    }
    if let Some(n) = crate::core::private_name::private_to_user_name_q(decl_name.clone()).get()
        && crate::env::environment::contains(env.clone(), n.clone(), true)
    {
        add_info(h, n)?;
        let msg = crate::m!(
            "a non-private declaration `",
            of_const_name(n, true),
            "` has already been declared"
        );
        return throw_error(h, msg);
    }
    Ok(())
}

/// `applyVisibility modifiers declName`: the name made private unless the visibility is
/// (inferred) public, checked not already declared, and marked protected when the modifiers say so.
pub fn apply_visibility<'a, H: TraceM<'a>>(
    h: &mut H,
    modifiers: &Modifiers,
    decl_name: Name,
) -> Result<Name> {
    let env = h.trace_core().env();
    let mut decl_name = decl_name;
    if !crate::elab::decl_modifiers::visibility_is_inferred_public(&env, modifiers.visibility()) {
        decl_name = crate::core::modifiers::mk_private_name(&env, decl_name);
    }
    check_not_already_declared(h, &decl_name)?;
    if modifiers.is_protected() {
        let n = decl_name.clone();
        h.modify_env_m(|env| crate::core::modifiers::add_protected(env, n));
    }
    Ok(decl_name)
}
