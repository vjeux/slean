//! Port of Lean v4.36.0's `checkNotAlreadyDeclared` and `applyVisibility`
//! (`src/Lean/Elab/DeclModifiers.lean`, Copyright Microsoft Corporation, Apache 2.0) at `MetaM`
//! (and the `TermElabM` above it), for the declaration elaborators' ports, in place of the
//! compiled call-site specializations they called (oracle's aux tracking, Dec 11). Added by
//! elab-decl.

use lean_types::init::prelude::{Name, NameApi as _};
use lean_types::lean::elab::decl_modifiers::{Modifiers, ModifiersApi as _};
use lean_types::lean::elab::info_tree::types::{
    ElabInfo, ElabInfoApi as _, Info, InfoApi as _, TermInfo, TermInfoApi as _,
};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::Exception;
use lean_types::lean::message::MessageData;
use lean_types::monad::MetaM;
use lean_types::{Option as LOption, OptionApi as _};

type Result<T> = core::result::Result<T, Exception>;

fn env_of(m: &MetaM<'_>) -> LeanEnvironment {
    use slean_core::rt::CoreOps;
    m.inner().env()
}

/// `setEnv env` at `MetaM` (its `modifyEnv`, which resets the caches).
fn set_env(m: &mut MetaM<'_>, env: LeanEnvironment) {
    slean_meta::imports::meta_modify_env(m, |_| env);
}

fn of_const_name(n: &Name, full_names: bool) -> MessageData {
    slean_data::vocab::message_format::of_const_name_port(n.clone(), full_names)
}

/// `addInfo declName`: a term info leaf for the constant at the current reference.
fn add_info(m: &mut MetaM<'_>, n: &Name) -> Result<()> {
    use slean_core::rt::CoreOps;
    let r = m.inner().ref_();
    let expr = crate::info_tree::main::mk_const_with_level_params(m.inner_mut(), n)?;
    let lctx = lean_calls::lean::local_context::EMPTY.get().clone();
    let info = TermInfo::mk(
        ElabInfo::mk(Name::anonymous(), r),
        lctx,
        LOption::none(),
        expr,
        false,
        false,
    );
    crate::info_tree::main::push_info_leaf(m, Info::of_term_info(info));
    Ok(())
}

/// `checkNotAlreadyDeclared declName`: under the environment with `isExporting` off (also the
/// context of its errors), an error when the name, its private version or its public version is
/// declared, or when it is reserved.
pub fn check_not_already_declared(m: &mut MetaM<'_>, decl_name: &Name) -> Result<()> {
    let saved = env_of(m);
    let env = slean_env::environment::set_exporting(saved.clone(), false);
    set_env(m, env.clone());
    let r = check_not_already_declared_body(m, &env, decl_name);
    set_env(m, saved);
    r
}

fn check_not_already_declared_body(
    m: &mut MetaM<'_>,
    env: &LeanEnvironment,
    decl_name: &Name,
) -> Result<()> {
    use lean_calls::lean::private_name::{private_to_user_name, private_to_user_name_q};
    if slean_env::environment::contains(env.clone(), decl_name.clone(), true) {
        add_info(m, decl_name)?;
        let msg = match private_to_user_name_q(decl_name.clone()).get() {
            None => slean_core::m!(
                "`",
                of_const_name(decl_name, true),
                "` has already been declared"
            ),
            Some(n) => slean_core::m!(
                "private declaration `",
                of_const_name(n, true),
                "` has already been declared"
            ),
        };
        return crate::port_util::throw_error(m, msg);
    }
    let private = lean_calls::lean::modifiers::mk_private_name(env, decl_name.clone());
    if lean_calls::lean::environment::is_reserved_name(
        env.clone(),
        private_to_user_name(decl_name.clone()),
    ) || lean_calls::lean::environment::is_reserved_name(env.clone(), private.clone())
    {
        let msg = slean_core::m!("`", of_const_name(decl_name, false), "` is a reserved name");
        return crate::port_util::throw_error(m, msg);
    }
    if slean_env::environment::contains(env.clone(), private.clone(), true) {
        add_info(m, &private)?;
        let msg = slean_core::m!(
            "a private declaration `",
            of_const_name(decl_name, true),
            "` has already been declared"
        );
        return crate::port_util::throw_error(m, msg);
    }
    if let Some(n) = private_to_user_name_q(decl_name.clone()).get() {
        if slean_env::environment::contains(env.clone(), n.clone(), true) {
            add_info(m, n)?;
            let msg = slean_core::m!(
                "a non-private declaration `",
                of_const_name(n, true),
                "` has already been declared"
            );
            return crate::port_util::throw_error(m, msg);
        }
    }
    Ok(())
}

/// `applyVisibility modifiers declName`: the name made private unless the visibility is
/// (inferred) public, checked not already declared, and marked protected when the modifiers say so.
pub fn apply_visibility(m: &mut MetaM<'_>, modifiers: &Modifiers, decl_name: Name) -> Result<Name> {
    let env = env_of(m);
    let mut decl_name = decl_name;
    if !lean_calls::lean::elab::decl_modifiers::visibility_is_inferred_public(
        &env,
        modifiers.visibility() as u8,
    ) {
        decl_name = lean_calls::lean::modifiers::mk_private_name(&env, decl_name);
    }
    check_not_already_declared(m, &decl_name)?;
    if modifiers.is_protected() {
        let n = decl_name.clone();
        slean_meta::imports::meta_modify_env(m, |env| {
            lean_calls::lean::modifiers::add_protected(env, n)
        });
    }
    Ok(decl_name)
}
