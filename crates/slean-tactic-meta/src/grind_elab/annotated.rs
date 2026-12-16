//! Port of Lean v4.36.0's `src/Lean/Elab/Tactic/Grind/Annotated.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): the `grind_annotated` command and the
//! `isGrindAnnotatedModule` query.
//!
//! Stays Lean's: the extension's registration.
//!
//! Safe code over lean-types handles; entries from export!.

use lean_obj::Nat;
use lean_types::init::prelude::Name;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::prelude::*;

/// `isGrindAnnotatedModule env modIdx`: the module was marked `grind_annotated`.
pub fn is_grind_annotated_module(env: LeanEnvironment, mod_idx: &Nat) -> bool {
    let state = crate::grind_elab::lint::ext_get_state(
        &crate::lean_globals::lean::elab::tactic::grind::annotated::GRIND_ANNOTATED_EXT
            .get()
            .clone(),
        env.clone(),
    );
    // `env.header.moduleNames[modIdx.toNat]!` (the default name when out of range)
    let header = slean_env::environment::header(&env);
    let module_name = mod_idx
        .to_small()
        .map(|i| lean_types::compat::env_header_module_name(&header, i))
        .unwrap_or_else(Name::anonymous);
    crate::grind_elab::lint::name_set_contains(&state, &module_name)
}

slean_sym::name! {
    K_GRIND_ANNOTATED = "Lean.Parser.Command.grindAnnotated",
}

/// `elabGrindAnnotated`: `grind_annotated "YYYY-MM-DD"`, the current module marked as annotated
/// (the date validated as a plain date).
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.grindAnnotated",
    decl = "_private.Lean.Elab.Tactic.Grind.Annotated.0.Lean.Elab.Tactic.Grind.elabGrindAnnotated",
    lean_src = "Lean/Elab/Tactic/Grind/Annotated.lean:33"
)]
pub fn elab_grind_annotated(
    c: &mut lean_types::monad::CommandM<'_>,
    stx: lean_types::init::prelude::Syntax,
) -> crate::grind_elab::runtime::Res<()> {
    let stx = &stx;
    use lean_types::init::prelude::ExceptView;
    if !crate::grind_elab::runtime::stx_is_of_kind(stx, K_GRIND_ANNOTATED.get()) {
        return slean_tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let date_stx = slean_tactic::syntax::arg(stx, 1);
    let date_value = slean_init::core_data::init::meta::defs::tsyntax_get_string(
        &lean_types::init::prelude::TSyntax::from_obj(date_stx.into_obj()),
    );
    match slean_init::system::lean_std::time::format::plain_date_parse(date_value).view() {
        ExceptView::Error { a0: err } => {
            let msg = slean_core::m!(
                "Invalid date format: ",
                slean_tactic::calls::string_to_message_data(err.as_str()),
                "\nExpected format: YYYY-MM-DD (e.g., \"2025-01-15\")"
            );
            slean_elab::syntax::throw_error_cmd(c, msg)
        }
        _ => {
            let mod_name = slean_elab::command::get_main_module(c)?;
            let ext =
                crate::lean_globals::lean::elab::tactic::grind::annotated::GRIND_ANNOTATED_EXT
                    .get()
                    .clone();
            crate::grind_elab::register_sym_simp::command_modify_env(c, |env| {
                crate::grind_elab::lint::ext_add_entry_pub(&ext, env, mod_name)
            });
            Ok(())
        }
    }
}
