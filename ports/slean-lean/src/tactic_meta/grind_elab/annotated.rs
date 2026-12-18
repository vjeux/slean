//! Port of Lean v4.37.0's `src/Lean/Elab/Tactic/Grind/Annotated.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): the `grind_annotated` command and the
//! `isGrindAnnotatedModule` query.
//!
//! Stays Lean's: the extension's registration.
//!
//! Safe code over lean-types handles; entries from export!.

use lean_obj::Nat;
use lean_types::init::prelude::Name;
use lean_types::init::prelude::NameApi as _;
use lean_types::lean::environment::LeanEnvironment;

/// `isGrindAnnotatedModule env modIdx`: the module was marked `grind_annotated`.
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.isGrindAnnotatedModule", boxed)]
pub fn is_grind_annotated_module(env: LeanEnvironment, mod_idx: &Nat) -> bool {
    let state = crate::tactic_meta::grind_elab::lint::ext_get_state(
        &crate::lean_globals::lean::elab::tactic::grind::annotated::GRIND_ANNOTATED_EXT
            .get()
            .clone(),
        env.clone(),
    );
    // `env.header.moduleNames[modIdx.toNat]!` (the default name when out of range)
    let header = crate::env::environment::header(&env);
    let module_name = mod_idx
        .to_small()
        .map(|i| {
            lean_types::lean::environment::EnvironmentHeaderApi::module_names(&header)
                .get(i)
                .cloned()
                .unwrap_or_else(lean_types::init::prelude::Name::anonymous)
        })
        .unwrap_or_else(Name::anonymous);
    crate::tactic_meta::grind_elab::lint::name_set_contains(&state, &module_name)
}

crate::name! {
    K_GRIND_ANNOTATED = "Lean.Parser.Command.grindAnnotated",
}

/// `elabGrindAnnotated`: `grind_annotated "YYYY-MM-DD"`, the current module marked as annotated
/// (the date validated as a plain date).
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.grindAnnotated",
    decl = "_private.Lean.Elab.Tactic.Grind.Annotated.0.Lean.Elab.Tactic.Grind.elabGrindAnnotated",
    lean_src = "Lean/Elab/Tactic/Grind/Annotated.lean:33"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Annotated.0.Lean.Elab.Tactic.Grind.elabGrindAnnotated",
    boxed
)]
pub fn elab_grind_annotated(
    c: &mut lean_types::monad::CommandM<'_>,
    stx: lean_types::init::prelude::Syntax,
) -> crate::tactic_meta::grind_elab::runtime::Res<()> {
    let stx = &stx;
    use lean_types::init::prelude::ExceptView;
    if !crate::tactic_meta::grind_elab::runtime::stx_is_of_kind(stx, K_GRIND_ANNOTATED.get()) {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let date_stx = crate::tactic::syntax::arg(stx, 1);
    let date_value = slean_init::core_data::init::meta::defs::tsyntax_get_string(
        &lean_types::init::prelude::TSyntax::from_obj(date_stx.into_obj()),
    );
    match slean_init::system::lean_std::time::format::plain_date_parse(date_value).view() {
        ExceptView::Error { a0: err } => {
            let msg = crate::m!(
                "Invalid date format: ",
                crate::tactic::calls::string_to_message_data(err.as_str()),
                "\nExpected format: YYYY-MM-DD (e.g., \"2025-01-15\")"
            );
            crate::elab::syntax::throw_error_cmd(c, msg)
        }
        _ => {
            let mod_name = crate::elab::command::get_main_module(c)?;
            let ext =
                crate::lean_globals::lean::elab::tactic::grind::annotated::GRIND_ANNOTATED_EXT
                    .get()
                    .clone();
            crate::tactic_meta::grind_elab::register_sym_simp::command_modify_env(c, |env| {
                crate::tactic_meta::grind_elab::lint::ext_add_entry_pub(&ext, env, mod_name)
            });
            Ok(())
        }
    }
}
