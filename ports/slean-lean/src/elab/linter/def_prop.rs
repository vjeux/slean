//! Port of Lean v4.35.0's `src/Lean/Linter/DefProp.lean` (Copyright Lean FRO, Apache 2.0) on
//! lean-obj's safe API: the `defProp` linter's `run` (`defPropLinter._lam_0`, under the compiled
//! `withSetOptionIn`), which every command runs: a `def` whose type is a proposition.

#![forbid(unsafe_code)]

use crate::elab::linter::rt_helpers::{get_info_trees, get_linter_options, log_lint_if};
use lean_obj::{LString, Obj};
use lean_types::lean::exception::Exception;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::CommandM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

lean_obj::global! {
    /// `linter.defProp : Lean.Option Bool`.
    pub static LINTER_DEF_PROP: Obj = "l_Lean_Linter_linter_defProp";
}

fn s(text: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(text))
}

/// `defPropLinter.run`: with `linter.defProp` on and no error in the command, every definition the
/// command's info trees elaborated whose type is a proposition is linted (abbreviations aside).
pub fn run(m: &mut CommandM<'_>) -> R<()> {
    use lean_types::lean::declaration::DefinitionValApi as _;
    use lean_types::lean::declaration::{ConstantInfoView, ReducibilityHintsView};
    use lean_types::lean::elab::command::{ContextApi as _, StateApi as _};
    let lo = get_linter_options(m)?;
    if !crate::elab::linter::init::get_linter_value(
        crate::lean_globals::lean::linter::def_prop::LINTER_DEF_PROP.get(),
        &lo,
    ) {
        return Ok(());
    }
    let has_errors = m.with_state(|st| crate::data::vocab::message::has_errors(st.messages()));
    if has_errors {
        return Ok(());
    }
    let env = m.with_state(|st| st.env().clone());
    let trees = get_info_trees(m)?;
    // spec 023 FR8: read `getDeclsByBody` from the shared single-pass command summary.
    let summary = crate::elab::linter::info_summary::get_or_build(&trees);
    for ts in &summary.per_tree {
        for decl_name in &ts.decls_by_body {
            let decl_name = decl_name.clone();
            let found = crate::env::environment::find_q(env.clone(), decl_name.clone(), false);
            let Some(info) = found.get().cloned() else {
                continue;
            };
            let ConstantInfoView::DefnInfo { val } = info.view() else {
                continue;
            };
            if matches!(val.hints().view(), ReducibilityHintsView::Abbrev) {
                continue;
            }
            let ty = crate::data::vocab::declaration::ci_type(&info);
            // `liftTermElabM <| isProp info.type`
            let is_prop = crate::elab::command::lift_term_elab_m_with(m, |t| {
                crate::meta::infer_type::is_prop(t.inner_mut(), &ty)
            })?;
            if is_prop {
                let r#ref = m.ctx().r#ref().clone();
                let msg = [
                    s("Definition `"),
                    crate::data::vocab::message_format::of_const_name_port(
                        decl_name.clone(),
                        false,
                    ),
                    s("` is a proposition; use `theorem` instead of `def`"),
                ]
                .into_iter()
                .reduce(MessageData::compose)
                .unwrap();
                log_lint_if(m, LINTER_DEF_PROP.get().clone(), r#ref, msg)?;
            }
        }
    }
    Ok(())
}

/// Port entries of the `defProp` linter.
pub mod entries {
    use super::*;

    /// `defPropLinter._lam_0` (`run`'s body under `withSetOptionIn`; its syntax argument is
    /// unused).
    #[lean_obj::lean_export(
        "Lean.Linter.DefProp.defPropLinter._lam_0",
        via = "Lean.Elab.Command.CommandElabM",
        boxed
    )]
    pub fn lam_0(m: &mut CommandM<'_>, _stx: &Obj) -> Result<Obj, Exception> {
        run(m)?;
        Ok(Obj::boxed(0))
    }
}
