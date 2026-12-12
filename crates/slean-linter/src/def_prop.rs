//! Port of Lean v4.36.0's `src/Lean/Linter/DefProp.lean` (Copyright Lean FRO, Apache 2.0) on
//! lean-obj's safe API: the `defProp` linter's `run` (`defPropLinter._lam_0`, under the compiled
//! `withSetOptionIn`), which every command runs: a `def` whose type is a proposition.

#![forbid(unsafe_code)]

use crate::rt_helpers::{get_info_trees, get_linter_options, log_lint_if};
use lean_containers::persistent_array::PersistentArrayExt;
use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::elab::info_tree::types::InfoTree;
use lean_types::lean::exception::Exception;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::CommandM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

lean_obj::import! {
    /// `liftTermElabM x` at `CommandElabM`.
    fn lift_term_elab_m(m: &mut CommandM<'_>, x: Obj) -> Result<Obj, Exception> =
        "l_Lean_Elab_Command_liftTermElabM___redArg"(x, m..2);
    /// `getDeclsByBody t`.
    fn get_decls_by_body(t: InfoTree) -> lean_types::List<Name> = "l_Lean_Linter_getDeclsByBody";
}

lean_obj::global! {
    /// `linter.defProp : Lean.Option Bool`.
    pub static LINTER_DEF_PROP: Obj = "l_Lean_Linter_linter_defProp";
}

fn s(text: &str) -> MessageData {
    lean_calls::lean::message::string_to_message_data(LString::new(text))
}

/// `defPropLinter.run`: with `linter.defProp` on and no error in the command, every definition the
/// command's info trees elaborated whose type is a proposition is linted (abbreviations aside).
pub fn run(m: &mut CommandM<'_>) -> R<()> {
    use lean_types::lean::declaration::DefinitionValApi as _;
    use lean_types::lean::declaration::{ConstantInfoView, ReducibilityHintsView};
    use lean_types::lean::elab::command::{ContextApi as _, StateApi as _};
    let lo = get_linter_options(m)?;
    if !crate::init::get_linter_value(&name(&["linter", "defProp"]), true, &lo) {
        return Ok(());
    }
    let has_errors = m.with_state(|st| lean_calls::lean::message::has_errors(st.messages()));
    if has_errors {
        return Ok(());
    }
    let env = m.with_state(|st| st.env().clone());
    let trees = get_info_trees(m)?;
    let trees: Vec<InfoTree> = trees.foldl(Vec::new(), |mut v, t| {
        v.push(t.clone());
        v
    });
    for t in trees {
        let decls: Vec<Name> = get_decls_by_body(t).iter().cloned().collect();
        for decl_name in decls {
            let found = lean_calls::lean::environment::environment_find_q_(
                env.clone(),
                decl_name.clone(),
                false,
            );
            let Some(info) = found.get().cloned() else {
                continue;
            };
            let ConstantInfoView::DefnInfo { val } = info.view() else {
                continue;
            };
            if matches!(val.hints().view(), ReducibilityHintsView::Abbrev) {
                continue;
            }
            let ty = lean_calls::lean::declaration::r_type(&info);
            // `isProp type`, lifted to `TermElabM`.
            let x = lean_obj::closure::Closure::from_monadic_fn_local::<
                lean_types::monad::TermFamily,
            >(0, move |t, _| {
                slean_meta::infer_type::is_prop(t.inner_mut(), &ty)
                    .map(|b| Obj::boxed(b as usize))
                    .map_err(lean_obj::Value::into_obj)
            });
            let is_prop = lift_term_elab_m(m, x.into_obj())?;
            if is_prop.unbox().unwrap_or(0) != 0 {
                let r#ref = m.ctx().r#ref().clone();
                let msg = [
                    s("Definition `"),
                    lean_calls::lean::message::of_const_name(decl_name.clone(), false),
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
    pub fn lam_0(m: &mut CommandM<'_>, _stx: &Obj) -> Result<Obj, Exception> {
        run(m)?;
        Ok(Obj::boxed(0))
    }
}
