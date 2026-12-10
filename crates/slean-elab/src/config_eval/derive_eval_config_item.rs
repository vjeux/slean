//! Port of Lean v4.36.0's `src/Lean/Elab/ConfigEval/DeriveEvalConfigItem.lean` (Copyright Lean
//! FRO, LLC, Apache 2.0) on lean-obj's safe API: the runtime helpers of derived
//! `EvalConfigItem` setters (`evalBoolItem`, `addConstInfo'`).

#![forbid(unsafe_code)]

use super::basic::eval_term_or_expr_with_elab;
use lean_obj::Obj;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::config_eval::types::{ConfigItem, ConfigItemApi as _};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi as _};
use lean_types::monad::TermM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

lean_obj::import! {
    /// `addConstInfo stx n expectedType?` at `TermElabM`, as compiled `addConstInfo'` specializes it.
    fn add_const_info(m: &mut TermM<'_>, stx: Syntax, n: Name, expected: Obj) -> Result<Obj, Exception> =
        "l_Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_addConstInfo_x27_spec__0"(stx, n, expected, m..6);
}

lean_obj::global! {
    pub static EVAL_TERM_BOOL: Obj = "l_Lean_Elab_ConfigEval_EvalTerm_instBool";
    pub static EVAL_EXPR_BOOL: Obj = "l_Lean_Elab_ConfigEval_EvalExpr_instBool";
}

fn info_enabled(m: &TermM<'_>) -> bool {
    use crate::info_tree::main::InfoTreeM as _;
    use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
    m.get_info_state().enabled()
}

/// `evalBoolItem item`: the item's cached boolean (with term information), else its value
/// evaluated as a `Bool`.
pub fn eval_bool_item(m: &mut TermM<'_>, item: &ConfigItem) -> R<bool> {
    if let Some(b) = item.bool_q().get().map(|b| {
        use lean_types::BoxedApi as _;
        b.get()
    }) {
        if info_enabled(m) {
            let e = Expr::r#const(
                Name::str(
                    Name::str(Name::anonymous(), lean_obj::LString::new("Bool")),
                    lean_obj::LString::new(if b { "true" } else { "false" }),
                ),
                lean_types::List::nil(),
            );
            crate::term::term_elab_m::add_term_info_prime(
                m,
                item.value().clone(),
                e,
                lean_types::Option::none(),
                lean_types::Option::none(),
                Name::anonymous(),
                false,
                false,
            )?;
        }
        return Ok(b);
    }
    let v =
        eval_term_or_expr_with_elab(m, EVAL_TERM_BOOL.get(), EVAL_EXPR_BOOL.get(), item.value())?;
    Ok(v.unbox() == Some(1))
}

/// `addConstInfo' ref projFn`: constant information for `projFn` when info trees are on and it
/// exists.
pub fn add_const_info_prime(m: &mut TermM<'_>, r: &Syntax, proj_fn: &Name) -> R<()> {
    use lean_types::lean::core_m::StateApi as _;
    if info_enabled(m) {
        let env = m.inner().inner().with_state(|s| s.env().clone());
        if lean_calls::lean::environment::contains(env, proj_fn.clone(), true) {
            add_const_info(
                m,
                r.clone(),
                proj_fn.clone(),
                lean_types::Option::<Expr>::none().into_obj(),
            )?;
        }
    }
    Ok(())
}

/// Port entries of the derived setters' helpers.
pub mod entries {
    use super::*;

    /// `evalBoolItem`.
    pub fn eval_bool_item(m: &mut TermM<'_>, item: ConfigItem) -> R<bool> {
        super::eval_bool_item(m, &item)
    }
    /// `addConstInfo'`.
    pub fn add_const_info_prime(m: &mut TermM<'_>, r: Syntax, proj_fn: Name) -> R<()> {
        super::add_const_info_prime(m, &r, &proj_fn)
    }
}
