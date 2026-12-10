//! Port of Lean v4.36.0's `Lean.Elab.Tactic.Classical` (Lean/Elab/Tactic/Classical.lean): the
//! `classical` tactic.
//!
//! `classical` itself is monad-generic: the module's compiled `TacticM` specialization runs
//! (with `withSaveInfoContext` and `withNarrowedArgTacticReuse`'s).

use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::prelude::Syntax;
use lean_types::lean::exception::Exception;
use lean_types::monad::{TacticFamily, TacticM};

use lean_calls::lean::elab::tactic::classical as orig;

type Res<T> = Result<T, Exception>;

/// `evalClassical stx`: `classical <| withSaveInfoContext <| Term.withNarrowedArgTacticReuse
/// (argIdx := 1) evalTactic stx`.
pub fn eval_classical(t: &mut TacticM<'_>, stx: &Syntax) -> Res<()> {
    let stx = stx.clone();
    let inner = Closure::from_monadic_fn::<TacticFamily>(0, move |t, _| {
        let stx = stx.clone();
        let reuse = Closure::from_monadic_fn::<TacticFamily>(0, move |t, _| {
            let eval = Closure::from_monadic_fn::<TacticFamily>(1, |t, args| {
                lean_calls::lean::elab::tactic::basic::eval_tactic(
                    t,
                    Syntax::from_obj(args[0].clone()),
                )
                .map_err(Value::into_obj)
            });
            orig::with_narrowed_arg_tactic_reuse_at_eval_classical(
                t,
                Nat::small(1),
                eval.into_obj(),
                stx.clone(),
            )
            .map_err(Value::into_obj)
        });
        orig::with_save_info_context_at_eval_classical(t, reuse.into_obj()).map_err(Value::into_obj)
    });
    let _: Obj = orig::classical_at_eval_classical(t, inner.into_obj())?;
    Ok(())
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    pub fn eval_classical(t: &mut TacticM<'_>, stx: Syntax) -> Res<()> {
        super::eval_classical(t, &stx)
    }
}
