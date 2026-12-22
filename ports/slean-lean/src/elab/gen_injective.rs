//! Port of Lean v4.36.0's `src/Lean/Elab/GenInjective.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): the `gen_injective_theorems%` command.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::Syntax;
use lean_types::lean::exception::Exception;
use lean_types::monad::CommandM;

/// `elabGenInjectiveTheorems stx`: the inductive type `stx[1]` names gets its constructor index
/// and its injectivity theorems (`liftTermElabM`).
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.genInjectiveTheorems",
    decl = "_private.Lean.Elab.GenInjective.0.Lean.Elab.Command.elabGenInjectiveTheorems",
    lean_src = "Lean/Elab/GenInjective.lean:15"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.GenInjective.0.Lean.Elab.Command.elabGenInjectiveTheorems",
    boxed
)]
pub fn elab_gen_injective_theorems(m: &mut CommandM<'_>, stx: &Syntax) -> Result<(), Exception> {
    let id = crate::elab::quot::arg(stx, 1);
    let x = Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
        vec![id.into_obj()],
        0,
        |m, caps, _| {
            (|| -> Result<Obj, Exception> {
                let decl =
                    crate::elab::info_tree::main::realize_global_const_no_overload_with_info(
                        m.inner_mut().inner_mut(),
                        Syntax::cast_ref(&caps[0]),
                        None,
                    )?;
                crate::meta_match::constructions::ctor_idx::exports::mk_ctor_idx(
                    m.inner_mut(),
                    decl.clone(),
                )?;
                crate::meta::injective::exports::mk_injective_theorems(m.inner_mut(), decl)?;
                Ok(Obj::boxed(0))
            })()
            .map_err(|e| e.into_obj())
        },
    );
    crate::elab::command::lift_term_elab_m(m, x.into_obj()).map(|_| ())
}
