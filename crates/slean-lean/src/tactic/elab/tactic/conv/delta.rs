//! `Lean.Elab.Tactic.Conv.Delta` (`Lean/Elab/Tactic/Conv/Delta.lean`): `delta` in `conv` mode.

use crate::meta::basic::MetaOps;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::with_main_context;
use crate::tactic::elab::tactic::conv::basic::{change_lhs, get_lhs};
use crate::tactic::runtime::TacticResult;
use crate::tactic::syntax;
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::monad::TacticM;
use lean_types::prelude::*;

/// `evalDelta`: `delta c₁ ... cₙ` on the left-hand side.
pub fn eval_delta(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    with_main_context(t, |t| {
        let mut decl_names = Vec::new();
        for id in syntax::args(&syntax::arg(stx, 1)).iter() {
            let n = crate::elab::info_tree::main::realize_global_const_no_overload_with_info_entry(
                t.inner_mut().inner_mut().inner_mut(),
                id.clone(),
                lean_types::Option::none(),
            )?;
            decl_names.push(n);
        }
        let lhs = get_lhs(t)?;
        let lhs = t.inner_mut().inner_mut().instantiate_mvars(lhs);
        let names = lean_obj::LArray::from_vec(decl_names);
        let p = Closure::from_fn_with(vec![names.into_obj()], 1, |c, mut args| {
            let n = Name::from_obj(args.pop().expect("one argument"));
            let names = lean_obj::LArray::<Name>::cast_ref(&c[0]);
            Obj::boxed(names.iter().any(|x| calls::name_beq(x, &n)) as usize)
        });
        let lhs_new = crate::tactic::meta::tactic::delta::exports::delta_expand(
            t.inner_mut().inner_mut().inner_mut(),
            lhs,
            p.into_obj(),
            false,
        )?;
        change_lhs(t, lhs_new)
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.Conv.delta",
        decl = "Lean.Elab.Tactic.Conv.evalDelta",
        lean_src = "Lean/Elab/Tactic/Conv/Delta.lean:13",
        range = "13:48-16:18",
        selection = "13:52-13:61"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalDelta", boxed)]
    pub fn eval_delta(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_delta(t, stx)
    }
}
