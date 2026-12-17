//! Port of Lean v4.36.0's `Lean.Elab.Tactic.AsAuxLemma` (Lean/Elab/Tactic/AsAuxLemma.lean): the
//! `as_aux_lemma => tac` tactic, which closes the goal with an auxiliary theorem proved by `tac`.

use crate::meta::basic::MetaOps;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::{eval_tactic, get_main_goal, with_main_context};
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic::runtime::TacticResult;
use lean_obj::closure::Closure;
use lean_obj::{LeanStatic, Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::expr::Expr;
use lean_types::monad::{MetaM, TacticFamily, TacticM};
use lean_types::prelude::*;

static K_AS_AUX_LEMMA: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    K_AS_AUX_LEMMA.set(crate::tactic::elab::deriving::dotted(&[
        "Lean",
        "Parser",
        "Tactic",
        "as_aux_lemma",
    ]));
}

fn meta<'m, 'a>(t: &'m mut TacticM<'a>) -> &'m mut MetaM<'a> {
    t.inner_mut().inner_mut()
}

/// `elabAsAuxLemma`: `as_aux_lemma => s` runs `s` on the main goal, then assigns it an auxiliary
/// theorem whose value is the proof `s` built.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.as_aux_lemma",
    decl = "Lean.Elab.Tactic.elabAsAuxLemma",
    lean_src = "Lean/Elab/Tactic/AsAuxLemma.lean:17"
)]
pub fn elab_as_aux_lemma(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), K_AS_AUX_LEMMA.get()) {
        return throw_error(
            meta(t),
            calls::string_to_message_data("Invalid as_aux_lemma syntax"),
        );
    }
    let s = slean_init::core_data::init::prelude::syntax_get_arg(stx, &lean_obj::Nat::small(2));
    with_main_context(t, |t| {
        let mvar_id = get_main_goal(t)?;
        let x = Closure::from_monadic_fn_local::<TacticFamily>(0, move |t, _| {
            eval_tactic(t, s.clone())
                .map(|()| Obj::boxed(0))
                .map_err(|e| e.into_obj())
        });
        let mvars = crate::tactic::elab::tactic::basic::exports::tactic_run(
            t.inner_mut(),
            mvar_id.clone(),
            x.into_obj(),
        )?;
        if mvars.iter().next().is_some() {
            return throw_error(
                meta(t),
                calls::string_to_message_data(
                    "Cannot abstract term into auxiliary lemma because there are open goals.",
                ),
            );
        }
        let m = meta(t);
        let e = m.instantiate_mvars(Expr::mvar(mvar_id.clone()));
        let ty = crate::tactic::meta::tactic::util::get_type(m, &mvar_id)?;
        let e = crate::meta::closure::mk_aux_theorem(
            m,
            &ty,
            &e,
            false,
            lean_types::Option::none(),
            true,
        )?;
        calls::assign(m, &mvar_id, e);
        Ok(())
    })
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Tactic.elabAsAuxLemma", boxed)]
    pub fn elab_as_aux_lemma(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::elab_as_aux_lemma(t, &stx)
    }
}
