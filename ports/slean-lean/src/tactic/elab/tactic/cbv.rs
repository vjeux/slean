//! Port of Lean v4.36.0's `Lean.Elab.Tactic.Cbv` (Lean/Elab/Tactic/Cbv.lean): the `cbv` and
//! `decide_cbv` tactics (the reduction itself is Lean.Meta.Tactic.Cbv's).

use crate::meta::basic::MetaOps;
use crate::tactic::elab::tactic::basic::{
    get_main_goal, lift_meta_finishing_tactic, lift_meta_tactic, with_main_context,
};
use crate::tactic::elab::tactic::location::{expand_opt_location, with_location};
use crate::tactic::runtime::TacticResult;
use crate::tactic::syntax;
use lean_obj::LeanStatic;
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::data::options::Options;
use lean_types::lean::elab::tactic::location::LocationView;
use lean_types::lean::expr::FVarId;
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

/// `cbvLocalDecl fvarId`: the type of the hypothesis reduced by `cbv`, in its own `SymM`
/// session.
pub fn cbv_local_decl(t: &mut TacticM<'_>, fvar_id: &FVarId) -> TacticResult<()> {
    lift_meta_tactic(t, |m, g| {
        let r =
            crate::tactic_meta::meta::tactic::cbv::main::exports::cbv_hyp(m, g, fvar_id.clone())?;
        Ok(match r.get() {
            None => List::nil(),
            Some(g) => List::cons(g.clone(), List::nil()),
        })
    })
}

/// `cbvTarget`: the goal's target reduced by `cbv`, in its own `SymM` session.
pub fn cbv_target(t: &mut TacticM<'_>) -> TacticResult<()> {
    lift_meta_tactic(t, |m, g| {
        let r = crate::tactic_meta::meta::tactic::cbv::main::exports::cbv_goal(m, g)?;
        Ok(match r.get() {
            None => List::nil(),
            Some(g) => List::cons(g.clone(), List::nil()),
        })
    })
}

/// The usage warning `cbv.warning` enables, at `stx`.
fn usage_warning(t: &mut TacticM<'_>, stx: &Syntax, msg: &str) -> TacticResult<()> {
    let warn = cbv_warning_get(
        meta(t).options(),
        crate::lean_globals::lean::meta::tactic::cbv::main::WARNING.get(),
    );
    if warn {
        crate::core::rt::log::log_warning_at(
            t,
            stx,
            crate::tactic::calls::string_to_message_data(msg),
        )?;
    }
    Ok(())
}

/// `evalCbv`: `cbv` (at a location).
pub fn eval_cbv(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    with_main_context(t, |t| {
        usage_warning(
            t,
            stx,
            "The `cbv` usage warning option is enabled. Disable it by setting `set_option cbv.warning false`.",
        )?;
        let loc = expand_opt_location(&syntax::arg(stx, 1));
        let wildcard_hyps: Option<Vec<FVarId>> = match loc.view() {
            LocationView::Wildcard => {
                let g = get_main_goal(t)?;
                Some(crate::tactic::meta::tactic::util::get_nondep_prop_hyps(
                    meta(t),
                    &g,
                )?)
            }
            _ => None,
        };
        with_location(
            t,
            &loc,
            |t, fvar_id| {
                if let Some(hyps) = &wildcard_hyps {
                    if !hyps.contains(&fvar_id) {
                        return Ok(());
                    }
                }
                cbv_local_decl(t, &fvar_id)
            },
            cbv_target,
            |t, _| {
                crate::tactic::meta::tactic::util::throw_error(
                    meta(t),
                    crate::tactic::calls::string_to_message_data("`cbv` failed"),
                )
            },
        )
    })
}

/// `evalDecideCbv`: `decide_cbv`, `of_decide_eq_true` applied and the `decide` goal closed by
/// `cbv`.
pub fn eval_decide_cbv(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_of_kind(stx, K_DECIDE_CBV.get()) {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    with_main_context(t, |t| {
        usage_warning(
            t,
            stx,
            "The `decide_cbv` usage warning option is enabled. Disable it by setting `set_option cbv.warning false`.",
        )?;
        lift_meta_finishing_tactic(t, |m, mvar| {
            let gs = crate::tactic::meta::tactic::apply::apply_const(
                m,
                &mvar,
                N_OF_DECIDE_EQ_TRUE.get(),
                &crate::tactic::meta::tactic::apply::default_config(),
            )?;
            let gs: Vec<_> = gs.iter().cloned().collect();
            let [mvar2] = &gs[..] else {
                return crate::tactic::meta::tactic::util::throw_error(
                    m,
                    crate::tactic::calls::string_to_message_data(
                        "Could not apply `of_decide_eq_true`",
                    ),
                );
            };
            crate::tactic_meta::meta::tactic::cbv::main::exports::cbv_decide_goal(
                m,
                mvar2.clone(),
            )?;
            Ok(())
        })
    })
}

static K_DECIDE_CBV: LeanStatic<Name> = LeanStatic::new();
static N_OF_DECIDE_EQ_TRUE: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    let d = crate::tactic::elab::deriving::dotted;
    K_DECIDE_CBV.set(d(&["Lean", "Parser", "Tactic", "decide_cbv"]));
    N_OF_DECIDE_EQ_TRUE.set(d(&["of_decide_eq_true"]));
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Tactic.Cbv.cbvLocalDecl", boxed)]
    pub fn cbv_local_decl(t: &mut TacticM<'_>, fvar_id: FVarId) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::cbv_local_decl(t, &fvar_id)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Cbv.cbvTarget", boxed)]
    pub fn cbv_target(t: &mut TacticM<'_>) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::cbv_target(t)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.cbv",
        decl = "Lean.Elab.Tactic.Cbv.evalCbv",
        lean_src = "Lean/Elab/Tactic/Cbv.lean:33"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Cbv.evalCbv", boxed)]
    pub fn eval_cbv(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_cbv(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.decide_cbv",
        decl = "Lean.Elab.Tactic.Cbv.evalDecideCbv",
        lean_src = "Lean/Elab/Tactic/Cbv.lean:48"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Cbv.evalDecideCbv", boxed)]
    pub fn eval_decide_cbv(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_decide_cbv(t, &stx)
    }
}

/// `cbv.warning.get opts` (`Option.get`: the option's value in `opts`, else its default).
fn cbv_warning_get(
    opts: &Options,
    opt: &lean_types::lean::data::options::Option<lean_types::Boxed<bool>>,
) -> bool {
    use lean_types::lean::data::options::OptionApi as _;
    crate::core::rt::options::get_bool(opts, opt.name(), opt.def_value().get())
}
