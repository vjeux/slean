//! Port of Lean v4.36.0's `Lean.Elab.Tactic.Cbv` (Lean/Elab/Tactic/Cbv.lean): the `cbv` and
//! `decide_cbv` tactics (the reduction itself is Lean.Meta.Tactic.Cbv's).

use crate::elab::tactic::basic::{
    get_main_goal, lift_meta_finishing_tactic, lift_meta_tactic, with_main_context,
};
use crate::elab::tactic::location::{expand_opt_location, with_location};
use crate::runtime::TacticResult;
use crate::syntax;
use lean_obj::{LeanStatic, Obj};
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::data::options::Options;
use lean_types::lean::elab::tactic::location::LocationView;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::FVarId;
use lean_types::lean::message::MessageData;
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;
use slean_meta::basic::MetaOps;

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

lean_obj::import! {
    // `logWarningAt ref msg` at `TacticM` (this module's
    // specializations).
    #[slot]
    fn log_warning_at(m: &mut TacticM<'_>, r: &Syntax, msg: MessageData) -> core::result::Result<Obj, Exception> = "l_Lean_logWarningAt___at___00Lean_Elab_Tactic_Cbv_evalCbv_spec__3"(r, msg, m..8);
}

/// `cbvLocalDecl fvarId`: the type of the hypothesis reduced by `cbv`, in its own `SymM`
/// session.
pub fn cbv_local_decl(t: &mut TacticM<'_>, fvar_id: &FVarId) -> TacticResult<()> {
    lift_meta_tactic(t, |m, g| {
        let r = lean_calls::lean::meta::tactic::cbv::main::cbv_hyp(m, g, fvar_id.clone())?;
        Ok(match r.get() {
            None => List::nil(),
            Some(g) => List::cons(g.clone(), List::nil()),
        })
    })
}

/// `cbvTarget`: the goal's target reduced by `cbv`, in its own `SymM` session.
pub fn cbv_target(t: &mut TacticM<'_>) -> TacticResult<()> {
    lift_meta_tactic(t, |m, g| {
        let r = lean_calls::lean::meta::tactic::cbv::main::cbv_goal(m, g)?;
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
        lean_calls::lean::meta::tactic::cbv::main::WARNING.get(),
    );
    if warn {
        log_warning_at(t, stx, crate::calls::string_to_message_data(msg))?;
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
                Some(crate::meta::tactic::util::get_nondep_prop_hyps(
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
                crate::meta::tactic::util::throw_error(
                    meta(t),
                    crate::calls::string_to_message_data("`cbv` failed"),
                )
            },
        )
    })
}

/// `evalDecideCbv`: `decide_cbv`, `of_decide_eq_true` applied and the `decide` goal closed by
/// `cbv`.
pub fn eval_decide_cbv(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_of_kind(stx, K_DECIDE_CBV.get()) {
        return crate::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    with_main_context(t, |t| {
        usage_warning(
            t,
            stx,
            "The `decide_cbv` usage warning option is enabled. Disable it by setting `set_option cbv.warning false`.",
        )?;
        lift_meta_finishing_tactic(t, |m, mvar| {
            let gs = crate::meta::tactic::apply::apply_const(
                m,
                &mvar,
                N_OF_DECIDE_EQ_TRUE.get(),
                &crate::meta::tactic::apply::default_config(),
            )?;
            let gs: Vec<_> = gs.iter().cloned().collect();
            let [mvar2] = &gs[..] else {
                return crate::meta::tactic::util::throw_error(
                    m,
                    crate::calls::string_to_message_data("Could not apply `of_decide_eq_true`"),
                );
            };
            lean_calls::lean::meta::tactic::cbv::main::cbv_decide_goal(m, mvar2.clone())?;
            Ok(())
        })
    })
}

static K_DECIDE_CBV: LeanStatic<Name> = LeanStatic::new();
static N_OF_DECIDE_EQ_TRUE: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    let d = crate::elab::deriving::dotted;
    K_DECIDE_CBV.set(d(&["Lean", "Parser", "Tactic", "decide_cbv"]));
    N_OF_DECIDE_EQ_TRUE.set(d(&["of_decide_eq_true"]));
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    pub fn cbv_local_decl(t: &mut TacticM<'_>, fvar_id: FVarId) -> TacticResult<()> {
        crate::init_ports();
        super::cbv_local_decl(t, &fvar_id)
    }

    pub fn cbv_target(t: &mut TacticM<'_>) -> TacticResult<()> {
        crate::init_ports();
        super::cbv_target(t)
    }

    pub fn eval_cbv(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::init_ports();
        super::eval_cbv(t, &stx)
    }

    pub fn eval_decide_cbv(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::init_ports();
        super::eval_decide_cbv(t, &stx)
    }
}

/// `cbv.warning.get opts` (`Option.get`: the option's value in `opts`, else its default).
fn cbv_warning_get(
    opts: &Options,
    opt: &lean_types::lean::data::options::Option<lean_types::Boxed<bool>>,
) -> bool {
    use lean_types::lean::data::options::OptionApi as _;
    slean_core::rt::options::get_bool(opts, opt.name(), opt.def_value().get())
}
