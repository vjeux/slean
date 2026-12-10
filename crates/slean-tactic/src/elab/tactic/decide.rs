//! `Lean.Elab.Tactic.Decide` (`Lean/Elab/Tactic/Decide.lean`): `decide` and `native_decide`
//! (`evalDecideCore` with its `doElab` path, `preprocessPropToDecide`, `elabNativeDecideCore`).
//!
//! Not ported yet (the compiled originals run): `doKernel` (an auxiliary lemma checked by the
//! kernel) and the lazy failure diagnosis (`diagnose`, `blameDecideReductionFailure`).
//! `elabDecideConfig` (`declare_config_elab elabDecideConfig Parser.Tactic.DecideConfig`) runs
//! through the shared configuration elaborator (`slean_elab::config_eval::engine`, spec 002 FR20).

use crate::calls;
use crate::elab::tactic::basic::lift_meta_tactic1;
use crate::elab::tactic::elab_term::close_main_goal_using;
use crate::meta::tactic::cleanup::cleanup_core;
use crate::meta::tactic::revert::revert;
use crate::meta::tactic::util::throw_error;
use crate::names;
use crate::runtime::TacticResult;
use crate::syntax;
use lean_calls::lean::elab::tactic::decide as decide_calls;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LeanStatic, Value};
use lean_types::List;
use lean_types::expr_data::ExprDataApi;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::init::tactics::{DecideConfig, DecideConfigApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi, ExprView};
use lean_types::lean::message::MessageData;
use lean_types::monad::{MetaFamily, MetaM, TacticM, TermM};
use lean_types::prelude::*;
use slean_core::m;
use slean_core::rt::message::indent_expr;
use slean_core::rt::views::ExprExt;
use slean_meta::basic::{MetaOps, TransparencyMode};
use slean_meta::imports::MetaResult;

static NAME_DECIDE: LeanStatic<Name> = LeanStatic::new();
static NAME_NATIVE_DECIDE: LeanStatic<Name> = LeanStatic::new();
static NAME_TRUE: LeanStatic<Name> = LeanStatic::new();
static NAME_EQ: LeanStatic<Name> = LeanStatic::new();
static NAME_BOOL: LeanStatic<Name> = LeanStatic::new();
static NAME_OF_DECIDE_EQ_TRUE: LeanStatic<Name> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_DECIDE.set(names::simple("decide"));
    NAME_NATIVE_DECIDE.set(names::simple("native_decide"));
    NAME_TRUE.set(dotted(&["Bool", "true"]));
    NAME_EQ.set(names::simple("Eq"));
    NAME_BOOL.set(names::simple("Bool"));
    NAME_OF_DECIDE_EQ_TRUE.set(names::simple("of_decide_eq_true"));
}

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

/// `{ : DecideConfig }`.
pub fn default_decide_config() -> DecideConfig {
    DecideConfig::mk(false, false, true, false)
}

/// `preprocessPropToDecide expectedType`: no metavariables, and no free variables left after
/// zeta-reduction.
pub fn preprocess_prop_to_decide(t: &mut TermM<'_>, expected: Expr) -> MetaResult<Expr> {
    let m = t.inner_mut();
    let mut e = m.instantiate_mvars(expected);
    if e.has_fvar() {
        e = lean_calls::lean::meta::transform::zeta_reduce(m, e, true, true, true)?;
    }
    if e.has_mvar() {
        let msg = m!(
            "Expected type must not contain metavariables",
            indent_expr(&e)
        );
        return throw_error(m, msg);
    }
    if e.has_fvar() {
        let hint = lean_calls::lean::message::hint_prime(m!(
            "Use the `+revert` option to automatically clean up and revert free variables"
        ));
        let msg = calls::message_append(
            m!(
                "Expected type must not contain free variables",
                indent_expr(&e)
            ),
            hint,
        );
        return throw_error(m, msg);
    }
    Ok(e)
}

fn is_const_of(e: &Expr, n: &Name) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, .. } if calls::name_beq(decl_name, n))
}

fn app_arg(e: &Expr) -> Expr {
    match e.view() {
        ExprView::App { arg, .. } => arg.clone(),
        _ => calls::default_expr(),
    }
}

/// `evalDecideCore.doElab tacticName expectedType`: `decide p` reduced to `true` by `whnf`.
fn do_elab(t: &mut TacticM<'_>, tactic_name: &Name, expected: &Expr) -> TacticResult<Expr> {
    let m = meta(t);
    let dec = lean_calls::lean::meta::app_builder::mk_decide(m, expected.clone())?;
    let inst = app_arg(&dec);
    let r =
        calls::with_at_least_transparency(m, TransparencyMode::Default, |m| m.whnf(dec.clone()))?;
    if is_const_of(&r, NAME_TRUE.get()) {
        let one = lean_types::List::cons(
            lean_types::lean::level::Level::succ(lean_types::lean::level::Level::zero()),
            List::nil(),
        );
        let eq = crate::expr_util::mk_app_n(
            Expr::r#const(NAME_EQ.get().clone(), one),
            vec![
                Expr::r#const(NAME_BOOL.get().clone(), List::nil()),
                dec.clone(),
                Expr::r#const(NAME_TRUE.get().clone(), List::nil()),
            ],
        );
        let refl = lean_calls::lean::meta::app_builder::mk_expected_prop_hint(
            lean_calls::lean::expr::REFL_BOOL_TRUE.get().clone(),
            eq,
        );
        return Ok(crate::expr_util::mk_app_n(
            Expr::r#const(NAME_OF_DECIDE_EQ_TRUE.get().clone(), List::nil()),
            vec![expected.clone(), inst, refl],
        ));
    }
    // The failure is diagnosed lazily (the compiled `diagnose`).
    let (tn, et, d2, r2) = (
        tactic_name.clone(),
        expected.clone(),
        dec.clone(),
        r.clone(),
    );
    let lazy = Closure::from_monadic_fn::<MetaFamily>(0, move |m, _| {
        decide_calls::diagnose(m, tn.clone(), et.clone(), d2.clone(), &r2)
            .map(|msg: MessageData| msg.into_obj())
            .map_err(|e: Exception| e.into_obj())
    });
    let msg = lean_calls::lean::meta::basic::of_lazy_m(
        lazy.into_obj(),
        LArray::from_vec(vec![expected.clone()]),
    );
    throw_error(m, msg)
}

/// `evalDecideCore tacticName cfg`.
pub fn eval_decide_core(
    t: &mut TacticM<'_>,
    tactic_name: &Name,
    cfg: &DecideConfig,
) -> TacticResult<()> {
    if cfg.revert() {
        // Clean up the local context, then revert what is left.
        lift_meta_tactic1(t, |m, g| {
            let g = cleanup_core(m, &g, &[], true)?;
            let decl = m.get_mvar_decl(&g)?;
            use lean_types::lean::metavar_context::MetavarDeclApi;
            let fvars: Vec<_> = lean_calls::lean::local_context::get_f_var_ids(decl.lctx())
                .iter()
                .cloned()
                .collect();
            let (_, g) = revert(m, &g, &fvars, false, true)?;
            Ok(Some(g))
        })?;
    }
    let (kernel, native) = (cfg.kernel(), cfg.native());
    let tn = tactic_name.clone();
    close_main_goal_using(
        t,
        tactic_name,
        move |t, expected, _| {
            if kernel && native {
                let msg = m!(
                    "Tactic `",
                    tn.clone(),
                    "` failed: Cannot simultaneously set both `+kernel` and `+native`"
                );
                return throw_error(meta(t), msg);
            }
            let expected = preprocess_prop_to_decide(t.inner_mut(), expected)?;
            if native {
                elab_native_decide_core(t, &tn, &expected)
            } else if kernel {
                decide_calls::do_kernel(t, tn.clone(), expected)
            } else {
                do_elab(t, &tn, &expected)
            }
        },
        true,
    )
}

/// `elabNativeDecideCore tacticName expectedType`.
pub fn elab_native_decide_core(
    t: &mut TacticM<'_>,
    tactic_name: &Name,
    expected: &Expr,
) -> TacticResult<Expr> {
    use slean_core::rt::core_m::CoreOps;
    let r#ref = meta(t).inner().ref_();
    let m = meta(t);
    let d = lean_calls::lean::meta::app_builder::mk_decide(m, expected.clone())?;
    let r = lean_calls::lean::meta::native::native_eq_true(
        m,
        tactic_name.clone(),
        d.clone(),
        &lean_types::Option::some(r#ref),
    )?;
    use lean_types::lean::meta::native::NativeEqTrueResultView;
    match r.view() {
        NativeEqTrueResultView::NotTrue => {
            let msg = m!(
                "Tactic `",
                tactic_name.clone(),
                "` evaluated that the proposition",
                indent_expr(expected),
                "\nis false"
            );
            throw_error(m, msg)
        }
        NativeEqTrueResultView::Success { prf } => {
            let s = app_arg(&d);
            Ok(crate::expr_util::mk_app_n(
                Expr::r#const(NAME_OF_DECIDE_EQ_TRUE.get().clone(), List::nil()),
                vec![expected.clone(), s, prf.clone()],
            ))
        }
        _ => unreachable!(),
    }
}

/// `elabDecideConfig cfg init logExceptions` (`declare_config_elab elabDecideConfig
/// Parser.Tactic.DecideConfig`) through the shared configuration elaborator.
pub fn elab_decide_config(
    t: &mut TacticM<'_>,
    cfg: Syntax,
    init: DecideConfig,
    log: bool,
) -> TacticResult<DecideConfig> {
    use crate::runtime::TacticOps as _;
    let log = log && t.recover();
    let s = ["Lean", "Parser", "Tactic", "DecideConfig"]
        .iter()
        .fold(Name::anonymous(), |n, p| {
            Name::str(n, lean_obj::LString::new(p))
        });
    let c = t.inner_mut().inner_mut().inner_mut();
    match slean_elab::config_eval::engine::elab_config_omitting(
        c,
        &s,
        &[],
        cfg,
        init.into_obj(),
        log,
    ) {
        Some(r) => r.map(DecideConfig::from_obj),
        None => panic!("DecideConfig: not covered by the shared configuration elaborator"),
    }
}

/// `evalDecide`: `decide` with its configuration.
pub fn eval_decide(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let cfg = elab_decide_config(t, syntax::arg(stx, 1), default_decide_config(), true)?;
    eval_decide_core(t, NAME_DECIDE.get(), &cfg)
}

/// `evalNativeDecide`: `native_decide`.
pub fn eval_native_decide(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let cfg = elab_decide_config(t, syntax::arg(stx, 1), default_decide_config(), true)?;
    let cfg = cfg.with_native(true);
    eval_decide_core(t, NAME_NATIVE_DECIDE.get(), &cfg)
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    /// `elabDecideConfig`.
    pub fn elab_decide_config(
        t: &mut TacticM<'_>,
        cfg: Syntax,
        init: DecideConfig,
        log: bool,
    ) -> TacticResult<DecideConfig> {
        crate::init_ports();
        super::elab_decide_config(t, cfg, init, log)
    }

    pub fn eval_decide(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::init_ports();
        super::eval_decide(t, stx)
    }

    pub fn eval_native_decide(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::init_ports();
        super::eval_native_decide(t, stx)
    }

    pub fn eval_decide_core(
        t: &mut TacticM<'_>,
        tactic_name: Name,
        cfg: &DecideConfig,
    ) -> TacticResult<()> {
        crate::init_ports();
        super::eval_decide_core(t, &tactic_name, cfg)
    }

    pub fn elab_native_decide_core(
        t: &mut TacticM<'_>,
        tactic_name: Name,
        expected: Expr,
    ) -> TacticResult<Expr> {
        crate::init_ports();
        super::elab_native_decide_core(t, &tactic_name, &expected)
    }
}
