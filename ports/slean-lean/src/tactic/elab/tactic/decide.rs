//! `Lean.Elab.Tactic.Decide` (`Lean/Elab/Tactic/Decide.lean`): `decide` and `native_decide`
//! (`evalDecideCore` with its `doElab` path, `preprocessPropToDecide`, `elabNativeDecideCore`).
//!
//! `doKernel` (an auxiliary lemma checked by the kernel) and the lazy failure diagnosis
//! (`diagnose`, `blameDecideReductionFailure`) included.
//! `elabDecideConfig` (`declare_config_elab elabDecideConfig Parser.Tactic.DecideConfig`) runs
//! through the shared configuration elaborator (`crate::elab::config_eval::engine`, spec 002 FR20).

use crate::core::rt::message::indent_expr;
use crate::core::rt::views::ExprExt;
use crate::m;
use crate::meta::basic::{MetaOps, TransparencyMode};
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::lift_meta_tactic1;
use crate::tactic::elab::tactic::elab_term::close_main_goal_using;
use crate::tactic::meta::tactic::cleanup::cleanup_core;
use crate::tactic::meta::tactic::revert::revert;
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic::names;
use crate::tactic::runtime::TacticResult;
use crate::tactic::syntax;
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
        e = crate::meta::transform::exports::zeta_reduce(m, e, true, true, true)?;
    }
    if e.has_mvar() {
        let msg = m!(
            "Expected type must not contain metavariables",
            indent_expr(&e)
        );
        return throw_error(m, msg);
    }
    if e.has_fvar() {
        let hint = crate::data::vocab::message::message_hint_prime(m!(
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
    let dec = crate::meta::app_builder::exports::mk_decide(m, expected.clone())?;
    let inst = app_arg(&dec);
    let r =
        calls::with_at_least_transparency(m, TransparencyMode::Default, |m| m.whnf(dec.clone()))?;
    if is_const_of(&r, NAME_TRUE.get()) {
        let one = lean_types::List::cons(
            lean_types::lean::level::Level::succ(lean_types::lean::level::Level::zero()),
            List::nil(),
        );
        let eq = crate::tactic::expr_util::mk_app_n(
            Expr::r#const(NAME_EQ.get().clone(), one),
            vec![
                Expr::r#const(NAME_BOOL.get().clone(), List::nil()),
                dec.clone(),
                Expr::r#const(NAME_TRUE.get().clone(), List::nil()),
            ],
        );
        let refl = crate::meta::app_builder::exports::mk_expected_prop_hint_e(
            crate::lean_globals::lean::expr::REFL_BOOL_TRUE
                .get()
                .clone(),
            eq,
        );
        return Ok(crate::tactic::expr_util::mk_app_n(
            Expr::r#const(NAME_OF_DECIDE_EQ_TRUE.get().clone(), List::nil()),
            vec![expected.clone(), inst, refl],
        ));
    }
    // The failure is diagnosed lazily, so that `decide` costs nothing more when it succeeds.
    // The message is reported later, possibly on another thread: its captures are Lean values.
    let caps = vec![
        tactic_name.clone().into_obj(),
        expected.clone().into_obj(),
        dec.clone().into_obj(),
        r.clone().into_obj(),
    ];
    let lazy = Closure::from_monadic_fn_with::<MetaFamily>(caps, 0, |m, caps, _| {
        let tn = Name::cast_ref(&caps[0]);
        let (et, d2, r2) = (
            Expr::cast_ref(&caps[1]),
            Expr::cast_ref(&caps[2]),
            Expr::cast_ref(&caps[3]),
        );
        diagnose(m, tn, et, d2, r2)
            .map(|msg: MessageData| msg.into_obj())
            .map_err(|e: Exception| e.into_obj())
    });
    let msg = crate::meta::basic_misc::exports::message_data_of_lazy_m(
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
            let fvars: Vec<_> = crate::data::vocab::local_context::get_fvar_ids(decl.lctx())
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
                do_kernel(t, &tn, &expected)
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
    use crate::core::rt::core_m::CoreOps;
    let r#ref = meta(t).inner().ref_();
    let m = meta(t);
    let d = crate::meta::app_builder::exports::mk_decide(m, expected.clone())?;
    let r = crate::meta::native::exports::native_eq_true(
        m,
        tactic_name.clone(),
        d.clone(),
        lean_types::Option::some(r#ref),
        false,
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
            Ok(crate::tactic::expr_util::mk_app_n(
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
    use crate::tactic::runtime::TacticOps as _;
    let log = log && t.recover();
    let c = t.inner_mut().inner_mut().inner_mut();
    crate::elab::config_eval::engine::elab_config(
        c,
        &<DecideConfig as lean_types::derive_config::LeanConfigTy>::TY,
        &crate::elab::config_eval::engine::View::default(),
        cfg,
        init.into_obj(),
        log,
    )
    .map(DecideConfig::from_obj)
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

    /// `blameDecideReductionFailure expr` (private).
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Decide.0.Lean.Elab.Tactic.blameDecideReductionFailure", owned_slots = [2], boxed)]
    pub fn blame_decide_reduction_failure(m: &mut MetaM<'_>, expr: Expr) -> MetaResult<Expr> {
        crate::tactic::init_ports();
        super::blame_decide_reduction_failure(m, expr)
    }

    /// `evalDecideCore.diagnose tacticName expectedType s r` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Decide.0.Lean.Elab.Tactic.evalDecideCore.diagnose",
        boxed
    )]
    pub fn diagnose(
        m: &mut MetaM<'_>,
        tactic_name: Name,
        expected: Expr,
        s: Expr,
        r: &Expr,
    ) -> MetaResult<MessageData> {
        crate::tactic::init_ports();
        super::diagnose(m, &tactic_name, &expected, &s, r)
    }

    /// `evalDecideCore.doKernel tacticName expectedType` (private).
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Decide.0.Lean.Elab.Tactic.evalDecideCore.doKernel", boxed, red_arg(x0, x1, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn do_kernel(t: &mut TacticM<'_>, tactic_name: Name, expected: Expr) -> TacticResult<Expr> {
        crate::tactic::init_ports();
        super::do_kernel(t, &tactic_name, &expected)
    }

    /// `elabDecideConfig`.
    #[lean_obj::lean_export("Lean.Elab.Tactic.elabDecideConfig", boxed, red_arg(x0, x1, x2, x3 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn elab_decide_config(
        t: &mut TacticM<'_>,
        cfg: Syntax,
        init: DecideConfig,
        log: bool,
    ) -> TacticResult<DecideConfig> {
        crate::tactic::init_ports();
        super::elab_decide_config(t, cfg, init, log)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.decide",
        decl = "Lean.Elab.Tactic.evalDecide",
        lean_src = "Lean/Elab/Tactic/Decide.lean:373",
        range = "373:44-397:74",
        selection = "373:48-373:58"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalDecide", boxed)]
    pub fn eval_decide(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_decide(t, stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.nativeDecide",
        decl = "Lean.Elab.Tactic.evalNativeDecide",
        lean_src = "Lean/Elab/Tactic/Decide.lean:410",
        range = "410:50-417:160",
        selection = "410:54-410:70"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalNativeDecide", boxed)]
    pub fn eval_native_decide(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_native_decide(t, stx)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.evalDecideCore", boxed)]
    pub fn eval_decide_core(
        t: &mut TacticM<'_>,
        tactic_name: Name,
        cfg: &DecideConfig,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_decide_core(t, &tactic_name, cfg)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.elabNativeDecideCore", boxed)]
    pub fn elab_native_decide_core(
        t: &mut TacticM<'_>,
        tactic_name: Name,
        expected: Expr,
    ) -> TacticResult<Expr> {
        crate::tactic::init_ports();
        super::elab_native_decide_core(t, &tactic_name, &expected)
    }
}

fn dname(s: &str) -> Name {
    crate::data::data::options::name(s)
}

fn is_app_of(e: &Expr, n: &str) -> bool {
    e.get_app_fn()
        .const_name()
        .is_some_and(|c| calls::name_beq(c, &dname(n)))
}

fn app_fn(e: &Expr) -> Expr {
    match e.view() {
        ExprView::App { r#fn, .. } => r#fn.clone(),
        _ => calls::default_expr(),
    }
}

fn is_bool_value(e: &Expr) -> bool {
    is_const_of(e, &dname("Bool.true")) || is_const_of(e, &dname("Bool.false"))
}

/// `blameDecideReductionFailure expr` (private): the Bool or `Decidable` expression, in whnf, that
/// keeps `expr` from reducing (a recursor's major premise, `Decidable.intro`'s proposition,
/// `decide`'s instance, or a matcher's stuck discriminant).
fn blame_decide_reduction_failure(m: &mut MetaM<'_>, expr: Expr) -> MetaResult<Expr> {
    m.with_inc_rec_depth(|m| {
        let expr = m.whnf(expr)?;
        let num_args = expr.get_app_num_args();
        if num_args >= 4 && (is_app_of(&expr, "Bool.rec") || is_app_of(&expr, "Decidable.rec")) {
            let arg = expr.get_app_args()[3].clone();
            return blame_decide_reduction_failure(m, arg);
        }
        if is_app_of(&expr, "Decidable.intro") && num_args == 3 {
            return blame_decide_reduction_failure(m, app_arg(&app_fn(&expr)));
        }
        if let ExprView::Proj {
            type_name,
            idx,
            r#struct,
        } = expr.view()
        {
            if calls::name_beq(type_name, &dname("Decidable")) && idx.is_zero() {
                return blame_decide_reduction_failure(m, r#struct.clone());
            }
        }
        if let Some(c) = expr.get_app_fn().const_name() {
            let env = crate::core::rt::core_m::CoreOps::env(m.inner());
            if let Some(info) = crate::meta::imports::get_matcher_info_q(&env, c) {
                use lean_types::lean::meta::r#match::matcher_info::MatcherInfoApi as _;
                let (num_params, num_discrs) = (small(info.num_params()), small(info.num_discrs()));
                let arity = num_params + 1 + num_discrs + info.alt_infos().len();
                if arity <= num_args {
                    let args = expr.get_app_args();
                    for i in 0..num_discrs {
                        let e1 = match args.get(num_params + 1 + i) {
                            Some(e) => e.clone(),
                            None => {
                                calls::lean_panic("index out of bounds");
                                calls::default_expr()
                            }
                        };
                        let ty = m.infer_type(e1.clone())?;
                        let ty = m.whnf(ty)?;
                        if is_const_of(&ty, &dname("Bool")) {
                            let e2 = m.whnf(e1)?;
                            if !is_bool_value(&e2) {
                                return blame_decide_reduction_failure(m, e2);
                            }
                        } else if is_app_of(&ty, "Decidable") {
                            let e2 = m.whnf(Expr::proj(
                                dname("Decidable"),
                                lean_obj::Nat::small(0),
                                e1,
                            ))?;
                            if !is_bool_value(&e2) {
                                return blame_decide_reduction_failure(m, e2);
                            }
                        }
                    }
                }
            }
        }
        Ok(expr)
    })
}

fn small(n: &lean_obj::Nat) -> usize {
    n.to_small().unwrap_or(usize::MAX)
}

/// `evalDecideCore.diagnose tacticName expectedType s r` (private): why `decide`'s instance `s`
/// reduced to `r` rather than `true`: `false`, or where reduction got stuck (re-reduced with
/// `diagnostics` on to name the unfolded `Decidable` instances), with a hint for `▸` and
/// `Classical.choice`.
fn diagnose(
    m: &mut MetaM<'_>,
    tactic_name: &Name,
    expected: &Expr,
    s: &Expr,
    r: &Expr,
) -> MetaResult<MessageData> {
    use calls::of_const_name;
    if is_const_of(r, &dname("Bool.false")) {
        return Ok(m!(
            "Tactic `",
            tactic_name.clone(),
            "` proved that the proposition",
            indent_expr(expected),
            "\nis false"
        ));
    }
    let (reason, unfolded_insts) = calls::without_modifying_state(m, |m| {
        crate::tactic::elab::tactic::basic::with_options_meta(
            m,
            |opts| crate::data::data::options::set_bool(opts, dname("diagnostics"), true),
            |m| {
                crate::meta::basic_state::modify_diag(m, |_| {
                    crate::lean_globals::lean::meta::basic::INST_INHABITED_DIAGNOSTICS_DEFAULT
                        .get()
                        .clone()
                });
                let reason =
                    calls::with_at_least_transparency(m, TransparencyMode::Default, |m| {
                        blame_decide_reduction_failure(m, s.clone())
                    })?;
                let mut unfolded: Vec<Name> = {
                    use lean_obj::Value as _;
                    use lean_types::lean::meta::basic::{DiagnosticsApi as _, StateApi as _};
                    use slean_rt::containers::phash_map::PersistentHashMapExt as _;
                    let counter = m.with_state(|st| st.diag().unfold_counter().clone());
                    lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
                        Name,
                        lean_obj::Nat,
                    >::cast_ref(&counter)
                    .foldl(Vec::new(), |mut cs, n, _| {
                        cs.push(n.clone());
                        cs
                    })
                };
                unfolded.sort_by(|a, b| {
                    if crate::data::data::name::lt(a, b) {
                        std::cmp::Ordering::Less
                    } else if crate::data::data::name::lt(b, a) {
                        std::cmp::Ordering::Greater
                    } else {
                        std::cmp::Ordering::Equal
                    }
                });
                let mut insts = Vec::new();
                for n in unfolded {
                    let e = crate::tactic::meta::tactic::util::mk_const_with_level_params(m, &n)?;
                    let ty = m.infer_type(e.clone())?;
                    let class = crate::meta::basic_misc::exports::is_class_q(m, ty)?;
                    if class
                        .get()
                        .is_some_and(|c| calls::name_beq(c, &dname("Decidable")))
                    {
                        insts.push(m!(
                            "`",
                            crate::pp::pretty_printer::entries5::of_const(e),
                            "`"
                        ));
                    }
                }
                Ok((reason, insts))
            },
        )
    })?;
    let stuck = if unfolded_insts.is_empty() {
        m!("Reduction got stuck at", indent_expr(&reason))
    } else {
        let instances = if unfolded_insts.len() == 1 {
            "instance"
        } else {
            "instances"
        };
        m!(
            "After unfolding the ",
            instances,
            " ",
            crate::data::vocab::message::message_and_list(List::from_vec(unfolded_insts)),
            ", reduction got stuck at",
            indent_expr(&reason)
        )
    };
    let hint = if is_app_of(&reason, "Eq.rec") {
        crate::data::vocab::message::message_hint_prime(m!(
            "Reduction got stuck on `▸` (",
            of_const_name(&dname("Eq.rec")),
            "), which suggests that one of the `",
            of_const_name(&dname("Decidable")),
            "` instances is defined using tactics such as `rw` or `simp`. To avoid tactics, make use of functions such as `",
            of_const_name(&dname("inferInstanceAs")),
            "` or `",
            of_const_name(&dname("decidable_of_decidable_of_iff")),
            "` to alter a proposition."
        ))
    } else if is_app_of(&reason, "Classical.choice") {
        crate::data::vocab::message::message_hint_prime(m!(
            "Reduction got stuck on `",
            of_const_name(&dname("Classical.choice")),
            "`, which indicates that a `",
            of_const_name(&dname("Decidable")),
            "` instance is defined using classical reasoning, proving an instance exists rather than giving a concrete construction. The `",
            tactic_name.clone(),
            "` tactic works by evaluating a decision procedure via reduction, and it cannot make progress with such instances. This can occur due to the `open scoped Classical` command, which enables the instance `",
            of_const_name(&dname("Classical.propDecidable")),
            "`."
        ))
    } else {
        crate::lean_globals::lean::message::NIL.get().clone()
    };
    Ok(m!(
        "Tactic `",
        tactic_name.clone(),
        "` failed to reduce",
        indent_expr(&crate::data::vocab::expr3::set_pp_explicit(s.clone(), true)),
        "\nto `",
        of_const_name(&dname("Bool.true")),
        "` or `",
        of_const_name(&dname("Bool.false")),
        "`.\n\n",
        stuck,
        hint
    ))
}

/// `evalDecideCore.doKernel tacticName expectedType` (private): `decide`'s proof handed to the
/// kernel as an auxiliary lemma (`mkAuxLemma`, which caches it), over the level parameters of
/// `expectedType` in the ambient order. On failure, a lazy diagnosis: the kernel's error when the
/// elaborator reduces the instance, else `diagnose`'s, else the kernel's again.
fn do_kernel(t: &mut TacticM<'_>, tactic_name: &Name, expected: &Expr) -> TacticResult<Expr> {
    use crate::tactic::runtime::TacticOps as _;
    use lean_types::lean::level::Level;
    let pf = crate::meta::app_builder::mk_decide_proof(meta(t), expected.clone())?;
    let s = app_arg(&app_fn(&pf));
    let levels_in_type = {
        use lean_types::lean::util::collect_level_params::StateApi as _;
        let st = crate::data::util::collect_level_params::collect_level_params(
            crate::lean_globals::lean::util::collect_level_params::INST_INHABITED_STATE
                .get()
                .default()
                .clone(),
            expected.clone(),
        );
        st.params().clone()
    };
    let level_names: Vec<Name> = crate::elab::term::term_elab_m::get_level_names(t.inner_mut())?
        .iter()
        .cloned()
        .collect();
    let lemma_levels: Vec<Name> = level_names
        .into_iter()
        .rev()
        .filter(|l| levels_in_type.iter().any(|p| calls::name_beq(p, l)))
        .collect();
    let (levels, ty, value) = (lemma_levels.clone(), expected.clone(), pf.clone());
    let r = t.try_catch_restore(
        move |t| {
            crate::tactic::elab::tactic::basic::with_options(
                t,
                |opts| crate::data::data::options::set_bool(opts, dname("Elab.async"), false),
                |t| {
                    crate::tactic_meta::meta::tactic::aux_lemma::exports::mk_aux_lemma(
                        meta(t),
                        List::from_vec(levels),
                        ty,
                        value,
                        lean_types::Option::none(),
                        true,
                        false,
                        false,
                        false,
                    )
                },
            )
            .map(Ok)
        },
        |_, ex| Ok(Err(ex)),
    )?;
    let ex = match r {
        Ok(lemma_name) => {
            let us = List::from_vec(lemma_levels.into_iter().map(Level::param).collect());
            return Ok(Expr::r#const(lemma_name, us));
        }
        Err(ex) => ex,
    };
    // The message is reported later, possibly on another thread: its captures are Lean values.
    let caps = vec![
        tactic_name.clone().into_obj(),
        expected.clone().into_obj(),
        s.clone().into_obj(),
        ex.clone().into_obj(),
    ];
    let lazy = Closure::from_monadic_fn_with::<MetaFamily>(caps, 0, |m, caps, _| {
        let (tn, et, s, ex) = (
            Name::cast_ref(&caps[0]).clone(),
            Expr::cast_ref(&caps[1]).clone(),
            Expr::cast_ref(&caps[2]).clone(),
            Exception::cast_ref(&caps[3]).clone(),
        );
        lean_obj::except::try_catch_runtime(
            m,
            |m| {
                let dec = crate::tactic::expr_util::mk_app_n(
                    Expr::r#const(dname("Decidable.decide"), List::nil()),
                    vec![et.clone(), s.clone()],
                );
                let r = calls::with_at_least_transparency(m, TransparencyMode::Default, |m| {
                    m.whnf(dec.clone())
                })?;
                if is_const_of(&r, NAME_TRUE.get()) {
                    return Ok(m!(
                        "Tactic `",
                        tn.clone(),
                        "` failed. The elaborator is able to reduce the `",
                        calls::of_const_name(&dname("Decidable")),
                        "` instance, but the kernel fails with:\n",
                        crate::core::rt::message::indent_d(calls::exception_to_message_data(&ex))
                    ));
                }
                diagnose(m, &tn, &et, &dec, &r)
            },
            |_, _| Ok(calls::exception_to_message_data(&ex)),
        )
        .map(|msg: MessageData| msg.into_obj())
        .map_err(|e: Exception| e.into_obj())
    });
    let msg = crate::meta::basic_misc::exports::message_data_of_lazy_m(
        lazy.into_obj(),
        LArray::from_vec(vec![expected.clone()]),
    );
    throw_error(meta(t), msg)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_expr_const_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Expr_const___override";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        pap fn p_l_private_lean_elab_tactic_decide_0_lean_elab_tactic_instevalexprdecideconfig_evalexpr_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Decide_0__Lean_Elab_Tactic_instEvalExprDecideConfig_evalExpr___boxed" / 6;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Decide.0.Lean.Elab.Tactic.instEvalExprDecideConfig", module = "Lean.Elab.Tactic.Decide")] pub c_l_private_lean_elab_tactic_decide_0_lean_elab_tactic_instevalexprdecideconfig "_private.Lean.Elab.Tactic.Decide.0.Lean.Elab.Tactic.instEvalExprDecideConfig" = {
        let v1945_x_1 = boxed(0);
        let v1952_x_1 = s("DecideConfig");
        let v1952_x_2 = s("Tactic");
        let v1952_x_3 = s("Parser");
        let v1952_x_4 = s("Lean");
        let v1945_x_2 = f_l_lean_name_mkstr4(v1952_x_4.clone(), v1952_x_3.clone(), v1952_x_2.clone(), v1952_x_1.clone());
        let v1946_x_1 = f_l_lean_expr_const_override(v1945_x_2.clone(), v1945_x_1.clone());
        let v1947_x_1 = ctor(1, [v1946_x_1.clone()], 0).finish();
        let v1947_x_2 = obj(p_l_private_lean_elab_tactic_decide_0_lean_elab_tactic_instevalexprdecideconfig_evalexpr_boxed_0());
        ctor(0, [v1947_x_2.clone(), v1947_x_1.clone()], 0).finish()
    } }
}

/// The `evalConfigItem` constants (`def_eval_config_item`, private) of this file's `declare_config_elab`s: the `EvalConfigItem` their bodies use, as compiled code reads it (spec 035 FR10).
pub mod eval_config_items {
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Decide.0.Lean.Elab.Tactic.elabDecideConfig.evalConfigItem", module = "Lean.Elab.Tactic.Decide")] pub c_l_decide_evalconfigitem "_private.Lean.Elab.Tactic.Decide.0.Lean.Elab.Tactic.elabDecideConfig.evalConfigItem" = {
        crate::elab::config_eval::engine::eval_config_item(&<lean_types::init::tactics::DecideConfig as lean_types::derive_config::LeanConfigTy>::TY, &crate::elab::config_eval::engine::View::default())
    } }
}
