//! Port of Lean v4.37.0's `src/Lean/Elab/Tactic/Grind/Config.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): `elabGrindConfigCore` (what `declare_term_config_elab` generates
//! around its item evaluator), `elabDeprecatedSplits`, the configuration elaborators
//! `make_elab_grind_config` generates, `elabConfigItems` and `withConfigItems`.
//!
//! The item evaluator `declare_term_config_elab` derives is config_item.rs's (slean-elab's
//! config_eval engine); the `evalConfig` closures are taken as `import!` paps of the symbols the
//! compiled code builds them from (exported from Rust by grind_config_eval.rs).
//!
//! Safe code over lean-types handles; entries from export!.

use crate::tactic_meta::grind_elab::runtime::{Res, term, with_ctx};
use lean_obj::LArray;
use lean_obj::{Obj, Value};
use lean_types::init::grind::config::{
    Config, ConfigInteractive, CutsatConfig, GrobnerConfig, LinarithConfig, OrderConfig,
};
use lean_types::init::prelude::Syntax;
use lean_types::lean::elab::tactic::grind::basic::ContextApi;
use lean_types::lean::meta::tactic::grind::types::ContextApi as GrindContextApi;
use lean_types::monad::{GrindTacticM, TacticM, TermM};

crate::name! {
    GRIND_CONFIG = "Lean.Grind.Config",
}

mod config_paps {
    lean_obj::import! {
        /// `fun c => evalExprWithElab c` at `Grind.Config` (`elabGrindConfig`, `elabConfigItems`).
        pub pap fn eval_grind_config() -> lean_obj::closure::Closure =
            "l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_Tactic_elabGrindConfig_spec__0___boxed" / 8;
        /// `elabGrindConfigInteractive`'s `evalConfig`.
        pub pap fn eval_grind_config_interactive() -> lean_obj::closure::Closure =
            "l_Lean_Elab_Tactic_elabGrindConfigInteractive___redArg___lam__0___boxed" / 8;
        /// `elabCutsatConfig`'s `evalConfig`.
        pub pap fn eval_cutsat_config() -> lean_obj::closure::Closure =
            "l_Lean_Elab_Tactic_elabCutsatConfig___redArg___lam__0___boxed" / 8;
        /// `elabLinarithConfig`'s `evalConfig`.
        pub pap fn eval_linarith_config() -> lean_obj::closure::Closure =
            "l_Lean_Elab_Tactic_elabLinarithConfig___redArg___lam__0___boxed" / 8;
        /// `elabOrderConfig`'s `evalConfig`.
        pub pap fn eval_order_config() -> lean_obj::closure::Closure =
            "l_Lean_Elab_Tactic_elabOrderConfig___redArg___lam__0___boxed" / 8;
        /// `elabGrobnerConfig`'s `evalConfig`.
        pub pap fn eval_grobner_config() -> lean_obj::closure::Closure =
            "l_Lean_Elab_Tactic_elabGrobnerConfig___redArg___lam__0___boxed" / 8;
        /// `elabGrindConfigCore`'s `onErr` (its `_lam_0`, exported from Rust: [`super::lams::on_err`]).
        pub pap fn on_err() -> lean_obj::closure::Closure =
            "l___private_Lean_Elab_Tactic_Grind_Config_0__Lean_Elab_Tactic_elabGrindConfigCore___redArg___lam__0___boxed" / 9;
    }
}

pub mod lams {
    use super::*;

    /// `elabGrindConfigCore`'s `onErr cfg cfgItem`: `defaultOnErr cfg cfgItem` with the type
    /// `Grind.Config`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Grind.Config.0.Lean.Elab.Tactic.elabGrindConfigCore._redArg._lam_0",
        via = "Lean.Elab.Term.TermElabM",
        boxed
    )]
    pub fn on_err(m: &mut TermM<'_>, cfg: Obj, cfg_item: &Obj) -> Result<Obj, Obj> {
        use lean_types::ListApi as _;
        use lean_types::lean::expr::{Expr, ExprApi as _};
        let ty = Expr::r#const(GRIND_CONFIG.get().clone(), lean_types::List::nil());
        crate::elab::config_eval::basic::default_on_err(
            m,
            cfg,
            Syntax::cast_ref(cfg_item),
            Some(&ty),
        )
        .map_err(|e| e.into_obj())
    }
}

/// `elabGrindConfigCore cfg init evalConfig logExceptions` (private, `declare_term_config_elab`):
/// `cfg`'s items applied to `init` by the derived item evaluator over `evalConfig`, errors logged
/// when `logExceptions` and the term context turns errors into `sorry`.
fn elab_grind_config_core(
    m: &mut TermM<'_>,
    eval_config: Obj,
    cfg: Syntax,
    init: Obj,
    log_exceptions: bool,
) -> Res<Obj> {
    use lean_types::lean::elab::term::term_elab_m::ContextApi as TermContextApi;
    let on_err = config_paps::on_err();
    let eval = crate::tactic_meta::grind_elab::config_item::eval_config_item(eval_config);
    let log = log_exceptions && m.ctx().err_to_sorry();
    crate::elab::config_eval::basic::set_config_prime(
        m.inner_mut().inner_mut(),
        eval.into_obj(),
        init,
        cfg,
        on_err.into_obj(),
        log,
    )
}

/// `elabDeprecatedSplits stx init config` (private): `config`, warned about (`linter.deprecated`)
/// when it changes `init`'s deprecated `splits`, with `splits := 0` read as `branches := 0`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Config.0.Lean.Elab.Tactic.elabDeprecatedSplits",
    boxed
)]
pub fn elab_deprecated_splits(
    c: &mut lean_types::monad::CoreM<'_>,
    stx: Syntax,
    init: Config,
    config: Config,
) -> Res<Config> {
    use lean_types::init::grind::config::ConfigApi;
    if config.splits() == init.splits() {
        return Ok(config);
    }
    crate::core::rt::log::log_lint_if(
        c,
        crate::lean_globals::lean::linter::deprecated::DEPRECATED.get(),
        &stx,
        crate::core::rt::message::of_text("`splits` has been deprecated, use `branches` instead"),
    )?;
    if config.splits().is_zero() {
        return Ok(config.with_branches(lean_obj::Nat::small(0)));
    }
    Ok(config)
}

/// A `make_elab_grind_config` elaborator: `let init : Grind.Config := { init with }` (`init`
/// itself at runtime), `elabGrindConfigCore cfg init evalConfig (logExceptions && recover)`, then
/// `elabDeprecatedSplits cfg init`.
fn elab_config_with(
    t: &mut TacticM<'_>,
    eval_config: lean_obj::closure::Closure,
    cfg: Syntax,
    init: Obj,
    log_exceptions: bool,
) -> Res<Config> {
    use lean_types::lean::elab::tactic::basic::ContextApi as TacticContextApi;
    let init = Config::from_obj(init);
    let log = log_exceptions && t.ctx().recover();
    let config = elab_grind_config_core(
        t.inner_mut(),
        eval_config.into_obj(),
        cfg.clone(),
        init.clone().into_obj(),
        log,
    )
    .map(Config::from_obj)?;
    elab_deprecated_splits(t.inner_mut().inner_mut().inner_mut(), cfg, init, config)
}

/// `elabGrindConfig cfg init logExceptions`.
#[lean_obj::lean_export("Lean.Elab.Tactic.elabGrindConfig", boxed, red_arg(x0, x1, x2, x3 borrowed, x5 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn elab_grind_config(t: &mut TacticM<'_>, cfg: Syntax, init: Config, log: bool) -> Res<Config> {
    elab_config_with(
        t,
        config_paps::eval_grind_config(),
        cfg,
        init.into_obj(),
        log,
    )
}

/// `elabGrindConfigInteractive cfg init logExceptions`.
#[lean_obj::lean_export("Lean.Elab.Tactic.elabGrindConfigInteractive", boxed, red_arg(x0, x1, x2, x3 borrowed, x5 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn elab_grind_config_interactive(
    t: &mut TacticM<'_>,
    cfg: Syntax,
    init: ConfigInteractive,
    log: bool,
) -> Res<Config> {
    elab_config_with(
        t,
        config_paps::eval_grind_config_interactive(),
        cfg,
        init.into_obj(),
        log,
    )
}

/// `elabCutsatConfig cfg init logExceptions`.
#[lean_obj::lean_export("Lean.Elab.Tactic.elabCutsatConfig", boxed, red_arg(x0, x1, x2, x3 borrowed, x5 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn elab_cutsat_config(
    t: &mut TacticM<'_>,
    cfg: Syntax,
    init: CutsatConfig,
    log: bool,
) -> Res<Config> {
    elab_config_with(
        t,
        config_paps::eval_cutsat_config(),
        cfg,
        init.into_obj(),
        log,
    )
}

/// `elabLinarithConfig cfg init logExceptions`.
#[lean_obj::lean_export("Lean.Elab.Tactic.elabLinarithConfig", boxed, red_arg(x0, x1, x2, x3 borrowed, x5 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn elab_linarith_config(
    t: &mut TacticM<'_>,
    cfg: Syntax,
    init: LinarithConfig,
    log: bool,
) -> Res<Config> {
    elab_config_with(
        t,
        config_paps::eval_linarith_config(),
        cfg,
        init.into_obj(),
        log,
    )
}

/// `elabOrderConfig cfg init logExceptions`.
#[lean_obj::lean_export("Lean.Elab.Tactic.elabOrderConfig", boxed, red_arg(x0, x1, x2, x3 borrowed, x5 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn elab_order_config(
    t: &mut TacticM<'_>,
    cfg: Syntax,
    init: OrderConfig,
    log: bool,
) -> Res<Config> {
    elab_config_with(
        t,
        config_paps::eval_order_config(),
        cfg,
        init.into_obj(),
        log,
    )
}

/// `elabGrobnerConfig cfg init logExceptions`.
#[lean_obj::lean_export("Lean.Elab.Tactic.elabGrobnerConfig", boxed, red_arg(x0, x1, x2, x3 borrowed, x5 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn elab_grobner_config(
    t: &mut TacticM<'_>,
    cfg: Syntax,
    init: GrobnerConfig,
    log: bool,
) -> Res<Config> {
    elab_config_with(
        t,
        config_paps::eval_grobner_config(),
        cfg,
        init.into_obj(),
        log,
    )
}

/// `elabConfigItems init items`: the items applied to `init`, nothing logged, then
/// `elabDeprecatedSplits`.
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.elabConfigItems", boxed, red_arg(x0, x1, x2 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn elab_config_items(m: &mut TermM<'_>, init: Config, items: LArray<Syntax>) -> Res<Config> {
    let cfg = slean_init::core_data::init::prelude::mk_null_node(items);
    let config = elab_grind_config_core(
        m,
        config_paps::eval_grind_config().into_obj(),
        cfg.clone(),
        init.clone().into_obj(),
        false,
    )
    .map(Config::from_obj)?;
    elab_deprecated_splits(m.inner_mut().inner_mut(), cfg, init, config)
}

/// `elabGrindConfigCore cfg init evalConfig logExceptions` (private).
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.Config.0.Lean.Elab.Tactic.elabGrindConfigCore", boxed, red_arg(x0, x1, x2, x3, x4 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_elab_grind_config_core(
    m: &mut TermM<'_>,
    eval_config: Obj,
    cfg: Syntax,
    init: Config,
    log: bool,
) -> Res<Config> {
    elab_grind_config_core(m, eval_config, cfg, init.into_obj(), log).map(Config::from_obj)
}

/// `withConfigItems items k`: `k` with the configuration items applied to grind's configuration,
/// and the solvers that configuration enables (`Solvers.activeIds`).
pub fn with_config_items<R>(
    t: &mut GrindTacticM<'_>,
    items: LArray<Syntax>,
    k: impl FnOnce(&mut GrindTacticM<'_>) -> Res<R>,
) -> Res<R> {
    if items.len() == 0 {
        return k(t);
    }
    let config = t.ctx().ctx().config().clone();
    let config = elab_config_items(term(t), config, items)?;
    let active_solvers = crate::tactic_meta::helpers::lift_io_core(
        crate::tactic_meta::grind_elab::runtime::core(t),
        crate::grind::types_solvers::solvers_active_ids(&config),
    )?;
    let c = t.ctx().clone();
    let gctx = c
        .ctx()
        .clone()
        .with_config(config)
        .with_active_solvers(active_solvers);
    let c = c.with_ctx(gctx);
    with_ctx(t, &c, k)
}

/// The export of `withConfigItems`: `k` is the Lean closure.
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.withConfigItems", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_with_config_items(
    t: &mut GrindTacticM<'_>,
    items: LArray<Syntax>,
    k: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    let k = lean_obj::closure::Closure::from_obj(k);
    with_config_items(t, items, |t| {
        k.call(t, vec![])
            .map_err(lean_types::lean::exception::Exception::from_obj)
    })
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_expr_const_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Expr_const___override";
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
        pap fn p_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_instevalexprconfig_evalexpr_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Grind_Config_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___boxed" / 6;
        pap fn p_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_instevalexprconfiginteractive_evalexpr_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Grind_Config_0__Lean_Elab_Tactic_instEvalExprConfigInteractive_evalExpr___boxed" / 6;
        pap fn p_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_instevalexprcutsatconfig_evalexpr_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Grind_Config_0__Lean_Elab_Tactic_instEvalExprCutsatConfig_evalExpr___boxed" / 6;
        pap fn p_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_instevalexprgrobnerconfig_evalexpr_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Grind_Config_0__Lean_Elab_Tactic_instEvalExprGrobnerConfig_evalExpr___boxed" / 6;
        pap fn p_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_instevalexprlinarithconfig_evalexpr_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Grind_Config_0__Lean_Elab_Tactic_instEvalExprLinarithConfig_evalExpr___boxed" / 6;
        pap fn p_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_instevalexprnoopconfig_evalexpr_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Grind_Config_0__Lean_Elab_Tactic_instEvalExprNoopConfig_evalExpr___boxed" / 6;
        pap fn p_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_instevalexprorderconfig_evalexpr_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Grind_Config_0__Lean_Elab_Tactic_instEvalExprOrderConfig_evalExpr___boxed" / 6;
    }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_elabgrindconfigcore_evalconfigitem_lam_0_closed_0 "_private.Lean.Elab.Tactic.Grind.Config.0.Lean.Elab.Tactic.elabGrindConfigCore.evalConfigItem._lam_0._closed_0" = {
        s("Lean")
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_elabgrindconfigcore_evalconfigitem_lam_0_closed_1 "_private.Lean.Elab.Tactic.Grind.Config.0.Lean.Elab.Tactic.elabGrindConfigCore.evalConfigItem._lam_0._closed_1" = {
        s("Grind")
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.Config.0.Lean.Elab.Tactic.instEvalExprConfig", module = "Lean.Elab.Tactic.Grind.Config")] pub c_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_instevalexprconfig "_private.Lean.Elab.Tactic.Grind.Config.0.Lean.Elab.Tactic.instEvalExprConfig" = {
        let v1980_x_1 = boxed(0);
        let v1978_x_1 = s("Config");
        let v1978_x_2 = c_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_elabgrindconfigcore_evalconfigitem_lam_0_closed_1();
        let v1978_x_3 = c_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_elabgrindconfigcore_evalconfigitem_lam_0_closed_0();
        let v1980_x_2 = f_l_lean_name_mkstr3(v1978_x_3.clone(), v1978_x_2.clone(), v1978_x_1.clone());
        let v1981_x_1 = f_l_lean_expr_const_override(v1980_x_2.clone(), v1980_x_1.clone());
        let v1982_x_1 = ctor(1, [v1981_x_1.clone()], 0).finish();
        let v1982_x_2 = obj(p_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_instevalexprconfig_evalexpr_boxed_0());
        ctor(0, [v1982_x_2.clone(), v1982_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.Config.0.Lean.Elab.Tactic.instEvalExprConfigInteractive", module = "Lean.Elab.Tactic.Grind.Config")] pub c_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_instevalexprconfiginteractive "_private.Lean.Elab.Tactic.Grind.Config.0.Lean.Elab.Tactic.instEvalExprConfigInteractive" = {
        let v1984_x_1 = boxed(0);
        let v1988_x_1 = s("ConfigInteractive");
        let v1988_x_2 = c_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_elabgrindconfigcore_evalconfigitem_lam_0_closed_1();
        let v1988_x_3 = c_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_elabgrindconfigcore_evalconfigitem_lam_0_closed_0();
        let v1984_x_2 = f_l_lean_name_mkstr3(v1988_x_3.clone(), v1988_x_2.clone(), v1988_x_1.clone());
        let v1985_x_1 = f_l_lean_expr_const_override(v1984_x_2.clone(), v1984_x_1.clone());
        let v1986_x_1 = ctor(1, [v1985_x_1.clone()], 0).finish();
        let v1986_x_2 = obj(p_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_instevalexprconfiginteractive_evalexpr_boxed_0());
        ctor(0, [v1986_x_2.clone(), v1986_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.Config.0.Lean.Elab.Tactic.instEvalExprCutsatConfig", module = "Lean.Elab.Tactic.Grind.Config")] pub c_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_instevalexprcutsatconfig "_private.Lean.Elab.Tactic.Grind.Config.0.Lean.Elab.Tactic.instEvalExprCutsatConfig" = {
        let v1990_x_1 = boxed(0);
        let v1994_x_1 = s("CutsatConfig");
        let v1994_x_2 = c_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_elabgrindconfigcore_evalconfigitem_lam_0_closed_1();
        let v1994_x_3 = c_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_elabgrindconfigcore_evalconfigitem_lam_0_closed_0();
        let v1990_x_2 = f_l_lean_name_mkstr3(v1994_x_3.clone(), v1994_x_2.clone(), v1994_x_1.clone());
        let v1991_x_1 = f_l_lean_expr_const_override(v1990_x_2.clone(), v1990_x_1.clone());
        let v1992_x_1 = ctor(1, [v1991_x_1.clone()], 0).finish();
        let v1992_x_2 = obj(p_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_instevalexprcutsatconfig_evalexpr_boxed_0());
        ctor(0, [v1992_x_2.clone(), v1992_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.Config.0.Lean.Elab.Tactic.instEvalExprGrobnerConfig", module = "Lean.Elab.Tactic.Grind.Config")] pub c_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_instevalexprgrobnerconfig "_private.Lean.Elab.Tactic.Grind.Config.0.Lean.Elab.Tactic.instEvalExprGrobnerConfig" = {
        let v1996_x_1 = boxed(0);
        let v2000_x_1 = s("GrobnerConfig");
        let v2000_x_2 = c_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_elabgrindconfigcore_evalconfigitem_lam_0_closed_1();
        let v2000_x_3 = c_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_elabgrindconfigcore_evalconfigitem_lam_0_closed_0();
        let v1996_x_2 = f_l_lean_name_mkstr3(v2000_x_3.clone(), v2000_x_2.clone(), v2000_x_1.clone());
        let v1997_x_1 = f_l_lean_expr_const_override(v1996_x_2.clone(), v1996_x_1.clone());
        let v1998_x_1 = ctor(1, [v1997_x_1.clone()], 0).finish();
        let v1998_x_2 = obj(p_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_instevalexprgrobnerconfig_evalexpr_boxed_0());
        ctor(0, [v1998_x_2.clone(), v1998_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.Config.0.Lean.Elab.Tactic.instEvalExprLinarithConfig", module = "Lean.Elab.Tactic.Grind.Config")] pub c_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_instevalexprlinarithconfig "_private.Lean.Elab.Tactic.Grind.Config.0.Lean.Elab.Tactic.instEvalExprLinarithConfig" = {
        let v2002_x_1 = boxed(0);
        let v2006_x_1 = s("LinarithConfig");
        let v2006_x_2 = c_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_elabgrindconfigcore_evalconfigitem_lam_0_closed_1();
        let v2006_x_3 = c_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_elabgrindconfigcore_evalconfigitem_lam_0_closed_0();
        let v2002_x_2 = f_l_lean_name_mkstr3(v2006_x_3.clone(), v2006_x_2.clone(), v2006_x_1.clone());
        let v2003_x_1 = f_l_lean_expr_const_override(v2002_x_2.clone(), v2002_x_1.clone());
        let v2004_x_1 = ctor(1, [v2003_x_1.clone()], 0).finish();
        let v2004_x_2 = obj(p_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_instevalexprlinarithconfig_evalexpr_boxed_0());
        ctor(0, [v2004_x_2.clone(), v2004_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.Config.0.Lean.Elab.Tactic.instEvalExprNoopConfig", module = "Lean.Elab.Tactic.Grind.Config")] pub c_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_instevalexprnoopconfig "_private.Lean.Elab.Tactic.Grind.Config.0.Lean.Elab.Tactic.instEvalExprNoopConfig" = {
        let v2008_x_1 = boxed(0);
        let v2012_x_1 = s("NoopConfig");
        let v2012_x_2 = c_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_elabgrindconfigcore_evalconfigitem_lam_0_closed_1();
        let v2012_x_3 = c_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_elabgrindconfigcore_evalconfigitem_lam_0_closed_0();
        let v2008_x_2 = f_l_lean_name_mkstr3(v2012_x_3.clone(), v2012_x_2.clone(), v2012_x_1.clone());
        let v2009_x_1 = f_l_lean_expr_const_override(v2008_x_2.clone(), v2008_x_1.clone());
        let v2010_x_1 = ctor(1, [v2009_x_1.clone()], 0).finish();
        let v2010_x_2 = obj(p_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_instevalexprnoopconfig_evalexpr_boxed_0());
        ctor(0, [v2010_x_2.clone(), v2010_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.Config.0.Lean.Elab.Tactic.instEvalExprOrderConfig", module = "Lean.Elab.Tactic.Grind.Config")] pub c_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_instevalexprorderconfig "_private.Lean.Elab.Tactic.Grind.Config.0.Lean.Elab.Tactic.instEvalExprOrderConfig" = {
        let v2014_x_1 = boxed(0);
        let v2018_x_1 = s("OrderConfig");
        let v2018_x_2 = c_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_elabgrindconfigcore_evalconfigitem_lam_0_closed_1();
        let v2018_x_3 = c_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_elabgrindconfigcore_evalconfigitem_lam_0_closed_0();
        let v2014_x_2 = f_l_lean_name_mkstr3(v2018_x_3.clone(), v2018_x_2.clone(), v2018_x_1.clone());
        let v2015_x_1 = f_l_lean_expr_const_override(v2014_x_2.clone(), v2014_x_1.clone());
        let v2016_x_1 = ctor(1, [v2015_x_1.clone()], 0).finish();
        let v2016_x_2 = obj(p_l_private_lean_elab_tactic_grind_config_0_lean_elab_tactic_instevalexprorderconfig_evalexpr_boxed_0());
        ctor(0, [v2016_x_2.clone(), v2016_x_1.clone()], 0).finish()
    } }
}
