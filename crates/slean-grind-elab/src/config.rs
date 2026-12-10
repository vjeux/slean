//! Port of Lean v4.36.0's `src/Lean/Elab/Tactic/Grind/Config.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): `elabGrindConfigCore` (what `declare_term_config_elab` generates
//! around its item evaluator), the configuration elaborators `make_elab_grind_config` generates,
//! `elabConfigItems` and `withConfigItems`.
//!
//! Stay compiled: the item evaluator `declare_term_config_elab` derives and the `evalConfig`
//! closures over the derived `EvalExpr` instances (taken as `import!` paps, as the compiled code
//! builds them).
//!
//! Safe code over lean-types handles; entries from export!.

use crate::runtime::{Res, term, with_ctx};
use lean_obj::LArray;
use lean_obj::{Obj, Value};
use lean_types::init::grind::config::{
    Config, ConfigInteractive, CutsatConfig, GrobnerConfig, LinarithConfig, OrderConfig,
};
use lean_types::init::prelude::Syntax;
use lean_types::lean::elab::tactic::grind::basic::ContextApi;
use lean_types::lean::meta::tactic::grind::types::ContextApi as GrindContextApi;
use lean_types::monad::{GrindTacticM, TacticM, TermM};

slean_sym::name! {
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
        /// `elabGrindConfigCore`'s derived item evaluator over `evalConfig`.
        pub pap fn eval_config_item(eval_config: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l___private_Lean_Elab_Tactic_Grind_Config_0__Lean_Elab_Tactic_elabGrindConfigCore_evalConfigItem___lam__0___boxed" / 10;
        /// `elabGrindConfigCore`'s `onErr` (its `_lam_0`, exported from Rust: [`super::lams::on_err`]).
        pub pap fn on_err() -> lean_obj::closure::Closure =
            "l___private_Lean_Elab_Tactic_Grind_Config_0__Lean_Elab_Tactic_elabGrindConfigCore___redArg___lam__0___boxed" / 9;
    }
}

pub mod lams {
    use super::*;

    /// `elabGrindConfigCore`'s `onErr cfg cfgItem`: `defaultOnErr cfg cfgItem` with the type
    /// `Grind.Config`.
    pub fn on_err(m: &mut TermM<'_>, cfg: Obj, cfg_item: &Obj) -> Result<Obj, Obj> {
        use lean_types::ListApi as _;
        use lean_types::lean::expr::{Expr, ExprApi as _};
        let ty = Expr::r#const(GRIND_CONFIG.get().clone(), lean_types::List::nil());
        slean_elab::config_eval::basic::default_on_err(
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
    let eval = config_paps::eval_config_item(eval_config);
    let log = log_exceptions && m.ctx().err_to_sorry();
    slean_elab::config_eval::basic::set_config_prime(
        m.inner_mut().inner_mut(),
        eval.into_obj(),
        init,
        cfg,
        on_err.into_obj(),
        log,
    )
}

/// A `make_elab_grind_config` elaborator: `elabGrindConfigCore cfg { init with } evalConfig
/// (logExceptions && recover)` (`{ init with }` is `init` itself at runtime).
fn elab_config_with(
    t: &mut TacticM<'_>,
    eval_config: lean_obj::closure::Closure,
    cfg: Syntax,
    init: Obj,
    log_exceptions: bool,
) -> Res<Config> {
    use lean_types::lean::elab::tactic::basic::ContextApi as TacticContextApi;
    let log = log_exceptions && t.ctx().recover();
    elab_grind_config_core(t.inner_mut(), eval_config.into_obj(), cfg, init, log)
        .map(Config::from_obj)
}

/// `elabGrindConfig cfg init logExceptions`.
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

/// `elabConfigItems init items`: the items applied to `init`, nothing logged.
pub fn elab_config_items(m: &mut TermM<'_>, init: Config, items: LArray<Syntax>) -> Res<Config> {
    let cfg = lean_calls::init::prelude::mk_null_node(items);
    elab_grind_config_core(
        m,
        config_paps::eval_grind_config().into_obj(),
        cfg,
        init.into_obj(),
        false,
    )
    .map(Config::from_obj)
}

/// `elabGrindConfigCore cfg init evalConfig logExceptions` (private).
pub fn entry_elab_grind_config_core(
    m: &mut TermM<'_>,
    eval_config: Obj,
    cfg: Syntax,
    init: Config,
    log: bool,
) -> Res<Config> {
    elab_grind_config_core(m, eval_config, cfg, init.into_obj(), log).map(Config::from_obj)
}

/// `withConfigItems items k`: `k` with the configuration items applied to grind's configuration.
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
    let c = t.ctx().clone();
    let gctx = c.ctx().clone().with_config(config);
    let c = c.with_ctx(gctx);
    with_ctx(t, &c, k)
}

/// The export of `withConfigItems`: `k` is the Lean closure.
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
