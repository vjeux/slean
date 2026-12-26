//! `Lean.Elab.Tactic.SolveByElim` (`Lean/Elab/Tactic/SolveByElim.lean`): the `solve_by_elim`,
//! `apply_assumption` and `apply_rules` tactics.

use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::{get_main_goal, lift_meta_tactic, replace_main_goal};
use crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax;
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic::names;
use crate::tactic::runtime::TacticOps;
use crate::tactic::runtime::TacticResult;
use crate::tactic::syntax;
use lean_obj::{LArray, LeanStatic, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::expr::MVarId;
use lean_types::lean::meta::tactic::backtrack::BacktrackConfigApi;
use lean_types::lean::meta::tactic::solve_by_elim::{
    ApplyRulesConfig, ApplyRulesConfigApi, SolveByElimConfig, SolveByElimConfigApi,
};
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;

static KIND_ARGS: LeanStatic<Name> = LeanStatic::new();
static KIND_ARG: LeanStatic<Name> = LeanStatic::new();
static KIND_STAR: LeanStatic<Name> = LeanStatic::new();
static KIND_ERASE: LeanStatic<Name> = LeanStatic::new();
static KIND_USING: LeanStatic<Name> = LeanStatic::new();
static KIND_SOLVE_BY_ELIM: LeanStatic<Name> = LeanStatic::new();
static KIND_APPLY_ASSUMPTION: LeanStatic<Name> = LeanStatic::new();
static KIND_APPLY_RULES: LeanStatic<Name> = LeanStatic::new();

names! {
    KIND_OPT_CONFIG = "Lean.Parser.Tactic.optConfig";
}

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    KIND_ARGS.set(dotted(&["Lean", "Parser", "Tactic", "SolveByElim", "args"]));
    KIND_ARG.set(dotted(&["Lean", "Parser", "Tactic", "SolveByElim", "arg"]));
    KIND_STAR.set(dotted(&["Lean", "Parser", "Tactic", "SolveByElim", "star"]));
    KIND_ERASE.set(dotted(&[
        "Lean",
        "Parser",
        "Tactic",
        "SolveByElim",
        "erase",
    ]));
    KIND_USING.set(dotted(&[
        "Lean",
        "Parser",
        "Tactic",
        "SolveByElim",
        "using_",
    ]));
    KIND_SOLVE_BY_ELIM.set(dotted(&["Lean", "Parser", "Tactic", "solveByElim"]));
    KIND_APPLY_ASSUMPTION.set(dotted(&["Lean", "Parser", "Tactic", "applyAssumption"]));
    KIND_APPLY_RULES.set(dotted(&["Lean", "Parser", "Tactic", "applyRules"]));
}

/// `parseArgs s`: whether `*` occurs, the added terms and the removed ones.
pub fn parse_args(s: Option<&Syntax>) -> (bool, Vec<Syntax>, Vec<Syntax>) {
    let args: Vec<Syntax> = match s {
        Some(s) if syntax::is_of_kind(s, KIND_ARGS.get()) => syntax::sep_args(&syntax::arg(s, 1)),
        _ => Vec::new(),
    };
    let mut star = false;
    let (mut add, mut remove) = (Vec::new(), Vec::new());
    for a in &args {
        // `arg := star <|> erase <|> term`.
        let inner = syntax::arg(a, 0);
        let k = syntax::kind(&inner);
        if !syntax::is_of_kind(a, KIND_ARG.get()) {
            // `panic!`, whose default is `none`: the same as `*`.
            crate::data::panic::panic_with_pos(
                lean_types::Option::<Syntax>::none(),
                "Lean.Elab.Tactic.SolveByElim",
                "Lean.Elab.Tactic.SolveByElim.parseArgs",
                58,
                11,
                "Unreachable parse of solve_by_elim arguments.",
            );
            star = true;
        } else if k == *KIND_STAR.get() {
            star = true;
        } else if k == *KIND_ERASE.get() {
            remove.push(syntax::arg(&inner, 1));
        } else {
            add.push(inner);
        }
    }
    (star, add, remove)
}

/// `parseUsing s`: the identifiers of `using …`.
pub fn parse_using(s: Option<&Syntax>) -> Vec<Syntax> {
    match s {
        Some(s) if syntax::is_of_kind(s, KIND_USING.get()) => syntax::sep_args(&syntax::arg(s, 1)),
        _ => Vec::new(),
    }
}

/// `processSyntax cfg only star add remove use goals`.
#[allow(clippy::too_many_arguments)]
pub fn process_syntax(
    m: &mut MetaM<'_>,
    cfg: SolveByElimConfig,
    only: bool,
    star: bool,
    add: Vec<Syntax>,
    remove: Vec<Syntax>,
    use_: Vec<Syntax>,
    goals: List<MVarId>,
) -> MetaResult<List<MVarId>> {
    if !remove.is_empty() && goals.iter().count() > 1 {
        let msg = calls::string_to_message_data(
            "Removing local hypotheses is not supported when operating on multiple goals.",
        );
        return throw_error(m, msg);
    }
    let to_tsyntax = |v: Vec<Syntax>| -> Vec<lean_types::init::prelude::TSyntax> {
        v.into_iter()
            .map(|s| lean_types::init::prelude::TSyntax::from_obj(s.into_obj()))
            .collect()
    };
    let set = crate::tactic::meta::tactic::solve_by_elim::exports::mk_assumption_set(
        m,
        only,
        star,
        List::from_vec(to_tsyntax(add)),
        List::from_vec(to_tsyntax(remove)),
        LArray::from_vec(to_tsyntax(use_)),
    )?;
    let lemmas = set.fst().clone();
    let ctx = set.snd().clone();
    crate::tactic::meta::tactic::solve_by_elim::solve_by_elim(m, cfg, lemmas, ctx, goals)
}

/// `$cfg:optConfig $[only%$o]? $[$t:args]? $[$use:using_]?`, the pattern the three tactics end
/// with, from the argument `i` on: the configuration, whether `only` is there, `parseArgs t` and
/// `parseUsing use`; `None` when it fails.
#[allow(clippy::type_complexity)]
fn match_rest(
    stx: &Syntax,
    i: usize,
) -> Option<(Syntax, bool, (bool, Vec<Syntax>, Vec<Syntax>), Vec<Syntax>)> {
    let cfg = syntax::arg(stx, i);
    let only = syntax::match_optional(&syntax::arg(stx, i + 1), 1)?;
    let args = syntax::match_optional_kind(&syntax::arg(stx, i + 2), KIND_ARGS.get())?;
    let using = syntax::match_optional_kind(&syntax::arg(stx, i + 3), KIND_USING.get())?;
    let (args, using) = (parse_args(args.as_ref()), parse_using(using.as_ref()));
    syntax::is_of_kind(&cfg, KIND_OPT_CONFIG.get()).then(|| (cfg, only.is_some(), args, using))
}

/// A `declare_config_elab elab struct where omit proc, suspend, discharge` elaborator
/// (`Lean/Elab/Tactic/SolveByElim.lean`) through the shared configuration elaborator
/// (`crate::elab::config_eval::engine`, spec 002 FR20): `setConfig'` with `logExceptions && recover`.
fn config_elab(
    t: &mut TacticM<'_>,
    ty: &'static lean_types::derive_config::ConfigTy,
    cfg: Syntax,
    init: Obj,
    log: bool,
) -> TacticResult<Obj> {
    let log = log && t.recover();
    let c = t.inner_mut().inner_mut().inner_mut();
    crate::elab::config_eval::engine::elab_config(c, ty, &view(), cfg, init, log)
}

/// The elaborators' `where omit proc, suspend, discharge`.
fn view() -> crate::elab::config_eval::engine::View {
    crate::elab::config_eval::engine::View {
        omit: vec![name!("proc"), name!("suspend"), name!("discharge")],
        handlers: Vec::new(),
    }
}

/// `elabConfig cfg init logExceptions` (`declare_config_elab elabConfig SolveByElimConfig`).
pub fn elab_config(
    t: &mut TacticM<'_>,
    cfg: Syntax,
    init: SolveByElimConfig,
    log: bool,
) -> TacticResult<SolveByElimConfig> {
    config_elab(
        t,
        &<SolveByElimConfig as lean_types::derive_config::LeanConfigTy>::TY,
        cfg,
        init.into_obj(),
        log,
    )
    .map(SolveByElimConfig::from_obj)
}

/// `elabApplyRulesConfig cfg init logExceptions` (`declare_config_elab elabApplyRulesConfig
/// ApplyRulesConfig`).
pub fn elab_apply_rules_config(
    t: &mut TacticM<'_>,
    cfg: Syntax,
    init: ApplyRulesConfig,
    log: bool,
) -> TacticResult<ApplyRulesConfig> {
    config_elab(
        t,
        &<ApplyRulesConfig as lean_types::derive_config::LeanConfigTy>::TY,
        cfg,
        init.into_obj(),
        log,
    )
    .map(ApplyRulesConfig::from_obj)
}

/// `evalApplyAssumption`.
pub fn eval_apply_assumption(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let (true, Some((cfg, only, (star, add, remove), use_))) = (
        syntax::is_of_kind(stx, KIND_APPLY_ASSUMPTION.get()),
        match_rest(stx, 1),
    ) else {
        return throw_unsupported_syntax();
    };
    let cfg: SolveByElimConfig = crate::tactic::elab::tactic::solve_by_elim::exports::elab_config(
        t,
        cfg,
        crate::tactic::meta::tactic::solve_by_elim::default_config(),
        true,
    )?;
    // `{ cfg with backtracking := false, maxDepth := 1 }`.
    let arc = cfg.to_apply_rules_config().clone();
    let bt = arc
        .to_backtrack_config()
        .clone()
        .with_max_depth(lean_obj::Nat::from_u64(1));
    let cfg = cfg
        .with_backtracking(false)
        .with_to_apply_rules_config(arc.with_to_backtrack_config(bt));
    let g = get_main_goal(t)?;
    let gs = process_syntax(
        t.inner_mut().inner_mut(),
        cfg,
        only,
        star,
        add,
        remove,
        use_,
        List::cons(g, List::nil()),
    )?;
    replace_main_goal(t, &gs)
}

/// `evalApplyRules`.
pub fn eval_apply_rules(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let (true, Some((cfg, only, (star, add, remove), use_))) = (
        syntax::is_of_kind(stx, KIND_APPLY_RULES.get()),
        match_rest(stx, 1),
    ) else {
        return throw_unsupported_syntax();
    };
    let arc: ApplyRulesConfig =
        crate::tactic::elab::tactic::solve_by_elim::exports::elab_apply_rules_config(
            t,
            cfg,
            crate::tactic::meta::tactic::solve_by_elim::default_apply_rules_config(),
            true,
        )?;
    // `{ cfg with backtracking := false }`: the `SolveByElimConfig` defaults around it.
    // (`intro`, `constructor` and `suggestions` at their defaults.)
    let cfg = SolveByElimConfig::mk(arc, false, true, true, false);
    lift_meta_tactic(t, |m, g| {
        process_syntax(
            m,
            cfg,
            only,
            star,
            add,
            remove,
            use_,
            List::cons(g, List::nil()),
        )
    })
}

/// `evalSolveByElim`.
pub fn eval_solve_by_elim(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let (true, Some(all_goals), Some((cfg, only, (star, add, remove), use_))) = (
        syntax::is_of_kind(stx, KIND_SOLVE_BY_ELIM.get()),
        syntax::match_optional(&syntax::arg(stx, 1), 1),
        match_rest(stx, 2),
    ) else {
        return throw_unsupported_syntax();
    };
    let goals = if all_goals.is_some() {
        t.get_goals()
    } else {
        List::cons(get_main_goal(t)?, List::nil())
    };
    let cfg: SolveByElimConfig = crate::tactic::elab::tactic::solve_by_elim::exports::elab_config(
        t,
        cfg,
        crate::tactic::meta::tactic::solve_by_elim::default_config(),
        true,
    )?;
    let add = if cfg.suggestions() {
        let mut add = add;
        add.extend(suggestion_terms(t)?);
        add
    } else {
        add
    };
    let rest = process_syntax(
        t.inner_mut().inner_mut(),
        cfg,
        only,
        star,
        add,
        remove,
        use_,
        goals,
    )?;
    if rest.iter().next().is_some() {
        let msg = calls::string_to_message_data(
            "Internal error: `solve_by_elim` unexpectedly returned subgoals",
        );
        return throw_error(t.inner_mut().inner_mut(), msg);
    }
    Ok(())
}

/// The library suggestions for the main goal that name constants of the environment, as
/// canonical identifiers.
fn suggestion_terms(t: &mut TacticM<'_>) -> TacticResult<Vec<Syntax>> {
    use lean_types::lean::library_suggestions::basic::{ConfigApi, SuggestionApi};
    let g = get_main_goal(t)?;
    // `{ caller := some "solve_by_elim" }`: the other fields at their defaults.
    let filter =
        lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(1, |_, _| {
            Ok(Obj::boxed(1))
        });
    let c = lean_types::lean::library_suggestions::basic::Config::mk(
        lean_obj::Nat::from_u64(100),
        lean_types::Option::some(lean_obj::LString::new("solve_by_elim")),
        filter.into_obj(),
        lean_types::Option::none(),
    );
    let suggestions =
        crate::server::library_suggestions::basic::select(t.inner_mut().inner_mut(), g, c)?;
    let mut out = Vec::new();
    for s in suggestions.iter() {
        let m = t.inner_mut().inner_mut();
        if crate::env::environment::contains(m.env(), s.name().clone(), false) {
            let r = crate::core::rt::core_m::CoreOps::ref_(m.inner());
            let id = slean_init::core_data::init::meta::defs::mk_c_ident_from(
                &r,
                s.name().clone(),
                true,
            );
            out.push(Syntax::from_obj(id.into_obj()));
        }
    }
    Ok(out)
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    /// `elabConfig` (`declare_config_elab elabConfig SolveByElimConfig`).
    pub fn elab_config(
        t: &mut TacticM<'_>,
        cfg: Syntax,
        init: SolveByElimConfig,
        log: bool,
    ) -> TacticResult<SolveByElimConfig> {
        crate::tactic::init_ports();
        super::elab_config(t, cfg, init, log)
    }

    /// `elabApplyRulesConfig` (`declare_config_elab elabApplyRulesConfig ApplyRulesConfig`).
    pub fn elab_apply_rules_config(
        t: &mut TacticM<'_>,
        cfg: Syntax,
        init: ApplyRulesConfig,
        log: bool,
    ) -> TacticResult<ApplyRulesConfig> {
        crate::tactic::init_ports();
        super::elab_apply_rules_config(t, cfg, init, log)
    }

    fn raw_list(l: &List<lean_types::init::prelude::TSyntax>) -> Vec<Syntax> {
        use lean_types::init::prelude::TSyntaxApi as _;
        l.iter().map(|t| t.raw().clone()).collect()
    }

    fn tsyntax_list(v: Vec<Syntax>) -> List<lean_types::init::prelude::TSyntax> {
        use lean_types::init::prelude::{TSyntax, TSyntaxApi as _};
        List::from_vec(v.into_iter().map(TSyntax::mk).collect())
    }

    /// `parseArgs s`: whether `*` appears, the terms `t`, and the terms `-t`.
    pub fn parse_args(
        s: lean_types::Option<lean_types::init::prelude::TSyntax>,
    ) -> lean_types::Prod<
        lean_types::Boxed<bool>,
        lean_types::Prod<
            List<lean_types::init::prelude::TSyntax>,
            List<lean_types::init::prelude::TSyntax>,
        >,
    > {
        use lean_types::init::prelude::TSyntaxApi as _;
        let s = s.get().map(|t| t.raw().clone());
        let (star, add, remove) = super::parse_args(s.as_ref());
        lean_types::Prod::new(
            lean_types::Boxed::new(star),
            lean_types::Prod::new(tsyntax_list(add), tsyntax_list(remove)),
        )
    }

    /// `processSyntax cfg only star add remove use goals`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Elab.Tactic.SolveByElim.processSyntax", boxed)]
    pub fn process_syntax(
        m: &mut MetaM<'_>,
        cfg: SolveByElimConfig,
        only: bool,
        star: bool,
        add: List<lean_types::init::prelude::TSyntax>,
        remove: List<lean_types::init::prelude::TSyntax>,
        use_: lean_obj::LArray<lean_types::init::prelude::TSyntax>,
        goals: List<MVarId>,
    ) -> MetaResult<List<MVarId>> {
        use lean_types::init::prelude::TSyntaxApi as _;
        crate::tactic::init_ports();
        let use_ = use_.iter().map(|t| t.raw().clone()).collect();
        super::process_syntax(
            m,
            cfg,
            only,
            star,
            raw_list(&add),
            raw_list(&remove),
            use_,
            goals,
        )
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.applyAssumption",
        decl = "Lean.Elab.Tactic.SolveByElim.evalApplyAssumption",
        lean_src = "Lean/Elab/Tactic/SolveByElim.lean:69",
        range = "69:0-79:31",
        selection = "69:4-69:23"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.SolveByElim.evalApplyAssumption", boxed)]
    pub fn eval_apply_assumption(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_apply_assumption(t, &stx)
    }

    /// Elaborator for apply_rules.
    ///
    /// See `Lean.MVarId.applyRules` for a `MetaM` level analogue of this tactic.
    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.applyRules",
        decl = "Lean.Elab.Tactic.SolveByElim.evalApplyRules",
        lean_src = "Lean/Elab/Tactic/SolveByElim.lean:87",
        doc,
        range = "87:0-95:31",
        selection = "87:4-87:18"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.SolveByElim.evalApplyRules", boxed)]
    pub fn eval_apply_rules(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_apply_rules(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.solveByElim",
        decl = "Lean.Elab.Tactic.SolveByElim.evalSolveByElim",
        lean_src = "Lean/Elab/Tactic/SolveByElim.lean:98",
        range = "98:0-111:31",
        selection = "98:4-98:19"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.SolveByElim.evalSolveByElim", boxed)]
    pub fn eval_solve_by_elim(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_solve_by_elim(t, &stx)
    }

    #[allow(dead_code)]
    fn _obj(o: Obj) -> Obj {
        o
    }
}

/// The `evalConfigItem` constants (`def_eval_config_item`, private) of this file's `declare_config_elab`s: the `EvalConfigItem` their bodies use, as compiled code reads it (spec 035 FR10).
pub mod eval_config_items {
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.SolveByElim.0.Lean.Elab.Tactic.SolveByElim.elabConfig.evalConfigItem", module = "Lean.Elab.Tactic.SolveByElim")] pub c_l_solvebyelim_evalconfigitem "_private.Lean.Elab.Tactic.SolveByElim.0.Lean.Elab.Tactic.SolveByElim.elabConfig.evalConfigItem" = {
        crate::elab::config_eval::engine::eval_config_item(&<super::SolveByElimConfig as lean_types::derive_config::LeanConfigTy>::TY, &super::view())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.SolveByElim.0.Lean.Elab.Tactic.SolveByElim.elabApplyRulesConfig.evalConfigItem", module = "Lean.Elab.Tactic.SolveByElim")] pub c_l_applyrules_evalconfigitem "_private.Lean.Elab.Tactic.SolveByElim.0.Lean.Elab.Tactic.SolveByElim.elabApplyRulesConfig.evalConfigItem" = {
        crate::elab::config_eval::engine::eval_config_item(&<super::ApplyRulesConfig as lean_types::derive_config::LeanConfigTy>::TY, &super::view())
    } }
}
