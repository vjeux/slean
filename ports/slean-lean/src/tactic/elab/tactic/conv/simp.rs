//! `Lean.Elab.Tactic.Conv.Simp` (`Lean/Elab/Tactic/Conv/Simp.lean`): `applySimpResult` and
//! `simp_match` in `conv` mode.
//! `simp`, `simp?`, `dsimp` and `dsimp?` in `conv` mode elaborate their simp context through
//! the tactic's `mkSimpContext`; the `?` forms rewrite themselves to the tactic syntax (as their
//! quotations do) and suggest the `simp only` call.

use crate::tactic::elab::tactic::basic::with_main_context;
use crate::tactic::elab::tactic::conv::basic::{change_lhs, get_lhs, update_lhs};
use crate::tactic::runtime::TacticResult;
use lean_types::init::prelude::Syntax;
use lean_types::lean::meta::tactic::simp::types::{Result as SimpResult, ResultApi};
use lean_types::monad::TacticM;
use lean_types::prelude::*;

/// `applySimpResult result`: the left-hand side replaced by `result.expr`.
pub fn apply_simp_result(t: &mut TacticM<'_>, result: &SimpResult) -> TacticResult<()> {
    match result.proof_q().get() {
        None => change_lhs(t, result.expr().clone()),
        Some(p) => update_lhs(t, result.expr().clone(), p.clone()),
    }
}

/// `evalSimpMatch`: `simp_match` on the left-hand side.
pub fn eval_simp_match(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    with_main_context(t, |t| {
        let lhs = get_lhs(t)?;
        let r = crate::tactic::meta::tactic::split::exports::simp_match(
            t.inner_mut().inner_mut(),
            lhs,
        )?;
        apply_simp_result(t, &r)
    })
}

static K_TACTIC_SIMP: lean_obj::LeanStatic<lean_types::init::prelude::Name> =
    lean_obj::LeanStatic::new();
static K_TACTIC_DSIMP: lean_obj::LeanStatic<lean_types::init::prelude::Name> =
    lean_obj::LeanStatic::new();
static K_SIMP_TRACE: lean_obj::LeanStatic<lean_types::init::prelude::Name> =
    lean_obj::LeanStatic::new();
static K_SIMP_ARGS: lean_obj::LeanStatic<lean_types::init::prelude::Name> =
    lean_obj::LeanStatic::new();
static K_DSIMP_ARGS: lean_obj::LeanStatic<lean_types::init::prelude::Name> =
    lean_obj::LeanStatic::new();
static K_DSIMP_TRACE: lean_obj::LeanStatic<lean_types::init::prelude::Name> =
    lean_obj::LeanStatic::new();
static K_TACTIC: lean_obj::LeanStatic<lean_types::init::prelude::Name> =
    lean_obj::LeanStatic::new();

/// The module's closed terms, set once at initialization.
pub fn init() {
    K_TACTIC_SIMP.set(lean_name!("Lean.Parser.Tactic.simp"));
    K_TACTIC_DSIMP.set(lean_name!("Lean.Parser.Tactic.dsimp"));
    K_SIMP_TRACE.set(lean_name!("Lean.Parser.Tactic.Conv.simpTrace"));
    K_SIMP_ARGS.set(lean_name!("Lean.Parser.Tactic.simpArgs"));
    K_DSIMP_ARGS.set(lean_name!("Lean.Parser.Tactic.dsimpArgs"));
    K_DSIMP_TRACE.set(lean_name!("Lean.Parser.Tactic.Conv.dsimpTrace"));
    K_TACTIC.set(lean_name!("tactic"));
}

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut lean_types::monad::MetaM<'b> {
    t.inner_mut().inner_mut()
}

/// `Lean.Meta.simp e ctx simprocs discharge?` with the default statistics.
fn meta_simp(
    t: &mut TacticM<'_>,
    e: lean_types::lean::expr::Expr,
    r: &lean_types::lean::elab::tactic::simp::MkSimpContextResult,
) -> TacticResult<(
    SimpResult,
    lean_types::lean::meta::tactic::simp::types::Stats,
)> {
    use lean_types::lean::elab::tactic::simp::MkSimpContextResultApi as _;
    let (ctx, simprocs) = (r.ctx().clone(), r.simprocs().clone());
    crate::tactic::elab::tactic::simp::discharge_wrapper_with(
        t,
        r.discharge_wrapper(),
        move |t, d| {
            let stats =
                crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
                    .get()
                    .clone();
            let p = crate::simp::main::exports::meta_simp(
                meta(t),
                e,
                ctx,
                simprocs,
                lean_types::Option::from_option(d),
                &stats,
            )?;
            Ok((p.fst().clone(), p.snd().clone()))
        },
    )
}

/// `Conv.evalSimp`: `simp` on the left-hand side.
pub fn eval_simp(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    with_main_context(t, |t| {
        let r = crate::tactic::elab::tactic::simp::mk_simp_context(
            t,
            stx,
            false,
            lean_types::lean::elab::tactic::simp::SimpKind::Simp,
        )?;
        let lhs = get_lhs(t)?;
        let (result, _) = meta_simp(t, lhs, &r)?;
        apply_simp_result(t, &result)
    })
}

/// `Conv.evalDSimp`: `dsimp` on the left-hand side.
pub fn eval_d_simp(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    with_main_context(t, |t| {
        let r = crate::tactic::elab::tactic::simp::mk_simp_context(
            t,
            stx,
            false,
            lean_types::lean::elab::tactic::simp::SimpKind::Dsimp,
        )?;
        let lhs = get_lhs(t)?;
        let p = d_simp(t, lhs, &r)?;
        change_lhs(t, p.0)
    })
}

/// `Lean.Meta.dsimp e ctx` (no simprocs, the default statistics).
fn d_simp(
    t: &mut TacticM<'_>,
    e: lean_types::lean::expr::Expr,
    r: &lean_types::lean::elab::tactic::simp::MkSimpContextResult,
) -> TacticResult<(
    lean_types::lean::expr::Expr,
    lean_types::lean::meta::tactic::simp::types::Stats,
)> {
    use lean_types::lean::elab::tactic::simp::MkSimpContextResultApi as _;
    let stats = crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
        .get()
        .clone();
    let p = crate::simp::main::exports::meta_dsimp(
        meta(t),
        e,
        r.ctx().clone(),
        lean_obj::LArray::from_vec(Vec::new()),
        stats,
    )?;
    Ok((p.fst().clone(), p.snd().clone()))
}

/// `addSuggestion tk stx (origSpan? := ← getRef)`.
fn suggest(t: &mut TacticM<'_>, tk: &Syntax, stx: Syntax) -> TacticResult<()> {
    use lean_types::lean::core_m::ContextApi as _;
    use lean_types::lean::meta::try_this::{
        Suggestion, SuggestionApi, SuggestionText, SuggestionTextApi,
    };
    let orig_span = lean_types::Option::some(t.inner().inner().inner().ctx().r#ref().clone());
    let s = Suggestion::mk(
        SuggestionText::tsyntax(
            K_TACTIC.get().clone(),
            lean_obj::Value::from_obj(stx.into_obj()),
        ),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
    );
    crate::tactic_meta::meta::tactic::try_this::exports::add_suggestion(
        t.inner_mut().inner_mut().inner_mut(),
        tk.clone(),
        s,
        orig_span,
        lean_obj::LString::new("Try this:"),
        lean_types::Option::none(),
        lean_types::lean::meta::hint::DiffGranularity::None,
        crate::lean_globals::lean::message::NIL.get().clone(),
    )
    .map(drop)
}

/// `mkSimpCallStx stx usedSimps`: `mkSimpOnly stx.unsetTrailing usedSimps`.
fn mk_simp_call_stx(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    used: &lean_types::lean::meta::tactic::simp::types::UsedSimps,
) -> TacticResult<Syntax> {
    let stx = slean_init::core_data::init::meta::defs::syntax_unset_trailing(stx.clone());
    crate::tactic::elab::tactic::simp::mk_simp_only(meta(t), &stx, used)
}

/// The tactic `simp`/`dsimp` node a `simp?`/`dsimp?` conv quotation builds: the token with its
/// position (`simp%$tk`), the configuration, the discharger slot, `only%$o`, `[args,*]` and an
/// empty location.
fn tactic_simp_of(
    q: &crate::tactic::quote::Q,
    kind: &lean_obj::LeanStatic<lean_types::init::prelude::Name>,
    tok: &str,
    tk: &Syntax,
    cfg: Syntax,
    discharger: Option<Syntax>,
    only: Option<Syntax>,
    args: Option<Syntax>,
) -> Syntax {
    use crate::tactic::syntax;
    let disch = q.null(discharger.into_iter().collect());
    let only = q.null(only.iter().map(|tk| q.token("only", tk)).collect());
    // `$[[$args,*]]?`: the input's `simpArgs`/`dsimpArgs` node is `"[" args "]"`.
    let args = q.null(match args {
        Some(a) => {
            let elems = syntax::args(&syntax::arg(&a, 1)).iter().cloned().collect();
            vec![q.atom("["), q.null(elems), q.atom("]")]
        }
        None => vec![],
    });
    q.node(
        kind,
        vec![q.token(tok, tk), cfg, disch, only, args, q.null(vec![])],
    )
}

/// `Conv.evalSimpTrace`: `simp?` on the left-hand side, suggesting `simp only [...]`.
pub fn eval_simp_trace(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use crate::tactic::syntax;
    use lean_types::lean::meta::tactic::simp::types::StatsApi as _;
    let stx = stx.clone();
    with_main_context(t, move |t| {
        // `(conv| simp?%$tk $cfg:optConfig $(discharger)? $[only%$o]? $[[$args,*]]?)`
        let (true, Some(cfg), Some(only), Some(args)) = (
            syntax::is_of_kind(&stx, K_SIMP_TRACE.get()),
            syntax::match_opt_config(&syntax::arg(&stx, 1)),
            syntax::match_optional_any(&syntax::arg(&stx, 3)),
            syntax::match_optional_kind(&syntax::arg(&stx, 4), K_SIMP_ARGS.get()),
        ) else {
            return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
        };
        let tk = syntax::arg(&stx, 0);
        let discharger = syntax::get_optional(&syntax::arg(&stx, 2));
        let q = crate::tactic::quote::Q::new(t.inner().inner().inner().ctx());
        let stx2 = tactic_simp_of(&q, &K_TACTIC_SIMP, "simp", &tk, cfg, discharger, only, args);
        let r = crate::tactic::elab::tactic::simp::mk_simp_context(
            t,
            &stx2,
            false,
            lean_types::lean::elab::tactic::simp::SimpKind::Simp,
        )?;
        let lhs = get_lhs(t)?;
        let (result, stats) = meta_simp(t, lhs, &r)?;
        apply_simp_result(t, &result)?;
        let call = mk_simp_call_stx(t, &stx2, stats.used_theorems())?;
        suggest(t, &tk, call)
    })
}

/// `Conv.evalDSimpTrace`: `dsimp?` on the left-hand side, suggesting `dsimp only [...]`.
pub fn eval_d_simp_trace(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use crate::tactic::syntax;
    use lean_types::lean::meta::tactic::simp::types::StatsApi as _;
    let stx = stx.clone();
    with_main_context(t, move |t| {
        // `(conv| dsimp?%$tk $cfg:optConfig $[only%$o]? $[[$args,*]]?)`
        let (true, Some(cfg), Some(only), Some(args)) = (
            syntax::is_of_kind(&stx, K_DSIMP_TRACE.get()),
            syntax::match_opt_config(&syntax::arg(&stx, 1)),
            syntax::match_optional_any(&syntax::arg(&stx, 2)),
            syntax::match_optional_kind(&syntax::arg(&stx, 3), K_DSIMP_ARGS.get()),
        ) else {
            return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
        };
        let tk = syntax::arg(&stx, 0);
        let q = crate::tactic::quote::Q::new(t.inner().inner().inner().ctx());
        let stx2 = tactic_simp_of(&q, &K_TACTIC_DSIMP, "dsimp", &tk, cfg, None, only, args);
        let r = crate::tactic::elab::tactic::simp::mk_simp_context(
            t,
            &stx2,
            false,
            lean_types::lean::elab::tactic::simp::SimpKind::Dsimp,
        )?;
        let lhs = get_lhs(t)?;
        let (result, stats) = d_simp(t, lhs, &r)?;
        change_lhs(t, result)?;
        let call = mk_simp_call_stx(t, &stx2, stats.used_theorems())?;
        suggest(t, &tk, call)
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.Conv.simp",
        decl = "Lean.Elab.Tactic.Conv.evalSimp",
        lean_src = "Lean/Elab/Tactic/Conv/Simp.lean:20",
        range = "20:47-24:24",
        selection = "20:51-20:59"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalSimp", boxed)]
    pub fn eval_simp(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_simp(t, &stx)
    }
    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.Conv.simpTrace",
        decl = "Lean.Elab.Tactic.Conv.evalSimpTrace",
        lean_src = "Lean/Elab/Tactic/Conv/Simp.lean:30"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalSimpTrace", boxed)]
    pub fn eval_simp_trace(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_simp_trace(t, &stx)
    }
    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.Conv.dsimp",
        decl = "Lean.Elab.Tactic.Conv.evalDSimp",
        lean_src = "Lean/Elab/Tactic/Conv/Simp.lean:29",
        range = "29:48-31:48",
        selection = "29:52-29:61"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalDSimp", boxed)]
    pub fn eval_d_simp(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_d_simp(t, &stx)
    }
    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.Conv.dsimpTrace",
        decl = "Lean.Elab.Tactic.Conv.evalDSimpTrace",
        lean_src = "Lean/Elab/Tactic/Conv/Simp.lean:50"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalDSimpTrace", boxed)]
    pub fn eval_d_simp_trace(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_d_simp_trace(t, &stx)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.applySimpResult", boxed)]
    pub fn apply_simp_result(t: &mut TacticM<'_>, result: SimpResult) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::apply_simp_result(t, &result)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.Conv.simpMatch",
        decl = "Lean.Elab.Tactic.Conv.evalSimpMatch",
        lean_src = "Lean/Elab/Tactic/Conv/Simp.lean:26",
        range = "26:52-27:48",
        selection = "26:56-26:69"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalSimpMatch", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn eval_simp_match(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_simp_match(t, stx)
    }
}
