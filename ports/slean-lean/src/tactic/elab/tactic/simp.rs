//! Port of Lean v4.37.0's `Lean.Elab.Tactic.Simp` (Lean/Elab/Tactic/Simp.lean): the `simp`,
//! `simp_all` and `dsimp` tactics.
//!
//! The generated config elaborators (`declare_config_elab`) stay compiled;
//! `pushUnusedSimpArgsInfo` and `withLoopChecking.go` run as the module's compiled
//! specializations. The functions from `tacticToDischarge` on are the tactic-meta track's.

use super::basic::{get_main_goal, replace_main_goal, with_main_context};
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::syntax;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LeanStatic, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::tactic::location::{Location, LocationView};
use lean_types::lean::elab::tactic::simp::{
    DischargeWrapper, DischargeWrapperView, ElabSimpArgResult, ElabSimpArgResultView,
    MkSimpContextResult, MkSimpContextResultApi, SimpKind,
};
use lean_types::lean::expr::FVarId;
use lean_types::lean::meta::tactic::simp::types::{
    Context as SimpContext, ContextApi, Diagnostics, Simprocs, Stats, StatsApi,
};
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;

type TacticResult<T> = MetaResult<T>;

static K_SIMP: LeanStatic<Name> = LeanStatic::new();
static K_SIMP_ARGS: LeanStatic<Name> = LeanStatic::new();
static K_DSIMP_ARGS: LeanStatic<Name> = LeanStatic::new();
static OPT_SIMP_TRACE: LeanStatic<Name> = LeanStatic::new();
static OPT_UNUSED_SIMP_ARGS: LeanStatic<Name> = LeanStatic::new();
static TAG_NESTED_MAX_REC_DEPTH: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    let d = |parts: &[&str]| {
        parts
            .iter()
            .fold(crate::tactic::names::anonymous(), |n, s| {
                Name::str(n, lean_obj::LString::new(s))
            })
    };
    K_SIMP.set(d(&["Lean", "Parser", "Tactic", "simp"]));
    K_SIMP_ARGS.set(d(&["Lean", "Parser", "Tactic", "simpArgs"]));
    K_DSIMP_ARGS.set(d(&["Lean", "Parser", "Tactic", "dsimpArgs"]));
    OPT_SIMP_TRACE.set(d(&["tactic", "simp", "trace"]));
    OPT_UNUSED_SIMP_ARGS.set(d(&["linter", "unusedSimpArgs"]));
    TAG_NESTED_MAX_REC_DEPTH.set(d(&["nested", "runtime", "maxRecDepth"]));
    init_rest();
}

fn meta<'m, 'a>(t: &'m mut TacticM<'a>) -> &'m mut MetaM<'a> {
    t.inner_mut().inner_mut()
}

/// `simpParamsPos` and `simpOnlyPos`: the children of a `simp` node.
const SIMP_PARAMS_POS: usize = 4;
const SIMP_ONLY_POS: usize = 3;

/// `isSimpOnly stx`.
pub fn is_simp_only(stx: &Syntax) -> bool {
    calls::name_beq(&syntax::kind(stx), K_SIMP.get())
        && !syntax::is_none(&syntax::arg(stx, SIMP_ONLY_POS))
}

/// `getSimpParams stx`: the `simp` arguments, without their separators.
pub fn get_simp_params(stx: &Syntax) -> Vec<Syntax> {
    syntax::sep_args(&syntax::arg(&syntax::arg(stx, SIMP_PARAMS_POS), 1))
}

/// `setSimpParams stx params`.
pub fn set_simp_params(stx: &Syntax, params: &[Syntax]) -> Syntax {
    if params.is_empty() {
        return syntax::set_arg(
            stx.clone(),
            SIMP_PARAMS_POS,
            syntax::mk_null_node(Vec::new()),
        );
    }
    let sep = syntax::atom(",");
    let mut elems = Vec::with_capacity(2 * params.len());
    for (i, p) in params.iter().enumerate() {
        if i > 0 {
            elems.push(sep.clone());
        }
        elems.push(p.clone());
    }
    let node = syntax::mk_null_node(vec![
        syntax::atom("["),
        syntax::mk_null_node(elems),
        syntax::atom("]"),
    ]);
    syntax::set_arg(stx.clone(), SIMP_PARAMS_POS, node)
}

/// ``(simpArgs| [$args,*])`` and ``(dsimpArgs| [$args,*])``: the arguments.
fn bracket_args(stx: &Syntax, kind: &LeanStatic<Name>) -> Option<Vec<Syntax>> {
    if syntax::is_of_kind(stx, kind.get()) && syntax::num_args(stx) == 3 {
        Some(syntax::sep_args(&syntax::arg(stx, 1)))
    } else {
        None
    }
}

/// `Lean.Parser.Tactic.getSimpArgs? stx`.
pub fn get_simp_args_q(stx: &Syntax) -> Option<Vec<Syntax>> {
    bracket_args(stx, &K_SIMP_ARGS)
}

/// `Lean.Parser.Tactic.getDSimpArgs? stx`.
pub fn get_dsimp_args_q(stx: &Syntax) -> Option<Vec<Syntax>> {
    bracket_args(stx, &K_DSIMP_ARGS)
}

/// `ElabSimpArgResult.simpTheorems r`: the theorems an argument added.
pub fn elab_simp_arg_result_simp_theorems(
    r: &ElabSimpArgResult,
) -> LArray<lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorem> {
    match r.view() {
        ElabSimpArgResultView::AddEntries { entries } => {
            let mut out = Vec::new();
            for e in entries.iter() {
                use lean_types::lean::meta::tactic::simp::simp_theorems::SimpEntryView;
                if let SimpEntryView::Thm { a0 } = e.view() {
                    out.push(a0.clone());
                }
            }
            LArray::from_vec(out)
        }
        _ => LArray::from_vec(Vec::new()),
    }
}

/// `Simp.DischargeWrapper.with w x`: `x` with the custom discharger, the term state shared with
/// it through its reference.
pub fn discharge_wrapper_with<R>(
    t: &mut TacticM<'_>,
    w: &DischargeWrapper,
    x: impl FnOnce(&mut TacticM<'_>, Option<Obj>) -> TacticResult<R>,
) -> TacticResult<R> {
    match w.view() {
        DischargeWrapperView::Default => x(t, None),
        DischargeWrapperView::Custom { r#ref, discharge } => {
            let cell =
                lean_obj::monad::LeanRef::<Obj>::new(r#ref.clone()).expect("IO.Ref Term.State");
            cell.set(t.inner_mut().get_state().into_obj());
            let r = x(t, Some(discharge.clone()));
            // `finally`: the term state the discharger left, whatever `x` did.
            t.inner_mut()
                .state()
                .set(lean_obj::Value::from_obj(cell.get()));
            r
        }
    }
}

/// `withSimpDiagnostics x`: `x`, then its diagnostics reported.
pub fn with_simp_diagnostics(
    t: &mut TacticM<'_>,
    x: impl FnOnce(&mut TacticM<'_>) -> TacticResult<Diagnostics>,
) -> TacticResult<()> {
    let stats = x(t)?;
    crate::simp::diagnostics::exports::report_diag(meta(t), stats)?;
    Ok(())
}

fn fvar_ids_of_location(
    t: &mut TacticM<'_>,
    hyps: &LArray<Syntax>,
) -> TacticResult<LArray<FVarId>> {
    crate::tactic::elab::tactic::elab_term::exports::get_fvar_ids(t, hyps.clone())
}

fn location_targets(t: &mut TacticM<'_>, loc: &Location) -> TacticResult<(LArray<FVarId>, bool)> {
    match loc.view() {
        LocationView::Targets {
            hypotheses,
            r#type: simplify_target,
        } => Ok((fvar_ids_of_location(t, hypotheses)?, simplify_target)),
        LocationView::Wildcard => {
            let g = get_main_goal(t)?;
            let hyps =
                crate::tactic::meta::tactic::util::exports::get_nondep_prop_hyps(meta(t), g)?;
            Ok((hyps, true))
        }
    }
}

/// `simpLocation ctx simprocs discharge? loc`.
pub fn simp_location(
    t: &mut TacticM<'_>,
    ctx: &SimpContext,
    simprocs: &LArray<Simprocs>,
    discharge: Option<Obj>,
    loc: &Location,
) -> TacticResult<Stats> {
    with_main_context(t, |t| {
        let (fvar_ids, simplify_target) = location_targets(t, loc)?;
        simp_location_go(t, ctx, simprocs, discharge, &fvar_ids, simplify_target)
    })
}

/// `simpLocation.go ctx simprocs discharge? fvarIdsToSimp simplifyTarget`.
pub fn simp_location_go(
    t: &mut TacticM<'_>,
    ctx: &SimpContext,
    simprocs: &LArray<Simprocs>,
    discharge: Option<Obj>,
    fvar_ids: &LArray<FVarId>,
    simplify_target: bool,
) -> TacticResult<Stats> {
    let mvar_id = get_main_goal(t)?;
    let ty = {
        use lean_types::lean::metavar_context::MetavarDeclApi;
        crate::meta::basic::MetaOps::get_mvar_decl(meta(t), &mvar_id)?
            .r#type()
            .clone()
    };
    super::rewrite::with_instances_type_check_note_tactic(t, &ty, |t| {
        let r = crate::simp::main::exports::simp_goal(
            meta(t),
            mvar_id.clone(),
            ctx.clone(),
            simprocs.clone(),
            lean_types::Option::from_option(discharge),
            simplify_target,
            fvar_ids.clone(),
            crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
                .get()
                .clone(),
        )?;
        let (result, stats) = (r.fst().clone(), r.snd().clone());
        match result.get() {
            None => replace_main_goal(t, &List::nil())?,
            Some(p) => replace_main_goal(t, &List::from_vec(vec![p.snd().clone()]))?,
        }
        Ok(stats)
    })
}

/// `dsimpLocation ctx simprocs loc`.
pub fn dsimp_location(
    t: &mut TacticM<'_>,
    ctx: &SimpContext,
    simprocs: &LArray<Simprocs>,
    loc: &Location,
) -> TacticResult<()> {
    with_main_context(t, |t| {
        let (fvar_ids, simplify_target) = location_targets(t, loc)?;
        dsimp_location_go(t, ctx, simprocs, &fvar_ids, simplify_target)
    })
}

/// `dsimpLocation.go ctx simprocs fvarIdsToSimp simplifyTarget`.
pub fn dsimp_location_go(
    t: &mut TacticM<'_>,
    ctx: &SimpContext,
    simprocs: &LArray<Simprocs>,
    fvar_ids: &LArray<FVarId>,
    simplify_target: bool,
) -> TacticResult<()> {
    with_simp_diagnostics(t, |t| {
        let mvar_id = get_main_goal(t)?;
        let ty = {
            use lean_types::lean::metavar_context::MetavarDeclApi;
            crate::meta::basic::MetaOps::get_mvar_decl(meta(t), &mvar_id)?
                .r#type()
                .clone()
        };
        super::rewrite::with_instances_type_check_note_tactic(t, &ty, |t| {
            let r = crate::simp::main::exports::dsimp_goal(
                meta(t),
                mvar_id.clone(),
                ctx.clone(),
                simprocs.clone(),
                simplify_target,
                fvar_ids.clone(),
                crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
                    .get()
                    .clone(),
            )?;
            let (result, stats) = (r.fst().clone(), r.snd().clone());
            match result.get() {
                None => replace_main_goal(t, &List::nil())?,
                Some(g) => replace_main_goal(t, &List::from_vec(vec![g.clone()]))?,
            }
            if crate::core::rt::options::get_bool(
                crate::meta::basic::MetaOps::options(meta(t)),
                OPT_SIMP_TRACE.get(),
                false,
            ) {
                let r = lean_types::lean::core_m::ContextApi::r#ref(meta(t).inner().ctx()).clone();
                let used = stats.used_theorems().clone();
                crate::meta::basic::MetaOps::with_mvar_context(meta(t), &mvar_id, |m| {
                    crate::tactic::elab::tactic::simp::exports::trace_simp_call(m, r, &used)
                })?;
            }
            Ok(stats.diag().clone())
        })
    })
}

/// `applyStarArg ctx`: the effect of `*`, every propositional hypothesis added as a theorem
/// unless erased.
pub fn apply_star_arg(m: &mut MetaM<'_>, ctx: SimpContext) -> MetaResult<SimpContext> {
    use lean_types::lean::meta::tactic::simp::simp_theorems::Origin;
    let mut thms = ctx.simp_theorems().clone();
    let hs = crate::tactic::meta::tactic::util::exports::get_prop_hyps(m)?;
    for h in hs.iter() {
        let origin = Origin::fvar(h.clone());
        if !crate::simp::simp_theorems::exports::simp_theorems_array_is_erased(&thms, &origin) {
            // `(← h.getDecl).toExpr`.
            let fv = lean_types::lean::expr::Expr::fvar(h.clone());
            // `LocalDecl.toExpr` is the free variable itself.
            crate::meta::basic::MetaOps::get_fvar_local_decl(m, &fv)?;
            let e = fv;
            thms = crate::simp::simp_theorems::exports::simp_theorems_array_add_theorem(
                m,
                thms,
                origin,
                e,
                ctx.index_config().clone(),
            )?;
        }
    }
    Ok(crate::simp::types::exports::context_set_simp_theorems(
        ctx, thms,
    ))
}

/// `mkSimpContext stx eraseLocal kind` with `getSimpTheorems` (the compiled original).
pub(crate) fn mk_simp_context(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    erase_local: bool,
    kind: SimpKind,
) -> TacticResult<MkSimpContextResult> {
    let get_thms = Closure::from_monadic_fn::<lean_types::monad::CoreFamily>(0, |m, _| {
        crate::simp::attr::exports::get_simp_theorems(m)
            .map(|v| v.into_obj())
            .map_err(|e| e.into_obj())
    });
    crate::tactic::elab::tactic::simp::exports::mk_simp_context(
        t,
        stx,
        erase_local,
        lean_types::lean::elab::tactic::simp::SimpKind::from_repr(kind as u8),
        false,
        get_thms.into_obj(),
    )
}

/// `evalDSimp stx`: the `dsimp` tactic.
pub fn eval_dsimp(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let r = with_main_context(t, |t| mk_simp_context(t, stx, false, SimpKind::Dsimp))?;
    let loc = super::location::expand_opt_location(&syntax::arg(stx, 5));
    dsimp_location(t, r.ctx(), r.simprocs(), &loc)
}

// ---- tactic-meta track (Dec 9 2026): the rest of `Lean.Elab.Tactic.Simp`, from the Lean source. ----

static K_SIMP_ERASE: LeanStatic<Name> = LeanStatic::new();
static K_SIMP_LEMMA: LeanStatic<Name> = LeanStatic::new();
static K_SIMP_POST: LeanStatic<Name> = LeanStatic::new();
static K_SIMP_PRE: LeanStatic<Name> = LeanStatic::new();
static K_SIMP_STAR: LeanStatic<Name> = LeanStatic::new();
static K_SIMP_ALL: LeanStatic<Name> = LeanStatic::new();
static N_EQ_SELF: LeanStatic<Name> = LeanStatic::new();
static N_IFF_SELF: LeanStatic<Name> = LeanStatic::new();
static N_TERM: LeanStatic<Name> = LeanStatic::new();

/// The tactic-meta part's closed terms (called from `init`).
fn init_rest() {
    let d = |parts: &[&str]| {
        parts
            .iter()
            .fold(crate::tactic::names::anonymous(), |n, s| {
                Name::str(n, lean_obj::LString::new(s))
            })
    };
    K_SIMP_ERASE.set(d(&["Lean", "Parser", "Tactic", "simpErase"]));
    K_SIMP_LEMMA.set(d(&["Lean", "Parser", "Tactic", "simpLemma"]));
    K_SIMP_POST.set(d(&["Lean", "Parser", "Tactic", "simpPost"]));
    K_SIMP_PRE.set(d(&["Lean", "Parser", "Tactic", "simpPre"]));
    K_SIMP_STAR.set(d(&["Lean", "Parser", "Tactic", "simpStar"]));
    K_SIMP_ALL.set(d(&["Lean", "Parser", "Tactic", "simpAll"]));
    N_EQ_SELF.set(d(&["eq_self"]));
    N_IFF_SELF.set(d(&["iff_self"]));
    N_TERM.set(d(&["term"]));
    K_TACTIC_TRY.set(d(&["Lean", "Parser", "Tactic", "tacticTry_"]));
    K_TACTIC_SEQ.set(d(&["Lean", "Parser", "Tactic", "tacticSeq"]));
    K_TACTIC_SEQ1_INDENTED.set(d(&["Lean", "Parser", "Tactic", "tacticSeq1Indented"]));
    K_PAREN.set(d(&["Lean", "Parser", "Tactic", "paren"]));
    N_SIMP_DISCHARGER.set(d(&["simp", "discharger"]));
}

/// `simpOnlyBuiltins`: `[eq_self, iff_self]`.
fn simp_only_builtins() -> [Name; 2] {
    [N_EQ_SELF.get().clone(), N_IFF_SELF.get().clone()]
}

static K_TACTIC_TRY: LeanStatic<Name> = LeanStatic::new();
static K_TACTIC_SEQ: LeanStatic<Name> = LeanStatic::new();
static K_TACTIC_SEQ1_INDENTED: LeanStatic<Name> = LeanStatic::new();
static K_PAREN: LeanStatic<Name> = LeanStatic::new();
static N_SIMP_DISCHARGER: LeanStatic<Name> = LeanStatic::new();

/// `tacticToDischarge tacticCode`: a discharger running `try (tacticCode)` on each side goal, in
/// a copy of the current term state kept in the returned reference.
pub fn tactic_to_discharge(t: &mut TacticM<'_>, tactic_code: &Syntax) -> TacticResult<(Obj, Obj)> {
    use crate::core::rt::core_m::CoreOps as _;
    // `(tactic| try ($tacticCode:tacticSeq))`
    let i =
        slean_init::core_data::init::prelude::source_info_from_ref(&meta(t).inner().ref_(), false);
    let node =
        |k: &Name, args: Vec<Syntax>| Syntax::node(i.clone(), k.clone(), LArray::from_vec(args));
    let atom = |s: &str| Syntax::atom(i.clone(), lean_obj::LString::new(s));
    let paren = node(
        K_PAREN.get(),
        vec![atom("("), tactic_code.clone(), atom(")")],
    );
    let seq = node(
        K_TACTIC_SEQ.get(),
        vec![node(
            K_TACTIC_SEQ1_INDENTED.get(),
            vec![node(crate::tactic::syntax::null_kind(), vec![paren])],
        )],
    );
    let tactic_code = node(K_TACTIC_TRY.get(), vec![atom("try"), seq]);
    let state_ref = lean_obj::monad::LeanRef::<Obj>::alloc(t.inner_mut().get_state().into_obj());
    let ctx = t.inner().ctx().clone();
    let r = state_ref.as_obj().clone();
    let disch = Closure::from_monadic_fn_local::<lean_types::monad::MetaSimpFamily>(
        1,
        move |m, args| {
            let e = lean_types::lean::expr::Expr::from_obj(args[0].clone());
            let r = (|| -> MetaResult<lean_types::Option<lean_types::lean::expr::Expr>> {
                let m = m.inner_mut().inner_mut();
                let mvar = crate::tactic::calls::mk_fresh_expr_synthetic_opaque_mvar(
                    m,
                    e,
                    N_SIMP_DISCHARGER.get().clone(),
                )?;
                let cell =
                    lean_obj::monad::LeanRef::<Obj>::new(r.clone()).expect("IO.Ref Term.State");
                let s = lean_types::lean::elab::term::term_elab_m::TermState::from_obj(cell.get());
                let (code, mvar2) = (tactic_code.clone(), mvar.clone());
                let run_tac = Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(
                    0,
                    move |m, _| {
                        let r =
                            (|| -> MetaResult<lean_types::Option<lean_types::lean::expr::Expr>> {
                                let (code, mvar3) = (code.clone(), mvar2.clone());
                                let body = Closure::from_monadic_fn_local::<
                                    lean_types::monad::TermFamily,
                                >(0, move |m, _| {
                                    let r = (|| -> MetaResult<lean_types::Option<lean_types::lean::expr::Expr>> {
                            let (code, mvar4) = (code.clone(), mvar3.clone());
                            let synth = Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(0, move |m, _| {
                                use lean_types::lean::elab::term::term_elab_m::{TacticMVarKind, TacticMVarKindApi as _};
                                crate::elab::synthetic_m_vars::run_tactic(
                                    m,
                                    crate::data::vocab::expr::mvar_id_bang(&mvar4),
                                    code.clone(),
                                    TacticMVarKind::term(),
                                    false,
                                )
                                .map(|()| lean_obj::Obj::boxed(0))
                                .map_err(|e| e.into_obj())
                            });
                            let _: Obj = crate::elab::synthetic_m_vars::with_synthesize_imp(m, synth.into_obj(), lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(1))?;
                            let result = crate::meta::basic::MetaOps::instantiate_mvars(m.inner_mut(), mvar3.clone());
                            if crate::data::vocab::expr::has_expr_mvar(&result) {
                                Ok(lean_types::Option::none())
                            } else {
                                Ok(lean_types::Option::some(result))
                            }
                        })();
                                    r.map(|v| v.into_obj()).map_err(|e| e.into_obj())
                                });
                                ::lean_obj::retype_result(crate::elab::term::term_elab_m::without_modifying_elab_meta_state_with_info(m, body.into_obj()))
                            })();
                        // `try ... catch _ => return none` (runtime exceptions propagate).
                        match r {
                            Ok(v) => Ok(v.into_obj()),
                            Err(e)
                                if lean_obj::except::LeanException::is_interrupt(&e)
                                    || lean_obj::except::LeanException::is_runtime(&e) =>
                            {
                                Err(e.into_obj())
                            }
                            Err(_) => {
                                Ok(lean_types::Option::<lean_types::lean::expr::Expr>::none()
                                    .into_obj())
                            }
                        }
                    },
                );
                let res = crate::elab::term::term_elab_m::term_elab_m_run(
                    m,
                    run_tac.into_obj(),
                    ctx.clone(),
                    s,
                )
                .map(
                    lean_obj::retype::<
                        _,
                        lean_types::Prod<
                            lean_types::Option<lean_types::lean::expr::Expr>,
                            lean_types::lean::elab::term::term_elab_m::TermState,
                        >,
                    >,
                )?;
                use lean_types::ProdApi as _;
                cell.set(res.snd().clone().into_obj());
                Ok(res.fst().clone())
            })();
            r.map(|v| v.into_obj()).map_err(|e| e.into_obj())
        },
    );
    Ok((state_ref.as_obj().clone(), disch.into_obj()))
}

/// `mkDischargeWrapper optDischargeSyntax`: the default discharger, or `tacticToDischarge` of the
/// `(discharger := tac)` argument.
fn mk_discharge_wrapper(
    t: &mut TacticM<'_>,
    opt_discharge_syntax: &Syntax,
) -> TacticResult<DischargeWrapper> {
    use lean_types::lean::elab::tactic::simp::DischargeWrapperApi as _;
    if syntax::is_none(opt_discharge_syntax) {
        return Ok(DischargeWrapper::default());
    }
    let code = syntax::arg(&syntax::arg(opt_discharge_syntax, 0), 3);
    let (r, d) = tactic_to_discharge(t, &code)?;
    Ok(DischargeWrapper::custom(r, d))
}

/// `({} : Simp.Config)`, and `({} : Simp.ConfigCtx)` with `contextual := true` (the closed terms
/// `elabSimpConfig` passes as the initial configurations).
pub(crate) fn default_simp_config(contextual: bool) -> lean_types::init::meta_types::SimpConfig {
    use lean_types::init::meta_types::{EtaStructMode, SimpConfig, SimpConfigApi as _};
    SimpConfig::mk(
        lean_obj::Nat::small(100000),
        lean_obj::Nat::small(2),
        contextual,
        true,  // memoize
        false, // singlePass
        true,  // zeta
        true,  // beta
        true,  // eta
        EtaStructMode::All,
        true,  // iota
        true,  // proj
        false, // decide
        false, // arith
        false, // autoUnfold
        true,  // dsimp
        true,  // failIfUnchanged
        false, // ground
        false, // unfoldPartialApp
        false, // zetaDelta
        true,  // index
        true,  // implicitDefEqProofs
        true,  // zetaUnused
        true,  // catchRuntime
        true,  // zetaHave
        true,  // letToHave
        true,  // congrConsts
        true,  // bitVecOfNat
        true,  // warnExponents
        false, // suggestions
        lean_types::Option::none(),
        false, // locals
        false, // instances
    )
}

/// `({} : DSimp.Config)`.
fn default_dsimp_config() -> lean_types::init::meta_types::DSimpConfig {
    use lean_types::init::meta_types::{DSimpConfig, DSimpConfigApi as _, EtaStructMode};
    DSimpConfig::mk(
        true, // zeta
        true, // beta
        true, // eta
        EtaStructMode::All,
        true,  // iota
        true,  // proj
        false, // decide
        false, // autoUnfold
        true,  // failIfUnchanged
        false, // unfoldPartialApp
        false, // zetaDelta
        true,  // index
        true,  // zetaUnused
        true,  // zetaHave
        false, // locals
        false, // instances
    )
}

/// `{ (c : DSimp.Config) with } : Simp.Config`: the shared fields from `c`, the defaults for the
/// rest.
fn simp_config_of_dsimp(
    c: &lean_types::init::meta_types::DSimpConfig,
) -> lean_types::init::meta_types::SimpConfig {
    use lean_types::init::meta_types::{DSimpConfigApi as _, SimpConfig, SimpConfigApi as _};
    SimpConfig::mk(
        lean_obj::Nat::small(100000),
        lean_obj::Nat::small(2),
        false, // contextual
        true,  // memoize
        false, // singlePass
        c.zeta(),
        c.beta(),
        c.eta(),
        c.eta_struct(),
        c.iota(),
        c.proj(),
        c.decide(),
        false, // arith
        c.auto_unfold(),
        true, // dsimp
        c.fail_if_unchanged(),
        false, // ground
        c.unfold_partial_app(),
        c.zeta_delta(),
        c.index(),
        true, // implicitDefEqProofs
        c.zeta_unused(),
        true, // catchRuntime
        c.zeta_have(),
        true,  // letToHave
        true,  // congrConsts
        true,  // bitVecOfNat
        true,  // warnExponents
        false, // suggestions
        lean_types::Option::none(),
        c.locals(),
        c.instances(),
    )
}

/// `elabSimpConfig optConfig kind`: the configuration of a `simp`, `simp_all` or `dsimp` call.
pub fn elab_simp_config(
    t: &mut TacticM<'_>,
    opt_config: &Syntax,
    kind: SimpKind,
) -> TacticResult<lean_types::lean::elab::tactic::simp::SimpConfigWithOptions> {
    use lean_types::lean::elab::tactic::simp::{
        DSimpConfigWithOptions, DSimpConfigWithOptionsApi as _, SimpConfigWithOptions,
        SimpConfigWithOptionsApi as _,
    };
    let empty = crate::lean_globals::lean::data::options::EMPTY
        .get()
        .clone();
    match kind {
        SimpKind::Simp => crate::tactic::elab::tactic::simp::exports::elab_simp_config_core(
            t,
            opt_config.clone(),
            default_simp_config(false),
            empty,
        ),
        SimpKind::SimpAll => crate::tactic::elab::tactic::simp::exports::elab_simp_config_ctx_core(
            t,
            opt_config.clone(),
            lean_types::init::meta_types::ConfigCtx::from_obj(default_simp_config(true).into_obj()),
            empty,
        ),
        SimpKind::Dsimp => {
            let r = crate::tactic::elab::tactic::simp::exports::elab_d_simp_config_core(
                t,
                opt_config.clone(),
                DSimpConfigWithOptions::mk(default_dsimp_config(), empty),
                true,
            )?;
            Ok(SimpConfigWithOptions::mk(
                simp_config_of_dsimp(r.config()),
                r.user_config().clone(),
            ))
        }
    }
}

/// `resolveSimpIdTheorem? simpArgTerm`: what a `simp` argument names: a term, a simproc, a simp
/// or simproc set, or nothing (to be elaborated).
#[allow(unreachable_code)]
fn resolve_simp_id_theorem_q(
    m: &mut lean_types::monad::TermM<'_>,
    simp_arg_term: &Syntax,
) -> TacticResult<lean_types::lean::elab::tactic::simp::ResolveSimpIdResult> {
    use lean_types::lean::elab::tactic::simp::{ResolveSimpIdResult, ResolveSimpIdResultApi as _};
    let resolve_ext = |m: &mut lean_types::monad::TermM<'_>,
                       n: Name|
     -> TacticResult<ResolveSimpIdResult> {
        let ext1 = crate::simp::simp_theorems::exports::get_simp_extension_q(
            m.inner_mut().inner_mut(),
            &n,
        )?;
        // spec 011 FR32: the simproc sets of the environment's imports only (the attribute
        // registered with each, `n` or the simproc attribute a simp attribute implies)
        let of_env = {
            use crate::core::rt::core_m::CoreOps as _;
            let env = m.inner().inner().env();
            crate::env::attributes::attribute_of_env(&env, &n)
                || crate::env::attributes::attribute_of_env(
                    &env,
                    &crate::simp::simproc::exports::simp_attr_name_to_simproc_attr_name(n.clone()),
                )
        };
        let ext2 = match crate::simp::simproc::entry_get_simproc_extension_q(n) {
            Ok(_) if !of_env => lean_types::Option::none(),
            Ok(v) => v,
            Err(err) => {
                // `liftIOCore`: the error at the current ref.
                use crate::core::rt::core_m::CoreOps as _;
                use lean_types::lean::exception::{Exception, ExceptionApi as _};
                let r#ref = m.inner().inner().ref_();
                let s = slean_init::system::init::system::io_error::to_string(err);
                return Err(Exception::error(
                    r#ref,
                    crate::core::rt::message::of_str(s.as_str()),
                ));
            }
        };
        if ext1.get().is_some() || ext2.get().is_some() {
            Ok(ResolveSimpIdResult::ext(
                ext1,
                lean_types::Option::from_obj(ext2.into_obj()),
            ))
        } else {
            Ok(ResolveSimpIdResult::none())
        }
    };
    if syntax::is_ident(simp_arg_term) {
        // `try ... catch _ =>` at `TermElabM`: no backtracking; runtime exceptions propagate.
        let r = (|m: &mut lean_types::monad::TermM<'_>| -> TacticResult<ResolveSimpIdResult> {
            // Deprecated constants are reported below, except for definitions.
            let e = crate::elab::term::term_elab_m::without_check_deprecated(m, |m| {
                crate::elab::term::term_elab_m::resolve_id_q(
                    m,
                    simp_arg_term.clone(),
                    lean_obj::LString::new("term"),
                    true,
                )
            })?;
            let check_deprecated = |m: &mut lean_types::monad::TermM<'_>, n: &Name| {
                crate::tactic::elab::tactic::rcases::with_ref_term_pub(m, simp_arg_term, |m| {
                    crate::elab::term::term_elab_m::check_deprecated_core(
                        m,
                        n.clone(),
                        lean_types::lean::linter::deprecated::DeprecationHint::ident(),
                    )
                })
            };
            if let Some(e) = e.get() {
                if let Some(n) = is_simproc_q(m.inner_mut(), e)? {
                    check_deprecated(m, &n)?;
                    return Ok(ResolveSimpIdResult::simproc(n));
                }
                // Definitions are unfolded, acting on occurrences that are already in the goal.
                if let lean_types::lean::expr::ExprView::Const { decl_name, .. } = e.view() {
                    use lean_types::lean::environment::AsyncConstantInfoApi as _;
                    let env = crate::meta::basic::MetaOps::env(m.inner_mut());
                    let is_defn =
                        crate::env::environment::find_async_q(env, decl_name.clone(), false)
                            .get()
                            .is_some_and(|info| {
                                matches!(
                                    info.kind(),
                                    lean_types::lean::environment::ConstantKind::Defn
                                )
                            });
                    if !is_defn {
                        check_deprecated(m, decl_name)?;
                    }
                }
                return Ok(ResolveSimpIdResult::expr(e.clone()));
            }
            let name = slean_init::core_data::init::prelude::name_erase_macro_scopes(
                &syntax::get_id(simp_arg_term),
            );
            if crate::simp::simproc::exports::is_builtin_simproc(m.inner_mut().inner_mut(), &name)?
            {
                Ok(ResolveSimpIdResult::simproc(name))
            } else {
                resolve_ext(m, name)
            }
        })(m);
        return match r {
            Err(e)
                if lean_obj::except::LeanException::is_interrupt(&e)
                    || lean_obj::except::LeanException::is_runtime(&e) =>
            {
                Err(e)
            }
            Err(_) => resolve_ext(
                m,
                slean_init::core_data::init::prelude::name_erase_macro_scopes(&syntax::get_id(
                    simp_arg_term,
                )),
            ),
            ok => ok,
        };
    }
    let e = crate::elab::builtin_notation::elab_cdot_function_alias_q(
        m,
        lean_types::init::prelude::TSyntax::from_obj(simp_arg_term.clone().into_obj()),
    )?;
    Ok(match e.get() {
        Some(e) => ResolveSimpIdResult::expr(e.clone()),
        None => ResolveSimpIdResult::none(),
    })
}

/// `resolveSimpIdTheorem?.isSimproc? e`: the simproc `e` names.
fn is_simproc_q(m: &mut MetaM<'_>, e: &lean_types::lean::expr::Expr) -> MetaResult<Option<Name>> {
    use lean_types::lean::expr::ExprView;
    let ExprView::Const { decl_name, .. } = e.view() else {
        return Ok(None);
    };
    let decl_name = decl_name.clone();
    if !crate::simp::simproc::exports::is_simproc(m.inner_mut(), decl_name.clone())? {
        return Ok(None);
    }
    Ok(Some(decl_name))
}

/// `elabDeclToUnfoldOrTheorem config id e post inv kind`: a simp argument naming a constant or a
/// local: its theorems, or the definition or let-variable to unfold.
fn elab_decl_to_unfold_or_theorem(
    m: &mut MetaM<'_>,
    config: &lean_types::lean::meta::basic::ConfigWithKey,
    id: &lean_types::lean::meta::tactic::simp::simp_theorems::Origin,
    e: &lean_types::lean::expr::Expr,
    post: bool,
    inv: bool,
    kind: SimpKind,
) -> MetaResult<ElabSimpArgResult> {
    use lean_types::lean::elab::tactic::simp::ElabSimpArgResultApi as _;
    use lean_types::lean::expr::ExprView;
    use lean_types::lean::meta::tactic::simp::simp_theorems::{SimpEntry, SimpEntryApi as _};
    let thms_entries =
        |thms: LArray<lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorem>| {
            LArray::from_vec(thms.iter().map(|t| SimpEntry::thm(t.clone())).collect())
        };
    match e.view() {
        ExprView::Const { decl_name, .. } => {
            let decl_name = decl_name.clone();
            let info = crate::core::rt::monad_env::get_const_val(m, decl_name.clone())?;
            use lean_types::lean::declaration::ConstantValApi as _;
            if crate::tactic::calls::is_prop(m, info.r#type().clone())? {
                let thms = crate::simp::simp_theorems::exports::mk_simp_theorem_from_const(
                    m,
                    decl_name,
                    post,
                    inv,
                    lean_obj::Nat::small(1000),
                    false,
                )?;
                return Ok(ElabSimpArgResult::add_entries(thms_entries(thms)));
            }
            if inv {
                let msg = crate::m!(
                    "Invalid `←` modifier: `",
                    crate::data::vocab::message_format::of_const_name_port(
                        decl_name.clone(),
                        false
                    ),
                    "` is a declaration name to be unfolded"
                );
                let hint = crate::data::vocab::message::message_hint_prime(crate::m!(
                    "The simplifier cannot \"refold\" definitions by name. Use `rw` for this instead,\n                      or use the `←` simp modifier with an equational lemma for `",
                    crate::data::vocab::message_format::of_const_name_port(
                        decl_name.clone(),
                        false
                    ),
                    "`."
                ));
                return crate::tactic::meta::tactic::util::throw_error(m, crate::m!(msg, hint));
            }
            if kind == SimpKind::Dsimp {
                return Ok(ElabSimpArgResult::add_entries(LArray::from_vec(vec![
                    SimpEntry::to_unfold(decl_name),
                ])));
            }
            let entries =
                crate::simp::simp_theorems::exports::mk_simp_entry_of_decl_to_unfold(m, decl_name)?;
            Ok(ElabSimpArgResult::add_entries(entries))
        }
        ExprView::Fvar { fvar_id } => {
            let fvar_id = fvar_id.clone();
            let decl = crate::meta::meta_basic::exports::fvar_id_get_decl(m, fvar_id.clone())?;
            if crate::tactic::calls::is_prop(
                m,
                crate::meta::basic::LocalDeclExt::type_(&decl).clone(),
            )? {
                let thms = crate::simp::simp_theorems::exports::mk_simp_theorem_from_expr(
                    m,
                    id.clone(),
                    LArray::new(),
                    e.clone(),
                    inv,
                    post,
                    lean_obj::Nat::small(1000),
                    config.clone(),
                )?;
                Ok(ElabSimpArgResult::add_entries(thms_entries(thms)))
            } else if !crate::data::vocab::local_context::is_let(&decl, false) {
                crate::tactic::meta::tactic::util::throw_error(
                    m,
                    crate::m!(
                        "Invalid argument: Variable `",
                        crate::core::rt::message::of_expr(e),
                        "` is not a proposition or let-declaration"
                    ),
                )
            } else if inv {
                let msg = crate::m!(
                    "Invalid `←` modifier: `",
                    crate::core::rt::message::of_expr(e),
                    "` is a let-declaration name to be unfolded"
                );
                let note =
                    crate::data::vocab::message::message_note(crate::core::rt::message::of_str(
                        "The simplifier cannot \"refold\" local declarations by name",
                    ));
                crate::tactic::meta::tactic::util::throw_error(m, crate::m!(msg, note))
            } else {
                Ok(ElabSimpArgResult::add_let_to_unfold(fvar_id))
            }
        }
        _ => {
            let thms = crate::simp::simp_theorems::exports::mk_simp_theorem_from_expr(
                m,
                id.clone(),
                LArray::new(),
                e.clone(),
                inv,
                post,
                lean_obj::Nat::small(1000),
                config.clone(),
            )?;
            Ok(ElabSimpArgResult::add_entries(thms_entries(thms)))
        }
    }
}

/// `elabSimpTheorem config id stx post inv`: a term argument, elaborated (its metavariables
/// abstracted) into simp theorems; `none` when it has a synthetic `sorry`.
fn elab_simp_theorem(
    m: &mut lean_types::monad::TermM<'_>,
    config: &lean_types::lean::meta::basic::ConfigWithKey,
    id: &lean_types::lean::meta::tactic::simp::simp_theorems::Origin,
    stx: &Syntax,
    post: bool,
    inv: bool,
) -> TacticResult<ElabSimpArgResult> {
    use lean_types::lean::elab::tactic::simp::ElabSimpArgResultApi as _;
    use lean_types::lean::meta::tactic::simp::simp_theorems::{SimpEntry, SimpEntryApi as _};
    let stx2 = stx.clone();
    let body = Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(0, move |m, _| {
        let r = (|| -> MetaResult<lean_types::Option<lean_types::Prod<LArray<Name>, lean_types::lean::expr::Expr>>> {
            crate::tactic::elab::tactic::rcases::with_ref_term_pub(m, &stx2, |m| {
                let e = crate::elab::term::term_elab_m::elab_term(m, stx2.clone(), lean_types::Option::none(), true, true)?;
                crate::elab::synthetic_m_vars::synthesize_synthetic_mvars(m, lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(1), true)?;
                let e = crate::meta::basic::MetaOps::instantiate_mvars(m.inner_mut(), e);
                if crate::data::util::sorry::has_synthetic_sorry(&e) {
                    return Ok(lean_types::Option::none());
                }
                let e = crate::data::vocab::expr3::eta(e);
                if crate::data::vocab::expr::has_mvar(&e) {
                    use lean_types::lean::meta::basic::AbstractMVarsResultApi as _;
                    let r = crate::meta::abstract_mvars::exports::abstract_mvars(m.inner_mut(), e, true)?;
                    Ok(lean_types::Option::some(lean_types::Prod::new(r.param_names().clone(), r.expr().clone())))
                } else {
                    Ok(lean_types::Option::some(lean_types::Prod::new(LArray::new(), e)))
                }
            })
        })();
        r.map(|v| v.into_obj()).map_err(|e| e.into_obj())
    });
    let thm_q: lean_types::Option<lean_types::Prod<LArray<Name>, lean_types::lean::expr::Expr>> =
        ::lean_obj::retype(
            crate::elab::term::term_elab_m::without_modifying_elab_meta_state_with_info(
                m,
                body.into_obj(),
            )?,
        );
    let Some(p) = thm_q.get() else {
        return Ok(ElabSimpArgResult::none());
    };
    use lean_types::ProdApi as _;
    let thms = crate::simp::simp_theorems::exports::mk_simp_theorem_from_expr(
        m.inner_mut(),
        id.clone(),
        p.fst().clone(),
        p.snd().clone(),
        inv,
        post,
        lean_obj::Nat::small(1000),
        config.clone(),
    )?;
    Ok(ElabSimpArgResult::add_entries(LArray::from_vec(
        thms.iter().map(|t| SimpEntry::thm(t.clone())).collect(),
    )))
}

/// `elabSimpArg indexConfig eraseLocal kind arg`: one `simp` argument (`simpErase`, `simpLemma`
/// or `simpStar`); with recovery on, a failure is logged and the argument is `none`.
fn elab_simp_arg(
    t: &mut TacticM<'_>,
    index_config: &lean_types::lean::meta::basic::ConfigWithKey,
    erase_local: bool,
    kind: SimpKind,
    arg: &Syntax,
) -> TacticResult<ElabSimpArgResult> {
    use crate::tactic::runtime::TacticCtxOps as _;
    use crate::tactic::runtime::TacticOps as _;
    use lean_types::lean::elab::tactic::simp::{
        ElabSimpArgResultApi as _, ResolveSimpIdResultView,
    };
    use lean_types::lean::meta::tactic::simp::simp_theorems::{Origin, OriginApi as _};
    let arg = arg.clone();
    t.with_ref_tactic(&arg.clone(), |t| {
        // `try ... catch ex =>` (`Tactic.tryCatch`: the state before the argument is restored).
        t.try_catch_restore(
            |t| -> TacticResult<ElabSimpArgResult> {
            let k = syntax::kind(&arg);
            if k == *K_SIMP_ERASE.get() {
                let fvar_q = if erase_local {
                    crate::elab::term::term_elab_m::is_local_ident_q(t.inner_mut(), syntax::arg(&arg, 1))?
                        .get()
                        .cloned()
                } else {
                    None
                };
                if let Some(fvar) = fvar_q {
                    return Ok(ElabSimpArgResult::erase(Origin::fvar(crate::data::vocab::expr::fvar_id_bang(&fvar))));
                }
                let id = syntax::arg(&arg, 1);
                let r = t.try_catch_restore(
                    |t| {
                        crate::elab::info_tree::main::realize_global_const_no_overload_with_info_entry(
                            meta(t).inner_mut(),
                            id.clone(),
                            lean_types::Option::none(),
                        )
                        .map(Some)
                    },
                    |_, _| Ok(None),
                )?;
                if let Some(decl_name) = r {
                    if crate::simp::simproc::exports::is_simproc(meta(t).inner_mut(), decl_name.clone())? {
                        return Ok(ElabSimpArgResult::erase_simproc(decl_name));
                    }
                    return Ok(ElabSimpArgResult::erase(Origin::decl(decl_name, true, false)));
                }
                let name = slean_init::core_data::init::prelude::name_erase_macro_scopes(&syntax::get_id(&id));
                if crate::simp::simproc::exports::is_builtin_simproc(meta(t).inner_mut(), &name)? {
                    return Ok(ElabSimpArgResult::erase_simproc(name));
                }
                // `throwUnknownConstantAt id name`: `withRef id (throwUnknownConstant name)`.
                return crate::tactic::elab::tactic::basic::with_ref(t, &id, |t| {
                    // TermElabM's `AddErrorMessageContext`: `getBetterRef` over the macro stack, the
                    // message in its context, `addMacroStack`.
                    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
                    use crate::core::rt::trace::TraceM as _;
                    let stack = t.inner().ctx().macro_stack().clone();
                    let opts = crate::env::core_m_ops::checked_options(meta(t).inner().ctx());
                    let mut add = |m: &mut MetaM<'_>,
                                   r: lean_types::init::prelude::Syntax,
                                   msg: lean_types::lean::message::MessageData| {
                        let r = crate::elab::util::get_better_ref(&r, &stack);
                        let msg = m.add_message_context(msg)?;
                        Ok((r, crate::tactic::elab::tactic::basic::add_macro_stack(&opts, msg, &stack)))
                    };
                    crate::core::rt::monad_env::throw_unknown_constant_with(meta(t), name, &mut add)
                });
            }
            if k == *K_SIMP_LEMMA.get() {
                let post = if syntax::is_none(&syntax::arg(&arg, 0)) {
                    true
                } else {
                    syntax::kind(&syntax::arg(&syntax::arg(&arg, 0), 0)) == *K_SIMP_POST.get()
                };
                let inv = !syntax::is_none(&syntax::arg(&arg, 1));
                let term = syntax::arg(&arg, 2);
                let r = resolve_simp_id_theorem_q(t.inner_mut(), &term)?;
                return match r.view() {
                    ResolveSimpIdResultView::Expr { e } => {
                        let name = crate::meta::basic::MetaOps::mk_fresh_id(meta(t));
                        let id = Origin::stx(name, arg.clone());
                        elab_decl_to_unfold_or_theorem(meta(t), index_config, &id, e, post, inv, kind)
                    }
                    ResolveSimpIdResultView::Simproc { decl_name } => {
                        // v4.33-v4.35 accept `←` on a simproc or an extension (spec 036).
                        if inv &&  true  {
                            let msg = crate::m!(
                                "Invalid `←` modifier: `",
                                crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
                                "` is a simproc"
                            );
                            return crate::tactic::calls::throw_error_at(meta(t), &syntax::arg(&arg, 1), msg);
                        }
                        Ok(ElabSimpArgResult::add_simproc(decl_name.clone(), post))
                    }
                    ResolveSimpIdResultView::Ext { ext1_q, ext2_q, .. } => {
                        if inv &&  true  {
                            let msg = crate::core::rt::message::of_str("Invalid `←` modifier: Cannot be used on a simp extension");
                            return crate::tactic::calls::throw_error_at(meta(t), &syntax::arg(&arg, 1), msg);
                        }
                        Ok(ElabSimpArgResult::ext(ext1_q.clone(), ext2_q.clone()))
                    }
                    _ => {
                        let name = crate::meta::basic::MetaOps::mk_fresh_id(meta(t));
                        let id = Origin::stx(name, arg.clone());
                        elab_simp_theorem(t.inner_mut(), index_config, &id, &term, post, inv)
                    }
                };
            }
            if k == *K_SIMP_STAR.get() {
                return Ok(ElabSimpArgResult::star());
            }
            super::elab_term::throw_unsupported_syntax()
            },
            |t, ex| {
                if t.recover() {
                    crate::core::rt::log::log_exception(meta(t), &ex)?;
                    Ok(ElabSimpArgResult::none())
                } else {
                    Err(ex)
                }
            },
        )
    })
}

/// `ElabSimpArgsResult`, as Rust has it.
pub struct ElabSimpArgsResultR {
    pub ctx: SimpContext,
    pub simprocs: LArray<Simprocs>,
    pub simp_args: Vec<(Syntax, ElabSimpArgResult)>,
}

/// `elabSimpArgs stx ctx simprocs eraseLocal kind ignoreStarArg`: the `[...]` arguments of a
/// `simp` call applied to the context and simprocs.
pub fn elab_simp_args(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    ctx: &SimpContext,
    simprocs: &LArray<Simprocs>,
    erase_local: bool,
    kind: SimpKind,
    ignore_star_arg: bool,
) -> TacticResult<ElabSimpArgsResultR> {
    use crate::tactic::runtime::TacticOps as _;
    if syntax::is_none(stx) {
        return Ok(ElabSimpArgsResultR {
            ctx: ctx.clone(),
            simprocs: simprocs.clone(),
            simp_args: Vec::new(),
        });
    }
    let stx2 = stx.clone();
    let (ctx2, simprocs2) = (ctx.clone(), simprocs.clone());
    let go = move |t: &mut TacticM<'_>| -> TacticResult<ElabSimpArgsResultR> {
        with_main_context(t, |t| {
            let zeta_delta_set = elab_simp_args_to_zeta_delta_set(t, &stx2, &ctx2)?;
            let zds = zeta_delta_set.clone();
            with_tracking_zeta_delta_set(t, zeta_delta_set, |t| {
                elab_simp_args_body(
                    t,
                    &stx2,
                    &ctx2,
                    &simprocs2,
                    erase_local,
                    kind,
                    ignore_star_arg,
                    &zds,
                )
            })
        })
    };
    if t.recover() {
        go(t)
    } else {
        // `Term.withoutErrToSorry` at `TacticM`: the term context with `errToSorry := false`.
        use crate::tactic::runtime::TacticCtxOps;
        use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
        let ctx = t.inner().ctx().clone().with_err_to_sorry(false);
        t.with_term_ctx_tactic(&ctx, go)
    }
}

/// The body of `elabSimpArgs`'s `go` under `withTrackingZetaDeltaSet`.
#[allow(clippy::too_many_arguments)]
fn elab_simp_args_body(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    ctx: &SimpContext,
    simprocs: &LArray<Simprocs>,
    erase_local: bool,
    kind: SimpKind,
    ignore_star_arg: bool,
    zeta_delta_set: &lean_types::lean_std::data::tree_set::basic::TreeSet<FVarId>,
) -> TacticResult<ElabSimpArgsResultR> {
    use crate::tactic::runtime::TacticCtxOps as _;
    use lean_types::init::meta_types::SimpConfigApi as _;
    use lean_types::lean::elab::tactic::simp::ElabSimpArgResultView as V;
    use lean_types::lean::meta::tactic::simp::simp_theorems as st;
    use lean_types::lean::meta::tactic::simp::simp_theorems::OriginView;
    let mut star_arg = false; // only after `*` can local declarations be erased
    let mut args: Vec<(Syntax, ElabSimpArgResult)> = Vec::new();
    let sep_args =
        slean_init::core_data::init::meta::defs::syntax_get_sep_args(&syntax::arg(stx, 1));
    let index_config = ctx.index_config().clone();
    for arg_stx in sep_args.iter() {
        let arg = elab_simp_arg(t, &index_config, erase_local || star_arg, kind, arg_stx)?;
        star_arg = !ignore_star_arg && (star_arg || matches!(arg.view(), V::Star));
        args.push((arg_stx.clone(), arg));
    }
    let mut thms_array: Vec<st::SimpTheorems> = ctx.simp_theorems().iter().cloned().collect();
    let mut thms = thms_array.first().cloned().unwrap_or_else(|| {
        crate::lean_globals::lean::meta::tactic::simp::simp_theorems::INST_INHABITED_SIMP_THEOREMS_DEFAULT
            .get()
            .clone()
    });
    let mut simprocs = simprocs.clone();
    for (r#ref, arg) in &args {
        match arg.view() {
            V::AddEntries { entries } => {
                for entry in entries.iter() {
                    thms = crate::simp::simp_theorems::exports::unerase_simp_entry(thms, entry);
                    thms = crate::simp::simp_theorems::exports::add_simp_entry(thms, entry.clone());
                }
            }
            V::AddLetToUnfold { fvar_id } => {
                thms = crate::simp::simp_theorems::exports::add_let_decl_to_unfold(
                    thms,
                    fvar_id.clone(),
                );
            }
            V::AddSimproc { simproc, post } => {
                simprocs = crate::simp::simproc::simprocs_array_add(
                    meta(t).inner_mut(),
                    simprocs,
                    simproc.clone(),
                    post,
                )?;
            }
            V::Erase { to_erase } => {
                if matches!(to_erase.view(), OriginView::Fvar { .. }) || ctx.config().auto_unfold()
                {
                    thms = crate::simp::simp_theorems::exports::erase_core(thms, to_erase.clone());
                } else {
                    let (th, er) = (thms.clone(), to_erase.clone());
                    // `SimpTheorems.erase` at `TacticM` (its `logWarning` is MetaM's, under the same ref).
                    thms = t.with_ref_tactic(r#ref, |t| {
                        crate::simp::simp_theorems::erase(meta(t), th, &er)
                    })?;
                }
            }
            V::EraseSimproc { to_erase } => {
                simprocs =
                    crate::simp::simproc::exports::simprocs_array_erase(simprocs, to_erase.clone());
            }
            V::Ext { ext1_q, ext2_q, .. } => {
                if let Some(simp_ext) = ext1_q.get() {
                    thms_array.push(
                        crate::simp::simp_theorems::exports::simp_extension_get_theorems(
                            meta(t).inner_mut(),
                            simp_ext,
                        )?,
                    );
                }
                if let Some(simproc_ext) = ext2_q.get() {
                    let s = crate::simp::simproc::exports::simproc_extension_get_simprocs(
                        meta(t).inner_mut(),
                        simproc_ext,
                    )?;
                    let mut v: Vec<Simprocs> = simprocs.iter().cloned().collect();
                    v.push(s);
                    simprocs = LArray::from_vec(v);
                }
            }
            _ => {}
        }
    }
    let used = crate::meta::basic_misc::exports::get_zeta_delta_fvar_ids(meta(t))?;
    let mut ctx = crate::simp::types::exports::context_set_zeta_delta_set(
        ctx.clone(),
        zeta_delta_set.clone(),
        used,
    );
    if thms_array.is_empty() {
        // `thmsArray.set! 0 thms` on an empty array leaves it unchanged.
    } else {
        thms_array[0] = thms;
    }
    ctx = crate::simp::types::exports::context_set_simp_theorems(ctx, LArray::from_vec(thms_array));
    if !ignore_star_arg && star_arg {
        ctx = apply_star_arg(meta(t), ctx)?;
    }
    Ok(ElabSimpArgsResultR {
        ctx,
        simprocs,
        simp_args: args,
    })
}

/// `elabSimpArgs.toZetaDeltaSet stx ctx`: with `zetaDelta := false`, the let-variables the
/// arguments name.
fn elab_simp_args_to_zeta_delta_set(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    ctx: &SimpContext,
) -> TacticResult<lean_types::lean_std::data::tree_set::basic::TreeSet<FVarId>> {
    use lean_types::init::meta_types::SimpConfigApi as _;
    use lean_types::lean::elab::tactic::simp::ResolveSimpIdResultView;
    use lean_types::lean::expr::ExprView;
    use slean_rt::containers::TreeSetExt as _;
    let empty = lean_types::lean_std::data::tree_set::basic::TreeSet::<FVarId>::empty();
    if ctx.config().zeta_delta() {
        return Ok(empty);
    }
    // `Term.withoutCheckDeprecated`: deprecated constants are not reported in this first pass.
    crate::tactic::elab::tactic::basic::without_check_deprecated(t, |t| {
        let mut s = empty;
        let sep_args =
            slean_init::core_data::init::meta::defs::syntax_get_sep_args(&syntax::arg(stx, 1));
        for arg in sep_args.iter() {
            if syntax::kind(arg) == *K_SIMP_LEMMA.get()
                && syntax::is_none(&syntax::arg(arg, 0))
                && syntax::is_none(&syntax::arg(arg, 1))
            {
                let term = syntax::arg(arg, 2);
                let r = resolve_simp_id_theorem_q(t.inner_mut(), &term)?;
                if let ResolveSimpIdResultView::Expr { e } = r.view() {
                    if let ExprView::Fvar { fvar_id } = e.view() {
                        let fvar_id = fvar_id.clone();
                        if crate::data::vocab::local_context::is_let(
                            &crate::meta::meta_basic::exports::fvar_id_get_decl(
                                meta(t),
                                fvar_id.clone(),
                            )?,
                            false,
                        ) {
                            s = s.insert(
                                |a, b| slean_rt::containers::name::quick_cmp(a.name(), b.name()),
                                fvar_id,
                            );
                        }
                    }
                }
            }
        }
        Ok(s)
    })
}

/// `elabSimpLocals thms kind`: every definition of the current file (but internal details and
/// instance-reducible ones) to unfold.
pub fn elab_simp_locals(
    m: &mut MetaM<'_>,
    thms: lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems,
    kind: SimpKind,
) -> MetaResult<lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems> {
    use crate::core::rt::core_m::CoreOps as _;
    #[allow(unused_imports)]
    use lean_types::lean::data::s_map::SMapApi as _;
    use lean_types::lean::declaration::ConstantInfoView;
    let env = m.inner().env().clone();
    let map2 = crate::env::environment::constants(env).map2().clone();
    let mut thms = thms;
    // `map₂.toList`: `foldl (fun ps k v => (k, v) :: ps) []`, so the fold's order reversed.
    let mut entries: Vec<(Name, lean_types::lean::declaration::ConstantInfo)> = {
        use lean_obj::Value as _;
        use slean_rt::containers::PersistentHashMapExt as _;
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
            Name,
            lean_types::lean::declaration::ConstantInfo,
        >::cast_ref(&map2)
        .foldl(Vec::new(), |mut v, k, c| {
            v.push((k.clone(), c.clone()));
            v
        })
    };
    entries.reverse();
    for (name, ci) in entries {
        if crate::data::data::name::is_internal_detail(name.clone())
            && !crate::core::private_name::is_private_name(&name)
        {
            continue;
        }
        if crate::env::reducibility_attrs::is_instance_reducible_core(
            m.inner().env().clone(),
            name.clone(),
        ) {
            continue;
        }
        if let ConstantInfoView::DefnInfo { .. } = ci.view() {
            let r = (|| -> MetaResult<lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems> {
                if kind == SimpKind::Dsimp {
                    Ok(crate::simp::simp_theorems::exports::add_decl_to_unfold_core(thms.clone(), name.clone()))
                } else {
                    let entries =
                        crate::simp::simp_theorems::exports::mk_simp_entry_of_decl_to_unfold(m, name.clone())?;
                    let mut th = thms.clone();
                    for entry in entries.iter() {
                        th = crate::simp::simp_theorems::exports::add_simp_entry(th, entry.clone());
                    }
                    Ok(th)
                }
            })();
            match r {
                Ok(th) => thms = th,
                Err(e)
                    if lean_obj::except::LeanException::is_interrupt(&e)
                        || lean_obj::except::LeanException::is_runtime(&e) =>
                {
                    return Err(e);
                }
                Err(_) => {} // Skip definitions that cannot be added.
            }
        }
    }
    Ok(thms)
}

/// `mkSimpContext stx eraseLocal kind ignoreStarArg simpTheorems`: the `Simp.Context`, simprocs
/// and discharger of a `simp`, `dsimp` or `simp_all` call.
pub fn mk_simp_context_full(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    erase_local: bool,
    kind: SimpKind,
    ignore_star_arg: bool,
    simp_theorems: &Obj,
) -> TacticResult<(MkSimpContextResult, Vec<(Syntax, ElabSimpArgResult)>)> {
    use lean_types::init::meta_types::SimpConfigApi as _;
    use lean_types::lean::elab::tactic::simp::{
        MkSimpContextResultApi as _, SimpConfigWithOptionsApi as _,
    };
    if !syntax::is_none(&syntax::arg(stx, 2)) {
        if kind == SimpKind::SimpAll {
            return crate::tactic::meta::tactic::util::throw_error(
                meta(t),
                crate::core::rt::message::of_str(
                    "Tactic `simp_all` does not support the `discharger` option",
                ),
            );
        }
        if kind == SimpKind::Dsimp {
            return crate::tactic::meta::tactic::util::throw_error(
                meta(t),
                crate::core::rt::message::of_str(
                    "Tactic `dsimp` does not support the `discharger` option",
                ),
            );
        }
    }
    let discharge_wrapper = mk_discharge_wrapper(t, &syntax::arg(stx, 2))?;
    let simp_only = !syntax::is_none(&syntax::arg(stx, SIMP_ONLY_POS));
    let mut simp_theorems = if simp_only {
        let mut s = crate::lean_globals::lean::meta::tactic::simp::simp_theorems::INST_INHABITED_SIMP_THEOREMS_DEFAULT.get().clone();
        for n in simp_only_builtins() {
            s = crate::simp::simp_theorems::exports::add_const(
                meta(t),
                s,
                n,
                true,
                false,
                lean_obj::Nat::small(1000),
            )?;
        }
        s
    } else {
        let f = Closure::from_obj(simp_theorems.clone());
        let r = f
            .call(meta(t).inner_mut(), vec![])
            .map_err(lean_types::lean::exception::Exception::from_obj)?;
        lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems::from_obj(r)
    };
    let simprocs = if simp_only {
        crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_SIMPROCS_DEFAULT
            .get()
            .clone()
    } else {
        crate::simp::simproc::exports::get_simprocs(meta(t).inner_mut())?
    };
    let congr_theorems = crate::simp::simp_congr_theorems::exports::get_simp_congr_theorems_core(
        meta(t).inner_mut(),
    )?;
    let cfg = elab_simp_config(t, &syntax::arg(stx, 1), kind)?;
    let (config, user_config) = (cfg.config().clone(), cfg.user_config().clone());
    if config.locals() {
        simp_theorems = elab_simp_locals(meta(t), simp_theorems, kind)?;
    }
    let ctx = crate::simp::types::exports::mk_context(
        meta(t),
        config,
        LArray::from_vec(vec![simp_theorems]),
        congr_theorems,
        user_config,
    )?;
    let r = elab_simp_args(
        t,
        &syntax::arg(stx, SIMP_PARAMS_POS),
        &ctx,
        &LArray::from_vec(vec![simprocs]),
        erase_local,
        kind,
        ignore_star_arg,
    )?;
    let simp_args_obj: LArray<lean_types::Prod<Syntax, ElabSimpArgResult>> = LArray::from_vec(
        r.simp_args
            .iter()
            .map(|(s, a)| lean_types::Prod::new(s.clone(), a.clone()))
            .collect(),
    );
    Ok((
        MkSimpContextResult::mk(r.ctx, r.simprocs, discharge_wrapper, simp_args_obj),
        r.simp_args,
    ))
}

/// `mkSimpOnly stx usedSimps`: the `simp only [...]` call equivalent to `stx` given the theorems
/// it used.
pub fn mk_simp_only(
    m: &mut MetaM<'_>,
    stx: &Syntax,
    used_simps: &lean_types::lean::meta::tactic::simp::types::UsedSimps,
) -> MetaResult<Syntax> {
    use crate::core::rt::core_m::CoreOps as _;
    use crate::meta::basic::MetaOps;
    use lean_types::lean::meta::tactic::simp::simp_theorems::OriginView;
    let is_simp_all = syntax::is_of_kind(stx, K_SIMP_ALL.get());
    let mut stx = stx.clone();
    let none = lean_types::init::prelude::SourceInfo::none();
    if syntax::is_none(&syntax::arg(&stx, 3)) {
        stx = slean_init::core_data::init::syntax::syntax_set_arg(
            stx,
            &lean_obj::Nat::small(3),
            slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(vec![
                Syntax::atom(none.clone(), lean_obj::LString::new("only")),
            ])),
        );
    }
    let mut args: Vec<Syntax> = Vec::new();
    let mut locals_or_star: Option<Vec<Name>> = Some(Vec::new());
    let lctx = m.lctx().clone();
    let env = m.inner().env().clone();
    let builtins = simp_only_builtins();
    for thm in crate::simp::types::exports::used_simps_to_array(used_simps).iter() {
        match thm.view() {
            OriginView::Decl {
                decl_name,
                post,
                inv,
            } => {
                let (decl_name, post, inv) = (decl_name.clone(), post, inv);
                if crate::env::environment::contains(env.clone(), decl_name.clone(), false)
                    && (inv || !builtins.contains(&decl_name))
                    && !crate::meta_match::match_::match_eqs_ext::exports::is_match_eqn_theorem(
                        env.clone(),
                        decl_name.clone(),
                    )
                {
                    let n =
                        crate::env::resolve_name::direct::unresolve_name_global_avoiding_locals(
                            m, &decl_name, false,
                        )?;
                    let decl = slean_init::core_data::init::meta::defs::mk_ident(n)
                        .raw()
                        .clone();
                    args.push(simp_lemma(m, post, inv, decl));
                } else if crate::simp::simproc::exports::is_builtin_simproc(
                    m.inner_mut(),
                    &decl_name,
                )? {
                    let decl = slean_init::core_data::init::meta::defs::mk_ident(decl_name)
                        .raw()
                        .clone();
                    args.push(simp_lemma(m, post, false, decl));
                }
            }
            OriginView::Fvar { fvar_id } => {
                if let Some(ldecl) =
                    crate::data::vocab::local_context::find_q(lctx.clone(), fvar_id.clone()).get()
                {
                    if is_simp_all && !crate::data::vocab::local_context::has_value(ldecl, false) {
                        continue;
                    }
                    locals_or_star = locals_or_star.and_then(|mut locals| {
                        let user_name = crate::data::vocab::local_context::user_name(ldecl);
                        let ok = !slean_init::core_data::init::meta::defs::name_is_inaccessible_user_name(
                            user_name.clone(),
                        ) && !slean_init::core_data::init::prelude::name_has_macro_scopes(&user_name)
                            && crate::data::vocab::local_context::find_from_user_name_q(
                                &lctx, &user_name,
                            )
                            .get()
                            .map(|d| crate::meta::basic::LocalDeclExt::fvar_id(d).clone())
                                == Some(crate::meta::basic::LocalDeclExt::fvar_id(ldecl).clone());
                        if ok {
                            locals.push(user_name);
                            Some(locals)
                        } else {
                            None
                        }
                    });
                }
            }
            OriginView::Stx { r#ref, .. } => {
                // simp theorems provided in the local invocation
                args.push(r#ref.clone());
            }
            OriginView::Other { .. } => {} // "special" simp lemmas, such as `simp_all`'s
        }
    }
    match locals_or_star {
        Some(locals) => {
            for id in locals {
                let i = quote_info(m);
                let ident = slean_init::core_data::init::meta::defs::mk_ident(id)
                    .raw()
                    .clone();
                args.push(Syntax::node(
                    i.clone(),
                    K_SIMP_LEMMA.get().clone(),
                    LArray::from_vec(vec![
                        null_node_i(&i, vec![]),
                        null_node_i(&i, vec![]),
                        ident,
                    ]),
                ));
            }
        }
        None => {
            let i = quote_info(m);
            args.push(Syntax::node(
                i.clone(),
                K_SIMP_STAR.get().clone(),
                LArray::from_vec(vec![Syntax::atom(i, lean_obj::LString::new("*"))]),
            ));
        }
    }
    Ok(set_simp_params(&stx, &args))
}

/// `SourceInfo.fromRef ref` of the current ref, as a quotation takes it.
fn quote_info(m: &MetaM<'_>) -> lean_types::init::prelude::SourceInfo {
    use crate::core::rt::core_m::CoreOps as _;
    slean_init::core_data::init::prelude::source_info_from_ref(&m.inner().ref_(), false)
}

/// A null node with the given info.
fn null_node_i(i: &lean_types::init::prelude::SourceInfo, args: Vec<Syntax>) -> Syntax {
    Syntax::node(
        i.clone(),
        crate::tactic::syntax::null_kind().clone(),
        LArray::from_vec(args),
    )
}

/// `(Parser.Tactic.simpLemma| $[↓]? $[←]? $decl:term)`.
fn simp_lemma(m: &MetaM<'_>, post: bool, inv: bool, decl: Syntax) -> Syntax {
    let i = quote_info(m);
    let pre = if post {
        null_node_i(&i, vec![])
    } else {
        null_node_i(
            &i,
            vec![Syntax::node(
                i.clone(),
                K_SIMP_PRE.get().clone(),
                LArray::from_vec(vec![Syntax::atom(i.clone(), lean_obj::LString::new("↓"))]),
            )],
        )
    };
    let arrow = if inv {
        null_node_i(
            &i,
            vec![Syntax::atom(i.clone(), lean_obj::LString::new("←"))],
        )
    } else {
        null_node_i(&i, vec![])
    };
    Syntax::node(
        i,
        K_SIMP_LEMMA.get().clone(),
        LArray::from_vec(vec![pre, arrow, decl]),
    )
}

/// `traceSimpCall stx usedSimps`: "Try this: simp only [...]" at the tactic.
pub fn trace_simp_call(
    m: &mut MetaM<'_>,
    stx: &Syntax,
    used_simps: &lean_types::lean::meta::tactic::simp::types::UsedSimps,
) -> MetaResult<()> {
    let s = mk_simp_only(m, stx, used_simps)?;
    let msg = crate::m!("Try this: ", crate::core::rt::message::of_syntax(&s), "");
    crate::core::rt::log::log_info_at(m, &syntax::arg(stx, 0), msg)
}

/// `warnUnusedSimpArgs simpArgs usedSimps`: the mask of the arguments the call used, as info for
/// the unused-simp-arguments linter.
pub fn warn_unused_simp_args(
    m: &mut MetaM<'_>,
    simp_args: &[(Syntax, ElabSimpArgResult)],
    used_simps: &lean_types::lean::meta::tactic::simp::types::UsedSimps,
) -> MetaResult<()> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::elab::tactic::simp::ElabSimpArgResultView as V;
    use lean_types::lean::meta::tactic::simp::simp_theorems::{
        Origin, OriginApi as _, SimpEntryView,
    };
    if simp_args.is_empty() {
        return Ok(());
    }
    let contains = |o: &Origin| crate::simp::types::exports::used_simps_contains(used_simps, o);
    let mut mask: Vec<lean_types::Boxed<bool>> = Vec::with_capacity(simp_args.len());
    for (_, arg) in simp_args {
        let used = match arg.view() {
            V::AddEntries { entries } => {
                let mut any = false;
                for entry in entries.iter() {
                    let u = match entry.view() {
                        SimpEntryView::Thm { a0: thm } => {
                            let id = warn_unused_simp_args_used_thm_id_of_simp_theorem(m, thm)?;
                            contains(&id)
                        }
                        SimpEntryView::ToUnfold { a0: decl_name } => {
                            contains(&Origin::decl(decl_name.clone(), true, false))
                        }
                        SimpEntryView::ToUnfoldThms { a1: thms, .. } => thms
                            .iter()
                            .any(|d| contains(&Origin::decl(d.clone(), true, false))),
                    };
                    if u {
                        any = true;
                        break;
                    }
                }
                any
            }
            V::AddSimproc { simproc, post } => {
                contains(&Origin::decl(simproc.clone(), post, false))
            }
            V::AddLetToUnfold { fvar_id } => contains(&Origin::fvar(fvar_id.clone())),
            _ => true, // not supported yet
        };
        mask.push(lean_types::Boxed::new(used));
    }
    let r#ref = m.inner().ref_();
    push_unused_simp_args_info(m, r#ref, LArray::from_vec(mask));
    Ok(())
}

/// `pushUnusedSimpArgsInfo simpStx mask`: a custom info leaf whose `Dynamic` value is the mask
/// (`UnusedSimpArgsInfo`, represented by its one field), for the `unusedSimpArgs` linter.
fn push_unused_simp_args_info(
    m: &mut MetaM<'_>,
    simp_stx: Syntax,
    mask: LArray<lean_types::Boxed<bool>>,
) {
    use lean_types::lean::elab::info_tree::types::{
        CustomInfo, CustomInfoApi as _, Info, InfoApi as _,
    };
    // `Dynamic.mk`: the type's `TypeName` (its name) paired with the value.
    // v4.37's constants module does not close over this instance (spec 036 FR4): its name, as
    // before v4.36.
    let type_name = crate::core::rt::names::name(&["Lean", "Elab", "Tactic", "UnusedSimpArgsInfo"]);
    let value = lean_types::Prod::new(type_name, mask).into_obj();
    let info = Info::of_custom_info(CustomInfo::mk(simp_stx, value));
    crate::elab::info_tree::main::push_info_leaf(m, info);
}

/// `warnUnusedSimpArgs.usedThmIdOfSimpTheorem thm`: an equation theorem's use counts for its
/// declaration.
fn warn_unused_simp_args_used_thm_id_of_simp_theorem(
    m: &mut MetaM<'_>,
    thm: &lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorem,
) -> MetaResult<lean_types::lean::meta::tactic::simp::simp_theorems::Origin> {
    use lean_types::lean::meta::tactic::simp::simp_theorems::{
        Origin, OriginApi as _, OriginView, SimpTheoremApi as _,
    };
    let thm_id = thm.origin().clone();
    if let OriginView::Decl {
        decl_name,
        post,
        inv: false,
    } = thm_id.view()
    {
        if let Some(d) = crate::meta::eqns::exports::is_eqn_thm_q(m.inner_mut(), decl_name)?.get() {
            return Ok(Origin::decl(d.clone(), post, false));
        }
    }
    Ok(thm_id)
}

/// `withLoopChecking r k`: `k`; on a (nested) `maxRecDepth` exception, the loop check runs
/// forced before the exception is rethrown; otherwise it runs unforced.
fn with_loop_checking<R>(
    t: &mut TacticM<'_>,
    r: &MkSimpContextResult,
    k: impl FnOnce(&mut TacticM<'_>) -> TacticResult<R>,
) -> TacticResult<R> {
    let x = match k(t) {
        Ok(x) => x,
        Err(e) => {
            let nested = crate::elab::linter::unused_variables::message_has_tag(
                &crate::env::exception::to_message_data(e.clone()),
                &|n: &Name| *n == *TAG_NESTED_MAX_REC_DEPTH.get(),
            );
            if crate::env::exception::is_max_rec_depth(e.clone()) || nested {
                with_loop_checking_go(t, r, true)?;
            }
            return Err(e);
        }
    };
    with_loop_checking_go(t, r, false)?;
    Ok(x)
}

/// `withLoopChecking.go force` (`liftMetaM`): `Simp.checkLoops` with the default methods over the
/// context's simprocs, on each theorem each simp argument added, at that argument's syntax.
fn with_loop_checking_go(
    t: &mut TacticM<'_>,
    r: &MkSimpContextResult,
    force: bool,
) -> TacticResult<()> {
    use lean_types::lean::elab::tactic::simp::MkSimpContextResultApi as _;
    let m = meta(t);
    for p in r.simp_args().iter() {
        let (r#ref, arg) = (p.fst(), p.snd());
        for thm in elab_simp_arg_result_simp_theorems(arg).iter() {
            let methods = crate::simp::rewrite::mk_default_methods_core(r.simprocs().clone());
            with_ref_meta(m, r#ref, |m| {
                crate::simp::loop_protection::check_loops(
                    m,
                    force,
                    r.ctx().clone(),
                    methods,
                    thm.clone(),
                )
            })?;
        }
    }
    Ok(())
}

/// `withRef ref x` at `MetaM`: `x` with the core context's reference replaced (`replaceRef`).
fn with_ref_meta<R>(m: &mut MetaM<'_>, r: &Syntax, f: impl FnOnce(&mut MetaM<'_>) -> R) -> R {
    use lean_types::lean::core_m::ContextApi as _;
    let core_ctx = m.inner().ctx().clone();
    let new_ref = slean_init::core_data::init::prelude::replace_ref(r, core_ctx.r#ref());
    let core_ctx = core_ctx.with_ref(new_ref);
    m.with_inner(|core| core.rebind(&core_ctx), |m| f(m))
}

/// `evalSimp stx`: the `simp` tactic.
pub fn eval_simp(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let stx = stx.clone();
    with_main_context(t, move |t| {
        with_simp_diagnostics(t, move |t| {
            use lean_types::init::meta_types::SimpConfigApi as _;
            let get_thms = Closure::from_monadic_fn::<lean_types::monad::CoreFamily>(0, |m, _| {
                crate::simp::attr::exports::get_simp_theorems(m)
                    .map(|v| v.into_obj())
                    .map_err(|e| e.into_obj())
            });
            let (r, simp_args) =
                mk_simp_context_full(t, &stx, false, SimpKind::Simp, false, &get_thms.into_obj())?;
            if r.ctx().config().suggestions() {
                return crate::tactic::meta::tactic::util::throw_error(
                    meta(t),
                    crate::core::rt::message::of_str(
                        "+suggestions requires using simp? instead of simp",
                    ),
                );
            }
            let (ctx, simprocs) = (r.ctx().clone(), r.simprocs().clone());
            let loc = super::location::expand_opt_location(&syntax::arg(&stx, 5));
            let r2 = r.clone();
            let stats = discharge_wrapper_with(t, r.discharge_wrapper(), move |t, discharge| {
                with_loop_checking(t, &r2, |t| {
                    simp_location(t, &ctx, &simprocs, discharge, &loc)
                })
            })?;
            after_simp(t, &stx, &simp_args, &stats)?;
            Ok(stats.diag().clone())
        })
    })
}

/// The end of `evalSimp`/`evalSimpAll`: the `simp only` trace, or the unused-arguments info.
fn after_simp(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    simp_args: &[(Syntax, ElabSimpArgResult)],
    stats: &Stats,
) -> TacticResult<()> {
    use crate::core::rt::core_m::CoreOps as _;
    use crate::tactic::runtime::TacticCtxOps as _;
    let opts = meta(t).inner().options().clone();
    if crate::core::rt::options::get_bool(&opts, OPT_SIMP_TRACE.get(), false) {
        return trace_simp_call(meta(t), stx, stats.used_theorems());
    }
    // `getLinterOptions` at `TacticM`: the core options with the environment's linter sets.
    let lopts = {
        use crate::core::rt::core_m::CoreOps as _;
        let core = meta(t).inner();
        crate::elab::linter::sets::to_linter_options(&core.env(), core.options().clone())
    };
    if crate::elab::linter::entries::get_linter_value(
        crate::lean_globals::lean::elab::tactic::simp::UNUSED_SIMP_ARGS.get(),
        &lopts,
    ) {
        t.with_ref_tactic(stx, |t| {
            warn_unused_simp_args(meta(t), simp_args, stats.used_theorems())
        })?;
    }
    Ok(())
}

/// `evalSimpAll stx`: the `simp_all` tactic.
pub fn eval_simp_all(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let stx = stx.clone();
    with_main_context(t, move |t| {
        with_simp_diagnostics(t, move |t| {
            use lean_types::init::meta_types::SimpConfigApi as _;
            let target = crate::tactic::elab::tactic::basic::exports::get_main_target(t)?;
            super::rewrite::with_instances_type_check_note_tactic(t, &target, |t| {
                let get_thms =
                    Closure::from_monadic_fn::<lean_types::monad::CoreFamily>(0, |m, _| {
                        crate::simp::attr::exports::get_simp_theorems(m)
                            .map(|v| v.into_obj())
                            .map_err(|e| e.into_obj())
                    });
                let (r, simp_args) = mk_simp_context_full(
                    t,
                    &stx,
                    true,
                    SimpKind::SimpAll,
                    true,
                    &get_thms.into_obj(),
                )?;
                if r.ctx().config().suggestions() {
                    return crate::tactic::meta::tactic::util::throw_error(
                        meta(t),
                        crate::core::rt::message::of_str(
                            "+suggestions requires using simp_all? instead of simp_all",
                        ),
                    );
                }
                let (ctx, simprocs) = (r.ctx().clone(), r.simprocs().clone());
                let (result, stats) = with_loop_checking(t, &r, |t| {
                    let g = get_main_goal(t)?;
                    let empty =
                        crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
                            .get()
                            .clone();
                    crate::simp::simp_all::simp_all(meta(t), g, ctx, simprocs, &empty)
                })?;
                match result {
                    None => replace_main_goal(t, &List::nil())?,
                    Some(g) => replace_main_goal(t, &List::from_vec(vec![g]))?,
                }
                after_simp(t, &stx, &simp_args, &stats)?;
                Ok(stats.diag().clone())
            })
        })
    })
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    // ---- tactic-meta track ----

    /// `elabSimpConfigCore` (`make_elab_simp_config elabSimpConfigCore Simp.Config`).
    #[lean_obj::lean_export("Lean.Elab.Tactic.elabSimpConfigCore", boxed, red_arg(x0, x1, x2, x3 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn elab_simp_config_core(
        t: &mut TacticM<'_>,
        opt_config: Syntax,
        init_config: lean_types::init::meta_types::SimpConfig,
        init_user_config: lean_types::lean::data::options::Options,
    ) -> TacticResult<lean_types::lean::elab::tactic::simp::SimpConfigWithOptions> {
        crate::tactic::init_ports();
        super::elab_simp_config_core(t, opt_config, init_config, init_user_config)
    }

    /// `elabSimpConfigCtxCore` (`make_elab_simp_config elabSimpConfigCtxCore Simp.ConfigCtx`).
    #[lean_obj::lean_export("Lean.Elab.Tactic.elabSimpConfigCtxCore", boxed, red_arg(x0, x1, x2, x3 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn elab_simp_config_ctx_core(
        t: &mut TacticM<'_>,
        opt_config: Syntax,
        init_config: lean_types::init::meta_types::ConfigCtx,
        init_user_config: lean_types::lean::data::options::Options,
    ) -> TacticResult<lean_types::lean::elab::tactic::simp::SimpConfigWithOptions> {
        crate::tactic::init_ports();
        super::elab_simp_config_ctx_core(t, opt_config, init_config, init_user_config)
    }

    /// `elabDSimpConfigCore` (`private declare_config_elab elabDSimpConfigCore
    /// DSimp.ConfigWithOptions`).
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.elabDSimpConfigCore", boxed, red_arg(x0, x1, x2, x3 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn elab_d_simp_config_core(
        t: &mut TacticM<'_>,
        cfg: Syntax,
        init: lean_types::lean::elab::tactic::simp::DSimpConfigWithOptions,
        log: bool,
    ) -> TacticResult<lean_types::lean::elab::tactic::simp::DSimpConfigWithOptions> {
        crate::tactic::init_ports();
        super::elab_d_simp_config_core(t, cfg, init, log)
    }

    fn args_vec(
        a: &LArray<lean_types::Prod<Syntax, ElabSimpArgResult>>,
    ) -> Vec<(Syntax, ElabSimpArgResult)> {
        use lean_types::ProdApi as _;
        a.iter()
            .map(|p| (p.fst().clone(), p.snd().clone()))
            .collect()
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.tacticToDischarge", boxed, red_arg(x0, x3 borrowed, x4 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn tactic_to_discharge(
        t: &mut TacticM<'_>,
        tactic_code: Syntax,
    ) -> TacticResult<lean_types::Prod<Obj, Obj>> {
        super::tactic_to_discharge(t, &tactic_code).map(|(r, d)| lean_types::Prod::new(r, d))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.elabSimpConfig", boxed, red_arg(x0, x1, x2 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed, repr(x1 = u8))]
    pub fn elab_simp_config(
        t: &mut TacticM<'_>,
        opt_config: Syntax,
        kind: SimpKind,
    ) -> TacticResult<lean_types::lean::elab::tactic::simp::SimpConfigWithOptions> {
        super::elab_simp_config(t, &opt_config, kind)
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.mkDischargeWrapper", boxed, red_arg(x0 borrowed, x3 borrowed, x4 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn mk_discharge_wrapper(
        t: &mut TacticM<'_>,
        opt_discharge_syntax: &Syntax,
    ) -> TacticResult<DischargeWrapper> {
        super::mk_discharge_wrapper(t, opt_discharge_syntax)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.resolveSimpIdTheorem?",
        boxed
    )]
    pub fn resolve_simp_id_theorem_q(
        m: &mut lean_types::monad::TermM<'_>,
        simp_arg_term: lean_types::init::prelude::TSyntax,
    ) -> TacticResult<lean_types::lean::elab::tactic::simp::ResolveSimpIdResult> {
        {
            use lean_types::init::prelude::TSyntaxApi as _;
            super::resolve_simp_id_theorem_q(m, simp_arg_term.raw())
        }
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.resolveSimpIdTheorem?.isSimproc?", boxed, red_arg(x0, x4 borrowed, void), red_arg_boxed)]
    pub fn resolve_simp_id_theorem_q_is_simproc_q(
        m: &mut MetaM<'_>,
        e: lean_types::lean::expr::Expr,
    ) -> MetaResult<lean_types::Option<Name>> {
        super::is_simproc_q(m, &e).map(lean_types::Option::from_option)
    }

    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.elabDeclToUnfoldOrTheorem", boxed, repr(x5 = u8))]
    pub fn elab_decl_to_unfold_or_theorem(
        m: &mut MetaM<'_>,
        config: lean_types::lean::meta::basic::ConfigWithKey,
        id: lean_types::lean::meta::tactic::simp::simp_theorems::Origin,
        e: lean_types::lean::expr::Expr,
        post: bool,
        inv: bool,
        kind: SimpKind,
    ) -> MetaResult<ElabSimpArgResult> {
        super::elab_decl_to_unfold_or_theorem(m, &config, &id, &e, post, inv, kind)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.elabSimpTheorem",
        boxed
    )]
    pub fn elab_simp_theorem(
        m: &mut lean_types::monad::TermM<'_>,
        config: lean_types::lean::meta::basic::ConfigWithKey,
        id: lean_types::lean::meta::tactic::simp::simp_theorems::Origin,
        stx: Syntax,
        post: bool,
        inv: bool,
    ) -> TacticResult<ElabSimpArgResult> {
        super::elab_simp_theorem(m, &config, &id, &stx, post, inv)
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.elabSimpArg", boxed, repr(x2 = u8))]
    pub fn elab_simp_arg(
        t: &mut TacticM<'_>,
        index_config: lean_types::lean::meta::basic::ConfigWithKey,
        erase_local: bool,
        kind: SimpKind,
        arg: Syntax,
    ) -> TacticResult<ElabSimpArgResult> {
        super::elab_simp_arg(t, &index_config, erase_local, kind, &arg)
    }

    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Elab.Tactic.elabSimpArgs", boxed, repr(x4 = u8))]
    pub fn elab_simp_args(
        t: &mut TacticM<'_>,
        stx: Syntax,
        ctx: SimpContext,
        simprocs: LArray<Simprocs>,
        erase_local: bool,
        kind: SimpKind,
        ignore_star_arg: bool,
    ) -> TacticResult<lean_types::lean::elab::tactic::simp::ElabSimpArgsResult> {
        use lean_types::lean::elab::tactic::simp::ElabSimpArgsResultApi as _;
        let r =
            super::elab_simp_args(t, &stx, &ctx, &simprocs, erase_local, kind, ignore_star_arg)?;
        Ok(
            lean_types::lean::elab::tactic::simp::ElabSimpArgsResult::mk(
                r.ctx,
                r.simprocs,
                LArray::from_vec(
                    r.simp_args
                        .into_iter()
                        .map(|(s, a)| lean_types::Prod::new(s, a))
                        .collect(),
                ),
            ),
        )
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.elabSimpArgs.toZetaDeltaSet",
        boxed
    )]
    pub fn elab_simp_args_to_zeta_delta_set(
        t: &mut TacticM<'_>,
        stx: &Syntax,
        ctx: &SimpContext,
    ) -> TacticResult<lean_types::lean_std::data::tree_set::basic::TreeSet<FVarId>> {
        super::elab_simp_args_to_zeta_delta_set(t, stx, ctx)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.elabSimpLocals", boxed, repr(x1 = u8))]
    pub fn elab_simp_locals(
        m: &mut MetaM<'_>,
        thms: lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems,
        kind: SimpKind,
    ) -> MetaResult<lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems> {
        super::elab_simp_locals(m, thms, kind)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.mkSimpContext", boxed, repr(x2 = u8))]
    pub fn mk_simp_context(
        t: &mut TacticM<'_>,
        stx: &Syntax,
        erase_local: bool,
        kind: SimpKind,
        ignore_star_arg: bool,
        simp_theorems: Obj,
    ) -> TacticResult<MkSimpContextResult> {
        super::mk_simp_context_full(t, stx, erase_local, kind, ignore_star_arg, &simp_theorems)
            .map(|(r, _)| r)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.mkSimpOnly", boxed)]
    pub fn mk_simp_only(
        m: &mut MetaM<'_>,
        stx: Syntax,
        used_simps: &lean_types::lean::meta::tactic::simp::types::UsedSimps,
    ) -> MetaResult<Syntax> {
        super::mk_simp_only(m, &stx, used_simps)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.traceSimpCall", boxed)]
    pub fn trace_simp_call(
        m: &mut MetaM<'_>,
        stx: Syntax,
        used_simps: &lean_types::lean::meta::tactic::simp::types::UsedSimps,
    ) -> MetaResult<()> {
        super::trace_simp_call(m, &stx, used_simps)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.warnUnusedSimpArgs", boxed)]
    pub fn warn_unused_simp_args(
        m: &mut MetaM<'_>,
        simp_args: &LArray<lean_types::Prod<Syntax, ElabSimpArgResult>>,
        used_simps: &lean_types::lean::meta::tactic::simp::types::UsedSimps,
    ) -> MetaResult<()> {
        super::warn_unused_simp_args(m, &args_vec(simp_args), used_simps)
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.warnUnusedSimpArgs.usedThmIdOfSimpTheorem", boxed, red_arg(x0, x4 borrowed, void), red_arg_boxed)]
    pub fn warn_unused_simp_args_used_thm_id_of_simp_theorem(
        m: &mut MetaM<'_>,
        thm: lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorem,
    ) -> MetaResult<lean_types::lean::meta::tactic::simp::simp_theorems::Origin> {
        super::warn_unused_simp_args_used_thm_id_of_simp_theorem(m, &thm)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.simp",
        decl = "Lean.Elab.Tactic.evalSimp",
        lean_src = "Lean/Elab/Tactic/Simp.lean:432",
        range = "432:42-438:19",
        selection = "432:46-432:54"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalSimp", boxed)]
    pub fn eval_simp(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        super::eval_simp(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.simpAll",
        decl = "Lean.Elab.Tactic.evalSimpAll",
        lean_src = "Lean/Elab/Tactic/Simp.lean:440",
        range = "440:45-448:19",
        selection = "440:49-440:60"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalSimpAll", boxed)]
    pub fn eval_simp_all(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        super::eval_simp_all(t, &stx)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.isSimpOnly", boxed)]
    pub fn is_simp_only(stx: lean_types::init::prelude::TSyntax) -> bool {
        crate::tactic::init_ports();
        super::is_simp_only(&Syntax::from_obj(stx.into_obj()))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.getSimpParams", boxed)]
    pub fn get_simp_params(stx: &lean_types::init::prelude::TSyntax) -> LArray<Syntax> {
        crate::tactic::init_ports();
        LArray::from_vec(super::get_simp_params(&Syntax::from_obj(
            stx.clone().into_obj(),
        )))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.setSimpParams", boxed)]
    pub fn set_simp_params(
        stx: lean_types::init::prelude::TSyntax,
        params: &LArray<Syntax>,
    ) -> lean_types::init::prelude::TSyntax {
        crate::tactic::init_ports();
        let v: Vec<Syntax> = params.iter().cloned().collect();
        let r = super::set_simp_params(&Syntax::from_obj(stx.into_obj()), &v);
        lean_types::init::prelude::TSyntax::from_obj(r.into_obj())
    }

    #[lean_obj::lean_export("Lean.Parser.Tactic.getSimpArgs?")]
    pub fn get_simp_args_q(stx: Syntax) -> lean_types::Option<LArray<Syntax>> {
        crate::tactic::init_ports();
        lean_types::Option::from_option(super::get_simp_args_q(&stx).map(LArray::from_vec))
    }

    #[lean_obj::lean_export("Lean.Parser.Tactic.getDSimpArgs?")]
    pub fn get_dsimp_args_q(stx: Syntax) -> lean_types::Option<LArray<Syntax>> {
        crate::tactic::init_ports();
        lean_types::Option::from_option(super::get_dsimp_args_q(&stx).map(LArray::from_vec))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.ElabSimpArgResult.simpTheorems", boxed)]
    pub fn simp_theorems(
        r: &ElabSimpArgResult,
    ) -> LArray<lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorem> {
        crate::tactic::init_ports();
        super::elab_simp_arg_result_simp_theorems(r)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Simp.DischargeWrapper.with", erased = [0], boxed, red_arg(x1 borrowed, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn discharge_wrapper_with(
        t: &mut TacticM<'_>,
        w: &DischargeWrapper,
        x: Obj,
    ) -> TacticResult<Obj> {
        crate::tactic::init_ports();
        super::discharge_wrapper_with(t, w, |t, d| {
            Closure::from_obj(x)
                .call(t, vec![lean_types::Option::from_option(d).into_obj()])
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.withSimpDiagnostics", boxed)]
    pub fn with_simp_diagnostics(t: &mut TacticM<'_>, x: Obj) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::with_simp_diagnostics(t, |t| {
            Closure::from_obj(x)
                .call(t, Vec::new())
                .map(Diagnostics::from_obj)
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.simpLocation", boxed)]
    pub fn simp_location(
        t: &mut TacticM<'_>,
        ctx: SimpContext,
        simprocs: LArray<Simprocs>,
        discharge: lean_types::Option<Obj>,
        loc: Location,
    ) -> TacticResult<Stats> {
        crate::tactic::init_ports();
        super::simp_location(t, &ctx, &simprocs, discharge.get().cloned(), &loc)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.simpLocation.go",
        boxed
    )]
    pub fn simp_location_go(
        t: &mut TacticM<'_>,
        ctx: SimpContext,
        simprocs: LArray<Simprocs>,
        discharge: lean_types::Option<Obj>,
        fvar_ids: LArray<FVarId>,
        simplify_target: bool,
    ) -> TacticResult<Stats> {
        crate::tactic::init_ports();
        super::simp_location_go(
            t,
            &ctx,
            &simprocs,
            discharge.get().cloned(),
            &fvar_ids,
            simplify_target,
        )
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.dsimpLocation", boxed)]
    pub fn dsimp_location(
        t: &mut TacticM<'_>,
        ctx: SimpContext,
        simprocs: LArray<Simprocs>,
        loc: Location,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::dsimp_location(t, &ctx, &simprocs, &loc)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.dsimpLocation.go",
        boxed
    )]
    pub fn dsimp_location_go(
        t: &mut TacticM<'_>,
        ctx: SimpContext,
        simprocs: LArray<Simprocs>,
        fvar_ids: LArray<FVarId>,
        simplify_target: bool,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::dsimp_location_go(t, &ctx, &simprocs, &fvar_ids, simplify_target)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.applyStarArg",
        boxed
    )]
    pub fn apply_star_arg(m: &mut MetaM<'_>, ctx: SimpContext) -> MetaResult<SimpContext> {
        crate::tactic::init_ports();
        super::apply_star_arg(m, ctx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.dsimp",
        decl = "Lean.Elab.Tactic.evalDSimp",
        lean_src = "Lean/Elab/Tactic/Simp.lean:470",
        range = "470:43-472:55",
        selection = "470:47-470:56"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalDSimp", boxed)]
    pub fn eval_dsimp(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_dsimp(t, &stx)
    }
}

// ---------------------------------------------------------------------------------------------
use crate::tactic::runtime::TacticOps as _;

// The configuration elaborators of `Lean/Elab/Tactic/Simp.lean` through the shared
// configuration elaborator (`crate::elab::config_eval::engine`, spec 002 FR20).

fn simple_name(parts: &[&str]) -> Name {
    parts.iter().fold(Name::anonymous(), |n, p| {
        Name::str(n, lean_obj::LString::new(p))
    })
}

/// The `option user`, `option user.*` and `option userConfig` handlers `elabSimpConfigAux` and
/// `elabDSimpConfigCore` share: `user_proj` is the structure's `userConfig` projection,
/// `user_config`/`with_user_config` read and update that field. The handlers capture only static
/// data (they sit in an `EvalConfigItem` object).
fn user_option_handlers(
    user_proj: &'static [&'static str],
    user_config: fn(&Obj) -> lean_types::lean::data::options::Options,
    with_user_config: fn(Obj, lean_types::lean::data::options::Options) -> Obj,
) -> Vec<crate::elab::config_eval::engine::Handler> {
    use crate::elab::config_eval::engine::{Handler, HandlerFn};
    use crate::elab::config_eval::{basic, extra};
    use std::sync::Arc;
    let err = |text: &'static str| -> HandlerFn {
        Arc::new(move |m, _cfg, item| {
            basic::add_const_info(m, item, &simple_name(user_proj))?;
            let msg = calls::string_to_message_data(text);
            calls::throw_error_at(m.inner_mut(), &basic::root(item), msg)
        })
    };
    vec![
        Handler {
            key: "user",
            wildcard: false,
            body: err("User options are of the form `user.optionName`"),
        },
        Handler {
            key: "user",
            wildcard: true,
            body: Arc::new(move |m, cfg, item| {
                basic::add_const_info(m, item, &simple_name(user_proj))?;
                let shifted = basic::shift(item.clone());
                let opts = extra::eval_set_options(
                    m,
                    &simple_name(&["tactic", "simp", "user"]),
                    user_config(&cfg),
                    &shifted,
                )?;
                Ok(with_user_config(cfg, opts))
            }),
        },
        Handler {
            key: "userConfig",
            wildcard: false,
            body: err(
                "Cannot set `userConfig` directly. User options are of the form `user.optionName`",
            ),
        },
    ]
}

/// `elabSimpConfigAux optConfig init evalConfig` (`private declare_config_elab elabSimpConfigAux
/// Simp.ConfigWithOptions (evalConfig : Term → TermElabM Meta.Simp.Config) where …`).
fn elab_simp_config_aux(
    t: &mut TacticM<'_>,
    opt_config: Syntax,
    init: lean_types::lean::elab::tactic::simp::SimpConfigWithOptions,
    eval_config: fn(&mut lean_types::monad::TermM<'_>, &Syntax) -> TacticResult<Obj>,
) -> TacticResult<lean_types::lean::elab::tactic::simp::SimpConfigWithOptions> {
    elab_simp_config_aux_log(t, opt_config, init, eval_config, true)
}

/// `elabSimpConfigAux` with its `logExceptions` argument: errors are logged (and the option
/// skipped) when it is set and the tactic framework recovers.
fn elab_simp_config_aux_log(
    t: &mut TacticM<'_>,
    opt_config: Syntax,
    init: lean_types::lean::elab::tactic::simp::SimpConfigWithOptions,
    eval_config: fn(&mut lean_types::monad::TermM<'_>, &Syntax) -> TacticResult<Obj>,
    log_exceptions: bool,
) -> TacticResult<lean_types::lean::elab::tactic::simp::SimpConfigWithOptions> {
    use crate::elab::config_eval::engine::{Handler, View};
    use lean_types::lean::elab::tactic::simp::{
        SimpConfigWithOptions, SimpConfigWithOptionsApi as _,
    };
    use std::sync::Arc;
    let log = log_exceptions && t.recover();
    let mut handlers = vec![Handler {
        key: "config",
        wildcard: false,
        body: Arc::new(move |m, cfg, item| {
            use lean_types::lean::elab::config_eval::types::ConfigItemApi as _;
            let config = eval_config(m, item.value())?;
            Ok(SimpConfigWithOptions::from_obj(cfg)
                .with_config(lean_types::init::meta_types::SimpConfig::from_obj(config))
                .into_obj())
        }),
    }];
    handlers.extend(user_option_handlers(
        &["Lean", "Meta", "Simp", "ConfigWithOptions", "userConfig"],
        |c| {
            SimpConfigWithOptions::from_obj(c.clone())
                .user_config()
                .clone()
        },
        |c, o| {
            SimpConfigWithOptions::from_obj(c)
                .with_user_config(o)
                .into_obj()
        },
    ));
    let view = View {
        omit: vec!["userConfig"],
        handlers,
    };
    let c = t.inner_mut().inner_mut().inner_mut();
    crate::elab::config_eval::engine::elab_config(
        c,
        &<SimpConfigWithOptions as lean_types::derive_config::LeanConfigTy>::TY,
        &view,
        opt_config,
        init.into_obj(),
        log,
    )
    .map(SimpConfigWithOptions::from_obj)
}

thread_local! {
    /// The `evalConfig` closures of the exported `elabSimpConfigAux` calls in progress (innermost
    /// last): config_eval's handlers are `Send + Sync`, so the handler reads the Lean closure here.
    static EVAL_CONFIG_CLOSURES: std::cell::RefCell<Vec<Obj>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// The innermost exported `elabSimpConfigAux` call's `evalConfig item.value`.
fn eval_config_closure(m: &mut lean_types::monad::TermM<'_>, stx: &Syntax) -> TacticResult<Obj> {
    let f = EVAL_CONFIG_CLOSURES
        .with(|s| s.borrow().last().cloned())
        .expect("an exported elabSimpConfigAux call's evalConfig");
    lean_obj::closure::Closure::from_obj(f)
        .call(m, vec![stx.clone().into_obj()])
        .map_err(lean_types::lean::exception::Exception::from_obj)
}

/// The export of `elabSimpConfigAux evalConfig optConfig init logExceptions` (private): the
/// shared elaborator with `evalConfig` the caller's `Term → TermElabM Simp.Config` closure.
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.elabSimpConfigAux", boxed, red_arg(x0, x1, x2, x3, x4 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn entry_elab_simp_config_aux(
    t: &mut TacticM<'_>,
    eval_config: Obj,
    opt_config: Syntax,
    init: lean_types::lean::elab::tactic::simp::SimpConfigWithOptions,
    log_exceptions: bool,
) -> TacticResult<lean_types::lean::elab::tactic::simp::SimpConfigWithOptions> {
    EVAL_CONFIG_CLOSURES.with(|s| s.borrow_mut().push(eval_config));
    let r = elab_simp_config_aux_log(t, opt_config, init, eval_config_closure, log_exceptions);
    EVAL_CONFIG_CLOSURES.with(|s| s.borrow_mut().pop());
    r
}

/// `evalExprWithElab c : TermElabM Simp.Config` through its derived `EvalExpr` instance
/// (`private local ensure_eval_expr_instance Simp.Config`).
fn eval_simp_config_expr(m: &mut lean_types::monad::TermM<'_>, stx: &Syntax) -> TacticResult<Obj> {
    crate::elab::config_eval::engine::eval_expr_with_elab_derived(
        m,
        &<lean_types::init::meta_types::SimpConfig as lean_types::derive_config::LeanConfigTy>::TY,
        stx,
    )
}

/// `evalExprWithElab c : TermElabM Simp.ConfigCtx` through its derived `EvalExpr` instance.
fn eval_simp_config_ctx_expr(
    m: &mut lean_types::monad::TermM<'_>,
    stx: &Syntax,
) -> TacticResult<Obj> {
    crate::elab::config_eval::engine::eval_expr_with_elab_derived(
        m,
        &<lean_types::init::meta_types::ConfigCtx as lean_types::derive_config::LeanConfigTy>::TY,
        stx,
    )
}

/// `evalExprWithElab c : TermElabM DSimp.Config` through its derived `EvalExpr` instance.
fn eval_d_simp_config_expr(
    m: &mut lean_types::monad::TermM<'_>,
    stx: &Syntax,
) -> TacticResult<Obj> {
    crate::elab::config_eval::engine::eval_expr_with_elab_derived(
        m,
        &<lean_types::init::meta_types::DSimpConfig as lean_types::derive_config::LeanConfigTy>::TY,
        stx,
    )
}

/// `elabSimpConfigCore optConfig initConfig initUserConfig` (`make_elab_simp_config
/// elabSimpConfigCore Simp.Config`): `elabSimpConfigAux` over `{ initConfig with userConfig :=
/// initUserConfig }`, the `(config := …)` value evaluated as a `Simp.Config`.
pub fn elab_simp_config_core(
    t: &mut TacticM<'_>,
    opt_config: Syntax,
    init_config: lean_types::init::meta_types::SimpConfig,
    init_user_config: lean_types::lean::data::options::Options,
) -> TacticResult<lean_types::lean::elab::tactic::simp::SimpConfigWithOptions> {
    use lean_types::lean::elab::tactic::simp::{
        SimpConfigWithOptions, SimpConfigWithOptionsApi as _,
    };
    let init = SimpConfigWithOptions::mk(init_config, init_user_config);
    elab_simp_config_aux(t, opt_config, init, eval_simp_config_expr)
}

/// `elabSimpConfigCtxCore optConfig initConfig initUserConfig` (`make_elab_simp_config
/// elabSimpConfigCtxCore Simp.ConfigCtx`): as `elabSimpConfigCore`, the value evaluated as a
/// `Simp.ConfigCtx` (`{ config with }` is the `Simp.Config` it extends, the same object).
pub fn elab_simp_config_ctx_core(
    t: &mut TacticM<'_>,
    opt_config: Syntax,
    init_config: lean_types::init::meta_types::ConfigCtx,
    init_user_config: lean_types::lean::data::options::Options,
) -> TacticResult<lean_types::lean::elab::tactic::simp::SimpConfigWithOptions> {
    use lean_types::lean::elab::tactic::simp::{
        SimpConfigWithOptions, SimpConfigWithOptionsApi as _,
    };
    let init = SimpConfigWithOptions::mk(
        lean_types::init::meta_types::SimpConfig::from_obj(init_config.into_obj()),
        init_user_config,
    );
    elab_simp_config_aux(t, opt_config, init, eval_simp_config_ctx_expr)
}

/// `elabDSimpConfigCore cfg init logExceptions` (`private declare_config_elab
/// elabDSimpConfigCore DSimp.ConfigWithOptions where …`).
pub fn elab_d_simp_config_core(
    t: &mut TacticM<'_>,
    cfg: Syntax,
    init: lean_types::lean::elab::tactic::simp::DSimpConfigWithOptions,
    log: bool,
) -> TacticResult<lean_types::lean::elab::tactic::simp::DSimpConfigWithOptions> {
    use lean_types::lean::elab::tactic::simp::DSimpConfigWithOptions;
    let log = log && t.recover();
    let c = t.inner_mut().inner_mut().inner_mut();
    crate::elab::config_eval::engine::elab_config(
        c,
        &<DSimpConfigWithOptions as lean_types::derive_config::LeanConfigTy>::TY,
        &d_simp_config_view(),
        cfg,
        init.into_obj(),
        log,
    )
    .map(DSimpConfigWithOptions::from_obj)
}

/// `elabDSimpConfigCore`'s `where` clause: `config` evaluated as a `DSimp.Config`, the user
/// options through their handlers, `userConfig` omitted.
fn d_simp_config_view() -> crate::elab::config_eval::engine::View {
    use crate::elab::config_eval::engine::{Handler, View};
    use lean_types::lean::elab::tactic::simp::{
        DSimpConfigWithOptions, DSimpConfigWithOptionsApi as _,
    };
    use std::sync::Arc;
    let mut handlers = vec![Handler {
        key: "config",
        wildcard: false,
        body: Arc::new(move |m, cfg, item| {
            use lean_types::lean::elab::config_eval::types::ConfigItemApi as _;
            let config = eval_d_simp_config_expr(m, item.value())?;
            Ok(DSimpConfigWithOptions::from_obj(cfg)
                .with_config(lean_types::init::meta_types::DSimpConfig::from_obj(config))
                .into_obj())
        }),
    }];
    handlers.extend(user_option_handlers(
        &["Lean", "Meta", "DSimp", "ConfigWithOptions", "userConfig"],
        |c| {
            DSimpConfigWithOptions::from_obj(c.clone())
                .user_config()
                .clone()
        },
        |c, o| {
            DSimpConfigWithOptions::from_obj(c)
                .with_user_config(o)
                .into_obj()
        },
    ));
    View {
        omit: vec!["userConfig"],
        handlers,
    }
}

/// `Meta.withTrackingZetaDeltaSet s x` at `TacticM` (through `mapMetaM`): with an empty `s`,
/// tracking off; otherwise a fresh cache (the old one put back), `zetaDeltaSet := s` and tracking
/// on; `zetaDeltaFVarIds` reset (and put back) either way.
fn with_tracking_zeta_delta_set<T>(
    t: &mut TacticM<'_>,
    s: lean_types::lean_std::data::tree_set::basic::TreeSet<lean_types::lean::expr::FVarId>,
    k: impl FnOnce(&mut TacticM<'_>) -> TacticResult<T>,
) -> TacticResult<T> {
    use lean_types::lean::meta::basic::{ContextApi as _, StateApi as _};
    let empty = slean_rt::containers::TreeSetExt::is_empty(&s);
    // `withFreshCache`
    let saved_cache = if empty {
        None
    } else {
        let c = meta(t).with_state(|st| st.cache().clone());
        let fresh = crate::lean_globals::lean::meta::basic::INST_INHABITED_CACHE_DEFAULT
            .get()
            .clone();
        meta(t).state().update(|st| st.with_cache(fresh));
        Some(c)
    };
    let ctx = meta(t).ctx().clone();
    let ctx = if empty {
        ctx.with_track_zeta_delta(false)
    } else {
        ctx.with_zeta_delta_set(s).with_track_zeta_delta(true)
    };
    // `withResetZetaDeltaFVarIds`
    let saved_ids = meta(t).with_state(|st| st.zeta_delta_f_var_ids().clone());
    meta(t)
        .state()
        .update(|st| st.with_zeta_delta_f_var_ids(slean_rt::containers::TreeSetExt::empty()));
    let r = t.with_meta_ctx(&ctx, k);
    meta(t)
        .state()
        .update(|st| st.with_zeta_delta_f_var_ids(saved_ids));
    if let Some(c) = saved_cache {
        meta(t).state().update(|st| st.with_cache(c));
    }
    r
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_expr_const_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Expr_const___override";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        pap fn p_l_private_lean_elab_tactic_simp_0_lean_elab_tactic_instevalexprconfig_1_evalexpr_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Simp_0__Lean_Elab_Tactic_instEvalExprConfig__1_evalExpr___boxed" / 6;
        pap fn p_l_private_lean_elab_tactic_simp_0_lean_elab_tactic_instevalexprconfig_evalexpr_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Simp_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___boxed" / 6;
        pap fn p_l_private_lean_elab_tactic_simp_0_lean_elab_tactic_instevalexprconfigctx_evalexpr_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Simp_0__Lean_Elab_Tactic_instEvalExprConfigCtx_evalExpr___boxed" / 6;
    }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_configeval_evalexprwithelab_at_00lean_elab_configeval_evaltermorexprwithelab_at_00_private_lean_elab_tactic_simp_0_lean_elab_tactic_elabsimpconfigaux_evalconfigitem_spec_3_spec_6_closed_0 "Lean.Elab.ConfigEval.evalExprWithElab._at_.Lean.Elab.ConfigEval.evalTermOrExprWithElab._at_._private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.elabSimpConfigAux.evalConfigItem.spec_3.spec_6._closed_0" = {
        s("Lean")
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_configeval_evalexprwithelab_at_00lean_elab_configeval_evaltermorexprwithelab_at_00_private_lean_elab_tactic_simp_0_lean_elab_tactic_elabsimpconfigaux_evalconfigitem_spec_3_spec_6_closed_1 "Lean.Elab.ConfigEval.evalExprWithElab._at_.Lean.Elab.ConfigEval.evalTermOrExprWithElab._at_._private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.elabSimpConfigAux.evalConfigItem.spec_3.spec_6._closed_1" = {
        s("Meta")
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Tactic.instImpl._@.Lean.Elab.Tactic.Simp.2597418670._hygCtx._hyg.9", module = "Lean.Elab.Tactic.Simp")] pub c_l_lean_elab_tactic_instimpl_00_x40_lean_elab_tactic_simp_2597418670_hygctx_hyg_9 "Lean.Elab.Tactic.instImpl._@.Lean.Elab.Tactic.Simp.2597418670._hygCtx._hyg.9" = {
        let v508_x_1 = s("UnusedSimpArgsInfo");
        let v508_x_2 = s("Tactic");
        let v508_x_3 = s("Elab");
        let v508_x_4 = c_l_lean_elab_configeval_evalexprwithelab_at_00lean_elab_configeval_evaltermorexprwithelab_at_00_private_lean_elab_tactic_simp_0_lean_elab_tactic_elabsimpconfigaux_evalconfigitem_spec_3_spec_6_closed_0();
        f_l_lean_name_mkstr4(v508_x_4.clone(), v508_x_3.clone(), v508_x_2.clone(), v508_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Tactic.instTypeNameUnusedSimpArgsInfo", module = "Lean.Elab.Tactic.Simp")] pub c_l_lean_elab_tactic_insttypenameunusedsimpargsinfo "Lean.Elab.Tactic.instTypeNameUnusedSimpArgsInfo" = {
        c_l_lean_elab_tactic_instimpl_00_x40_lean_elab_tactic_simp_2597418670_hygctx_hyg_9()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Tactic.simpOnlyBuiltins", module = "Lean.Elab.Tactic.Simp")] pub c_l_lean_elab_tactic_simponlybuiltins "Lean.Elab.Tactic.simpOnlyBuiltins" = {
        let v549_x_1 = boxed(0);
        let v548_x_1 = s("iff_self");
        let v549_x_2 = f_l_lean_name_mkstr1(v548_x_1.clone());
        let v550_x_1 = ctor(1, [v549_x_2.clone(), v549_x_1.clone()], 0).finish();
        let v546_x_1 = s("eq_self");
        let v550_x_2 = f_l_lean_name_mkstr1(v546_x_1.clone());
        ctor(1, [v550_x_2.clone(), v550_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Tactic.simpOnlyPos", module = "Lean.Elab.Tactic.Simp")] pub c_l_lean_elab_tactic_simponlypos "Lean.Elab.Tactic.simpOnlyPos" = { nat(3) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Tactic.simpParamsPos", module = "Lean.Elab.Tactic.Simp")] pub c_l_lean_elab_tactic_simpparamspos "Lean.Elab.Tactic.simpParamsPos" = { nat(4) } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_tactic_simp_0_lean_elab_tactic_elabsimpconfigaux_evalconfigitem_lam_0_closed_0 "_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.elabSimpConfigAux.evalConfigItem._lam_0._closed_0" = {
        s("Simp")
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_tactic_simp_0_lean_elab_tactic_elabsimpconfigaux_evalconfigitem_lam_0_closed_11 "_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.elabSimpConfigAux.evalConfigItem._lam_0._closed_11" = {
        s("Config")
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.instEvalExprConfig", module = "Lean.Elab.Tactic.Simp")] pub c_l_private_lean_elab_tactic_simp_0_lean_elab_tactic_instevalexprconfig "_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.instEvalExprConfig" = {
        let v2087_x_1 = boxed(0);
        let v2090_x_1 = c_l_private_lean_elab_tactic_simp_0_lean_elab_tactic_elabsimpconfigaux_evalconfigitem_lam_0_closed_11();
        let v2090_x_2 = c_l_private_lean_elab_tactic_simp_0_lean_elab_tactic_elabsimpconfigaux_evalconfigitem_lam_0_closed_0();
        let v2090_x_3 = c_l_lean_elab_configeval_evalexprwithelab_at_00lean_elab_configeval_evaltermorexprwithelab_at_00_private_lean_elab_tactic_simp_0_lean_elab_tactic_elabsimpconfigaux_evalconfigitem_spec_3_spec_6_closed_1();
        let v2090_x_4 = c_l_lean_elab_configeval_evalexprwithelab_at_00lean_elab_configeval_evaltermorexprwithelab_at_00_private_lean_elab_tactic_simp_0_lean_elab_tactic_elabsimpconfigaux_evalconfigitem_spec_3_spec_6_closed_0();
        let v2087_x_2 = f_l_lean_name_mkstr4(v2090_x_4.clone(), v2090_x_3.clone(), v2090_x_2.clone(), v2090_x_1.clone());
        let v2088_x_1 = f_l_lean_expr_const_override(v2087_x_2.clone(), v2087_x_1.clone());
        let v2089_x_1 = ctor(1, [v2088_x_1.clone()], 0).finish();
        let v2089_x_2 = obj(p_l_private_lean_elab_tactic_simp_0_lean_elab_tactic_instevalexprconfig_evalexpr_boxed_0());
        ctor(0, [v2089_x_2.clone(), v2089_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.instEvalExprConfig_1", module = "Lean.Elab.Tactic.Simp")] pub c_l_private_lean_elab_tactic_simp_0_lean_elab_tactic_instevalexprconfig_1 "_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.instEvalExprConfig_1" = {
        let v2081_x_1 = boxed(0);
        let v2085_x_1 = c_l_private_lean_elab_tactic_simp_0_lean_elab_tactic_elabsimpconfigaux_evalconfigitem_lam_0_closed_11();
        let v2085_x_2 = s("DSimp");
        let v2085_x_3 = c_l_lean_elab_configeval_evalexprwithelab_at_00lean_elab_configeval_evaltermorexprwithelab_at_00_private_lean_elab_tactic_simp_0_lean_elab_tactic_elabsimpconfigaux_evalconfigitem_spec_3_spec_6_closed_1();
        let v2085_x_4 = c_l_lean_elab_configeval_evalexprwithelab_at_00lean_elab_configeval_evaltermorexprwithelab_at_00_private_lean_elab_tactic_simp_0_lean_elab_tactic_elabsimpconfigaux_evalconfigitem_spec_3_spec_6_closed_0();
        let v2081_x_2 = f_l_lean_name_mkstr4(v2085_x_4.clone(), v2085_x_3.clone(), v2085_x_2.clone(), v2085_x_1.clone());
        let v2082_x_1 = f_l_lean_expr_const_override(v2081_x_2.clone(), v2081_x_1.clone());
        let v2083_x_1 = ctor(1, [v2082_x_1.clone()], 0).finish();
        let v2083_x_2 = obj(p_l_private_lean_elab_tactic_simp_0_lean_elab_tactic_instevalexprconfig_1_evalexpr_boxed_0());
        ctor(0, [v2083_x_2.clone(), v2083_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.instEvalExprConfigCtx", module = "Lean.Elab.Tactic.Simp")] pub c_l_private_lean_elab_tactic_simp_0_lean_elab_tactic_instevalexprconfigctx "_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.instEvalExprConfigCtx" = {
        let v2092_x_1 = boxed(0);
        let v2096_x_1 = s("ConfigCtx");
        let v2096_x_2 = c_l_private_lean_elab_tactic_simp_0_lean_elab_tactic_elabsimpconfigaux_evalconfigitem_lam_0_closed_0();
        let v2096_x_3 = c_l_lean_elab_configeval_evalexprwithelab_at_00lean_elab_configeval_evaltermorexprwithelab_at_00_private_lean_elab_tactic_simp_0_lean_elab_tactic_elabsimpconfigaux_evalconfigitem_spec_3_spec_6_closed_1();
        let v2096_x_4 = c_l_lean_elab_configeval_evalexprwithelab_at_00lean_elab_configeval_evaltermorexprwithelab_at_00_private_lean_elab_tactic_simp_0_lean_elab_tactic_elabsimpconfigaux_evalconfigitem_spec_3_spec_6_closed_0();
        let v2092_x_2 = f_l_lean_name_mkstr4(v2096_x_4.clone(), v2096_x_3.clone(), v2096_x_2.clone(), v2096_x_1.clone());
        let v2093_x_1 = f_l_lean_expr_const_override(v2092_x_2.clone(), v2092_x_1.clone());
        let v2094_x_1 = ctor(1, [v2093_x_1.clone()], 0).finish();
        let v2094_x_2 = obj(p_l_private_lean_elab_tactic_simp_0_lean_elab_tactic_instevalexprconfigctx_evalexpr_boxed_0());
        ctor(0, [v2094_x_2.clone(), v2094_x_1.clone()], 0).finish()
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "simp/derived.rs"]
pub mod derived;

/// The `evalConfigItem` constant (`def_eval_config_item`, private) of `elabDSimpConfigCore`: the
/// `EvalConfigItem` its body uses, as compiled code reads it (spec 035 FR10).
pub mod eval_config_items {
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.elabDSimpConfigCore.evalConfigItem", module = "Lean.Elab.Tactic.Simp")] pub c_l_dsimp_evalconfigitem "_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.elabDSimpConfigCore.evalConfigItem" = {
        crate::elab::config_eval::engine::eval_config_item(&<lean_types::lean::elab::tactic::simp::DSimpConfigWithOptions as lean_types::derive_config::LeanConfigTy>::TY, &super::d_simp_config_view())
    } }
}
