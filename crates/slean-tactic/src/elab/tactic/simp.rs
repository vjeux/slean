//! Port of Lean v4.36.0's `Lean.Elab.Tactic.Simp` (Lean/Elab/Tactic/Simp.lean): the `simp`,
//! `simp_all` and `dsimp` tactics.
//!
//! Not ported yet (the compiled originals run, called from here): `tacticToDischarge`,
//! `mkDischargeWrapper`, `elabSimpConfig`, the simp-argument elaborators
//! (`resolveSimpIdTheorem?`, `elabDeclToUnfoldOrTheorem`, `elabSimpTheorem`, `elabSimpArg`,
//! `elabSimpArgs`), `elabSimpLocals`, `mkSimpContext`, `mkSimpOnly`, `traceSimpCall`,
//! `pushUnusedSimpArgsInfo` and `warnUnusedSimpArgs`.

use super::basic::{get_main_goal, replace_main_goal, with_main_context};
use crate::calls;
use crate::syntax;
use lean_calls::lean::elab::tactic::simp as orig;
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
use slean_meta::imports::MetaResult;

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
        parts.iter().fold(crate::names::anonymous(), |n, s| {
            Name::str(n, lean_obj::LString::new(s))
        })
    };
    K_SIMP.set(d(&["Lean", "Parser", "Tactic", "simp"]));
    K_SIMP_ARGS.set(d(&["Lean", "Parser", "Tactic", "simpArgs"]));
    K_DSIMP_ARGS.set(d(&["Lean", "Parser", "Tactic", "dsimpArgs"]));
    OPT_SIMP_TRACE.set(d(&["tactic", "simp", "trace"]));
    OPT_UNUSED_SIMP_ARGS.set(d(&["linter", "unusedSimpArgs"]));
    TAG_NESTED_MAX_REC_DEPTH.set(d(&["nested", "runtime", "maxRecDepth"]));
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
    lean_calls::lean::meta::tactic::simp::diagnostics::report_diag(meta(t), stats)?;
    Ok(())
}

fn fvar_ids_of_location(
    t: &mut TacticM<'_>,
    hyps: &LArray<Syntax>,
) -> TacticResult<LArray<FVarId>> {
    lean_calls::lean::elab::tactic::elab_term::get_f_var_ids(t, hyps.clone())
}

fn location_targets(t: &mut TacticM<'_>, loc: &Location) -> TacticResult<(LArray<FVarId>, bool)> {
    match loc.view() {
        LocationView::Targets {
            hypotheses,
            r#type: simplify_target,
        } => Ok((fvar_ids_of_location(t, hypotheses)?, simplify_target)),
        LocationView::Wildcard => {
            let g = get_main_goal(t)?;
            let hyps = lean_calls::lean::meta::tactic::util::get_nondep_prop_hyps(meta(t), g)?;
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
        slean_meta::basic::MetaOps::get_mvar_decl(meta(t), &mvar_id)?
            .r#type()
            .clone()
    };
    super::rewrite::with_instances_type_check_note_tactic(t, &ty, |t| {
        let r = lean_calls::lean::meta::tactic::simp::main::simp_goal(
            meta(t),
            mvar_id.clone(),
            ctx.clone(),
            simprocs.clone(),
            lean_types::Option::from_option(discharge),
            simplify_target,
            fvar_ids.clone(),
            lean_calls::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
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
            slean_meta::basic::MetaOps::get_mvar_decl(meta(t), &mvar_id)?
                .r#type()
                .clone()
        };
        super::rewrite::with_instances_type_check_note_tactic(t, &ty, |t| {
            let r = lean_calls::lean::meta::tactic::simp::main::dsimp_goal(
                meta(t),
                mvar_id.clone(),
                ctx.clone(),
                simprocs.clone(),
                simplify_target,
                fvar_ids.clone(),
                lean_calls::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
                    .get()
                    .clone(),
            )?;
            let (result, stats) = (r.fst().clone(), r.snd().clone());
            match result.get() {
                None => replace_main_goal(t, &List::nil())?,
                Some(g) => replace_main_goal(t, &List::from_vec(vec![g.clone()]))?,
            }
            if slean_core::rt::options::get_bool(
                slean_meta::basic::MetaOps::options(meta(t)),
                OPT_SIMP_TRACE.get(),
                false,
            ) {
                let r = lean_types::lean::core_m::ContextApi::r#ref(meta(t).inner().ctx()).clone();
                let used = stats.used_theorems().clone();
                slean_meta::basic::MetaOps::with_mvar_context(meta(t), &mvar_id, |m| {
                    orig::trace_simp_call(m, r, &used)
                })?;
            }
            Ok(stats.diag().clone())
        })
    })
}

/// `applyStarArg ctx`: the effect of `*`, every propositional hypothesis added as a theorem
/// unless erased.
pub fn apply_star_arg(m: &mut MetaM<'_>, ctx: SimpContext) -> MetaResult<SimpContext> {
    use lean_calls::lean::meta::tactic::simp::simp_theorems as st;
    use lean_types::lean::meta::tactic::simp::simp_theorems::Origin;
    let mut thms = ctx.simp_theorems().clone();
    let hs = lean_calls::lean::meta::tactic::util::get_prop_hyps(m)?;
    for h in hs.iter() {
        let origin = Origin::fvar(h.clone());
        if !st::is_erased(&thms, &origin) {
            // `(← h.getDecl).toExpr`.
            let fv = lean_types::lean::expr::Expr::fvar(h.clone());
            // `LocalDecl.toExpr` is the free variable itself.
            slean_meta::basic::MetaOps::get_fvar_local_decl(m, &fv)?;
            let e = fv;
            thms = st::add_theorem(m, thms, origin, e, ctx.index_config().clone())?;
        }
    }
    Ok(lean_calls::lean::meta::tactic::simp::types::set_simp_theorems(ctx, thms))
}

/// `mkSimpContext stx eraseLocal kind` with `getSimpTheorems` (the compiled original).
fn mk_simp_context(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    erase_local: bool,
    kind: SimpKind,
) -> TacticResult<MkSimpContextResult> {
    let get_thms = Closure::from_monadic_fn::<lean_types::monad::CoreFamily>(0, |m, _| {
        lean_calls::lean::meta::tactic::simp::attr::get_simp_theorems(m)
            .map(|v| v.into_obj())
            .map_err(|e| e.into_obj())
    });
    orig::mk_simp_context(t, stx, erase_local, kind as u8, false, get_thms.into_obj())
}

/// `evalDSimp stx`: the `dsimp` tactic.
pub fn eval_dsimp(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let r = with_main_context(t, |t| mk_simp_context(t, stx, false, SimpKind::Dsimp))?;
    let loc = super::location::expand_opt_location(&syntax::arg(stx, 5));
    dsimp_location(t, r.ctx(), r.simprocs(), &loc)
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    pub fn is_simp_only(stx: lean_types::init::prelude::TSyntax) -> bool {
        crate::init_ports();
        super::is_simp_only(&Syntax::from_obj(stx.into_obj()))
    }

    pub fn get_simp_params(stx: &lean_types::init::prelude::TSyntax) -> LArray<Syntax> {
        crate::init_ports();
        LArray::from_vec(super::get_simp_params(&Syntax::from_obj(
            stx.clone().into_obj(),
        )))
    }

    pub fn set_simp_params(
        stx: lean_types::init::prelude::TSyntax,
        params: &LArray<Syntax>,
    ) -> lean_types::init::prelude::TSyntax {
        crate::init_ports();
        let v: Vec<Syntax> = params.iter().cloned().collect();
        let r = super::set_simp_params(&Syntax::from_obj(stx.into_obj()), &v);
        lean_types::init::prelude::TSyntax::from_obj(r.into_obj())
    }

    pub fn get_simp_args_q(stx: Syntax) -> lean_types::Option<LArray<Syntax>> {
        crate::init_ports();
        lean_types::Option::from_option(super::get_simp_args_q(&stx).map(LArray::from_vec))
    }

    pub fn get_dsimp_args_q(stx: Syntax) -> lean_types::Option<LArray<Syntax>> {
        crate::init_ports();
        lean_types::Option::from_option(super::get_dsimp_args_q(&stx).map(LArray::from_vec))
    }

    pub fn simp_theorems(
        r: &ElabSimpArgResult,
    ) -> LArray<lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorem> {
        crate::init_ports();
        super::elab_simp_arg_result_simp_theorems(r)
    }

    pub fn discharge_wrapper_with(
        t: &mut TacticM<'_>,
        w: &DischargeWrapper,
        x: Obj,
    ) -> TacticResult<Obj> {
        crate::init_ports();
        super::discharge_wrapper_with(t, w, |t, d| {
            Closure::from_obj(x)
                .call(t, vec![lean_types::Option::from_option(d).into_obj()])
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }

    pub fn with_simp_diagnostics(t: &mut TacticM<'_>, x: Obj) -> TacticResult<()> {
        crate::init_ports();
        super::with_simp_diagnostics(t, |t| {
            Closure::from_obj(x)
                .call(t, Vec::new())
                .map(Diagnostics::from_obj)
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }

    pub fn simp_location(
        t: &mut TacticM<'_>,
        ctx: SimpContext,
        simprocs: LArray<Simprocs>,
        discharge: lean_types::Option<Obj>,
        loc: Location,
    ) -> TacticResult<Stats> {
        crate::init_ports();
        super::simp_location(t, &ctx, &simprocs, discharge.get().cloned(), &loc)
    }

    pub fn simp_location_go(
        t: &mut TacticM<'_>,
        ctx: SimpContext,
        simprocs: LArray<Simprocs>,
        discharge: lean_types::Option<Obj>,
        fvar_ids: LArray<FVarId>,
        simplify_target: bool,
    ) -> TacticResult<Stats> {
        crate::init_ports();
        super::simp_location_go(
            t,
            &ctx,
            &simprocs,
            discharge.get().cloned(),
            &fvar_ids,
            simplify_target,
        )
    }

    pub fn dsimp_location(
        t: &mut TacticM<'_>,
        ctx: SimpContext,
        simprocs: LArray<Simprocs>,
        loc: Location,
    ) -> TacticResult<()> {
        crate::init_ports();
        super::dsimp_location(t, &ctx, &simprocs, &loc)
    }

    pub fn dsimp_location_go(
        t: &mut TacticM<'_>,
        ctx: SimpContext,
        simprocs: LArray<Simprocs>,
        fvar_ids: LArray<FVarId>,
        simplify_target: bool,
    ) -> TacticResult<()> {
        crate::init_ports();
        super::dsimp_location_go(t, &ctx, &simprocs, &fvar_ids, simplify_target)
    }

    pub fn apply_star_arg(m: &mut MetaM<'_>, ctx: SimpContext) -> MetaResult<SimpContext> {
        crate::init_ports();
        super::apply_star_arg(m, ctx)
    }

    pub fn eval_dsimp(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::init_ports();
        super::eval_dsimp(t, &stx)
    }
}
