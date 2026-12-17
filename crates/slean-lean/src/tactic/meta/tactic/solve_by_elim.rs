//! `Lean.Meta.Tactic.SolveByElim` (`Lean/Meta/Tactic/SolveByElim.lean`): `solve_by_elim`'s
//! configuration combinators, `applyTactics`/`applyFirst`, and the search (`solveByElim`,
//! `MVarId.applyRules`) on top of `backtrack`.
//!
//! `mkAssumptionSet` is the tactic-meta track's (the module moved from tactics): its thunks are Rust
//! `TermElabM` closures.

use crate::core::rt::trace::{default_trace_result, with_trace_node};
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic::names;
use lean_obj::closure::Closure;
use lean_obj::{LeanStatic, Nat, Obj, Value};
use lean_types::List;
use lean_types::init::meta::defs::{ApplyConfig, ApplyConfigApi};
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, MVarId};
use lean_types::lean::meta::tactic::backtrack::{BacktrackConfig, BacktrackConfigApi};
use lean_types::lean::meta::tactic::solve_by_elim::{
    ApplyRulesConfig, ApplyRulesConfigApi, SolveByElimConfig, SolveByElimConfigApi,
};
use lean_types::monad::{MetaFamily, MetaM, TermFamily};
use lean_types::prelude::*;

static TRACE_SOLVE_BY_ELIM: LeanStatic<Name> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    TRACE_SOLVE_BY_ELIM.set(dotted(&["Meta", "Tactic", "solveByElim"]));
}

fn call_meta(m: &mut MetaM<'_>, f: &Obj, args: Vec<Obj>) -> MetaResult<Obj> {
    Closure::from_obj(f.clone())
        .call(m, args)
        .map_err(Exception::from_obj)
}

fn ok<T: Value>(r: MetaResult<T>) -> Result<Obj, Obj> {
    r.map(|v| v.into_obj()).map_err(|e| e.into_obj())
}

fn list(v: Vec<MVarId>) -> List<MVarId> {
    List::from_vec(v)
}

fn append(a: &List<MVarId>, b: &List<MVarId>) -> List<MVarId> {
    let mut v: Vec<MVarId> = a.iter().cloned().collect();
    v.extend(b.iter().cloned());
    list(v)
}

fn some_list(l: List<MVarId>) -> Obj {
    lean_types::Option::some(l).into_obj()
}

fn failed<T>(m: &mut MetaM<'_>) -> MetaResult<T> {
    throw_error(m, calls::string_to_message_data("failed"))
}

/// `cfg.toApplyRulesConfig.toBacktrackConfig`.
fn bt(cfg: &SolveByElimConfig) -> BacktrackConfig {
    cfg.to_apply_rules_config().to_backtrack_config().clone()
}

fn with_bt(cfg: SolveByElimConfig, b: BacktrackConfig) -> SolveByElimConfig {
    let arc: ApplyRulesConfig = cfg
        .to_apply_rules_config()
        .clone()
        .with_to_backtrack_config(b);
    cfg.with_to_apply_rules_config(arc)
}

fn with_discharge_obj(cfg: SolveByElimConfig, d: Obj) -> SolveByElimConfig {
    let b = bt(&cfg).with_discharge(d);
    with_bt(cfg, b)
}

fn with_proc_obj(cfg: SolveByElimConfig, p: Obj) -> SolveByElimConfig {
    let b = bt(&cfg).with_proc(p);
    with_bt(cfg, b)
}

/// `cfg.accept test`: goals passing `test` are returned as subgoals.
pub fn accept(cfg: SolveByElimConfig, test: Obj) -> SolveByElimConfig {
    let old = bt(&cfg).discharge().clone();
    let d = Closure::from_monadic_fn_with::<MetaFamily>(vec![test, old], 1, |m, caps, mut args| {
        let (test, old) = (&caps[0], &caps[1]);
        let g = args.pop().expect("one argument");
        let passes = call_meta(m, test, vec![g.clone()]).map_err(|e| e.into_obj())?;
        if passes.unbox() == Some(1) {
            Ok(lean_types::Option::<List<MVarId>>::none().into_obj())
        } else {
            Closure::from_obj(old.clone()).call(m, vec![g])
        }
    });
    with_discharge_obj(cfg, d.into_obj())
}

/// `cfg.mainGoalProc proc`: `proc` on the main goal, falling back to the old `proc`.
pub fn main_goal_proc(cfg: SolveByElimConfig, proc_: Obj) -> SolveByElimConfig {
    let old = bt(&cfg).proc().clone();
    let p =
        Closure::from_monadic_fn_with::<MetaFamily>(vec![proc_, old], 2, |m, caps, mut args| {
            let (proc_, old) = (&caps[0], &caps[1]);
            let goals = List::<MVarId>::from_obj(args.pop().expect("two arguments"));
            let orig = args.pop().expect("two arguments");
            let gv: Vec<MVarId> = goals.iter().cloned().collect();
            let Some((g, gs)) = gv.split_first() else {
                return Closure::from_obj(old.clone())
                    .call(m, vec![orig, List::<MVarId>::nil().into_obj()]);
            };
            let gs = list(gs.to_vec());
            let r = lean_obj::except::try_catch(
                m,
                |m| {
                    let new = call_meta(m, &proc_, vec![g.clone().into_obj()])?;
                    Ok(Some(append(&List::from_obj(new), &gs)))
                },
                |_, _| Ok(None),
            )
            .map_err(|e: Exception| e.into_obj())?;
            match r {
                Some(l) => Ok(some_list(l)),
                None => Closure::from_obj(old.clone()).call(m, vec![orig, goals.into_obj()]),
            }
        });
    with_proc_obj(cfg, p.into_obj())
}

fn intro1p_closure() -> Obj {
    Closure::from_monadic_fn::<MetaFamily>(1, |m, mut args| {
        let g = MVarId::from_obj(args.pop().expect("one argument"));
        ok(crate::tactic::meta::tactic::intro::intro1p(m, &g)
            .map(|(_, g)| List::cons(g, List::nil())))
    })
    .into_obj()
}

fn synth_assign(m: &mut MetaM<'_>, g: &MVarId) -> MetaResult<()> {
    let ty = crate::tactic::meta::tactic::util::get_type(m, g)?;
    let inst = calls::synth_instance(m, ty)?;
    calls::assign(m, g, inst);
    Ok(())
}

/// `cfg.intros`.
pub fn intros(cfg: SolveByElimConfig) -> SolveByElimConfig {
    main_goal_proc(cfg, intro1p_closure())
}

/// `cfg.synthInstance`.
pub fn synth_instance(cfg: SolveByElimConfig) -> SolveByElimConfig {
    let f = Closure::from_monadic_fn::<MetaFamily>(1, |m, mut args| {
        let g = MVarId::from_obj(args.pop().expect("one argument"));
        ok(synth_assign(m, &g).map(|()| List::<MVarId>::nil()))
    });
    main_goal_proc(cfg, f.into_obj())
}

/// `cfg.withDischarge discharge`: `discharge`, falling back to the old one.
pub fn with_discharge(cfg: SolveByElimConfig, discharge: Obj) -> SolveByElimConfig {
    let old = bt(&cfg).discharge().clone();
    let d = Closure::from_monadic_fn_with::<MetaFamily>(
        vec![discharge, old],
        1,
        |m, caps, mut args| {
            let (discharge, old) = (&caps[0], &caps[1]);
            let g = args.pop().expect("one argument");
            let r = lean_obj::except::try_catch(
                m,
                |m| call_meta(m, discharge, vec![g.clone()]).map(Some),
                |_, _| Ok(None),
            )
            .map_err(|e: Exception| e.into_obj())?;
            match r {
                Some(o) => Ok(o),
                None => Closure::from_obj(old.clone()).call(m, vec![g]),
            }
        },
    );
    with_discharge_obj(cfg, d.into_obj())
}

/// `cfg.introsAfter`.
pub fn intros_after(cfg: SolveByElimConfig) -> SolveByElimConfig {
    let f = Closure::from_monadic_fn::<MetaFamily>(1, |m, mut args| {
        let g = MVarId::from_obj(args.pop().expect("one argument"));
        match crate::tactic::meta::tactic::intro::intro1p(m, &g) {
            Ok((_, g)) => Ok(some_list(List::cons(g, List::nil()))),
            Err(e) => Err(e.into_obj()),
        }
    });
    with_discharge(cfg, f.into_obj())
}

/// `cfg.constructorAfter`.
pub fn constructor_after(cfg: SolveByElimConfig) -> SolveByElimConfig {
    let f = Closure::from_monadic_fn::<MetaFamily>(1, |m, mut args| {
        let g = MVarId::from_obj(args.pop().expect("one argument"));
        // `{ newGoals := .all }`.
        let acfg = ApplyConfig::mk(
            lean_types::init::meta::defs::ApplyNewGoals::All,
            true,
            false,
            true,
        );
        match crate::tactic::meta::tactic::constructor::constructor(m, &g, &acfg) {
            Ok(gs) => Ok(some_list(gs)),
            Err(e) => Err(e.into_obj()),
        }
    });
    with_discharge(cfg, f.into_obj())
}

/// `cfg.synthInstanceAfter`.
pub fn synth_instance_after(cfg: SolveByElimConfig) -> SolveByElimConfig {
    let f = Closure::from_monadic_fn::<MetaFamily>(1, |m, mut args| {
        let g = MVarId::from_obj(args.pop().expect("one argument"));
        match synth_assign(m, &g) {
            Ok(()) => Ok(some_list(List::nil())),
            Err(e) => Err(e.into_obj()),
        }
    });
    with_discharge(cfg, f.into_obj())
}

/// `cfg.testPartialSolutions test`.
pub fn test_partial_solutions(cfg: SolveByElimConfig, test: Obj) -> SolveByElimConfig {
    let old = bt(&cfg).proc().clone();
    let p = Closure::from_monadic_fn_with::<MetaFamily>(vec![test, old], 2, |m, caps, mut args| {
        let (test, old) = (&caps[0], &caps[1]);
        let goals = args.pop().expect("two arguments");
        let orig = args.pop().expect("two arguments");
        let r: MetaResult<()> = (|| {
            let mut sols = Vec::new();
            for g in List::<MVarId>::from_obj(orig.clone()).iter() {
                let e =
                    m.with_mvar_context(g, |m| Ok(m.instantiate_mvars(Expr::mvar(g.clone()))))?;
                sols.push(e);
            }
            let passed = call_meta(m, test, vec![List::from_vec(sols).into_obj()])?;
            if passed.unbox() != Some(1) {
                return failed(m);
            }
            Ok(())
        })();
        r.map_err(|e| e.into_obj())?;
        Closure::from_obj(old.clone()).call(m, vec![orig, goals])
    });
    with_proc_obj(cfg, p.into_obj())
}

/// `cfg.testSolutions test`: `test` on complete solutions only.
pub fn test_solutions(cfg: SolveByElimConfig, test: Obj) -> SolveByElimConfig {
    let f = Closure::from_monadic_fn_with::<MetaFamily>(vec![test], 1, |m, caps, mut args| {
        let test = &caps[0];
        let sols_obj = args.pop().expect("one argument");
        let sols = List::<Expr>::from_obj(sols_obj.clone());
        if sols.iter().any(crate::data::vocab::expr::has_mvar) {
            Ok(Obj::boxed(1))
        } else {
            Closure::from_obj(test.clone()).call(m, vec![sols_obj])
        }
    });
    test_partial_solutions(cfg, f.into_obj())
}

/// `cfg.requireUsingAll use`: solutions must mention every expression of `use`.
pub fn require_using_all(cfg: SolveByElimConfig, use_: List<Expr>) -> SolveByElimConfig {
    let f = Closure::from_monadic_fn_with::<MetaFamily>(
        vec![use_.into_obj()],
        1,
        |_, caps, mut args| {
            let use_ = List::<Expr>::cast_ref(&caps[0]);
            let sols = List::<Expr>::from_obj(args.pop().expect("one argument"));
            let all = use_.iter().all(|e| {
                sols.iter()
                    .any(|s| crate::data::util::find_expr::occurs(e.clone(), s))
            });
            Ok(Obj::boxed(all as usize))
        },
    );
    test_solutions(cfg, f.into_obj())
}

/// `cfg.processOptions`: `intro` and `constructor` as dischargers.
pub fn process_options(cfg: SolveByElimConfig) -> SolveByElimConfig {
    let cfg = if cfg.intro() {
        let c = cfg.clone().with_intro(false);
        intros_after(c)
    } else {
        cfg
    };
    if cfg.constructor() {
        let c = cfg.clone().with_constructor(false);
        constructor_after(c)
    } else {
        cfg
    }
}

/// `applyTactics cfg transparency lemmas g`: the iterator of the lemmas that apply to `g`, each
/// with its new goals (instances synthesized away).
pub fn apply_tactics(
    m: &mut MetaM<'_>,
    cfg: &ApplyConfig,
    transparency: lean_types::init::meta_types::TransparencyMode,
    lemmas: List<Expr>,
    g: &MVarId,
) -> MetaResult<lean_types::lean::meta::iterator::Iterator<List<MVarId>>> {
    let iter = crate::meta::iterator::exports::of_list(
        m,
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(lemmas)),
    )?;
    let caps = vec![cfg.clone().into_obj(), g.clone().into_obj()];
    let f = Closure::from_monadic_fn_with::<MetaFamily>(caps, 1, move |m, caps, mut args| {
        let cfg = ApplyConfig::cast_ref(&caps[0]);
        let g = MVarId::cast_ref(&caps[1]);
        let e = Expr::from_obj(args.pop().expect("one argument"));
        let saved = m.save_state().map_err(|e| e.into_obj())?;
        let r: MetaResult<List<MVarId>> = with_trace_node(
            m,
            TRACE_SOLVE_BY_ELIM.get(),
            default_trace_result,
            {
                let e = e.clone();
                move |_, _| Ok(m!("trying to apply: ", e))
            },
            |m| {
                let goals = m.with_transparency(transparency, |m| {
                    crate::tactic::meta::tactic::apply::apply(m, g, e.clone(), cfg, None)
                })?;
                let mut kept = Vec::new();
                for g in goals.iter() {
                    let r = lean_obj::except::try_catch(
                        m,
                        |m| {
                            crate::tactic::meta::tactic::util::exports::infer_instance(m, g.clone())
                                .map(|_| false)
                        },
                        |_, _| Ok(true),
                    )?;
                    if r {
                        kept.push(g.clone());
                    }
                }
                Ok(list(kept))
            },
            true,
            "",
        );
        match r {
            Ok(l) => Ok(lean_types::Option::some(l).into_obj()),
            Err(e)
                if lean_obj::except::LeanException::is_interrupt(&e)
                    || lean_obj::except::LeanException::is_runtime(&e) =>
            {
                Err(e.into_obj())
            }
            Err(_) => {
                m.restore(&saved).map_err(|e| e.into_obj())?;
                Ok(lean_types::Option::<List<MVarId>>::none().into_obj())
            }
        }
    });
    Ok(::lean_obj::retype(
        crate::meta::iterator::exports::filter_map_m(f.into_obj(), iter),
    ))
}

/// `Iterator.head`: the first value, the state it was found in restored.
fn iterator_head(
    m: &mut MetaM<'_>,
    it: lean_types::lean::meta::iterator::Iterator<List<MVarId>>,
) -> MetaResult<List<MVarId>> {
    use lean_types::lean::meta::iterator::IteratorApi;
    let next = call_meta(m, it.next(), vec![])?;
    let next = lean_types::Option::<
        lean_types::Prod<List<MVarId>, lean_types::lean::meta::basic::SavedState>,
    >::from_obj(next);
    match next.get() {
        None => failed(m),
        Some(p) => {
            m.restore(p.snd())?;
            Ok(p.fst().clone())
        }
    }
}

/// `applyFirst cfg transparency lemmas g`.
pub fn apply_first(
    m: &mut MetaM<'_>,
    cfg: &ApplyConfig,
    transparency: lean_types::init::meta_types::TransparencyMode,
    lemmas: List<Expr>,
    g: &MVarId,
) -> MetaResult<List<MVarId>> {
    let it = apply_tactics(m, cfg, transparency, lemmas, g)?;
    iterator_head(m, it)
}

/// `elabContextLemmas cfg g lemmas ctx`: the context's lemmas, then the given ones, elaborated
/// in `g`'s context.
pub fn elab_context_lemmas(
    m: &mut MetaM<'_>,
    cfg: &SolveByElimConfig,
    g: &MVarId,
    lemmas: &List<Obj>,
    ctx: &Obj,
) -> MetaResult<List<Expr>> {
    // `g.withContext (TermElabM.run' do pure ((← ctx cfg) ++ (← lemmas.mapM id)))`: a fresh term
    // context and state (tactic-meta track, from tactics).
    use lean_types::ProdApi as _;
    let (cfg, lemmas, ctx) = (cfg.clone(), lemmas.clone(), ctx.clone());
    m.with_mvar_context(g, move |m| {
        let caps = vec![
            ctx.clone(),
            cfg.clone().into_obj(),
            lemmas.clone().into_obj(),
        ];
        let go = Closure::from_monadic_fn_with::<TermFamily>(caps, 0, |t, caps, _| {
            let (ctx, cfg) = (&caps[0], &caps[1]);
            let lemmas = List::<Obj>::cast_ref(&caps[2]);
            (|| -> Result<List<Expr>, Exception> {
                let hyps = List::<Expr>::from_obj(
                    Closure::cast_ref(ctx)
                        .call(t, vec![cfg.clone()])
                        .map_err(Exception::from_obj)?,
                );
                let mut es: Vec<Expr> = hyps.iter().cloned().collect();
                for l in lemmas.iter() {
                    es.push(Expr::from_obj(
                        Closure::cast_ref(l)
                            .call(t, vec![])
                            .map_err(Exception::from_obj)?,
                    ));
                }
                Ok(List::from_vec(es))
            })()
            .map(Value::into_obj)
            .map_err(Value::into_obj)
        });
        let st = crate::lean_globals::lean::elab::term::term_elab_m::INST_INHABITED_STATE_DEFAULT
            .get()
            .clone();
        let r: lean_types::Prod<List<Expr>, lean_types::lean::elab::term::term_elab_m::TermState> =
            ::lean_obj::retype(crate::elab::term::term_elab_m::term_elab_m_run(
                m,
                go.into_obj(),
                crate::meta::mk_iff::default_term_context(),
                st,
            )?);
        Ok(r.fst().clone())
    })
}

fn transparency_of(cfg: &SolveByElimConfig) -> lean_types::init::meta_types::TransparencyMode {
    cfg.to_apply_rules_config().transparency()
}

/// `applyLemmas cfg lemmas ctx g`.
pub fn apply_lemmas(
    m: &mut MetaM<'_>,
    cfg: &SolveByElimConfig,
    lemmas: &List<Obj>,
    ctx: &Obj,
    g: &MVarId,
) -> MetaResult<lean_types::lean::meta::iterator::Iterator<List<MVarId>>> {
    let es = elab_context_lemmas(m, cfg, g, lemmas, ctx)?;
    apply_tactics(
        m,
        cfg.to_apply_rules_config().to_apply_config(),
        transparency_of(cfg),
        es,
        g,
    )
}

/// `applyFirstLemma cfg lemmas ctx g`.
pub fn apply_first_lemma(
    m: &mut MetaM<'_>,
    cfg: &SolveByElimConfig,
    lemmas: &List<Obj>,
    ctx: &Obj,
    g: &MVarId,
) -> MetaResult<List<MVarId>> {
    let es = elab_context_lemmas(m, cfg, g, lemmas, ctx)?;
    apply_first(
        m,
        cfg.to_apply_rules_config().to_apply_config(),
        transparency_of(cfg),
        es,
        g,
    )
}

/// `solveByElim.run cfg goals`.
fn run(
    m: &mut MetaM<'_>,
    cfg: &SolveByElimConfig,
    lemmas: &List<Obj>,
    ctx: &Obj,
    goals: List<MVarId>,
) -> MetaResult<List<MVarId>> {
    if cfg.backtracking() {
        let caps = vec![
            cfg.clone().into_obj(),
            lemmas.clone().into_obj(),
            ctx.clone(),
        ];
        let next = Closure::from_monadic_fn_with::<MetaFamily>(caps, 1, |m, caps, mut args| {
            let c = SolveByElimConfig::cast_ref(&caps[0]);
            let l = List::<Obj>::cast_ref(&caps[1]);
            let g = MVarId::from_obj(args.pop().expect("one argument"));
            ok(apply_lemmas(m, c, l, &caps[2], &g))
        });
        crate::tactic::meta::tactic::backtrack::backtrack(
            m,
            bt(cfg),
            TRACE_SOLVE_BY_ELIM.get().clone(),
            next.into_obj(),
            goals,
        )
    } else {
        let max_depth = bt(cfg).max_depth().clone();
        let f = |m: &mut MetaM<'_>, g: &MVarId| apply_first_lemma(m, cfg, lemmas, ctx, g);
        repeat1_meta(m, &f, goals, &max_depth)
    }
}

/// `solveByElim cfg lemmas ctx goals`.
pub fn solve_by_elim(
    m: &mut MetaM<'_>,
    cfg: SolveByElimConfig,
    lemmas: List<Obj>,
    ctx: Obj,
    goals: List<MVarId>,
) -> MetaResult<List<MVarId>> {
    let cfg = process_options(cfg);
    let gv: Vec<MVarId> = goals.iter().cloned().collect();
    let exfalso = cfg.to_apply_rules_config().exfalso();
    lean_obj::except::try_catch(
        m,
        |m| run(m, &cfg, &lemmas, &ctx, goals.clone()),
        |m, e| {
            if gv.len() == 1 && exfalso {
                with_trace_node(
                    m,
                    TRACE_SOLVE_BY_ELIM.get(),
                    default_trace_result,
                    |_, _| {
                        Ok(calls::string_to_message_data(
                            "⏮️ starting over using `exfalso`",
                        ))
                    },
                    |m| {
                        let g =
                            crate::tactic::meta::tactic::apply::exports::exfalso(m, gv[0].clone())?;
                        run(m, &cfg, &lemmas, &ctx, List::cons(g, List::nil()))
                    },
                    true,
                    "",
                )
            } else {
                Err(e)
            }
        },
    )
}

/// `saturateSymm symm hyps`: the hypotheses, then their symmetric versions.
pub fn saturate_symm(m: &mut MetaM<'_>, symm: bool, hyps: List<Expr>) -> MetaResult<List<Expr>> {
    if !symm {
        return Ok(hyps);
    }
    let mut out: Vec<Expr> = hyps.iter().cloned().collect();
    for h in hyps.iter() {
        let r = lean_obj::except::try_catch(
            m,
            |m| crate::tactic::meta::tactic::symm::expr_apply_symm(m, h).map(Some),
            |_, _| Ok(None),
        )?;
        if let Some(e) = r {
            out.push(e);
        }
    }
    Ok(List::from_vec(out))
}

/// `MVarId.applyRules cfg lemmas only g`.
pub fn apply_rules(
    m: &mut MetaM<'_>,
    cfg: SolveByElimConfig,
    lemmas: List<Obj>,
    only: bool,
    g: MVarId,
) -> MetaResult<List<MVarId>> {
    let ctx = Closure::from_monadic_fn::<TermFamily>(1, move |t, mut args| {
        let cfg = SolveByElimConfig::from_obj(args.pop().expect("one argument"));
        if only {
            return Ok(List::<Expr>::nil().into_obj());
        }
        let r: MetaResult<List<Expr>> = (|| {
            let hyps: Vec<Expr> =
                crate::tactic::elab::tactic::generalize::get_local_hyps(t.inner())
                    .into_iter()
                    .map(Expr::fvar)
                    .collect();
            saturate_symm(
                t.inner_mut(),
                cfg.to_apply_rules_config().symm(),
                List::from_vec(hyps.iter().cloned().collect()),
            )
        })();
        ok(r)
    });
    let cfg = cfg.with_backtracking(false);
    solve_by_elim(m, cfg, lemmas, ctx.into_obj(), List::cons(g, List::nil()))
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
// ---------------------------------------------------------------------------------------------
// `mkAssumptionSet` (tactic-meta track, from tactics).

/// `elab' t`: `Term.elabTerm t none` as a `TermElabM Expr` thunk.
fn elab_thunk(t: lean_types::init::prelude::Syntax) -> Obj {
    Closure::from_monadic_fn_with::<TermFamily>(vec![t.into_obj()], 0, |m, caps, _args| {
        crate::elab::term::term_elab_m::elab_term(
            m,
            lean_types::init::prelude::Syntax::from_obj(caps[0].clone()),
            lean_types::Option::none(),
            true,
            true,
        )
        .map(|e| e.into_obj())
        .map_err(|ex| ex.into_obj())
    })
    .into_obj()
}

/// `liftM (mkConstWithFreshMVarLevels n)` as a `TermElabM Expr` thunk.
fn const_thunk(n: Name) -> Obj {
    Closure::from_monadic_fn_with::<TermFamily>(vec![n.into_obj()], 0, |m, caps, _args| {
        crate::meta::meta_basic::exports::mk_const_with_fresh_mvar_levels(
            m.inner_mut(),
            Name::from_obj(caps[0].clone()),
        )
        .map(|e| e.into_obj())
        .map_err(|ex| ex.into_obj())
    })
    .into_obj()
}

/// `getLocalHyps`: the free variables of the local context's declarations that are not
/// implementation details, in order.
fn local_hyps(m: &MetaM<'_>) -> Vec<Expr> {
    use crate::meta::basic::LocalDeclExt as _;
    calls::lctx_decls(m.lctx())
        .iter()
        .filter(|d| !d.is_implementation_detail())
        .map(|d| Expr::fvar(d.fvar_id().clone()))
        .collect()
}

/// `mkAssumptionSet noDefaults star add remove use`: the lemmas `solve_by_elim` may apply (the
/// terms `add`, the declarations labelled by the attributes `use`, and unless `only`, `rfl`,
/// `trivial`, `congrFun` and `congrArg`) as elaboration thunks, and the local hypotheses it may
/// use (none with `only` without `*`; else all but `remove`, closed under `symm` with
/// `cfg.symm`).
pub fn mk_assumption_set(
    m: &mut MetaM<'_>,
    no_defaults: bool,
    star: bool,
    add: List<lean_types::init::prelude::Syntax>,
    remove: List<lean_types::init::prelude::Syntax>,
    use_: &lean_obj::LArray<lean_types::init::prelude::Syntax>,
) -> MetaResult<lean_types::Prod<List<Obj>, Obj>> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::init::prelude::{Preresolved, PreresolvedApi as _, Syntax, SyntaxApi as _};
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    if star && !no_defaults {
        return throw_error(
            m,
            crate::core::rt::message::of_str("It doesn't make sense to use `*` without `only`."),
        );
    }
    // `['(rfl), '(trivial), '(congrFun), '(congrArg)]`: hygienic identifiers at the current ref.
    let core_ctx = m.inner().ctx().clone();
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&m.inner().ref_(), false);
    let (quot_ctx, scope) = (
        core_ctx.to_cold().quot_context().clone(),
        core_ctx.to_cold().curr_macro_scope().clone(),
    );
    let defaults: Vec<Obj> = ["rfl", "trivial", "congrFun", "congrArg"]
        .iter()
        .map(|s| {
            let n = names::simple(s);
            let val = slean_init::core_data::init::prelude::add_macro_scope(
                quot_ctx.clone(),
                n.clone(),
                scope.clone(),
            );
            let pre = List::cons(Preresolved::decl(n, List::nil()), List::nil());
            let id = Syntax::ident(
                info.clone(),
                slean_init::core_data::init::prelude::string_to_raw_substring_prime(
                    lean_obj::LString::new(s),
                ),
                val,
                pre,
            );
            elab_thunk(id)
        })
        .collect();
    let mut labelled = Vec::new();
    for id in use_.iter() {
        let attr = slean_init::core_data::init::prelude::syntax_get_id(id);
        for n in crate::env::label_attribute::labelled(m.inner_mut(), attr)?.iter() {
            labelled.push(const_thunk(n.clone()));
        }
    }
    let mut lemmas: Vec<Obj> = add.iter().map(|t| elab_thunk(t.clone())).collect();
    lemmas.extend(labelled);
    if !no_defaults {
        lemmas.extend(defaults);
    }
    if remove.iter().next().is_some() && no_defaults && !star {
        return throw_error(
            m,
            crate::core::rt::message::of_str(
                "It doesn't make sense to remove local hypotheses when using `only` without `*`.",
            ),
        );
    }
    let locals = Closure::from_monadic_fn_with::<TermFamily>(
        vec![remove.into_obj()],
        1,
        move |m, caps, mut args| {
            let remove = List::<lean_types::init::prelude::Syntax>::cast_ref(&caps[0]);
            let cfg = SolveByElimConfig::from_obj(args.pop().expect("one argument"));
            (|| -> MetaResult<List<Expr>> {
                if no_defaults && !star {
                    return Ok(List::nil());
                }
                let hyps = local_hyps(m.inner());
                let mut removed = Vec::new();
                for t in remove.iter() {
                    removed.push(crate::elab::term::term_elab_m::elab_term(
                        m,
                        t.clone(),
                        lean_types::Option::none(),
                        true,
                        true,
                    )?);
                }
                // `List.removeAll` (`BEq Expr`: `Expr.eqv`).
                let kept: Vec<Expr> = hyps
                    .into_iter()
                    .filter(|h| {
                        !removed
                            .iter()
                            .any(|r| slean_leanobj::expr_eq::expr_eqv(h, r))
                    })
                    .collect();
                saturate_symm(
                    m.inner_mut(),
                    cfg.to_apply_rules_config().symm(),
                    List::from_vec(kept),
                )
            })()
            .map(|l| l.into_obj())
            .map_err(|ex| ex.into_obj())
        },
    )
    .into_obj();
    Ok(lean_types::Prod::new(List::from_vec(lemmas), locals))
}

pub mod exports {
    use super::*;

    /// `solveByElim.run lemmas ctx cfg goals` (the `where` function, its captured lemmas and
    /// context first).
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.SolveByElim.0.Lean.Meta.SolveByElim.solveByElim.run",
        boxed
    )]
    pub fn solve_by_elim_run(
        m: &mut MetaM<'_>,
        lemmas: List<Obj>,
        ctx: Obj,
        cfg: SolveByElimConfig,
        goals: List<MVarId>,
    ) -> MetaResult<List<MVarId>> {
        crate::tactic::init_ports();
        super::run(m, &cfg, &lemmas, &ctx, goals)
    }

    /// `mkAssumptionSet.elab' t`: `Term.elabTerm t none`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.SolveByElim.0.Lean.Meta.SolveByElim.mkAssumptionSet.elab'",
        boxed
    )]
    pub fn mk_assumption_set_elab_prime(
        m: &mut lean_types::monad::TermM<'_>,
        t: lean_types::init::prelude::TSyntax,
    ) -> MetaResult<Expr> {
        crate::tactic::init_ports();
        crate::elab::term::term_elab_m::elab_term(
            m,
            t.raw().clone(),
            lean_types::Option::none(),
            true,
            true,
        )
    }

    #[lean_obj::lean_export("Lean.Meta.SolveByElim.mkAssumptionSet", boxed)]
    pub fn mk_assumption_set(
        m: &mut MetaM<'_>,
        no_defaults: bool,
        star: bool,
        add: List<lean_types::init::prelude::TSyntax>,
        remove: List<lean_types::init::prelude::TSyntax>,
        use_: lean_obj::LArray<lean_types::init::prelude::TSyntax>,
    ) -> MetaResult<lean_types::Prod<List<Obj>, Obj>> {
        use lean_types::init::prelude::TSyntaxApi as _;
        crate::tactic::init_ports();
        let raw = |l: &List<lean_types::init::prelude::TSyntax>| {
            List::from_vec(l.iter().map(|t| t.raw().clone()).collect())
        };
        let use_ = lean_obj::LArray::from_vec(use_.iter().map(|t| t.raw().clone()).collect());
        super::mk_assumption_set(m, no_defaults, star, raw(&add), raw(&remove), &use_)
    }

    #[lean_obj::lean_export("Lean.Meta.SolveByElim.SolveByElimConfig.accept")]
    pub fn accept(cfg: SolveByElimConfig, test: Obj) -> SolveByElimConfig {
        crate::tactic::init_ports();
        super::accept(cfg, test)
    }
    #[lean_obj::lean_export("Lean.Meta.SolveByElim.SolveByElimConfig.mainGoalProc")]
    pub fn main_goal_proc(cfg: SolveByElimConfig, p: Obj) -> SolveByElimConfig {
        crate::tactic::init_ports();
        super::main_goal_proc(cfg, p)
    }
    #[lean_obj::lean_export("Lean.Meta.SolveByElim.SolveByElimConfig.intros")]
    pub fn intros(cfg: SolveByElimConfig) -> SolveByElimConfig {
        crate::tactic::init_ports();
        super::intros(cfg)
    }
    #[lean_obj::lean_export("Lean.Meta.SolveByElim.SolveByElimConfig.synthInstance")]
    pub fn synth_instance(cfg: SolveByElimConfig) -> SolveByElimConfig {
        crate::tactic::init_ports();
        super::synth_instance(cfg)
    }
    #[lean_obj::lean_export("Lean.Meta.SolveByElim.SolveByElimConfig.withDischarge")]
    pub fn with_discharge(cfg: SolveByElimConfig, d: Obj) -> SolveByElimConfig {
        crate::tactic::init_ports();
        super::with_discharge(cfg, d)
    }
    #[lean_obj::lean_export("Lean.Meta.SolveByElim.SolveByElimConfig.introsAfter")]
    pub fn intros_after(cfg: SolveByElimConfig) -> SolveByElimConfig {
        crate::tactic::init_ports();
        super::intros_after(cfg)
    }
    #[lean_obj::lean_export("Lean.Meta.SolveByElim.SolveByElimConfig.constructorAfter")]
    pub fn constructor_after(cfg: SolveByElimConfig) -> SolveByElimConfig {
        crate::tactic::init_ports();
        super::constructor_after(cfg)
    }
    #[lean_obj::lean_export("Lean.Meta.SolveByElim.SolveByElimConfig.synthInstanceAfter")]
    pub fn synth_instance_after(cfg: SolveByElimConfig) -> SolveByElimConfig {
        crate::tactic::init_ports();
        super::synth_instance_after(cfg)
    }
    #[lean_obj::lean_export("Lean.Meta.SolveByElim.SolveByElimConfig.testPartialSolutions")]
    pub fn test_partial_solutions(cfg: SolveByElimConfig, test: Obj) -> SolveByElimConfig {
        crate::tactic::init_ports();
        super::test_partial_solutions(cfg, test)
    }
    #[lean_obj::lean_export("Lean.Meta.SolveByElim.SolveByElimConfig.testSolutions")]
    pub fn test_solutions(cfg: SolveByElimConfig, test: Obj) -> SolveByElimConfig {
        crate::tactic::init_ports();
        super::test_solutions(cfg, test)
    }
    #[lean_obj::lean_export("Lean.Meta.SolveByElim.SolveByElimConfig.requireUsingAll")]
    pub fn require_using_all(cfg: SolveByElimConfig, use_: List<Expr>) -> SolveByElimConfig {
        crate::tactic::init_ports();
        super::require_using_all(cfg, use_)
    }
    #[lean_obj::lean_export("Lean.Meta.SolveByElim.SolveByElimConfig.processOptions")]
    pub fn process_options(cfg: SolveByElimConfig) -> SolveByElimConfig {
        crate::tactic::init_ports();
        super::process_options(cfg)
    }
    #[lean_obj::lean_export("Lean.Meta.SolveByElim.applyTactics", boxed, red_arg(x0, x1, x2, x3, x5 borrowed, x7 borrowed, void), red_arg_boxed, repr(x1 = u8))]
    pub fn apply_tactics(
        m: &mut MetaM<'_>,
        cfg: ApplyConfig,
        transparency: lean_types::init::meta_types::TransparencyMode,
        lemmas: List<Expr>,
        g: MVarId,
    ) -> MetaResult<lean_types::lean::meta::iterator::Iterator<List<MVarId>>> {
        crate::tactic::init_ports();
        super::apply_tactics(m, &cfg, transparency, lemmas, &g)
    }
    #[lean_obj::lean_export("Lean.Meta.SolveByElim.applyFirst", boxed, repr(x1 = u8))]
    pub fn apply_first(
        m: &mut MetaM<'_>,
        cfg: ApplyConfig,
        transparency: lean_types::init::meta_types::TransparencyMode,
        lemmas: List<Expr>,
        g: MVarId,
    ) -> MetaResult<List<MVarId>> {
        crate::tactic::init_ports();
        super::apply_first(m, &cfg, transparency, lemmas, &g)
    }
    #[lean_obj::lean_export("Lean.Meta.SolveByElim.elabContextLemmas", boxed)]
    pub fn elab_context_lemmas(
        m: &mut MetaM<'_>,
        cfg: SolveByElimConfig,
        g: MVarId,
        lemmas: List<Obj>,
        ctx: Obj,
    ) -> MetaResult<List<Expr>> {
        crate::tactic::init_ports();
        super::elab_context_lemmas(m, &cfg, &g, &lemmas, &ctx)
    }
    #[lean_obj::lean_export("Lean.Meta.SolveByElim.applyLemmas", boxed)]
    pub fn apply_lemmas(
        m: &mut MetaM<'_>,
        cfg: SolveByElimConfig,
        lemmas: List<Obj>,
        ctx: Obj,
        g: MVarId,
    ) -> MetaResult<lean_types::lean::meta::iterator::Iterator<List<MVarId>>> {
        crate::tactic::init_ports();
        super::apply_lemmas(m, &cfg, &lemmas, &ctx, &g)
    }
    #[lean_obj::lean_export("Lean.Meta.SolveByElim.applyFirstLemma", boxed)]
    pub fn apply_first_lemma(
        m: &mut MetaM<'_>,
        cfg: SolveByElimConfig,
        lemmas: List<Obj>,
        ctx: Obj,
        g: MVarId,
    ) -> MetaResult<List<MVarId>> {
        crate::tactic::init_ports();
        super::apply_first_lemma(m, &cfg, &lemmas, &ctx, &g)
    }
    #[lean_obj::lean_export("Lean.Meta.SolveByElim.solveByElim", boxed)]
    pub fn solve_by_elim(
        m: &mut MetaM<'_>,
        cfg: SolveByElimConfig,
        lemmas: List<Obj>,
        ctx: Obj,
        goals: List<MVarId>,
    ) -> MetaResult<List<MVarId>> {
        crate::tactic::init_ports();
        super::solve_by_elim(m, cfg, lemmas, ctx, goals)
    }
    #[lean_obj::lean_export("Lean.Meta.SolveByElim.saturateSymm", boxed)]
    pub fn saturate_symm(
        m: &mut MetaM<'_>,
        symm: bool,
        hyps: List<Expr>,
    ) -> MetaResult<List<Expr>> {
        crate::tactic::init_ports();
        super::saturate_symm(m, symm, hyps)
    }
    #[lean_obj::lean_export("Lean.MVarId.applyRules", boxed)]
    pub fn apply_rules(
        m: &mut MetaM<'_>,
        cfg: SolveByElimConfig,
        lemmas: List<Obj>,
        only: bool,
        g: MVarId,
    ) -> MetaResult<List<MVarId>> {
        crate::tactic::init_ports();
        super::apply_rules(m, cfg, lemmas, only, g)
    }

    #[allow(dead_code)]
    fn _nat(n: Nat) -> Nat {
        n
    }
}

/// `{ maxDepth }` for `BacktrackConfig`: Lean's default hooks (`proc := fun _ _ => pure none`,
/// `suspend := fun _ => pure false`, `discharge := fun _ => failure`).
pub(crate) fn default_backtrack_config(max_depth: u64) -> BacktrackConfig {
    let proc_ = Closure::from_monadic_fn::<MetaFamily>(2, |_, _| {
        Ok(lean_types::Option::<List<MVarId>>::none().into_obj())
    });
    let suspend = Closure::from_monadic_fn::<MetaFamily>(1, |_, _| Ok(Obj::boxed(0)));
    let discharge = Closure::from_monadic_fn::<MetaFamily>(1, |m, _| {
        failed::<Obj>(m).map_err(|e| e.into_obj())
    });
    BacktrackConfig::mk(
        Nat::from_u64(max_depth),
        proc_.into_obj(),
        suspend.into_obj(),
        discharge.into_obj(),
        false,
    )
}

/// `{} : ApplyConfig`.
pub(crate) fn default_apply_config() -> ApplyConfig {
    ApplyConfig::mk(
        lean_types::init::meta::defs::ApplyNewGoals::NonDependentFirst,
        true,
        false,
        true,
    )
}

/// `{} : ApplyRulesConfig` (`maxDepth := 50`).
pub fn default_apply_rules_config() -> ApplyRulesConfig {
    ApplyRulesConfig::mk(
        default_backtrack_config(50),
        default_apply_config(),
        lean_types::init::meta_types::TransparencyMode::Default,
        true,
        true,
    )
}

/// `{} : SolveByElimConfig` (`maxDepth := 6`).
pub fn default_config() -> SolveByElimConfig {
    let arc = ApplyRulesConfig::mk(
        default_backtrack_config(6),
        default_apply_config(),
        lean_types::init::meta_types::TransparencyMode::Default,
        true,
        true,
    );
    SolveByElimConfig::mk(arc, true, true, true, false)
}

/// `observing? (f g)` at `MetaM`: `f g`'s goals, or `none` with the state restored when it throws
/// (interrupts and runtime exceptions propagate, as `Core.tryCatch`).
fn observing_goals(
    m: &mut MetaM<'_>,
    f: &dyn Fn(&mut MetaM<'_>, &MVarId) -> MetaResult<List<MVarId>>,
    g: &MVarId,
) -> MetaResult<Option<List<MVarId>>> {
    let saved = m.save_state()?;
    match f(m, g) {
        Ok(l) => Ok(Some(l)),
        Err(e)
            if lean_obj::except::LeanException::is_interrupt(&e)
                || lean_obj::except::LeanException::is_runtime(&e) =>
        {
            Err(e)
        }
        Err(_) => {
            m.restore(&saved)?;
            Ok(None)
        }
    }
}

/// `repeat1' f goals maxIters` at `MetaM` (Lean/Meta/Tactic/Repeat.lean): `repeat'Core`'s loop
/// (`go`: the goals, the stack of later goal lists, the goals not revisited), the unassigned ones
/// of what it kept, "`repeat1'` made no progress" when `f` never succeeded.
pub fn repeat1_meta(
    m: &mut MetaM<'_>,
    f: &dyn Fn(&mut MetaM<'_>, &MVarId) -> MetaResult<List<MVarId>>,
    goals: List<MVarId>,
    max_iters: &Nat,
) -> MetaResult<List<MVarId>> {
    let mut n: u64 = max_iters.to_u64().unwrap_or(u64::MAX);
    let mut progress = false;
    let mut goals: std::collections::VecDeque<MVarId> = goals.iter().cloned().collect();
    let mut stk: Vec<std::collections::VecDeque<MVarId>> = Vec::new();
    let mut acc: Vec<MVarId> = Vec::new();
    loop {
        let Some(g) = goals.pop_front() else {
            // `| n, p, [], goals::stk, acc => go n p goals stk acc`; `| _, p, [], [], acc`
            match stk.pop() {
                Some(next) => {
                    goals = next;
                    continue;
                }
                None => break,
            }
        };
        if crate::tactic::meta::tactic::util::is_assigned(m, &g) {
            continue;
        }
        if n == 0 {
            // `(p, acc.push g ++ goals |> stk.foldl .appendList)`
            acc.push(g);
            acc.extend(goals.drain(..));
            for l in stk.drain(..).rev() {
                acc.extend(l);
            }
            break;
        }
        n -= 1;
        match observing_goals(m, f, &g)? {
            Some(new_goals) => {
                progress = true;
                stk.push(std::mem::replace(
                    &mut goals,
                    new_goals.iter().cloned().collect(),
                ));
            }
            None => acc.push(g),
        }
    }
    // `acc.filterM fun g => not <$> g.isAssigned`
    let kept: Vec<MVarId> = acc
        .into_iter()
        .filter(|g| !crate::tactic::meta::tactic::util::is_assigned(m, g))
        .collect();
    if !progress {
        return crate::tactic::meta::tactic::util::throw_error(
            m,
            crate::core::rt::message::of_str("`repeat1'` made no progress"),
        );
    }
    Ok(list(kept))
}

/// `instance : Coe SolveByElimConfig BacktrackConfig := ⟨(·.toApplyRulesConfig.toBacktrackConfig)⟩`
/// (`Coe` is represented by its only field, the function).
#[lean_obj::lean_export(
    "Lean.Meta.SolveByElim.SolveByElimConfig.instCoeBacktrackConfig",
    module = "Lean.Meta.Tactic.SolveByElim"
)]
pub fn inst_coe_backtrack_config() -> Obj {
    Closure::from_fn(1, |mut args| {
        let cfg = SolveByElimConfig::from_obj(args.pop().expect("one argument"));
        bt(&cfg).into_obj()
    })
    .into_obj()
}
