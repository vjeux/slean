//! `Lean.Meta.Tactic.SolveByElim` (`Lean/Meta/Tactic/SolveByElim.lean`): `solve_by_elim`'s
//! configuration combinators, `applyTactics`/`applyFirst`, and the search (`solveByElim`,
//! `MVarId.applyRules`) on top of `backtrack`.
//!
//! Not ported (the compiled originals run): `mkAssumptionSet`.

use crate::calls;
use crate::meta::tactic::util::throw_error;
use crate::names;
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
use slean_core::m;
use slean_core::rt::trace::{default_trace_result, with_trace_node};
use slean_meta::basic::MetaOps;
use slean_meta::imports::MetaResult;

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
    let d = Closure::from_monadic_fn::<MetaFamily>(1, move |m, mut args| {
        let g = args.pop().expect("one argument");
        let passes = call_meta(m, &test, vec![g.clone()]).map_err(|e| e.into_obj())?;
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
    let p = Closure::from_monadic_fn::<MetaFamily>(2, move |m, mut args| {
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
        ok(crate::meta::tactic::intro::intro1p(m, &g).map(|(_, g)| List::cons(g, List::nil())))
    })
    .into_obj()
}

fn synth_assign(m: &mut MetaM<'_>, g: &MVarId) -> MetaResult<()> {
    let ty = crate::meta::tactic::util::get_type(m, g)?;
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
    let d = Closure::from_monadic_fn::<MetaFamily>(1, move |m, mut args| {
        let g = args.pop().expect("one argument");
        let r = lean_obj::except::try_catch(
            m,
            |m| call_meta(m, &discharge, vec![g.clone()]).map(Some),
            |_, _| Ok(None),
        )
        .map_err(|e: Exception| e.into_obj())?;
        match r {
            Some(o) => Ok(o),
            None => Closure::from_obj(old.clone()).call(m, vec![g]),
        }
    });
    with_discharge_obj(cfg, d.into_obj())
}

/// `cfg.introsAfter`.
pub fn intros_after(cfg: SolveByElimConfig) -> SolveByElimConfig {
    let f = Closure::from_monadic_fn::<MetaFamily>(1, |m, mut args| {
        let g = MVarId::from_obj(args.pop().expect("one argument"));
        match crate::meta::tactic::intro::intro1p(m, &g) {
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
        match crate::meta::tactic::constructor::constructor(m, &g, &acfg) {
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
    let p = Closure::from_monadic_fn::<MetaFamily>(2, move |m, mut args| {
        let goals = args.pop().expect("two arguments");
        let orig = args.pop().expect("two arguments");
        let r: MetaResult<()> = (|| {
            let mut sols = Vec::new();
            for g in List::<MVarId>::from_obj(orig.clone()).iter() {
                let e =
                    m.with_mvar_context(g, |m| Ok(m.instantiate_mvars(Expr::mvar(g.clone()))))?;
                sols.push(e);
            }
            let passed = call_meta(m, &test, vec![List::from_vec(sols).into_obj()])?;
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
    let f = Closure::from_monadic_fn::<MetaFamily>(1, move |m, mut args| {
        let sols_obj = args.pop().expect("one argument");
        let sols = List::<Expr>::from_obj(sols_obj.clone());
        if sols.iter().any(lean_calls::lean::expr::has_m_var) {
            Ok(Obj::boxed(1))
        } else {
            Closure::from_obj(test.clone()).call(m, vec![sols_obj])
        }
    });
    test_partial_solutions(cfg, f.into_obj())
}

/// `cfg.requireUsingAll use`: solutions must mention every expression of `use`.
pub fn require_using_all(cfg: SolveByElimConfig, use_: List<Expr>) -> SolveByElimConfig {
    let f = Closure::from_monadic_fn::<MetaFamily>(1, move |_, mut args| {
        let sols = List::<Expr>::from_obj(args.pop().expect("one argument"));
        let all = use_.iter().all(|e| {
            sols.iter()
                .any(|s| lean_calls::lean::util::find_expr::occurs(e.clone(), s))
        });
        Ok(Obj::boxed(all as usize))
    });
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
    let iter = lean_calls::lean::meta::iterator::of_list(m, lemmas)?;
    let (cfg, g) = (cfg.clone(), g.clone());
    let f = Closure::from_monadic_fn::<MetaFamily>(1, move |m, mut args| {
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
                    crate::meta::tactic::apply::apply(m, &g, e.clone(), &cfg, None)
                })?;
                let mut kept = Vec::new();
                for g in goals.iter() {
                    let r = lean_obj::except::try_catch(
                        m,
                        |m| {
                            lean_calls::lean::meta::tactic::util::infer_instance(m, g.clone())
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
    Ok(lean_calls::lean::meta::iterator::filter_map_m(
        f.into_obj(),
        iter,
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
    // The compiled original: it runs `TermElabM.run'` with the default context and state.
    lean_calls::lean::meta::tactic::solve_by_elim::elab_context_lemmas(
        m,
        cfg.clone(),
        g.clone(),
        lemmas.clone(),
        ctx.clone(),
    )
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
        let (c, l, x) = (cfg.clone(), lemmas.clone(), ctx.clone());
        let next = Closure::from_monadic_fn::<MetaFamily>(1, move |m, mut args| {
            let g = MVarId::from_obj(args.pop().expect("one argument"));
            ok(apply_lemmas(m, &c, &l, &x, &g))
        });
        crate::meta::tactic::backtrack::backtrack(
            m,
            bt(cfg),
            TRACE_SOLVE_BY_ELIM.get().clone(),
            next.into_obj(),
            goals,
        )
    } else {
        let (c, l, x) = (cfg.clone(), lemmas.clone(), ctx.clone());
        let f = Closure::from_monadic_fn::<MetaFamily>(1, move |m, mut args| {
            let g = MVarId::from_obj(args.pop().expect("one argument"));
            ok(apply_first_lemma(m, &c, &l, &x, &g))
        });
        let max_depth = bt(cfg).max_depth().clone();
        lean_calls::lean::meta::tactic::solve_by_elim::repeat1_prime_at_solve_by_elim(
            m,
            f.into_obj(),
            goals,
            max_depth,
        )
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
                        let g = lean_calls::lean::meta::tactic::apply::exfalso(m, gv[0].clone())?;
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
            |m| crate::meta::tactic::symm::expr_apply_symm(m, h).map(Some),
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
            let hyps: Vec<Expr> = crate::elab::tactic::generalize::get_local_hyps(t.inner())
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
pub mod exports {
    use super::*;

    pub fn accept(cfg: SolveByElimConfig, test: Obj) -> SolveByElimConfig {
        crate::init_ports();
        super::accept(cfg, test)
    }
    pub fn main_goal_proc(cfg: SolveByElimConfig, p: Obj) -> SolveByElimConfig {
        crate::init_ports();
        super::main_goal_proc(cfg, p)
    }
    pub fn intros(cfg: SolveByElimConfig) -> SolveByElimConfig {
        crate::init_ports();
        super::intros(cfg)
    }
    pub fn synth_instance(cfg: SolveByElimConfig) -> SolveByElimConfig {
        crate::init_ports();
        super::synth_instance(cfg)
    }
    pub fn with_discharge(cfg: SolveByElimConfig, d: Obj) -> SolveByElimConfig {
        crate::init_ports();
        super::with_discharge(cfg, d)
    }
    pub fn intros_after(cfg: SolveByElimConfig) -> SolveByElimConfig {
        crate::init_ports();
        super::intros_after(cfg)
    }
    pub fn constructor_after(cfg: SolveByElimConfig) -> SolveByElimConfig {
        crate::init_ports();
        super::constructor_after(cfg)
    }
    pub fn synth_instance_after(cfg: SolveByElimConfig) -> SolveByElimConfig {
        crate::init_ports();
        super::synth_instance_after(cfg)
    }
    pub fn test_partial_solutions(cfg: SolveByElimConfig, test: Obj) -> SolveByElimConfig {
        crate::init_ports();
        super::test_partial_solutions(cfg, test)
    }
    pub fn test_solutions(cfg: SolveByElimConfig, test: Obj) -> SolveByElimConfig {
        crate::init_ports();
        super::test_solutions(cfg, test)
    }
    pub fn require_using_all(cfg: SolveByElimConfig, use_: List<Expr>) -> SolveByElimConfig {
        crate::init_ports();
        super::require_using_all(cfg, use_)
    }
    pub fn process_options(cfg: SolveByElimConfig) -> SolveByElimConfig {
        crate::init_ports();
        super::process_options(cfg)
    }
    pub fn apply_tactics(
        m: &mut MetaM<'_>,
        cfg: ApplyConfig,
        transparency: lean_types::init::meta_types::TransparencyMode,
        lemmas: List<Expr>,
        g: MVarId,
    ) -> MetaResult<lean_types::lean::meta::iterator::Iterator<List<MVarId>>> {
        crate::init_ports();
        super::apply_tactics(m, &cfg, transparency, lemmas, &g)
    }
    pub fn apply_first(
        m: &mut MetaM<'_>,
        cfg: ApplyConfig,
        transparency: lean_types::init::meta_types::TransparencyMode,
        lemmas: List<Expr>,
        g: MVarId,
    ) -> MetaResult<List<MVarId>> {
        crate::init_ports();
        super::apply_first(m, &cfg, transparency, lemmas, &g)
    }
    pub fn elab_context_lemmas(
        m: &mut MetaM<'_>,
        cfg: SolveByElimConfig,
        g: MVarId,
        lemmas: List<Obj>,
        ctx: Obj,
    ) -> MetaResult<List<Expr>> {
        crate::init_ports();
        super::elab_context_lemmas(m, &cfg, &g, &lemmas, &ctx)
    }
    pub fn apply_lemmas(
        m: &mut MetaM<'_>,
        cfg: SolveByElimConfig,
        lemmas: List<Obj>,
        ctx: Obj,
        g: MVarId,
    ) -> MetaResult<lean_types::lean::meta::iterator::Iterator<List<MVarId>>> {
        crate::init_ports();
        super::apply_lemmas(m, &cfg, &lemmas, &ctx, &g)
    }
    pub fn apply_first_lemma(
        m: &mut MetaM<'_>,
        cfg: SolveByElimConfig,
        lemmas: List<Obj>,
        ctx: Obj,
        g: MVarId,
    ) -> MetaResult<List<MVarId>> {
        crate::init_ports();
        super::apply_first_lemma(m, &cfg, &lemmas, &ctx, &g)
    }
    pub fn solve_by_elim(
        m: &mut MetaM<'_>,
        cfg: SolveByElimConfig,
        lemmas: List<Obj>,
        ctx: Obj,
        goals: List<MVarId>,
    ) -> MetaResult<List<MVarId>> {
        crate::init_ports();
        super::solve_by_elim(m, cfg, lemmas, ctx, goals)
    }
    pub fn saturate_symm(
        m: &mut MetaM<'_>,
        symm: bool,
        hyps: List<Expr>,
    ) -> MetaResult<List<Expr>> {
        crate::init_ports();
        super::saturate_symm(m, symm, hyps)
    }
    pub fn apply_rules(
        m: &mut MetaM<'_>,
        cfg: SolveByElimConfig,
        lemmas: List<Obj>,
        only: bool,
        g: MVarId,
    ) -> MetaResult<List<MVarId>> {
        crate::init_ports();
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
