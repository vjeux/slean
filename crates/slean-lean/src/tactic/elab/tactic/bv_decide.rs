//! Port of Lean v4.36.0's `src/Lean/Elab/Tactic/BVDecide.lean` (Copyright (c) 2024 Lean FRO,
//! LLC, Apache 2.0): the `bv_decide`, `bv_check` and `bv_normalize` tactics and their frontends.
//!
//! `bv_decide?` (`evalBvTraceTactic` with `BVTrace`) and `bv_check`'s tactic (`evalBvCheckTactic`)
//! stay Lean's for now: their suggestions are syntax quotations. Calls into the `bv_decide`
//! frontend (slean-sym) go through lean-calls. Safe code over lean-types handles; C entries from
//! the generated exports (`ports.txt`).

use crate::tactic::runtime::TacticResult;
use crate::tactic::syntax;
use lean_obj::closure::Closure;
use lean_obj::monad::MonadHandle;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::MVarId;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
    Hyp, HypApi, Mode, ModeApi, PreProcessState, PreProcessStateApi, Target, TargetApi,
    TypeAnalysis, TypeAnalysisApi,
};
use lean_types::lean::meta::tactic::bv_decide::tactic_context::{TacticContext, TacticContextApi};
use lean_types::lean_std::tactic::bv_decide::syntax::{
    BVDecideConfig, BVDecideConfigApi, SolverMode,
};
use lean_types::monad::{
    CoreM, GrindFamily, MetaFamily, MetaM, PreProcessFamily, ReifyFamily, TacticM, TermM,
};
use lean_types::prelude::*;

use crate::core::rt::names::name_dotted;

/// The name `a.b.c` of its dotted components.
fn name(dotted: &str) -> Name {
    use lean_types::init::prelude::NameApi;
    dotted
        .split('.')
        .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)))
}

/// `throwError msg` at `CoreM`.
fn throw_error_core(m: &mut CoreM<'_>, msg: MessageData) -> Result<Obj, Exception> {
    crate::elab::log::core_throw_error(m, msg)
}

/// `throwError msg` at `TermElabM`.
fn throw_error_term(m: &mut TermM<'_>, msg: MessageData) -> Result<Obj, Exception> {
    crate::elab::log::term_throw_error(m, msg)
}

slean_version::if_else_ge_4_36!({
    lean_obj::import! {
        /// `ReifyM.run x hypotheses cfg` (`x` a Lean closure).
        fn reify_m_run(g: &mut lean_types::monad::GrindM<'_>, x: Obj, hypotheses: LArray<Hyp>, cfg: BVDecideConfig) -> Result<Obj, Exception> =
            "l_Lean_Meta_Tactic_BVDecide_ReifyM_run___redArg"(x, hypotheses, cfg, g..9);
        /// `closeWithBVReflection g unsatProver`.
        fn close_with_bv_reflection(r: &mut lean_types::monad::ReifyM<'_>, g: MVarId, unsat_prover: Obj) -> Result<Obj, Exception> =
            "l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg"(g, unsat_prover, r..11);
        /// `lratChecker ctx`, an `UnsatProver Unit`.
        pap fn lrat_checker_pap(ctx: TacticContext) -> Closure = "l_Lean_Meta_Tactic_BVDecide_lratChecker___boxed" / 16;
    }
} else {
    lean_obj::import! {
        /// `M.run x hypotheses cfg` (`x` a Lean closure; named `M` over `SymM` in <= v4.35).
        fn reify_m_run(s: &mut lean_types::monad::SymM<'_>, x: Obj, hypotheses: LArray<Hyp>, cfg: BVDecideConfig) -> Result<Obj, Exception> =
            "l_Lean_Meta_Tactic_BVDecide_M_run___redArg"(x, hypotheses, cfg, s..6);
        /// `closeWithBVReflection g unsatProver` (8-slot `ReifyM` in <= v4.35).
        fn close_with_bv_reflection(r: &mut lean_types::monad::ReifyM<'_>, g: MVarId, unsat_prover: Obj) -> Result<Obj, Exception> =
            "l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg"(g, unsat_prover, r..8);
        /// `lratChecker ctx`, an `UnsatProver Unit` (arity 9 in <= v4.35).
        pap fn lrat_checker_pap(ctx: TacticContext) -> Closure = "l_Lean_Meta_Tactic_BVDecide_lratChecker___boxed" / 9;
    }
});

/// `({} : BVDecideConfig)`.
fn default_bv_decide_config() -> BVDecideConfig {
    slean_version::if_else_ge_4_36!({
        BVDecideConfig::mk(
            lean_obj::Nat::small(10),
            true,
            true,
            false,
            true,
            true,
            true,
            true,
            true,
            false,
            lean_obj::Nat::small(100_000),
            false,
            SolverMode::Proof,
            false,
            lean_obj::Nat::small(64),
        )
    } else {
        BVDecideConfig::mk(
            lean_obj::Nat::small(10),
            true,
            true,
            false,
            true,
            true,
            true,
            true,
            true,
            false,
            lean_obj::Nat::small(100_000),
            false,
            SolverMode::Proof,
        )
    })
}

/// `({} : Grind.Config)`: `Grind.mkDefaultParams {}`'s configuration.

/// `{ target }`: `PreProcessM.run`'s initial state.
fn initial_state(target: Target) -> PreProcessState {
    use lean_containers::{HashMapExt, HashSetExt, PersistentHashMapExt};
    use lean_types::lean::meta::tactic::grind::bv_decide::types::{Caches, CachesApi};
    use lean_types::lean_std::data::hash_set::basic::HashSet;
    let phm = || {
        Value::from_obj(
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Name, Obj>::empty()
                .into_obj(),
        )
    };
    let caches = Caches::mk(phm(), phm(), phm(), phm());
    let type_analysis = TypeAnalysis::mk(
        HashSet::<Name>::empty(),
        HashSet::<Name>::empty(),
        Value::from_obj(
            lean_types::lean_std::data::hash_map::basic::HashMap::<Name, Obj>::empty().into_obj(),
        ),
        HashSet::<Name>::empty(),
    );
    PreProcessState::mk(caches, type_analysis, target, LArray::new(), false)
}

fn core<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut CoreM<'b> {
    t.inner_mut().inner_mut().inner_mut()
}

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

/// `ensureBvDecide`: an error unless `Std.Tactic.BVDecide` is imported.
pub fn ensure_bv_decide(c: &mut CoreM<'_>) -> TacticResult<()> {
    use crate::core::rt::core_m::CoreOps;
    let env = c.env();
    let idx = crate::env::environment::get_module_idx_q(&env, &name_dotted("Std.Tactic.BVDecide"));
    if idx.get().is_none() {
        throw_error_core(
            c,
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                "to use `bv_decide`, please include `import Std.Tactic.BVDecide`",
            )),
        )?;
    }
    Ok(())
}

/// `BVCheck.getSrcDir`: the directory of the file being elaborated.
pub fn get_src_dir(m: &mut TermM<'_>) -> TacticResult<FilePath> {
    use lean_types::lean::core_m::{ColdApi, ContextApi};
    let file_name = m.inner().inner().ctx().to_cold().file_name().clone();
    match slean_init::system::init::system::file_path::parent(FilePath::mk(file_name.clone()))
        .get()
        .cloned()
    {
        Some(dir) => Ok(dir),
        None => {
            let msg = MessageData::compose(
                MessageData::compose(
                    crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                        "cannot compute parent directory of `",
                    )),
                    crate::core::rt::message::of_text_string(file_name),
                ),
                crate::data::vocab::message_format::string_to_message_data_port(LString::new("`")),
            );
            throw_error_term(m, msg).map(|_| unreachable!())
        }
    }
}

/// `BVCheck.mkContext lratPath cfg types`: the tactic context with the LRAT path relative to the
/// file's directory.
pub fn bv_check_mk_context(
    m: &mut TermM<'_>,
    lrat_path: FilePath,
    cfg: BVDecideConfig,
    types: lean_types::Option<LArray<Name>>,
) -> TacticResult<TacticContext> {
    let lrat_path = slean_init::system::init::system::file_path::join(get_src_dir(m)?, lrat_path);
    crate::sym::bv_decide::tactic_context::entry_tactic_context_new(m, lrat_path, cfg, types)
}

/// `BVCheck.bvCheck g hypotheses ctx`: the reflected goal closed by the LRAT certificate the
/// context names.
pub fn bv_check(
    g: &mut lean_types::monad::GrindM<'_>,
    goal: MVarId,
    hypotheses: LArray<Hyp>,
    ctx: TacticContext,
) -> TacticResult<()> {
    slean_version::if_else_ge_4_36!({
        {
            let cfg = ctx.config().clone();
            let x = Closure::from_monadic_fn_with::<ReifyFamily>(
                vec![goal.into_obj(), ctx.into_obj()],
                0,
                |r, caps, _| {
                    let prover = lrat_checker_pap(TacticContext::from_obj(caps[1].clone())).into_obj();
                    close_with_bv_reflection(r, MVarId::from_obj(caps[0].clone()), prover)
                        .map(|_| Obj::boxed(0))
                        .map_err(Value::into_obj)
                },
            );
            reify_m_run(g, x.into_obj(), hypotheses, cfg)?;
            Ok(())
        }
    } else {
        bv_check_sym(g.inner_mut().inner_mut(), goal, hypotheses, ctx)
    })
}

slean_version::if_lt_4_36! {
    /// `BVCheck.bvCheck` in <= v4.35 (`SymM` directly; spec 036 FR4).
    pub fn bv_check_sym(
        s: &mut lean_types::monad::SymM<'_>,
        goal: MVarId,
        hypotheses: LArray<Hyp>,
        ctx: TacticContext,
    ) -> TacticResult<()> {
        let cfg = ctx.config().clone();
        let x = Closure::from_monadic_fn_with::<ReifyFamily>(
            vec![goal.into_obj(), ctx.into_obj()],
            0,
            |r, caps, _| {
                let prover = lrat_checker_pap(TacticContext::from_obj(caps[1].clone())).into_obj();
                close_with_bv_reflection(r, MVarId::from_obj(caps[0].clone()), prover)
                    .map(|_| Obj::boxed(0))
                    .map_err(Value::into_obj)
            },
        );
        reify_m_run(s, x.into_obj(), hypotheses, cfg)?;
        Ok(())
    }
}

/// `BVCheck.evalBvCheck target ctx warn`: `warn` when the preprocessing alone closes the target,
/// else `bvCheck` on the preprocessed hypotheses.
pub fn eval_bv_check(
    g: &mut lean_types::monad::GrindM<'_>,
    target: Target,
    ctx: TacticContext,
    warn: Obj,
) -> TacticResult<()> {
    use lean_obj::monad::Layer;
    let pctx = slean_version::if_else_ge_4_36!({
        crate::sym::bv_decide::normalize::basic::entry_tactic_context_pre_process_context(
            ctx.clone(),
        )
    } else {
        crate::sym::bv_decide::normalize::basic::entry_pre_process_context_new(
            Mode::solve(ctx.restricted_types().clone()),
            ctx.config().clone(),
            &lean_types::Option::none(),
        )
    });
    let (r, _s) = Layer::run(&pctx, initial_state(target), g.reborrow(), |p| {
        let p = &mut p.reborrow();
        let closed = slean_version::if_else_ge_4_36!({
            crate::sym::bv_decide::normalize::entry_bv_normalize(
                p,
                &lean_types::Option::none(),
            )?
        } else {
            crate::sym::bv_decide::normalize::entry_bv_normalize(p, &lean_types::Option::none())?
        });
        if closed {
            // `warn : MetaM Unit`, lifted.
            <Closure as Value>::from_obj(warn.clone())
                .call(
                    p.inner_mut().inner_mut().inner_mut().inner_mut(),
                    Vec::new(),
                )
                .map_err(Exception::from_obj)?;
            Ok(())
        } else {
            let goal = p.with_state(|s| {
                crate::sym::bv_decide::normalize::basic::entry_target_mvar_id(s.target())
            });
            let hyps = p.with_state(|s| s.hypotheses().clone());
            bv_check(p.inner_mut(), goal, hyps, ctx.clone())
        }
    });
    r
}

/// `$cfg:optConfig $[$types:bvTypes]?` after the tactic's keyword.
fn cfg_and_types(stx: &Syntax) -> Option<(Syntax, Option<Syntax>)> {
    let cfg = syntax::arg(stx, 1);
    if !syntax::is_of_kind(&cfg, &name_dotted("Lean.Parser.Tactic.optConfig")) {
        return None;
    }
    let opt = syntax::arg(stx, 2);
    if syntax::is_none(&opt) {
        return Some((cfg, None));
    }
    let types = syntax::arg(&opt, 0);
    if !syntax::is_of_kind(&types, &name_dotted("Lean.Parser.Tactic.bvTypes")) {
        return None;
    }
    Some((cfg, Some(types)))
}

fn opt_tsyntax(s: Option<Syntax>) -> lean_types::Option<TSyntax> {
    match s {
        Some(s) => lean_types::Option::some(TSyntax::from_obj(s.into_obj())),
        None => lean_types::Option::none(),
    }
}

/// An `IO` error lifted into `TacticM`: an error at the current reference with its text.
fn lift_io<T>(
    t: &mut TacticM<'_>,
    r: Result<T, lean_types::init::system::io_error::Error>,
) -> TacticResult<T> {
    r.map_err(|err| {
        use lean_types::lean::core_m::ContextApi;
        let rf = core(t).ctx().r#ref().clone();
        let msg = crate::core::rt::message::of_text_string(
            slean_init::system::init::system::io_error::to_string(err),
        );
        lean_types::lean::exception::ExceptionApi::error(rf, msg)
    })
}

/// `IO.FS.withTempFile f` at `TacticM`: `f` on a fresh temporary file, removed after it (`try …
/// finally`: also when `f` fails, the removal's error winning when both fail).
fn with_temp_file<R>(
    t: &mut TacticM<'_>,
    f: impl FnOnce(&mut TacticM<'_>, Obj, FilePath) -> TacticResult<R>,
) -> TacticResult<R> {
    use lean_types::ProdApi;
    let hp = lift_io(t, lean_calls::init::system::io::create_temp_file())?;
    let (handle, path) = (hp.fst().clone(), hp.snd().clone());
    let r = f(t, handle, path.clone());
    let fin = lift_io(t, lean_calls::init::system::io::remove_file(&path));
    match (r, fin) {
        (r, Ok(_)) => r,
        (_, Err(e)) => Err(e),
    }
}

/// `evalBvDecide`: `bv_decide config types?`, the main goal closed by bitblasting (the LRAT
/// proof in a temporary file).
pub fn eval_bv_decide(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let Some((cfg, types)) = syntax::is_of_kind(stx, &name_dotted("Lean.Parser.Tactic.bvDecide"))
        .then(|| cfg_and_types(stx))
        .flatten()
    else {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    ensure_bv_decide(core(t))?;
    let cfg = crate::sym::bv_decide::attr::elab_bv_decide_config(
        t,
        cfg,
        default_bv_decide_config(),
        true,
    )?;
    let types =
        crate::sym::bv_decide::attr::entry_elab_bv_decide_types(core(t), opt_tsyntax(types), &cfg)?;
    with_temp_file(t, move |t, _handle, lrat_file| {
        let ctx = crate::sym::bv_decide::tactic_context::entry_tactic_context_new(
            t.inner_mut(),
            lrat_file,
            cfg,
            types,
        )?;
        // `liftMetaFinishingTactic fun g => do …`
        crate::tactic::elab::tactic::basic::lift_meta_finishing_tactic(t, move |m, g| {
            let params = crate::grind::main_driver::exports::mk_default_params(
                m,
                default_grind_config(),
            )?;
            let x = Closure::from_monadic_fn_with::<GrindFamily>(
                vec![g.into_obj(), ctx.into_obj()],
                0,
                |gm, caps, _| {
                    crate::sym::bv_decide::main::entry_bv_decide(
                        gm,
                        Target::mvar_id_target(MVarId::from_obj(caps[0].clone())),
                        TacticContext::from_obj(caps[1].clone()),
                    )
                    .map(Value::into_obj)
                    .map_err(Value::into_obj)
                },
            );
            crate::grind::main_run::entry_grind_m_run(
                m,
                x.into_obj(),
                params,
                lean_types::Option::none(),
            )?;
            Ok(())
        })
    })
}

/// `evalBVNormalize`: `bv_normalize config types?`, the main goal replaced by its preprocessed
/// form (closed when the preprocessing closes it).
pub fn eval_bv_normalize(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use lean_types::ProdApi;
    use lean_types::lean::meta::tactic::assert::{Hypothesis, HypothesisApi};
    let Some((cfg, types)) =
        syntax::is_of_kind(stx, &name_dotted("Lean.Parser.Tactic.bvNormalize"))
            .then(|| cfg_and_types(stx))
            .flatten()
    else {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    ensure_bv_decide(core(t))?;
    let cfg = crate::sym::bv_decide::attr::elab_bv_decide_config(
        t,
        cfg,
        default_bv_decide_config(),
        true,
    )?;
    let types =
        crate::sym::bv_decide::attr::entry_elab_bv_decide_types(core(t), opt_tsyntax(types), &cfg)?;
    let g = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
    let params = crate::grind::main_driver::exports::mk_default_params(
        meta(t),
        default_grind_config(),
    )?;
    // `Normalize.bvNormalize.run (.new (.solve types) cfg) (.mvarIdTarget g)`
    let pctx = slean_version::if_else_ge_4_36!({
        crate::sym::bv_decide::normalize::basic::entry_pre_process_context_new(
            Mode::solve(types),
            cfg,
            &lean_types::Option::none(),
        )
    } else {
        crate::sym::bv_decide::normalize::basic::entry_pre_process_context_new(Mode::solve(types), cfg, &lean_types::Option::none())
    });
    let x = Closure::from_monadic_fn_with::<GrindFamily>(
        vec![pctx.into_obj(), g.into_obj()],
        0,
        |gm, caps, _| {
            use lean_obj::monad::Layer;
            let pctx = lean_types::lean::meta::tactic::bv_decide::normalize::basic::PreProcessContext::from_obj(
                caps[0].clone(),
            );
            let target = Target::mvar_id_target(MVarId::from_obj(caps[1].clone()));
            let (r, s) = Layer::run(&pctx, initial_state(target), gm.reborrow(), |p| {
                slean_version::if_else_ge_4_36!({
                    crate::sym::bv_decide::normalize::entry_bv_normalize(
                        &mut p.reborrow(),
                        &lean_types::Option::none(),
                    )
                } else {
                    crate::sym::bv_decide::normalize::entry_bv_normalize(
                        &mut p.reborrow(),
                        &lean_types::Option::none(),
                    )
                })
            });
            let r = r.map_err(Value::into_obj)?;
            Ok(lean_types::Prod::new(lean_types::Boxed::new(r), s).into_obj())
        },
    );
    let res: lean_types::Prod<lean_types::Boxed<bool>, PreProcessState> =
        ::lean_obj::retype(crate::grind::main_run::entry_grind_m_run(
            meta(t),
            x.into_obj(),
            params,
            lean_types::Option::none(),
        )?);
    let state = res.snd().clone();
    let goal = crate::sym::bv_decide::normalize::basic::entry_target_mvar_id(state.target());
    if crate::tactic::meta::tactic::util::is_assigned(meta(t), &goal) {
        crate::tactic::elab::tactic::basic::replace_main_goal(t, &List::nil())
    } else {
        let hyps: Vec<Hypothesis> = state
            .hypotheses()
            .iter()
            .map(|h| {
                Hypothesis::mk(
                    h.name().clone(),
                    h.r#type().clone(),
                    h.value().clone(),
                    lean_types::lean::expr::BinderInfo::Default,
                    lean_types::lean::local_context::LocalDeclKind::Default,
                )
            })
            .collect();
        let r = crate::tactic::meta::tactic::assert::exports::assert_hypotheses(
            meta(t),
            goal,
            LArray::from_vec(hyps),
        )?;
        let goal = r.snd().clone();
        crate::tactic::elab::tactic::basic::replace_main_goal(t, &List::cons(goal, List::nil()))
    }
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    pub fn ensure_bv_decide(c: &mut CoreM<'_>) -> TacticResult<()> {
        super::ensure_bv_decide(c)
    }

    pub fn get_src_dir(m: &mut TermM<'_>) -> TacticResult<FilePath> {
        super::get_src_dir(m)
    }

    pub fn bv_check_mk_context(
        m: &mut TermM<'_>,
        lrat_path: FilePath,
        cfg: BVDecideConfig,
        types: lean_types::Option<LArray<Name>>,
    ) -> TacticResult<TacticContext> {
        super::bv_check_mk_context(m, lrat_path, cfg, types)
    }

    pub fn bv_check(
        g: &mut lean_types::monad::GrindM<'_>,
        goal: MVarId,
        hypotheses: LArray<Hyp>,
        ctx: TacticContext,
    ) -> TacticResult<()> {
        super::bv_check(g, goal, hypotheses, ctx)
    }

    pub fn eval_bv_check(
        g: &mut lean_types::monad::GrindM<'_>,
        target: Target,
        ctx: TacticContext,
        warn: Obj,
    ) -> TacticResult<()> {
        super::eval_bv_check(g, target, ctx, warn)
    }

    pub fn get_lrat_file_name(m: &mut TermM<'_>) -> TacticResult<FilePath> {
        super::get_lrat_file_name(m)
    }

    pub fn bv_trace_mk_context(
        m: &mut TermM<'_>,
        cfg: BVDecideConfig,
        types: lean_types::Option<LArray<Name>>,
    ) -> TacticResult<TacticContext> {
        super::bv_trace_mk_context(m, cfg, types)
    }

    pub fn eval_bv_trace(
        g: &mut lean_types::monad::GrindM<'_>,
        target: Target,
        ctx: TacticContext,
    ) -> TacticResult<lean_types::lean::elab::tactic::bv_decide::TraceResult> {
        super::eval_bv_trace(g, target, ctx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.bvDecide",
        decl = "Lean.Elab.Tactic.BVDecide.evalBvDecide",
        lean_src = "Lean/Elab/Tactic/BVDecide.lean:199"
    )]
    pub fn eval_bv_decide(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_bv_decide(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.bvNormalize",
        decl = "Lean.Elab.Tactic.BVDecide.evalBVNormalize",
        lean_src = "Lean/Elab/Tactic/BVDecide.lean:260"
    )]
    pub fn eval_bv_normalize(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_bv_normalize(t, &stx)
    }
}

#[allow(unused_imports)]
use {MetaFamily as _, PreProcessFamily as _};

/// `({} : Grind.Config)`: `Grind.mkDefaultParams {}`'s configuration (the defaults of
/// `Init/Grind/Config.lean`, in declaration order).
pub(crate) fn default_grind_config() -> lean_types::init::grind::config::Config {
    use lean_types::init::grind::config::{Config, ConfigApi};
    let n = lean_obj::Nat::small;
    slean_version::if_else_ge_4_36!({
        Config::mk(
            false,                      // trace
            false,                      // markInstances
            false,                      // lax
            false,                      // suggestions
            false,                      // locals
            n(9),                       // splits
            n(5),                       // ematch
            n(8),                       // gen
            n(8),                       // genLocal
            n(1000),                    // instances
            true,                       // matchEqs
            true,                       // splitMatch
            true,                       // splitIte
            false,                      // splitIndPred
            false,                      // splitImp
            n(1000),                    // canonHeartbeats
            true,                       // ext
            false,                      // extAll
            true,                       // etaStruct
            true,                       // funext
            true,                       // lookahead
            true,                       // verbose
            true,                       // clean
            false,                      // qlia
            true,                       // mbtc
            true,                       // zetaDelta
            true,                       // zeta
            false,                      // distrib
            true,                       // ring
            n(100_000),                 // ringSteps
            n(1024),                    // ringMaxDegree
            true,                       // linarith
            true,                       // lia
            n(10_000),                  // liaSteps
            true,                       // hom
            true,                       // ac
            n(1000),                    // acSteps
            n(1_048_576),               // exp
            true,                       // abstractProof
            true,                       // inj
            true,                       // order
            n(10),                      // min
            n(50),                      // detailed
            true,                       // useSorry
            false,                      // revert
            true,                       // funCC
            true,                       // reducible
            lean_types::Option::none(), // maxSuggestions
        )
    } else {
        Config::mk(
            false,                      // trace
            false,                      // markInstances
            false,                      // lax
            false,                      // suggestions
            false,                      // locals
            n(9),                       // splits
            n(5),                       // ematch
            n(8),                       // gen
            n(8),                       // genLocal
            n(1000),                    // instances
            true,                       // matchEqs
            true,                       // splitMatch
            true,                       // splitIte
            false,                      // splitIndPred
            false,                      // splitImp
            n(1000),                    // canonHeartbeats
            true,                       // ext
            false,                      // extAll
            true,                       // etaStruct
            true,                       // funext
            true,                       // lookahead
            true,                       // verbose
            true,                       // clean
            false,                      // qlia
            true,                       // mbtc
            true,                       // zetaDelta
            true,                       // zeta
            true,                       // ring
            n(100_000),                 // ringSteps
            n(1024),                    // ringMaxDegree
            true,                       // linarith
            true,                       // lia
            n(10_000),                  // liaSteps
            true,                       // hom
            true,                       // ac
            n(1000),                    // acSteps
            n(1_048_576),               // exp
            true,                       // abstractProof
            true,                       // inj
            true,                       // order
            n(10),                      // min
            n(50),                      // detailed
            true,                       // useSorry
            false,                      // revert
            true,                       // funCC
            true,                       // reducible
            lean_types::Option::none(), // maxSuggestions
        )
    })
}

/// `logWarning msg` at `MetaM`.
fn log_warning_meta(m: &mut MetaM<'_>, msg: MessageData) -> Result<Obj, Exception> {
    crate::core::rt::log::log_warning(m, msg).map(|()| Obj::boxed(0))
}

/// `` `(tactic| bv_normalize $cfgStx $[$typesStx:bvTypes]?) ``, at the current reference.
fn bv_normalize_stx(ref_: &Syntax, cfg_stx: &Syntax, types: Option<Syntax>) -> Syntax {
    use lean_types::init::prelude::SyntaxApi;
    let info = slean_init::core_data::init::prelude::source_info_from_ref(ref_, false);
    let types: Vec<Syntax> = types.into_iter().collect();
    Syntax::node(
        info.clone(),
        name_dotted("Lean.Parser.Tactic.bvNormalize"),
        LArray::from_vec(vec![
            Syntax::atom(info.clone(), LString::new("bv_normalize")),
            cfg_stx.clone(),
            Syntax::node(info, name_dotted("null"), LArray::from_vec(types)),
        ]),
    )
}

/// `evalBvCheckTactic`'s `warn`: the goal closes by preprocessing alone, so a warning and a
/// `bv_normalize` suggestion.
fn bv_check_warn(
    m: &mut MetaM<'_>,
    tk: &Syntax,
    cfg_stx: &Syntax,
    types: Option<Syntax>,
) -> TacticResult<()> {
    use lean_types::lean::core_m::ContextApi;
    use lean_types::lean::meta::try_this::{
        Suggestion, SuggestionApi, SuggestionText, SuggestionTextApi,
    };
    let ref_ = m.inner().ctx().r#ref().clone();
    let stx = bv_normalize_stx(&ref_, cfg_stx, types);
    log_warning_meta(
        m,
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "This goal can be closed by only applying bv_normalize, no need to keep the LRAT proof around.",
        )),
    )?;
    let s = Suggestion::mk(
        SuggestionText::tsyntax(name_dotted("tactic"), TSyntax::from_obj(stx.into_obj())),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
    );
    crate::tactic_meta::meta::tactic::try_this::exports::add_suggestion(
        m.inner_mut(),
        tk.clone(),
        s,
        lean_types::Option::some(ref_),
        LString::new("Try this:"),
        lean_types::Option::none(),
        lean_types::lean::meta::hint::DiffGranularity::from_repr(4),
        crate::lean_globals::lean::message::NIL.get().clone(),
    )?;
    Ok(())
}

/// `evalBvCheckTactic`: `bv_check config types? "file.lrat"`, the main goal closed by the LRAT
/// proof in that file (next to the source file), or a `bv_normalize` suggestion when the
/// preprocessing alone closes it.
pub fn eval_bv_check_tactic(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let unsupported = crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax::<()>;
    if !syntax::is_of_kind(stx, &name_dotted("Lean.Parser.Tactic.bvCheck")) {
        return unsupported();
    }
    let cfg_stx = syntax::arg(stx, 1);
    if !syntax::is_of_kind(&cfg_stx, &name_dotted("Lean.Parser.Tactic.optConfig")) {
        return unsupported();
    }
    let tk = syntax::arg(stx, 0);
    let opt = syntax::arg(stx, 2);
    let types_stx = if syntax::is_none(&opt) {
        None
    } else {
        let ty = syntax::arg(&opt, 0);
        if !syntax::is_of_kind(&ty, &name_dotted("Lean.Parser.Tactic.bvTypes")) {
            return unsupported();
        }
        Some(ty)
    };
    let path = syntax::arg(stx, 3);
    if !syntax::is_of_kind(&path, &name_dotted("str")) {
        return unsupported();
    }
    ensure_bv_decide(core(t))?;
    let cfg = crate::sym::bv_decide::attr::elab_bv_decide_config(
        t,
        cfg_stx.clone(),
        default_bv_decide_config(),
        true,
    )?;
    let types = crate::sym::bv_decide::attr::entry_elab_bv_decide_types(
        core(t),
        opt_tsyntax(types_stx.clone()),
        &cfg,
    )?;
    let lrat = slean_init::core_data::init::meta::defs::tsyntax_get_string(&TSyntax::from_obj(
        path.into_obj(),
    ));
    let ctx = bv_check_mk_context(t.inner_mut(), FilePath::mk(lrat), cfg, types)?;
    let g = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
    let params = crate::grind::main_driver::exports::mk_default_params(
        meta(t),
        default_grind_config(),
    )?;
    let types_obj = match types_stx {
        Some(s) => lean_types::Option::some(s),
        None => lean_types::Option::none(),
    };
    let warn = Closure::from_monadic_fn_with::<MetaFamily>(
        vec![tk.into_obj(), cfg_stx.into_obj(), types_obj.into_obj()],
        0,
        |m, caps, _| {
            let types = lean_types::Option::<Syntax>::from_obj(caps[2].clone())
                .get()
                .cloned();
            bv_check_warn(
                m,
                &Syntax::from_obj(caps[0].clone()),
                &Syntax::from_obj(caps[1].clone()),
                types,
            )
            .map(|_| Obj::boxed(0))
            .map_err(Value::into_obj)
        },
    );
    let x = Closure::from_monadic_fn_with::<GrindFamily>(
        vec![g.into_obj(), ctx.into_obj(), warn.into_obj()],
        0,
        |gm, caps, _| {
            eval_bv_check(
                gm,
                Target::mvar_id_target(MVarId::from_obj(caps[0].clone())),
                TacticContext::from_obj(caps[1].clone()),
                caps[2].clone(),
            )
            .map(|_| Obj::boxed(0))
            .map_err(Value::into_obj)
        },
    );
    crate::grind::main_run::entry_grind_m_run(
        meta(t),
        x.into_obj(),
        params,
        lean_types::Option::none(),
    )?;
    Ok(())
}

/// `evalBvCheckTactic`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.bvCheck",
    decl = "Lean.Elab.Tactic.BVDecide.evalBvCheckTactic",
    lean_src = "Lean/Elab/Tactic/BVDecide.lean:245"
)]
pub fn entry_eval_bv_check_tactic(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
    crate::tactic::init_ports();
    eval_bv_check_tactic(t, &stx)
}

lean_obj::import! {
    /// `LRAT.trim proof` (Lean.Meta.Tactic.BVDecide.LRAT.Trim).
    fn lrat_trim(
        proof: &LArray<lean_types::lean_std::tactic::bv_decide::lrat::actions::Action<LArray<lean_obj::Int>, lean_obj::Nat>>,
    ) -> lean_types::init::prelude::Except<
        LString,
        LArray<lean_types::lean_std::tactic::bv_decide::lrat::actions::Action<LArray<lean_obj::Int>, lean_obj::Nat>>,
    > = "l_Lean_Meta_Tactic_BVDecide_LRAT_trim"(proof);
}

/// `BVTrace.getLratFileName`: `<file>-<declaration>-<line>-<column>.lrat` for the current
/// reference.
pub fn get_lrat_file_name(m: &mut TermM<'_>) -> TacticResult<FilePath> {
    use lean_types::lean::core_m::{ColdApi, ContextApi};
    use lean_types::lean::data::position::PositionApi;
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    let cold = m.inner().inner().ctx().to_cold().clone();
    let Some(base) = slean_init::system::init::system::file_path::file_name(FilePath::mk(
        cold.file_name().clone(),
    ))
    .get()
    .cloned() else {
        let msg = crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "could not find file name",
        ));
        return throw_error_term(m, msg).map(|_| unreachable!());
    };
    let Some(decl_name) = m.ctx().decl_name_q().get().cloned() else {
        let msg = crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "could not find declaration name",
        ));
        return throw_error_term(m, msg).map(|_| unreachable!());
    };
    // `getRefPos`: the reference's position, `0` without one.
    let r = m.inner().inner().ctx().r#ref().clone();
    let pos = slean_init::core_data::init::prelude::syntax_get_pos_q(&r, false)
        .get()
        .cloned()
        .unwrap_or_else(|| {
            use lean_types::init::prelude::PosRawApi;
            lean_types::init::prelude::PosRaw::mk(lean_obj::Nat::small(0))
        });
    let p = crate::data::data::position::to_position(cold.file_map().clone(), &pos);
    let s = format!(
        "{}-{}-{}-{}.lrat",
        base.as_str(),
        slean_init::core_data::init::data::to_string::name::name_to_string(decl_name, true)
            .as_str(),
        p.line(),
        p.column()
    );
    Ok(FilePath::mk(LString::new(&s)))
}

/// `BVTrace.mkContext cfg types?`: the context whose LRAT file is named for the current
/// declaration and position.
pub fn bv_trace_mk_context(
    m: &mut TermM<'_>,
    cfg: BVDecideConfig,
    types: lean_types::Option<LArray<Name>>,
) -> TacticResult<TacticContext> {
    let lrat_path = get_lrat_file_name(m)?;
    bv_check_mk_context(m, lrat_path, cfg, types)
}

/// `g.withContext x` in `GrindM`.
fn grind_with_mvar_context<R>(
    g: &mut lean_types::monad::GrindM<'_>,
    goal: &MVarId,
    f: impl FnOnce(&mut lean_types::monad::GrindM<'_>) -> TacticResult<R>,
) -> TacticResult<R> {
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let meta = g.inner_mut().inner_mut().inner_mut();
    let decl = crate::meta::imports::mvar_id_get_decl(meta, goal.clone())?;
    let meta_ctx = crate::core::rt::core_m::copy_of(meta.ctx())
        .with_lctx(decl.lctx().clone())
        .with_local_instances(decl.local_instances().clone());
    let mut g2 = g.map_inner(|gl| gl.map_inner(|s| s.map_inner(|meta| meta.rebind(&meta_ctx))));
    f(&mut g2.reborrow())
}

/// An `IO` error lifted into `GrindM`: an error at the current reference with its text.
fn lift_io_grind<T>(
    g: &mut lean_types::monad::GrindM<'_>,
    r: Result<T, lean_types::init::system::io_error::Error>,
) -> TacticResult<T> {
    use lean_types::lean::core_m::ContextApi;
    r.map_err(|err| {
        let rf = g.inner().inner().inner().inner().ctx().r#ref().clone();
        let msg = crate::core::rt::message::of_text_string(
            slean_init::system::init::system::io_error::to_string(err),
        );
        lean_types::lean::exception::ExceptionApi::error(rf, msg)
    })
}

/// `BVTrace.evalBvTrace target ctx`: `bvDecide` without trimming the proof, then what `bv_decide?`
/// suggests: `bv_normalize` when preprocessing closed the goal, `bv_check` on the (trimmed) LRAT
/// file, or `bv_decide` again when the CEGAR loop added lemmas.
pub fn eval_bv_trace(
    g: &mut lean_types::monad::GrindM<'_>,
    target: Target,
    ctx: TacticContext,
) -> TacticResult<lean_types::lean::elab::tactic::bv_decide::TraceResult> {
    use lean_types::lean::elab::tactic::bv_decide::{TraceResult, TraceResultApi};
    let cfg = ctx.config().clone();
    let ctx2 = ctx.clone().with_config(cfg.clone().with_trim_proofs(false));
    let goal = crate::sym::bv_decide::normalize::basic::entry_target_mvar_id(&target);
    let trace_res = grind_with_mvar_context(g, &goal, |g| {
        lean_calls::lean::meta::tactic::bv_decide::main::bv_decide(g, target, ctx2)
    })?;
    slean_version::if_else_ge_4_36!({
        {
            use lean_types::lean::elab::tactic::bv_decide::{TraceAction, TraceActionApi};
            use lean_types::lean::meta::tactic::bv_decide::main::ResultApi;
            use lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::CegarCertApi;
            let trace = trace_res.cegar_cert().clone();
            if trace.lrat_cert().get().is_none() {
                return Ok(TraceResult::mk(
                    trace.lemmas().clone(),
                    TraceAction::normalize(),
                ));
            }
            if !trace.lemmas().is_empty() {
                return Ok(TraceResult::mk(
                    trace.lemmas().clone(),
                    TraceAction::decide(),
                ));
            }
        }
    } else {
        {
            use lean_types::lean::meta::tactic::bv_decide::main::ResultApi;
            if trace_res.lrat_cert().get().is_none() {
                return Ok(TraceResult::normalize());
            }
        }
    });
    if cfg.trim_proofs() {
        // spec 036 FR4: slean-init's ports on v4.36, the compiled originals where slean-init's
        // ports-compat holds them.
        let proof = slean_version::if_else_ge_4_36!({
            slean_init::sat::lean_std::tactic::bv_decide::lrat::parser::load_lrat_proof(ctx.lrat_path())
        } else {
            lean_calls::lean_std::tactic::bv_decide::lrat::parser::load_lrat_proof(ctx.lrat_path()) // lean-calls: spec 036 FR4 (v4.35 held)
        });
        let proof = lift_io_grind(g, proof)?;
        let trimmed = match lrat_trim(&proof).view() {
            lean_types::init::prelude::ExceptView::Ok { a0 } => Ok(a0.clone()),
            lean_types::init::prelude::ExceptView::Error { a0 } => Err(
                slean_init::system::init::system::io_error::user_error(a0.clone()),
            ),
        };
        let trimmed = lift_io_grind(g, trimmed)?;
        let r = slean_version::if_else_ge_4_36!({
            slean_init::sat::lean_std::tactic::bv_decide::lrat::parser::dump_lrat_proof(
                ctx.lrat_path(),
                &trimmed,
                cfg.binary_proofs(),
            )
        } else {
            lean_calls::lean_std::tactic::bv_decide::lrat::parser::dump_lrat_proof( // lean-calls: spec 036 FR4 (v4.35 held)
                ctx.lrat_path(),
                &trimmed,
                cfg.binary_proofs(),
            )
        });
        lift_io_grind(g, r)?;
    }
    let Some(lrat_file) =
        slean_init::system::init::system::file_path::file_name(ctx.lrat_path().clone())
            .get()
            .cloned()
    else {
        let msg = crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "could not find file name",
        ));
        return throw_error_meta_bv_trace(g.inner_mut().inner_mut().inner_mut(), msg)
            .map(|_| unreachable!());
    };
    slean_version::if_else_ge_4_36!({
        {
            use lean_types::lean::elab::tactic::bv_decide::{TraceAction, TraceActionApi};
            Ok(TraceResult::mk(
                LArray::from_vec(Vec::new()),
                TraceAction::check(FilePath::mk(lrat_file)),
            ))
        }
    } else {
        Ok(TraceResult::check(FilePath::mk(lrat_file)))
    })
}

/// `throwError msg` at `MetaM`.
fn throw_error_meta_bv_trace(m: &mut MetaM<'_>, msg: MessageData) -> Result<Obj, Exception> {
    crate::elab::log::meta_throw_error(m, msg)
}

/// `node info kind args`.
fn stx_node(info: &lean_types::init::prelude::SourceInfo, kind: &str, args: Vec<Syntax>) -> Syntax {
    use lean_types::init::prelude::SyntaxApi;
    Syntax::node(info.clone(), name(kind), LArray::from_vec(args))
}

/// `atom info val`.
fn stx_atom(info: &lean_types::init::prelude::SourceInfo, val: &str) -> Syntax {
    use lean_types::init::prelude::SyntaxApi;
    Syntax::atom(info.clone(), LString::new(val))
}

/// `` `(tactic| have : $lemmaStx := by $proofStx) `` as the quotation in `withHaves` builds it, at
/// the current reference: its `this` a hygiene-info identifier scoped by the current macro scope,
/// resolving in the namespaces open where the quotation is written.
fn have_stx(m: &MetaM<'_>, lemma_stx: Syntax, proof_stx: Syntax) -> Syntax {
    use lean_types::init::prelude::{Preresolved, PreresolvedApi, SyntaxApi};
    use lean_types::lean::core_m::{ColdApi, ContextApi};
    let ctx = m.inner().ctx();
    let info = slean_init::core_data::init::prelude::source_info_from_ref(ctx.r#ref(), false);
    let cold = ctx.to_cold();
    let null = stx_node(&info, "null", Vec::new());
    let val = slean_init::core_data::init::prelude::add_macro_scope(
        cold.quot_context().clone(),
        Name::anonymous(),
        cold.curr_macro_scope().clone(),
    );
    let preresolved: Vec<Preresolved> = [
        "Lean.Elab.Tactic.BVDecide",
        "Lean.Meta.Tactic",
        "Lean.Meta.Tactic.BVDecide",
        "Lean.Elab.Tactic.BVDecide",
        "Lean.Meta",
    ]
    .iter()
    .map(|ns| Preresolved::namespace(name(ns)))
    .collect();
    let this = Syntax::ident(
        info.clone(),
        slean_init::core_data::init::prelude::string_to_raw_substring_prime(LString::new("")),
        val,
        List::from_vec(preresolved),
    );
    let let_id = stx_node(
        &info,
        "Lean.Parser.Term.letId",
        vec![stx_node(&info, "hygieneInfo", vec![this])],
    );
    let type_spec = stx_node(
        &info,
        "Lean.Parser.Term.typeSpec",
        vec![stx_atom(&info, ":"), lemma_stx],
    );
    let by_tactic = stx_node(
        &info,
        "Lean.Parser.Term.byTactic",
        vec![stx_atom(&info, "by"), proof_stx],
    );
    let let_id_decl = stx_node(
        &info,
        "Lean.Parser.Term.letIdDecl",
        vec![
            let_id,
            null.clone(),
            stx_node(&info, "null", vec![type_spec]),
            stx_atom(&info, ":="),
            by_tactic,
        ],
    );
    stx_node(
        &info,
        "Lean.Parser.Tactic.tacticHave__",
        vec![
            stx_atom(&info, "have"),
            stx_node(&info, "Lean.Parser.Term.letConfig", vec![null]),
            stx_node(&info, "Lean.Parser.Term.letDecl", vec![let_id_decl]),
        ],
    )
}

slean_version::if_ge_4_36! {
    /// `evalBvTraceTactic`'s final tactic: `bv_normalize`, `bv_check "<file>"` or `bv_decide`, with
    /// the call's configuration and types.
    fn bv_trace_final_tac(
        ref_: &Syntax,
        action: &lean_types::lean::elab::tactic::bv_decide::TraceAction,
        cfg_stx: &Syntax,
        types: Option<Syntax>,
    ) -> Syntax {
        use lean_types::lean::elab::tactic::bv_decide::TraceActionView;
        let info = lean_calls::init::prelude::from_ref(ref_, false);
        let types = stx_node(&info, "null", types.into_iter().collect());
        match action.view() {
            TraceActionView::Normalize => stx_node(
                &info,
                "Lean.Parser.Tactic.bvNormalize",
                vec![stx_atom(&info, "bv_normalize"), cfg_stx.clone(), types],
            ),
            TraceActionView::Check { path } => {
                use lean_types::init::prelude::{SourceInfo, SourceInfoApi};
                let lit = lean_calls::init::meta::defs::mk_str_lit(
                    FilePathApi::to_string(path).clone(),
                    SourceInfo::none(),
                );
                stx_node(
                    &info,
                    "Lean.Parser.Tactic.bvCheck",
                    vec![
                        stx_atom(&info, "bv_check"),
                        cfg_stx.clone(),
                        types,
                        Syntax::from_obj(lit.into_obj()),
                    ],
                )
            }
            TraceActionView::Decide => stx_node(
                &info,
                "Lean.Parser.Tactic.bvDecide",
                vec![stx_atom(&info, "bv_decide"), cfg_stx.clone(), types],
            ),
        }
    }
}

slean_version::if_lt_4_36! {
    fn bv_trace_final_tac_v35(
        ref_: &Syntax,
        res: &lean_types::lean::elab::tactic::bv_decide::TraceResult,
        cfg_stx: &Syntax,
        types: Option<Syntax>,
    ) -> Syntax {
        use lean_types::lean::elab::tactic::bv_decide::TraceResultView;
        let info = lean_calls::init::prelude::from_ref(ref_, false);
        let types = stx_node(&info, "null", types.into_iter().collect());
        match res.view() {
            TraceResultView::Normalize => stx_node(
                &info,
                "Lean.Parser.Tactic.bvNormalize",
                vec![stx_atom(&info, "bv_normalize"), cfg_stx.clone(), types],
            ),
            TraceResultView::Check { path } => {
                use lean_types::init::prelude::{SourceInfo, SourceInfoApi};
                let lit = lean_calls::init::meta::defs::mk_str_lit(
                    FilePathApi::to_string(path).clone(),
                    SourceInfo::none(),
                );
                stx_node(
                    &info,
                    "Lean.Parser.Tactic.bvCheck",
                    vec![
                        stx_atom(&info, "bv_check"),
                        cfg_stx.clone(),
                        types,
                        Syntax::from_obj(lit.into_obj()),
                    ],
                )
            }
            _ => unreachable!("TraceResult has two constructors in <= v4.35"),
        }
    }
}

/// `evalBvTraceTactic`: `bv_decide? config types?`, a suggestion of the tactics that close the
/// goal without a SAT solver call: the CEGAR loop's lemmas as `have`s, then `bv_normalize`,
/// `bv_check` on a recorded LRAT file, or `bv_decide`.
pub fn eval_bv_trace_tactic(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let unsupported = crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax::<()>;
    if !syntax::is_of_kind(stx, &name_dotted("Lean.Parser.Tactic.bvTrace")) {
        return unsupported();
    }
    let cfg_stx = syntax::arg(stx, 1);
    if !syntax::is_of_kind(&cfg_stx, &name_dotted("Lean.Parser.Tactic.optConfig")) {
        return unsupported();
    }
    let tk = syntax::arg(stx, 0);
    let opt = syntax::arg(stx, 2);
    let types_stx = if syntax::is_none(&opt) {
        None
    } else {
        let ty = syntax::arg(&opt, 0);
        if !syntax::is_of_kind(&ty, &name_dotted("Lean.Parser.Tactic.bvTypes")) {
            return unsupported();
        }
        Some(ty)
    };
    ensure_bv_decide(core(t))?;
    let cfg = crate::sym::bv_decide::attr::elab_bv_decide_config(
        t,
        cfg_stx.clone(),
        default_bv_decide_config(),
        true,
    )?;
    let types = crate::sym::bv_decide::attr::entry_elab_bv_decide_types(
        core(t),
        opt_tsyntax(types_stx.clone()),
        &cfg,
    )?;
    let ctx = bv_trace_mk_context(t.inner_mut(), cfg, types)?;
    let g = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
    let params = crate::grind::main_driver::exports::mk_default_params(
        meta(t),
        default_grind_config(),
    )?;
    let types_obj = match types_stx {
        Some(s) => lean_types::Option::some(s),
        None => lean_types::Option::none(),
    };
    let x = Closure::from_monadic_fn_with::<GrindFamily>(
        vec![
            g.into_obj(),
            ctx.into_obj(),
            tk.into_obj(),
            cfg_stx.into_obj(),
            types_obj.into_obj(),
        ],
        0,
        |gm, caps, _| {
            let types = lean_types::Option::<Syntax>::from_obj(caps[4].clone())
                .get()
                .cloned();
            bv_trace_run(
                gm,
                MVarId::from_obj(caps[0].clone()),
                TacticContext::from_obj(caps[1].clone()),
                &Syntax::from_obj(caps[2].clone()),
                &Syntax::from_obj(caps[3].clone()),
                types,
            )
            .map(|_| Obj::boxed(0))
            .map_err(Value::into_obj)
        },
    );
    crate::grind::main_run::entry_grind_m_run(
        meta(t),
        x.into_obj(),
        params,
        lean_types::Option::none(),
    )?;
    Ok(())
}

/// The `GrindM` part of `evalBvTraceTactic`.
fn bv_trace_run(
    g: &mut lean_types::monad::GrindM<'_>,
    goal: MVarId,
    ctx: TacticContext,
    tk: &Syntax,
    cfg_stx: &Syntax,
    types: Option<Syntax>,
) -> TacticResult<()> {
    use lean_types::lean::core_m::ContextApi;
    use lean_types::lean::meta::try_this::{
        Suggestion, SuggestionApi, SuggestionText, SuggestionTextApi,
    };
    let r = eval_bv_trace(g, Target::mvar_id_target(goal.clone()), ctx)?;
    let (haves, final_tac, ref_) = slean_version::if_else_ge_4_36!({
        {
            use lean_types::lean::elab::tactic::bv_decide::TraceResultApi;
            use lean_types::lean::meta::tactic::bv_decide::normalize::basic::HypApi as _;
            use lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::CegarHypApi;
            let lemmas = r.lemmas().clone();
            let haves = grind_with_mvar_context(g, &goal, |g| {
                let m = g.inner_mut().inner_mut().inner_mut();
                let mut haves: Vec<Syntax> = Vec::with_capacity(lemmas.len());
                for lemma in lemmas.iter() {
                    let lemma_stx =
                        crate::pp::delab_basic::entries7::delab_at_meta(
                            m,
                            lemma.hyp().r#type().clone(),
                            <lean_types::lean_std::data::tree_map::basic::TreeMap<
                                lean_obj::Nat,
                                lean_types::lean::data::options::Options,
                            > as lean_containers::tree_map::TreeMapExt<_, _>>::empty(),
                        )?;
                    let proof_stx = <Closure as Value>::from_obj(lemma.tactic_proof().clone())
                        .call(m, Vec::new())
                        .map_err(Exception::from_obj)?;
                    haves.push(have_stx(
                        m,
                        Syntax::from_obj(lemma_stx.into_obj()),
                        Syntax::from_obj(proof_stx),
                    ));
                }
                Ok(haves)
            })?;
            let ref_ = g.inner().inner().inner().inner().ctx().r#ref().clone();
            let final_tac = bv_trace_final_tac(&ref_, r.action(), cfg_stx, types);
            (haves, final_tac, ref_)
        }
    } else {
        {
            let ref_ = g.inner().inner().inner().inner().ctx().r#ref().clone();
            let final_tac = bv_trace_final_tac_v35(&ref_, &r, cfg_stx, types);
            (Vec::new(), final_tac, ref_)
        }
    });
    // `withHaves`: `(tacticSeq| $(haves.push finalTac)*)`, its empty separators null nodes
    // (`SepArray.ofElems`).
    let mut seq = haves;
    seq.push(final_tac);
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&ref_, false);
    let elems = slean_init::core_data::init::meta::defs::mk_sep_array(&LArray::from_vec(seq), {
        use lean_types::init::prelude::{SourceInfo, SourceInfoApi, SyntaxApi};
        Syntax::node(
            SourceInfo::none(),
            name_dotted("null"),
            LArray::from_vec(Vec::new()),
        )
    });
    let tac_seq = stx_node(
        &info,
        "Lean.Parser.Tactic.tacticSeq",
        vec![stx_node(
            &info,
            "Lean.Parser.Tactic.tacticSeq1Indented",
            vec![stx_node(&info, "null", elems.iter().cloned().collect())],
        )],
    );
    let s = Suggestion::mk(
        SuggestionText::tsyntax(
            name_dotted("Lean.Parser.Tactic.tacticSeq"),
            TSyntax::from_obj(tac_seq.into_obj()),
        ),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
    );
    crate::tactic_meta::meta::tactic::try_this::exports::add_suggestion(
        g.inner_mut().inner_mut().inner_mut().inner_mut(),
        tk.clone(),
        s,
        lean_types::Option::some(ref_),
        LString::new("Try this:"),
        lean_types::Option::none(),
        lean_types::lean::meta::hint::DiffGranularity::from_repr(4),
        crate::lean_globals::lean::message::NIL.get().clone(),
    )?;
    Ok(())
}

/// `evalBvTraceTactic`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.bvTrace",
    decl = "Lean.Elab.Tactic.BVDecide.evalBvTraceTactic",
    lean_src = "Lean/Elab/Tactic/BVDecide.lean:213"
)]
pub fn entry_eval_bv_trace_tactic(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
    crate::tactic::init_ports();
    eval_bv_trace_tactic(t, &stx)
}
