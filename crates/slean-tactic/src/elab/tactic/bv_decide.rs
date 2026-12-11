//! Port of Lean v4.36.0's `src/Lean/Elab/Tactic/BVDecide.lean` (Copyright (c) 2024 Lean FRO,
//! LLC, Apache 2.0): the `bv_decide`, `bv_check` and `bv_normalize` tactics and their frontends.
//!
//! `bv_decide?` (`evalBvTraceTactic` with `BVTrace`) and `bv_check`'s tactic (`evalBvCheckTactic`)
//! stay Lean's for now: their suggestions are syntax quotations. Calls into the `bv_decide`
//! frontend (slean-sym) go through lean-calls. Safe code over lean-types handles; C entries from
//! the generated exports (`ports.txt`).

use crate::runtime::TacticResult;
use crate::syntax;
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

/// The name `a.b.c` of its dotted components.
fn name(dotted: &str) -> Name {
    use lean_types::init::prelude::NameApi;
    dotted
        .split('.')
        .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)))
}

lean_obj::import! {
    /// `throwError msg` at `CoreM`, as compiled `ensureBvDecide` specializes it.
    fn throw_error_core(m: &mut CoreM<'_>, msg: MessageData) -> Result<Obj, Exception> =
        "l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0___redArg"(msg, m..2);
    /// `throwError msg` at `TermElabM`, as compiled `BVCheck.getSrcDir` specializes it.
    fn throw_error_term(m: &mut TermM<'_>, msg: MessageData) -> Result<Obj, Exception> =
        "l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0___redArg"(msg, m..6);
    /// `ReifyM.run x hypotheses cfg` (`x` a Lean closure).
    fn reify_m_run(g: &mut lean_types::monad::GrindM<'_>, x: Obj, hypotheses: LArray<Hyp>, cfg: BVDecideConfig) -> Result<Obj, Exception> =
        "l_Lean_Meta_Tactic_BVDecide_ReifyM_run___redArg"(x, hypotheses, cfg, g..9);
    /// `closeWithBVReflection g unsatProver`.
    fn close_with_bv_reflection(r: &mut lean_types::monad::ReifyM<'_>, g: MVarId, unsat_prover: Obj) -> Result<Obj, Exception> =
        "l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg"(g, unsat_prover, r..11);
    /// `lratChecker ctx`, an `UnsatProver Unit`.
    pap fn lrat_checker_pap(ctx: TacticContext) -> Closure = "l_Lean_Meta_Tactic_BVDecide_lratChecker___boxed" / 16;
}

/// `({} : BVDecideConfig)`.
fn default_bv_decide_config() -> BVDecideConfig {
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
    use slean_core::rt::core_m::CoreOps;
    let env = c.env();
    let idx = lean_calls::lean::environment::get_module_idx_q(&env, &name("Std.Tactic.BVDecide"));
    if idx.get().is_none() {
        throw_error_core(
            c,
            lean_calls::lean::message::string_to_message_data(LString::new(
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
    match lean_calls::init::system::file_path::parent(FilePath::mk(file_name.clone()))
        .get()
        .cloned()
    {
        Some(dir) => Ok(dir),
        None => {
            let msg = MessageData::compose(
                MessageData::compose(
                    lean_calls::lean::message::string_to_message_data(LString::new(
                        "cannot compute parent directory of `",
                    )),
                    slean_core::rt::message::of_text_string(file_name),
                ),
                lean_calls::lean::message::string_to_message_data(LString::new("`")),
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
    let lrat_path = lean_calls::init::system::file_path::join(get_src_dir(m)?, lrat_path);
    lean_calls::lean::meta::tactic::bv_decide::tactic_context::new(m, lrat_path, cfg, types)
}

/// `BVCheck.bvCheck g hypotheses ctx`: the reflected goal closed by the LRAT certificate the
/// context names.
pub fn bv_check(
    g: &mut lean_types::monad::GrindM<'_>,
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
    reify_m_run(g, x.into_obj(), hypotheses, cfg)?;
    Ok(())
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
    let pctx = lean_calls::lean::meta::tactic::bv_decide::normalize::basic::pre_process_context(
        ctx.clone(),
    );
    let (r, _s) = Layer::run(&pctx, initial_state(target), g.reborrow(), |p| {
        let p = &mut p.reborrow();
        if lean_calls::lean::meta::tactic::bv_decide::normalize::bv_normalize(
            p,
            &lean_types::Option::none(),
        )? {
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
                lean_calls::lean::meta::tactic::bv_decide::normalize::basic::mvar_id(s.target())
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
    if !syntax::is_of_kind(&cfg, &name("Lean.Parser.Tactic.optConfig")) {
        return None;
    }
    let opt = syntax::arg(stx, 2);
    if syntax::is_none(&opt) {
        return Some((cfg, None));
    }
    let types = syntax::arg(&opt, 0);
    if !syntax::is_of_kind(&types, &name("Lean.Parser.Tactic.bvTypes")) {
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
        let msg = slean_core::rt::message::of_text_string(
            lean_calls::init::system::io_error::to_string(err),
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
    let Some((cfg, types)) = syntax::is_of_kind(stx, &name("Lean.Parser.Tactic.bvDecide"))
        .then(|| cfg_and_types(stx))
        .flatten()
    else {
        return crate::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    ensure_bv_decide(core(t))?;
    let cfg = lean_calls::lean::meta::tactic::bv_decide::attr::elab_bv_decide_config(
        t,
        cfg,
        default_bv_decide_config(),
        true,
    )?;
    let types = lean_calls::lean::meta::tactic::bv_decide::attr::elab_bv_decide_types(
        core(t),
        opt_tsyntax(types),
        &cfg,
    )?;
    with_temp_file(t, move |t, _handle, lrat_file| {
        let ctx = lean_calls::lean::meta::tactic::bv_decide::tactic_context::new(
            t.inner_mut(),
            lrat_file,
            cfg,
            types,
        )?;
        // `liftMetaFinishingTactic fun g => do …`
        crate::elab::tactic::basic::lift_meta_finishing_tactic(t, move |m, g| {
            let params = lean_calls::lean::meta::tactic::grind::main::mk_default_params(
                m,
                default_grind_config(),
            )?;
            let x = Closure::from_monadic_fn_with::<GrindFamily>(
                vec![g.into_obj(), ctx.into_obj()],
                0,
                |gm, caps, _| {
                    lean_calls::lean::meta::tactic::bv_decide::main::bv_decide(
                        gm,
                        Target::mvar_id_target(MVarId::from_obj(caps[0].clone())),
                        TacticContext::from_obj(caps[1].clone()),
                    )
                    .map(Value::into_obj)
                    .map_err(Value::into_obj)
                },
            );
            lean_calls::lean::meta::tactic::grind::main::run::<Obj>(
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
    let Some((cfg, types)) = syntax::is_of_kind(stx, &name("Lean.Parser.Tactic.bvNormalize"))
        .then(|| cfg_and_types(stx))
        .flatten()
    else {
        return crate::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    ensure_bv_decide(core(t))?;
    let cfg = lean_calls::lean::meta::tactic::bv_decide::attr::elab_bv_decide_config(
        t,
        cfg,
        default_bv_decide_config(),
        true,
    )?;
    let types = lean_calls::lean::meta::tactic::bv_decide::attr::elab_bv_decide_types(
        core(t),
        opt_tsyntax(types),
        &cfg,
    )?;
    let g = crate::elab::tactic::basic::get_main_goal(t)?;
    let params = lean_calls::lean::meta::tactic::grind::main::mk_default_params(
        meta(t),
        default_grind_config(),
    )?;
    // `Normalize.bvNormalize.run (.new (.solve types) cfg) (.mvarIdTarget g)`
    let pctx = lean_calls::lean::meta::tactic::bv_decide::normalize::basic::new(
        Mode::solve(types),
        cfg,
        &lean_types::Option::none(),
    );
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
                lean_calls::lean::meta::tactic::bv_decide::normalize::bv_normalize(
                    &mut p.reborrow(),
                    &lean_types::Option::none(),
                )
            });
            let r = r.map_err(Value::into_obj)?;
            Ok(lean_types::Prod::new(lean_types::Boxed::new(r), s).into_obj())
        },
    );
    let res: lean_types::Prod<lean_types::Boxed<bool>, PreProcessState> =
        lean_calls::lean::meta::tactic::grind::main::run(
            meta(t),
            x.into_obj(),
            params,
            lean_types::Option::none(),
        )?;
    let state = res.snd().clone();
    let goal = lean_calls::lean::meta::tactic::bv_decide::normalize::basic::mvar_id(state.target());
    if crate::meta::tactic::util::is_assigned(meta(t), &goal) {
        crate::elab::tactic::basic::replace_main_goal(t, &List::nil())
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
        let r = lean_calls::lean::meta::tactic::assert::assert_hypotheses(
            meta(t),
            goal,
            LArray::from_vec(hyps),
        )?;
        let goal = r.snd().clone();
        crate::elab::tactic::basic::replace_main_goal(t, &List::cons(goal, List::nil()))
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

    pub fn eval_bv_decide(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::init_ports();
        super::eval_bv_decide(t, &stx)
    }

    pub fn eval_bv_normalize(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::init_ports();
        super::eval_bv_normalize(t, &stx)
    }
}

#[allow(unused_imports)]
use {MetaFamily as _, PreProcessFamily as _};

/// `({} : Grind.Config)`: `Grind.mkDefaultParams {}`'s configuration (the defaults of
/// `Init/Grind/Config.lean`, in declaration order).
fn default_grind_config() -> lean_types::init::grind::config::Config {
    use lean_types::init::grind::config::{Config, ConfigApi};
    let n = lean_obj::Nat::small;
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
}

lean_obj::import! {
    /// `logWarning msg` at `MetaM`, as compiled `evalBvCheckTactic` specializes it.
    fn log_warning_meta(m: &mut MetaM<'_>, msg: MessageData) -> Result<Obj, Exception> =
        "l_Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0"(msg, m..4);
}

/// `` `(tactic| bv_normalize $cfgStx $[$typesStx:bvTypes]?) ``, at the current reference.
fn bv_normalize_stx(ref_: &Syntax, cfg_stx: &Syntax, types: Option<Syntax>) -> Syntax {
    use lean_types::init::prelude::SyntaxApi;
    let info = lean_calls::init::prelude::from_ref(ref_, false);
    let types: Vec<Syntax> = types.into_iter().collect();
    Syntax::node(
        info.clone(),
        name("Lean.Parser.Tactic.bvNormalize"),
        LArray::from_vec(vec![
            Syntax::atom(info.clone(), LString::new("bv_normalize")),
            cfg_stx.clone(),
            Syntax::node(info, name("null"), LArray::from_vec(types)),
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
        lean_calls::lean::message::string_to_message_data(LString::new(
            "This goal can be closed by only applying bv_normalize, no need to keep the LRAT proof around.",
        )),
    )?;
    let s = Suggestion::mk(
        SuggestionText::tsyntax(name("tactic"), TSyntax::from_obj(stx.into_obj())),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
    );
    lean_calls::lean::meta::tactic::try_this::add_suggestion(
        m.inner_mut(),
        tk.clone(),
        s,
        lean_types::Option::some(ref_),
        LString::new("Try this:"),
        lean_types::Option::none(),
        4,
        lean_calls::lean::message::NIL.get().clone(),
    )?;
    Ok(())
}

/// `evalBvCheckTactic`: `bv_check config types? "file.lrat"`, the main goal closed by the LRAT
/// proof in that file (next to the source file), or a `bv_normalize` suggestion when the
/// preprocessing alone closes it.
pub fn eval_bv_check_tactic(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let unsupported = crate::elab::tactic::elab_term::throw_unsupported_syntax::<()>;
    if !syntax::is_of_kind(stx, &name("Lean.Parser.Tactic.bvCheck")) {
        return unsupported();
    }
    let cfg_stx = syntax::arg(stx, 1);
    if !syntax::is_of_kind(&cfg_stx, &name("Lean.Parser.Tactic.optConfig")) {
        return unsupported();
    }
    let tk = syntax::arg(stx, 0);
    let opt = syntax::arg(stx, 2);
    let types_stx = if syntax::is_none(&opt) {
        None
    } else {
        let ty = syntax::arg(&opt, 0);
        if !syntax::is_of_kind(&ty, &name("Lean.Parser.Tactic.bvTypes")) {
            return unsupported();
        }
        Some(ty)
    };
    let path = syntax::arg(stx, 3);
    if !syntax::is_of_kind(&path, &name("str")) {
        return unsupported();
    }
    ensure_bv_decide(core(t))?;
    let cfg = lean_calls::lean::meta::tactic::bv_decide::attr::elab_bv_decide_config(
        t,
        cfg_stx.clone(),
        default_bv_decide_config(),
        true,
    )?;
    let types = lean_calls::lean::meta::tactic::bv_decide::attr::elab_bv_decide_types(
        core(t),
        opt_tsyntax(types_stx.clone()),
        &cfg,
    )?;
    let lrat = lean_calls::init::meta::defs::get_string(&TSyntax::from_obj(path.into_obj()));
    let ctx = bv_check_mk_context(t.inner_mut(), FilePath::mk(lrat), cfg, types)?;
    let g = crate::elab::tactic::basic::get_main_goal(t)?;
    let params = lean_calls::lean::meta::tactic::grind::main::mk_default_params(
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
    lean_calls::lean::meta::tactic::grind::main::run::<Obj>(
        meta(t),
        x.into_obj(),
        params,
        lean_types::Option::none(),
    )?;
    Ok(())
}

/// `evalBvCheckTactic`.
pub fn entry_eval_bv_check_tactic(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
    crate::init_ports();
    eval_bv_check_tactic(t, &stx)
}
