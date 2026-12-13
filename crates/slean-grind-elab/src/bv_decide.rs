//! Port of Lean v4.36.0's `src/Lean/Elab/Tactic/Grind/BVDecide.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): `bv_decide`, `bv_decide?`, `bv_check`, `bv_normalize` and
//! `bv_decide_push` in `sym =>` mode, and the configuration elaborator they share.
//!
//! The quotations (`bv_decide?`'s `have` steps, its `grindSeq`, the `bv_normalize`/`bv_check`/
//! `bv_decide` steps) are built as the compiled quotations build them, the hygiene information
//! included.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::basic::{get_main_goal, lift_goal_m, lift_grind_m, replace_main_goal};
use crate::runtime::{Res, core, stx_is_none, stx_is_of_kind};
use lean_obj::monad::MonadHandle;
use lean_obj::{LArray, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::init::system::file_path::FilePathApi;
use lean_types::lean::expr::MVarId;
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
    Mode, ModeApi, PreProcessState, PreProcessStateApi, Target, TargetApi, TypeAnalysis,
    TypeAnalysisApi,
};
use lean_types::lean_std::tactic::bv_decide::syntax::{
    BVDecideConfig, BVDecideConfigApi, SolverMode,
};
use lean_types::monad::GrindTacticM;
use lean_types::prelude::*;
use slean_core::m;
use slean_tactic::syntax::arg;

slean_sym::name! {
    K_BV_DECIDE = "Lean.Parser.Tactic.Grind.bvDecide",
    K_BV_NORMALIZE = "Lean.Parser.Tactic.Grind.bvNormalize",
    K_BV_DECIDE_PUSH = "Lean.Parser.Tactic.Grind.bvDecidePush",
    K_OPT_CONFIG = "Lean.Parser.Tactic.optConfig",
    K_BV_TYPES = "Lean.Parser.Tactic.bvTypes",
    BV_DECIDE = "bv_decide",
    BV_NORMALIZE = "bv_normalize",
    BV_DECIDE_PUSH = "bv_decide_push",
}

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

/// `elabBVDecideConfig cfg goal elaborator`: the configuration elaborated as a tactic would, with
/// `goal` as the only goal.
pub fn elab_bv_decide_config(
    m: &mut lean_types::monad::TermM<'_>,
    cfg: Syntax,
    goal: MVarId,
    elaborator: Name,
) -> Res<BVDecideConfig> {
    use lean_obj::monad::Layer;
    use lean_types::lean::elab::term::term_elab_m::{TacticState, TacticStateApi};
    let ctx = lean_types::lean::elab::tactic::basic::Context::mk(elaborator, true);
    let s = TacticState::mk(List::cons(goal, List::nil()));
    let (r, _) = Layer::run(&ctx, s, m.reborrow(), |l| {
        slean_sym::bv_decide::attr::elab_bv_decide_config(
            &mut l.reborrow(),
            cfg,
            default_bv_decide_config(),
            true,
        )
    });
    r
}

/// `$cfg:optConfig $[$types:bvTypes]?`: the configuration and the optional types clause.
fn cfg_and_types(stx: &Syntax) -> Option<(Syntax, Option<Syntax>)> {
    let cfg = arg(stx, 1);
    if !stx_is_of_kind(&cfg, K_OPT_CONFIG.get()) {
        return None;
    }
    let opt = arg(stx, 2);
    if stx_is_none(&opt) {
        return Some((cfg, None));
    }
    let types = arg(&opt, 0);
    if !stx_is_of_kind(&types, K_BV_TYPES.get()) {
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

/// `evalBvDecide`: `bv_decide config types?`, the main goal closed by bit-blasting (the LRAT proof
/// in a temporary file).
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.bvDecide",
    decl = "_private.Lean.Elab.Tactic.Grind.BVDecide.0.Lean.Elab.Tactic.Grind.evalBvDecide",
    lean_src = "Lean/Elab/Tactic/Grind/BVDecide.lean:29"
)]
pub fn eval_bv_decide(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    use lean_types::lean::meta::tactic::grind::types::GoalApi;
    let Some((cfg, types)) = (stx_is_of_kind(&stx, K_BV_DECIDE.get()))
        .then(|| cfg_and_types(&stx))
        .flatten()
    else {
        return slean_tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    lean_calls::lean::elab::tactic::bv_decide::ensure_bv_decide(core(t))?;
    let g = get_main_goal(t)?;
    let cfg = elab_bv_decide_config(
        crate::runtime::term(t),
        cfg,
        g.mvar_id().clone(),
        BV_DECIDE.get().clone(),
    )?;
    let types = lean_calls::lean::meta::tactic::bv_decide::attr::elab_bv_decide_types(
        core(t),
        opt_tsyntax(types),
        &cfg,
    )?;
    with_temp_file(t, move |t, _handle, lrat_file| {
        let (g, cfg, types) = (g.clone(), cfg.clone(), types.clone());
        let r: Res<()> = (|| {
            let ctx = lean_calls::lean::meta::tactic::bv_decide::tactic_context::new(
                crate::runtime::term(t),
                lrat_file,
                cfg,
                types,
            )?;
            lift_grind_m(t, move |gm| {
                lean_calls::lean::meta::tactic::bv_decide::main::bv_decide(
                    gm,
                    Target::grind_target(g),
                    ctx,
                )
            })?;
            replace_main_goal(t, List::nil())
        })();
        r
    })
}

/// An `IO` error lifted into `GrindTacticM` (`liftIOCore`): an error at the current reference
/// with the error's text.
fn lift_io<T>(
    t: &mut GrindTacticM<'_>,
    r: Result<T, lean_types::init::system::io_error::Error>,
) -> Res<T> {
    r.map_err(|err| {
        use lean_types::init::data::format::basic::{Format, FormatApi};
        let rf = crate::runtime::core_ctx(t).r#ref().clone();
        let msg = lean_calls::lean::message::of_format(Format::text(
            lean_calls::init::system::io_error::to_string(err),
        ));
        lean_types::lean::exception::Exception::error(rf, msg)
    })
}

/// `IO.FS.withTempFile f` at `GrindTacticM`: `f` on a fresh temporary file, removed after it
/// (`try ... finally`: also when `f` fails, the removal's error winning when both fail).
fn with_temp_file<R>(
    t: &mut GrindTacticM<'_>,
    f: impl FnOnce(&mut GrindTacticM<'_>, Obj, lean_types::init::system::file_path::FilePath) -> Res<R>,
) -> Res<R> {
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

/// `{ target }` (`PreProcessM.run`'s initial state).
fn initial_state(target: Target) -> PreProcessState {
    use lean_containers::{HashMapExt, HashSetExt, PersistentHashMapExt};
    use lean_types::lean::meta::tactic::grind::bv_decide::types::{Caches, CachesApi};
    let phm = || {
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Name, Obj>::empty()
            .into_obj()
    };
    let caches = Caches::mk(phm(), phm(), phm(), phm());
    let type_analysis = TypeAnalysis::mk(
        lean_types::lean_std::data::hash_set::basic::HashSet::<Name>::empty(),
        lean_types::lean_std::data::hash_set::basic::HashSet::<Name>::empty(),
        Value::from_obj(
            lean_types::lean_std::data::hash_map::basic::HashMap::<Name, Obj>::empty().into_obj(),
        ),
        lean_types::lean_std::data::hash_set::basic::HashSet::<Name>::empty(),
    );
    PreProcessState::mk(caches, type_analysis, target, LArray::new(), false)
}

/// `evalBVNormalize`: `bv_normalize config types?`, the main goal closed by the normalizer alone.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.bvNormalize",
    decl = "_private.Lean.Elab.Tactic.Grind.BVDecide.0.Lean.Elab.Tactic.Grind.evalBVNormalize",
    lean_src = "Lean/Elab/Tactic/Grind/BVDecide.lean:88"
)]
pub fn eval_bv_normalize(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    use lean_obj::monad::Layer;
    use lean_types::lean::meta::tactic::grind::types::GoalApi;
    let Some((cfg, types)) = (stx_is_of_kind(&stx, K_BV_NORMALIZE.get()))
        .then(|| cfg_and_types(&stx))
        .flatten()
    else {
        return slean_tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    lean_calls::lean::elab::tactic::bv_decide::ensure_bv_decide(core(t))?;
    let g = get_main_goal(t)?;
    let cfg = elab_bv_decide_config(
        crate::runtime::term(t),
        cfg,
        g.mvar_id().clone(),
        BV_NORMALIZE.get().clone(),
    )?;
    let types = lean_calls::lean::meta::tactic::bv_decide::attr::elab_bv_decide_types(
        core(t),
        opt_tsyntax(types),
        &cfg,
    )?;
    let ctx = slean_version::if_else_ge_4_36!({
        lean_calls::lean::meta::tactic::bv_decide::normalize::basic::new(
            Mode::solve(types),
            cfg,
            &lean_types::Option::none(),
        )
    } else {
        lean_calls::lean::meta::tactic::bv_decide::normalize::basic::new(Mode::solve(types), cfg)
    });
    let state = lift_grind_m(t, move |gm| {
        let s0 = initial_state(Target::grind_target(g));
        let (r, s) = Layer::run(&ctx, s0, gm.reborrow(), |p| {
            slean_version::if_else_ge_4_36!({
                lean_calls::lean::meta::tactic::bv_decide::normalize::bv_normalize(
                    &mut p.reborrow(),
                    &lean_types::Option::none(),
                )
            } else {
                lean_calls::lean::meta::tactic::bv_decide::normalize::bv_normalize(
                    &mut p.reborrow(),
                )
            })
        });
        r.map(|_| s)
    })?;
    let mvar_id =
        lean_calls::lean::meta::tactic::bv_decide::normalize::basic::mvar_id(state.target());
    if crate::rewrite::is_assigned(t, &mvar_id) {
        replace_main_goal(t, List::nil())
    } else {
        crate::runtime::throw_error(t, m!("`bv_normalize` failed to close the goal"))
    }
}

/// `evalBVPush`: `bv_decide_push config`, the normalizer's push mode on the main goal.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.bvDecidePush",
    decl = "_private.Lean.Elab.Tactic.Grind.BVDecide.0.Lean.Elab.Tactic.Grind.evalBVPush",
    lean_src = "Lean/Elab/Tactic/Grind/BVDecide.lean:103"
)]
pub fn eval_bv_push(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    use lean_obj::monad::Layer;
    use lean_types::lean::meta::tactic::bv_decide::normalize::basic::TargetView;
    use lean_types::lean::meta::tactic::grind::types::GoalApi;
    let cfg = arg(&stx, 1);
    if !stx_is_of_kind(&stx, K_BV_DECIDE_PUSH.get()) || !stx_is_of_kind(&cfg, K_OPT_CONFIG.get()) {
        return slean_tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    lean_calls::lean::elab::tactic::bv_decide::ensure_bv_decide(core(t))?;
    let g = get_main_goal(t)?;
    let cfg = elab_bv_decide_config(
        crate::runtime::term(t),
        cfg,
        g.mvar_id().clone(),
        BV_DECIDE_PUSH.get().clone(),
    )?;
    lift_goal_m(t, move |gm| {
        let g = slean_grind::handles::get_goal(gm);
        let ctx = slean_version::if_else_ge_4_36!({
            lean_calls::lean::meta::tactic::bv_decide::normalize::basic::new(
                Mode::push(),
                cfg,
                &lean_types::Option::none(),
            )
        } else {
            lean_calls::lean::meta::tactic::bv_decide::normalize::basic::new(Mode::push(), cfg)
        });
        let s0 = initial_state(Target::grind_target(g));
        let (r, state) = Layer::run(&ctx, s0, gm.inner_mut().reborrow(), |p| {
            slean_version::if_else_ge_4_36!({
                lean_calls::lean::meta::tactic::bv_decide::normalize::bv_normalize(
                    &mut p.reborrow(),
                    &lean_types::Option::none(),
                )
            } else {
                lean_calls::lean::meta::tactic::bv_decide::normalize::bv_normalize(
                    &mut p.reborrow(),
                )
            })
        });
        r?;
        match state.target().view() {
            TargetView::GrindTarget { goal } => {
                let goal = goal.clone();
                gm.state().set(goal);
                Ok(())
            }
            _ => slean_grind::handles::panic_m::<()>(
                lean_calls::init::util::mk_panic_message_with_decl(
                    &lean_obj::LString::new("Lean.Elab.Tactic.Grind.BVDecide"),
                    &lean_obj::LString::new("_private.Lean.Elab.Tactic.Grind.BVDecide.0.Lean.Elab.Tactic.Grind.evalBVPush"),
                    lean_obj::Nat::small(113),
                    lean_obj::Nat::small(46),
                    &lean_obj::LString::new("unreachable code has been reached"),
                )
                .as_str(),
            ),
        }
    })
}

/// The export of `elabBVDecideConfig`.
pub fn entry_elab_bv_decide_config(
    m: &mut lean_types::monad::TermM<'_>,
    cfg: TSyntax,
    goal: MVarId,
    elaborator: Name,
) -> Res<BVDecideConfig> {
    elab_bv_decide_config(m, Syntax::from_obj(cfg.into_obj()), goal, elaborator)
}

slean_sym::name! {
    CAT_GRIND = "grind",
}

/// `(grind| <atom> $cfgStx:optConfig $[$typesStx:bvTypes]? <path>?)`, as the compiled quotation
/// builds it: every node and atom at `SourceInfo.fromRef ref`, the types clause as a null node and
/// the path as a string literal without source information.
fn bv_quote(
    r: &Syntax,
    kind: &Name,
    atom: &str,
    cfg: Syntax,
    types: Option<Syntax>,
    path: Option<&lean_obj::LString>,
) -> Syntax {
    use lean_types::init::prelude::SourceInfo;
    let info = lean_calls::init::prelude::from_ref(r, false);
    let types_node = Syntax::node(
        info.clone(),
        lean_calls::init::prelude::NULL_KIND.get().clone(),
        LArray::from_vec(types.into_iter().collect()),
    );
    let mut args = vec![
        Syntax::atom(info.clone(), lean_obj::LString::new(atom)),
        cfg,
        types_node,
    ];
    if let Some(p) = path {
        let lit = lean_calls::init::meta::defs::mk_str_lit(p.clone(), SourceInfo::none());
        args.push(Syntax::from_obj(lit.into_obj()));
    }
    Syntax::node(info, kind.clone(), LArray::from_vec(args))
}

/// `TryThis.addSuggestion tk stx (origSpan? := ref)` with the defaults, `stx` of kind `kind`.
fn add_try_this(
    m: &mut lean_types::monad::CoreM<'_>,
    tk: Syntax,
    kind: Name,
    stx: Obj,
    r: Syntax,
) -> Res<()> {
    use lean_types::lean::meta::try_this::{Suggestion, SuggestionText};
    let s = Suggestion::mk(
        SuggestionText::tsyntax(kind, TSyntax::from_obj(stx)),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
    );
    lean_calls::lean::meta::tactic::try_this::add_suggestion(
        m,
        tk,
        s,
        lean_types::Option::some(r),
        lean_obj::LString::new("Try this:"),
        lean_types::Option::none(),
        4,
        lean_calls::lean::message::NIL.get().clone(),
    )
    .map(drop)
}

/// `evalBvCheck`'s `warn` action (a `MetaM` closure): the `bv_normalize` quotation at the current
/// reference, the warning that the LRAT proof is not needed, then the suggestion.
fn bv_check_warn(cfg: Syntax, tk: Syntax, types: Option<Syntax>) -> Obj {
    let types: lean_types::Option<Syntax> = match types {
        Some(s) => lean_types::Option::some(s),
        None => lean_types::Option::none(),
    };
    lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        vec![cfg.into_obj(), tk.into_obj(), types.into_obj()],
        0,
        |m, caps, _| {
            use lean_types::lean::core_m::ContextApi as _;
            let cfg = Syntax::from_obj(caps[0].clone());
            let tk = Syntax::from_obj(caps[1].clone());
            let types = lean_types::Option::<Syntax>::from_obj(caps[2].clone())
                .get()
                .cloned();
            let r = m.inner().ctx().r#ref().clone();
            let stx = bv_quote(&r, K_BV_NORMALIZE.get(), "bv_normalize", cfg, types, None);
            let msg = lean_calls::lean::message::string_to_message_data(lean_obj::LString::new(
                "This goal can be closed by only applying bv_normalize, no need to keep the LRAT proof around.",
            ));
            slean_core::rt::log::log_warning(m, msg).map_err(Value::into_obj)?;
            add_try_this(
                m.inner_mut(),
                tk,
                CAT_GRIND.get().clone(),
                stx.into_obj(),
                r,
            )
            .map_err(Value::into_obj)?;
            Ok(Obj::boxed(0))
        },
    )
    .into_obj()
}

slean_sym::name! {
    K_BV_CHECK = "Lean.Parser.Tactic.Grind.bvCheck",
    K_STR = "str",
    BV_CHECK = "bv_check",
}

/// `evalBvCheck`: `bv_check config types? "file.lrat"`, the main goal closed by checking the LRAT
/// proof in the given file (relative to the source's directory), or by the normalizer alone with a
/// warning and a `bv_normalize` suggestion.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.bvCheck",
    decl = "_private.Lean.Elab.Tactic.Grind.BVDecide.0.Lean.Elab.Tactic.Grind.evalBvCheck",
    lean_src = "Lean/Elab/Tactic/Grind/BVDecide.lean:74"
)]
pub fn eval_bv_check(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    use lean_types::lean::meta::tactic::grind::types::GoalApi;
    let Some((cfg_stx, types_stx)) = (stx_is_of_kind(&stx, K_BV_CHECK.get()))
        .then(|| cfg_and_types(&stx))
        .flatten()
    else {
        return slean_tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    let path = arg(&stx, 3);
    if !stx_is_of_kind(&path, K_STR.get()) {
        return slean_tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let tk = arg(&stx, 0);
    let warn = bv_check_warn(cfg_stx.clone(), tk, types_stx.clone());
    lean_calls::lean::elab::tactic::bv_decide::ensure_bv_decide(core(t))?;
    let g = get_main_goal(t)?;
    let cfg = elab_bv_decide_config(
        crate::runtime::term(t),
        cfg_stx,
        g.mvar_id().clone(),
        BV_CHECK.get().clone(),
    )?;
    let types = lean_calls::lean::meta::tactic::bv_decide::attr::elab_bv_decide_types(
        core(t),
        opt_tsyntax(types_stx),
        &cfg,
    )?;
    let file = lean_calls::init::meta::defs::get_string(&TSyntax::from_obj(path.into_obj()));
    let ctx = lean_calls::lean::elab::tactic::bv_decide::bv_check_mk_context(
        crate::runtime::term(t),
        lean_types::init::system::file_path::FilePath::mk(file),
        cfg,
        types,
    )?;
    lift_grind_m(t, move |gm| {
        lean_calls::lean::elab::tactic::bv_decide::eval_bv_check(
            gm,
            Target::grind_target(g),
            ctx,
            warn.into_obj(),
        )
        .map(drop)
    })?;
    replace_main_goal(t, List::nil())
}

slean_sym::name! {
    K_BV_TRACE = "Lean.Parser.Tactic.Grind.bvTrace",
    K_GRIND_SEQ = "Lean.Parser.Tactic.Grind.grindSeq",
    BV_DECIDE_TRACE = "bv_decide?",
}

slean_sym::name! {
    K_HAVE_SILENT = "Lean.Parser.Tactic.Grind.haveSilent",
    K_GRIND_HAVE = "Lean.Parser.Tactic.Grind.have",
    K_LET_DECL = "Lean.Parser.Term.letDecl",
    K_LET_ID_DECL = "Lean.Parser.Term.letIdDecl",
    K_LET_ID = "Lean.Parser.Term.letId",
    K_HYGIENE_INFO = "hygieneInfo",
    K_TYPE_SPEC = "Lean.Parser.Term.typeSpec",
    K_BY_TACTIC = "Lean.Parser.Term.byTactic",
    K_GRIND_STEP = "Lean.Parser.Tactic.Grind.grindStep",
    K_GRIND_SEQ1_INDENTED = "Lean.Parser.Tactic.Grind.grindSeq1Indented",
    NS_ELAB_GRIND = "Lean.Elab.Tactic.Grind",
    NS_BV_DECIDE = "Lean.Meta.Tactic.BVDecide",
}

fn quote_node(
    info: &lean_types::init::prelude::SourceInfo,
    kind: &Name,
    args: Vec<Syntax>,
) -> Syntax {
    Syntax::node(info.clone(), kind.clone(), LArray::from_vec(args))
}

fn quote_atom(info: &lean_types::init::prelude::SourceInfo, val: &str) -> Syntax {
    Syntax::atom(info.clone(), lean_obj::LString::new(val))
}

fn quote_null(info: &lean_types::init::prelude::SourceInfo, args: Vec<Syntax>) -> Syntax {
    quote_node(info, lean_calls::init::prelude::NULL_KIND.get(), args)
}

slean_version::if_ge_4_36! {
/// The `have` step of a lemma `bv_decide` used (`evalBvTrace`'s `trace.lemmas.mapM` body):
/// `have : $lemmaStx` (the statement delaborated), or `have : $lemmaStx := by $proofStx` when the
/// lemma has a `grind` proof, built as the compiled quotations build them. The second's binder is
/// the quotation's hygiene info: an anonymous identifier with the quotation's macro scope,
/// preresolved to the namespaces open where the quotation is written (`Lean.Elab.Tactic.Grind`
/// and `Lean.Meta.Tactic.BVDecide`).
fn bv_trace_have(
    m: &mut lean_types::monad::MetaM<'_>,
    lemma: &lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::CegarHyp,
) -> Res<Syntax> {
    use lean_containers::TreeMapExt as _;
    use lean_types::init::prelude::{Preresolved, PreresolvedApi};
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    use lean_types::lean::meta::tactic::bv_decide::normalize::basic::HypApi as _;
    use lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::CegarHypApi as _;
    let lemma_stx = lean_calls::lean::pretty_printer::delaborator::basic::pretty_printer_delab(
        m,
        lemma.hyp().r#type().clone(),
        lean_types::lean_std::data::tree_map::basic::TreeMap::empty(),
    )?;
    let lemma_stx = Syntax::from_obj(lemma_stx.into_obj());
    let proof = lean_obj::closure::Closure::cast_ref(lemma.grind_proof())
        .call(m, vec![])
        .map_err(lean_types::lean::exception::Exception::from_obj)?;
    let proof = lean_types::Option::<Syntax>::from_obj(proof).get().cloned();
    let core = m.inner().ctx().clone();
    let info = lean_calls::init::prelude::from_ref(core.r#ref(), false);
    let Some(proof) = proof else {
        return Ok(quote_node(
            &info,
            K_HAVE_SILENT.get(),
            vec![
                quote_atom(&info, "have"),
                quote_null(&info, vec![]),
                quote_atom(&info, ":"),
                lemma_stx,
            ],
        ));
    };
    let cold = core.to_cold();
    let hygiene = Syntax::ident(
        info.clone(),
        lean_calls::init::prelude::to_raw_substring_prime(lean_obj::LString::new("")),
        lean_calls::init::prelude::lean_add_macro_scope(
            cold.quot_context().clone(),
            Name::anonymous(),
            cold.curr_macro_scope().clone(),
        ),
        List::from_vec(vec![
            Preresolved::namespace(NS_ELAB_GRIND.get().clone()),
            Preresolved::namespace(NS_BV_DECIDE.get().clone()),
        ]),
    );
    let let_id = quote_node(
        &info,
        K_LET_ID.get(),
        vec![quote_node(&info, K_HYGIENE_INFO.get(), vec![hygiene])],
    );
    let type_spec = quote_node(
        &info,
        K_TYPE_SPEC.get(),
        vec![quote_atom(&info, ":"), lemma_stx],
    );
    let by_tactic = quote_node(
        &info,
        K_BY_TACTIC.get(),
        vec![quote_atom(&info, "by"), proof],
    );
    let decl = quote_node(
        &info,
        K_LET_ID_DECL.get(),
        vec![
            let_id,
            quote_null(&info, vec![]),
            quote_null(&info, vec![type_spec]),
            quote_atom(&info, ":="),
            by_tactic,
        ],
    );
    Ok(quote_node(
        &info,
        K_GRIND_HAVE.get(),
        vec![
            quote_atom(&info, "have"),
            quote_node(&info, K_LET_DECL.get(), vec![decl]),
        ],
    ))
}
}

/// `withHaves final`: the haves and `final` as `grindStep`s of a `grindSeq` quotation, the steps
/// separated as `SepArray.ofElems ""` separates them (empty null nodes), as the compiled quotation
/// builds it.
fn bv_trace_with_haves(
    m: &mut lean_types::monad::MetaM<'_>,
    haves: &[Syntax],
    final_: Syntax,
) -> Syntax {
    use lean_types::lean::core_m::ContextApi as _;
    let r = m.inner().ctx().r#ref().clone();
    let info = lean_calls::init::prelude::from_ref(&r, false);
    let steps: Vec<Syntax> = haves
        .iter()
        .cloned()
        .chain(std::iter::once(final_))
        .map(|t| {
            quote_node(
                &info,
                K_GRIND_STEP.get(),
                vec![t, quote_null(&info, vec![])],
            )
        })
        .collect();
    let mut sep_steps = Vec::with_capacity(steps.len() * 2);
    for (i, s) in steps.into_iter().enumerate() {
        if i > 0 {
            // `SepArray.ofElems ""`: an empty separator is `mkNullNode`, which `sepByIndent`'s
            // formatter reads as a line break.
            sep_steps.push(Syntax::node(
                lean_types::init::prelude::SourceInfo::none(),
                lean_calls::init::prelude::NULL_KIND.get().clone(),
                LArray::from_vec(vec![]),
            ));
        }
        sep_steps.push(s);
    }
    quote_node(
        &info,
        K_GRIND_SEQ.get(),
        vec![quote_node(
            &info,
            K_GRIND_SEQ1_INDENTED.get(),
            vec![quote_null(&info, sep_steps)],
        )],
    )
}

/// `evalBvTrace`: `bv_decide? config types?`, the goal traced by `bv_decide` and the steps that
/// close it (the lemmas it used as `have`s, then `bv_normalize`, `bv_check "file.lrat"` or
/// `bv_decide`) suggested in its place.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.bvTrace",
    decl = "_private.Lean.Elab.Tactic.Grind.BVDecide.0.Lean.Elab.Tactic.Grind.evalBvTrace",
    lean_src = "Lean/Elab/Tactic/Grind/BVDecide.lean:41"
)]
pub fn eval_bv_trace(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    use lean_types::lean::meta::tactic::grind::types::GoalApi;
    let Some((cfg_stx, types_stx)) = (stx_is_of_kind(&stx, K_BV_TRACE.get()))
        .then(|| cfg_and_types(&stx))
        .flatten()
    else {
        return slean_tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    let tk = arg(&stx, 0);
    lean_calls::lean::elab::tactic::bv_decide::ensure_bv_decide(core(t))?;
    let g = get_main_goal(t)?;
    let cfg = elab_bv_decide_config(
        crate::runtime::term(t),
        cfg_stx.clone(),
        g.mvar_id().clone(),
        BV_DECIDE_TRACE.get().clone(),
    )?;
    let types = lean_calls::lean::meta::tactic::bv_decide::attr::elab_bv_decide_types(
        core(t),
        opt_tsyntax(types_stx.clone()),
        &cfg,
    )?;
    let ctx = lean_calls::lean::elab::tactic::bv_decide::bv_trace_mk_context(
        crate::runtime::term(t),
        cfg,
        types,
    )?;
    let g2 = g.clone();
    let trace = lift_grind_m(t, move |gm| {
        lean_calls::lean::elab::tactic::bv_decide::eval_bv_trace(gm, Target::grind_target(g2), ctx)
    })?;
    let r = crate::runtime::core_ctx(t).r#ref().clone();
    let quote = |kind: &Name, atom: &str, path: Option<&lean_obj::LString>| {
        bv_quote(&r, kind, atom, cfg_stx.clone(), types_stx.clone(), path)
    };
    let (haves, step) = slean_version::if_else_ge_4_36!({
        {
            use lean_types::lean::elab::tactic::bv_decide::{TraceActionView, TraceResultApi};
            let lemmas = trace.lemmas().clone();
            let haves = crate::runtime::with_mvar_context(t, g.mvar_id(), |t| {
                let m = crate::runtime::meta(t);
                lemmas
                    .iter()
                    .map(|lemma| bv_trace_have(m, lemma))
                    .collect::<Res<Vec<Syntax>>>()
            })?;
            let step = match trace.action().view() {
                TraceActionView::Normalize => quote(K_BV_NORMALIZE.get(), "bv_normalize", None),
                TraceActionView::Check { path } => {
                    quote(K_BV_CHECK.get(), "bv_check", Some(path.to_string()))
                }
                TraceActionView::Decide => quote(K_BV_DECIDE.get(), "bv_decide", None),
                TraceActionView::_Phantom(n, _) => match n {},
            };
            (haves, step)
        }
    } else {
        {
            use lean_types::lean::elab::tactic::bv_decide::TraceResultView;
            let step = match trace.view() {
                TraceResultView::Normalize => quote(K_BV_NORMALIZE.get(), "bv_normalize", None),
                TraceResultView::Check { path } => {
                    quote(K_BV_CHECK.get(), "bv_check", Some(path.to_string()))
                }
                TraceResultView::_Phantom(n, _) => match n {},
            };
            (Vec::new(), step)
        }
    });
    let seq = bv_trace_with_haves(crate::runtime::meta(t), &haves, step);
    add_try_this(core(t), tk, K_GRIND_SEQ.get().clone(), seq.into_obj(), r)?;
    replace_main_goal(t, List::nil())
}
