//! Port of Lean v4.35.0's `src/Lean/Elab/Tactic/Grind/BVDecide.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): `bv_decide`, `bv_decide?`, `bv_check`, `bv_normalize` and
//! `bv_decide_push` in `sym =>` mode, and the configuration elaborator they share.
//!
//! The quotations (the `bv_normalize`/`bv_check` steps `bv_decide?` suggests) are built as the
//! compiled quotations build them.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::m;
use crate::tactic::syntax::arg;
use crate::tactic_meta::grind_elab::basic::{
    get_main_goal, lift_goal_m, lift_grind_m, replace_main_goal,
};
use crate::tactic_meta::grind_elab::runtime::{Res, core, stx_is_none, stx_is_of_kind};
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

crate::name! {
    K_BV_DECIDE = "Lean.Parser.Tactic.Grind.bvDecide",
    K_BV_NORMALIZE = "Lean.Parser.Tactic.Grind.bvNormalize",
    K_BV_DECIDE_PUSH = "Lean.Parser.Tactic.Grind.bvDecidePush",
    K_OPT_CONFIG = "Lean.Parser.Tactic.optConfig",
    K_BV_TYPES = "Lean.Parser.Tactic.bvTypes",
    BV_DECIDE = "bv_decide",
    BV_NORMALIZE = "bv_normalize",
    BV_DECIDE_PUSH = "bv_decide_push",
}

/// `({} : BVDecideConfig)` (v4.35.0's fields: no `uf`, no `cegarRounds`).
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
    )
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
        crate::sym::bv_decide::attr::elab_bv_decide_config(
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
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BVDecide.0.Lean.Elab.Tactic.Grind.evalBvDecide",
    boxed
)]
pub fn eval_bv_decide(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    use lean_types::lean::meta::tactic::grind::types::GoalApi;
    let Some((cfg, types)) = (stx_is_of_kind(&stx, K_BV_DECIDE.get()))
        .then(|| cfg_and_types(&stx))
        .flatten()
    else {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    crate::tactic::elab::tactic::bv_decide::exports::ensure_bv_decide(core(t))?;
    let g = get_main_goal(t)?;
    let cfg = elab_bv_decide_config(
        crate::tactic_meta::grind_elab::runtime::term(t),
        cfg,
        g.mvar_id().clone(),
        BV_DECIDE.get().clone(),
    )?;
    let types =
        crate::sym::bv_decide::attr::entry_elab_bv_decide_types(core(t), opt_tsyntax(types), &cfg)?;
    with_temp_file(t, move |t, _handle, lrat_file| {
        let (g, cfg, types) = (g.clone(), cfg.clone(), types.clone());
        let r: Res<()> = (|| {
            let ctx = crate::sym::bv_decide::tactic_context::entry_tactic_context_new(
                crate::tactic_meta::grind_elab::runtime::term(t),
                lrat_file,
                cfg,
                types,
            )?;
            lift_grind_m(t, move |gm| {
                crate::sym::bv_decide::main::entry_bv_decide(gm, Target::grind_target(g), ctx)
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
        let rf = crate::tactic_meta::grind_elab::runtime::core_ctx(t)
            .r#ref()
            .clone();
        let msg = crate::data::vocab::message::message_of_format(Format::text(
            slean_init::system::init::system::io_error::to_string(err),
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
    let hp = lift_io(t, lean_types::externs::init::system::io::create_temp_file())?;
    let (handle, path) = (hp.fst().clone(), hp.snd().clone());
    let r = f(t, handle, path.clone());
    let fin = lift_io(t, lean_types::externs::init::system::io::remove_file(&path));
    match (r, fin) {
        (r, Ok(_)) => r,
        (_, Err(e)) => Err(e),
    }
}

/// `{ target }` (`PreProcessM.run`'s initial state).
fn initial_state(target: Target) -> PreProcessState {
    use lean_types::lean::meta::tactic::grind::bv_decide::types::{Caches, CachesApi};
    use slean_rt::containers::{HashMapExt, HashSetExt, PersistentHashMapExt};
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
    lean_src = "Lean/Elab/Tactic/Grind/BVDecide.lean:73"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BVDecide.0.Lean.Elab.Tactic.Grind.evalBVNormalize",
    boxed
)]
pub fn eval_bv_normalize(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    use lean_obj::monad::Layer;
    use lean_types::lean::meta::tactic::grind::types::GoalApi;
    let Some((cfg, types)) = (stx_is_of_kind(&stx, K_BV_NORMALIZE.get()))
        .then(|| cfg_and_types(&stx))
        .flatten()
    else {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    crate::tactic::elab::tactic::bv_decide::exports::ensure_bv_decide(core(t))?;
    let g = get_main_goal(t)?;
    let cfg = elab_bv_decide_config(
        crate::tactic_meta::grind_elab::runtime::term(t),
        cfg,
        g.mvar_id().clone(),
        BV_NORMALIZE.get().clone(),
    )?;
    let types =
        crate::sym::bv_decide::attr::entry_elab_bv_decide_types(core(t), opt_tsyntax(types), &cfg)?;
    let ctx = crate::sym::bv_decide::normalize::basic::entry_pre_process_context_new(
        Mode::solve(types),
        cfg,
    );
    let state = lift_grind_m(t, move |gm| {
        let s0 = initial_state(Target::grind_target(g));
        let (r, s) = Layer::run(&ctx, s0, gm.reborrow(), |p| {
            crate::sym::bv_decide::normalize::entry_bv_normalize(&mut p.reborrow())
        });
        r.map(|_| s)
    })?;
    let mvar_id = crate::sym::bv_decide::normalize::basic::entry_target_mvar_id(state.target());
    if crate::tactic_meta::grind_elab::rewrite::is_assigned(t, &mvar_id) {
        replace_main_goal(t, List::nil())
    } else {
        crate::tactic_meta::grind_elab::runtime::throw_error(
            t,
            m!("`bv_normalize` failed to close the goal"),
        )
    }
}

/// `evalBVPush`: `bv_decide_push config`, the normalizer's push mode on the main goal.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.bvDecidePush",
    decl = "_private.Lean.Elab.Tactic.Grind.BVDecide.0.Lean.Elab.Tactic.Grind.evalBVPush",
    lean_src = "Lean/Elab/Tactic/Grind/BVDecide.lean:88"
)]
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.BVDecide.0.Lean.Elab.Tactic.Grind.evalBVPush", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn eval_bv_push(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    use lean_obj::monad::Layer;
    use lean_types::lean::meta::tactic::bv_decide::normalize::basic::TargetView;
    use lean_types::lean::meta::tactic::grind::types::GoalApi;
    let cfg = arg(&stx, 1);
    if !stx_is_of_kind(&stx, K_BV_DECIDE_PUSH.get()) || !stx_is_of_kind(&cfg, K_OPT_CONFIG.get()) {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    crate::tactic::elab::tactic::bv_decide::exports::ensure_bv_decide(core(t))?;
    let g = get_main_goal(t)?;
    let cfg = elab_bv_decide_config(
        crate::tactic_meta::grind_elab::runtime::term(t),
        cfg,
        g.mvar_id().clone(),
        BV_DECIDE_PUSH.get().clone(),
    )?;
    lift_goal_m(t, move |gm| {
        let g = crate::grind::handles::get_goal(gm);
        let ctx = crate::sym::bv_decide::normalize::basic::entry_pre_process_context_new(
            Mode::push(),
            cfg,
        );
        let s0 = initial_state(Target::grind_target(g));
        let (r, state) = Layer::run(&ctx, s0, gm.inner_mut().reborrow(), |p| {
            crate::sym::bv_decide::normalize::entry_bv_normalize(&mut p.reborrow())
        });
        r?;
        match state.target().view() {
            TargetView::GrindTarget { goal } => {
                let goal = goal.clone();
                gm.state().set(goal);
                Ok(())
            }
            _ => crate::grind::handles::panic_m::<()>(
                slean_init::system::init::util::mk_panic_message_with_decl(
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
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.BVDecide.0.Lean.Elab.Tactic.Grind.elabBVDecideConfig", boxed, red_arg(x0, x1, x2, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn entry_elab_bv_decide_config(
    m: &mut lean_types::monad::TermM<'_>,
    cfg: TSyntax,
    goal: MVarId,
    elaborator: Name,
) -> Res<BVDecideConfig> {
    elab_bv_decide_config(m, Syntax::from_obj(cfg.into_obj()), goal, elaborator)
}

crate::name! {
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
    let info = slean_init::core_data::init::prelude::source_info_from_ref(r, false);
    let types_node = Syntax::node(
        info.clone(),
        slean_init::lean_globals::init::prelude::NULL_KIND
            .get()
            .clone(),
        LArray::from_vec(types.into_iter().collect()),
    );
    let mut args = vec![
        Syntax::atom(info.clone(), lean_obj::LString::new(atom)),
        cfg,
        types_node,
    ];
    if let Some(p) = path {
        let lit = slean_init::core_data::init::meta::defs::syntax_mk_str_lit(
            p.clone(),
            SourceInfo::none(),
        );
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
    crate::tactic_meta::meta::tactic::try_this::exports::add_suggestion(
        m,
        tk,
        s,
        lean_types::Option::some(r),
        lean_obj::LString::new("Try this:"),
        lean_types::Option::none(),
        lean_types::lean::meta::hint::DiffGranularity::from_repr(4),
        crate::lean_globals::lean::message::NIL.get().clone(),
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
            let msg = crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(
                "This goal can be closed by only applying bv_normalize, no need to keep the LRAT proof around.",
            ));
            crate::core::rt::log::log_warning(m, msg).map_err(Value::into_obj)?;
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

crate::name! {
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
    lean_src = "Lean/Elab/Tactic/Grind/BVDecide.lean:59"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BVDecide.0.Lean.Elab.Tactic.Grind.evalBvCheck",
    boxed
)]
pub fn eval_bv_check(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    use lean_types::lean::meta::tactic::grind::types::GoalApi;
    let Some((cfg_stx, types_stx)) = (stx_is_of_kind(&stx, K_BV_CHECK.get()))
        .then(|| cfg_and_types(&stx))
        .flatten()
    else {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    let path = arg(&stx, 3);
    if !stx_is_of_kind(&path, K_STR.get()) {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let tk = arg(&stx, 0);
    let warn = bv_check_warn(cfg_stx.clone(), tk, types_stx.clone());
    crate::tactic::elab::tactic::bv_decide::exports::ensure_bv_decide(core(t))?;
    let g = get_main_goal(t)?;
    let cfg = elab_bv_decide_config(
        crate::tactic_meta::grind_elab::runtime::term(t),
        cfg_stx,
        g.mvar_id().clone(),
        BV_CHECK.get().clone(),
    )?;
    let types = crate::sym::bv_decide::attr::entry_elab_bv_decide_types(
        core(t),
        opt_tsyntax(types_stx),
        &cfg,
    )?;
    let file = slean_init::core_data::init::meta::defs::tsyntax_get_string(&TSyntax::from_obj(
        path.into_obj(),
    ));
    let ctx = crate::tactic::elab::tactic::bv_decide::exports::bv_check_mk_context(
        crate::tactic_meta::grind_elab::runtime::term(t),
        lean_types::init::system::file_path::FilePath::mk(file),
        cfg,
        types,
    )?;
    lift_grind_m(t, move |gm| {
        crate::tactic::elab::tactic::bv_decide::exports::eval_bv_check(
            gm,
            Target::grind_target(g),
            ctx,
            warn.into_obj(),
        )
        .map(drop)
    })?;
    replace_main_goal(t, List::nil())
}

crate::name! {
    K_BV_TRACE = "Lean.Parser.Tactic.Grind.bvTrace",
    BV_DECIDE_TRACE = "bv_decide?",
}

/// `evalBvTrace`: `bv_decide? config types?`, the goal traced by `bv_decide` and the step that
/// closes it (`bv_normalize`, or `bv_check "file.lrat"`) suggested in its place, as a
/// `TSyntax `grind`.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.bvTrace",
    decl = "_private.Lean.Elab.Tactic.Grind.BVDecide.0.Lean.Elab.Tactic.Grind.evalBvTrace",
    lean_src = "Lean/Elab/Tactic/Grind/BVDecide.lean:41"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BVDecide.0.Lean.Elab.Tactic.Grind.evalBvTrace",
    boxed
)]
pub fn eval_bv_trace(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    use lean_types::lean::meta::tactic::grind::types::GoalApi;
    let Some((cfg_stx, types_stx)) = (stx_is_of_kind(&stx, K_BV_TRACE.get()))
        .then(|| cfg_and_types(&stx))
        .flatten()
    else {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    let tk = arg(&stx, 0);
    crate::tactic::elab::tactic::bv_decide::exports::ensure_bv_decide(core(t))?;
    let g = get_main_goal(t)?;
    let cfg = elab_bv_decide_config(
        crate::tactic_meta::grind_elab::runtime::term(t),
        cfg_stx.clone(),
        g.mvar_id().clone(),
        BV_DECIDE_TRACE.get().clone(),
    )?;
    let types = crate::sym::bv_decide::attr::entry_elab_bv_decide_types(
        core(t),
        opt_tsyntax(types_stx.clone()),
        &cfg,
    )?;
    let ctx = crate::tactic::elab::tactic::bv_decide::exports::bv_trace_mk_context(
        crate::tactic_meta::grind_elab::runtime::term(t),
        cfg,
        types,
    )?;
    let trace = lift_grind_m(t, move |gm| {
        crate::tactic::elab::tactic::bv_decide::exports::eval_bv_trace(
            gm,
            Target::grind_target(g),
            ctx,
        )
    })?;
    let r = crate::tactic_meta::grind_elab::runtime::core_ctx(t)
        .r#ref()
        .clone();
    let step = {
        use lean_types::lean::elab::tactic::bv_decide::TraceResultView;
        match trace.view() {
            TraceResultView::Normalize => bv_quote(
                &r,
                K_BV_NORMALIZE.get(),
                "bv_normalize",
                cfg_stx,
                types_stx,
                None,
            ),
            TraceResultView::Check { path } => bv_quote(
                &r,
                K_BV_CHECK.get(),
                "bv_check",
                cfg_stx,
                types_stx,
                Some(path.to_string()),
            ),
        }
    };
    add_try_this(core(t), tk, CAT_GRIND.get().clone(), step.into_obj(), r)?;
    replace_main_goal(t, List::nil())
}
