//! `Lean.Elab.Tactic.Simpa` (`Lean/Elab/Tactic/Simpa.lean`): `simpa`, which simplifies the goal
//! and (with `using e`) the type of `e`, then closes the goal with the result; with `?` or
//! `trace.simp` it suggests the `simpa only [...]` call.

use std::cell::RefCell;
use std::rc::Rc;

use crate::core::rt::core_m::CoreOps;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::tactic::runtime::{TacticOps, TacticResult};
use crate::tactic::syntax;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax, TSyntax, TSyntaxApi};
use lean_types::lean::elab::tactic::simp::{DischargeWrapper, MkSimpContextResultApi};
use lean_types::lean::elab::term::term_elab_m::TacticSavedState;
use lean_types::lean::expr::{Expr, ExprView, FVarId, MVarId};
use lean_types::lean::meta::hint::{
    DiffGranularity, Suggestion as HintSuggestion, SuggestionApi as _,
};
use lean_types::lean::meta::tactic::simp::types::{
    Context as SimpContext, Simprocs, Stats, StatsApi,
};
use lean_types::lean::meta::try_this::{
    Suggestion, SuggestionApi, SuggestionText, SuggestionTextApi,
};
use lean_types::monad::{MetaM, TacticFamily, TacticM};
use lean_types::prelude::*;

use crate::tactic_meta::quote::{atom, info, node, null_node, tsyntax};

crate::name! {
    SIMPA = "Lean.Parser.Tactic.simpa",
    SIMPA_ARGS_REST = "Lean.Parser.Tactic.simpaArgsRest",
    SIMPA_USING_BANG = "Lean.Parser.Tactic.simpaUsingBang",
    SIMPA_USING_BANG_ARGS_REST = "Lean.Parser.Tactic.simpaUsingBangArgsRest",
    SIMPA_BANG = "Lean.Parser.Tactic.tacticSimpa!_",
    OPT_CONFIG = "Lean.Parser.Tactic.optConfig",
    SIMP_ARGS = "Lean.Parser.Tactic.simpArgs",
    SIMP = "Lean.Parser.Tactic.simp",
    SIMP_AUTO_UNFOLD = "Lean.Parser.Tactic.simpAutoUnfold",
    SIMP_TRACE = "Lean.Parser.Tactic.simpTrace",
    SIMP_TRACE_ARGS_REST = "Lean.Parser.Tactic.simpTraceArgsRest",
    SIMP_TRACE_BANG = "Lean.Parser.Tactic.tacticSimp?!_",
    LOCATION = "Lean.Parser.Tactic.location",
    LOCATION_HYP = "Lean.Parser.Tactic.locationHyp",
    TACTIC = "tactic",
    N_H = "h",
    N_THIS = "this",
    N_SIMPA = "simpa",
    TACTIC_SIMP_TRACE = "tactic.simp.trace",
}

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

lean_obj::import! {
    /// `getSimpTheorems` as a closure (`mkSimpContext`'s default `simpTheorems` argument).
    pub pap fn get_simp_theorems_pap() -> Closure = "l_Lean_Meta_getSimpTheorems___boxed" / 3;
}

/// `getLinterUnnecessarySimpa o`.
pub fn get_linter_unnecessary_simpa(o: &lean_types::lean::linter::init::LinterOptions) -> bool {
    crate::elab::linter::entries::get_linter_value(
        crate::lean_globals::lean::elab::tactic::simpa::UNNECESSARY_SIMPA.get(),
        o,
    )
}

/// `{ suggestion := tac }` (the `TSyntax` coercion).
fn tactic_suggestion(tac: &TSyntax) -> Suggestion {
    Suggestion::mk(
        SuggestionText::tsyntax(TACTIC.get().clone(), tac.clone()),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
    )
}

/// `logUnnecessarySimpa initialState ref replacement`: the linter's "`simp` already closes the
/// goal", with a `simp` replacement hint when that replays.
fn log_unnecessary_simpa(
    t: &mut TacticM<'_>,
    initial_state: &TacticSavedState,
    r#ref: &Syntax,
    replacement: &TSyntax,
) -> TacticResult<()> {
    let mut msg = crate::core::rt::message::of_str("`simp` already closes the goal");
    if crate::tactic_meta::meta::tactic::try_this::is_valid_tactic(
        t,
        initial_state,
        replacement,
        None,
    )? {
        let suggestion = HintSuggestion::mk(
            tactic_suggestion(replacement),
            lean_types::Option::some(r#ref.clone()),
            lean_types::Option::none(),
            DiffGranularity::None,
        );
        let hint = crate::meta::hint::exports::message_data_hint(
            meta(t).inner_mut(),
            crate::core::rt::message::of_str("Use `simp` instead of `simpa`:"),
            &LArray::from_vec(vec![suggestion]),
            lean_types::Option::some(r#ref.clone()),
            lean_types::Option::none(),
            false,
        )?;
        msg = m!(msg, hint);
    }
    {
        use lean_types::lean::data::options::OptionApi as _;
        crate::tactic::lint::log_lint(
            meta(t),
            crate::lean_globals::lean::elab::tactic::simpa::UNNECESSARY_SIMPA
                .get()
                .name(),
            r#ref,
            msg,
        )
    }
}

/// The pieces of a `simpa` call (`simpa%tk ?%squeeze? !%unfold? cfg disch? only%only?
/// [args,*]? (using%usingTk usingArg)?`).
struct SimpaStx {
    tk: Syntax,
    squeeze: Option<Syntax>,
    unfold: Option<Syntax>,
    cfg: Syntax,
    disch: Option<Syntax>,
    only: Option<Syntax>,
    args: Option<LArray<Syntax>>,
    using_tk: Option<Syntax>,
    using_arg: Option<Syntax>,
}

/// An optional piece: `none` for an empty node, the node's single argument otherwise (`None`
/// as the outer option when the node is neither, the quotation pattern failing).
fn opt1(stx: &Syntax) -> Option<Option<Syntax>> {
    if syntax::is_none(stx) {
        Some(None)
    } else if slean_init::core_data::init::prelude::syntax_matches_null(stx.clone(), &Nat::small(1))
    {
        Some(Some(syntax::arg(stx, 0)))
    } else {
        None
    }
}

/// The quotation pattern of `evalSimpaCore`.
fn match_simpa(stx: &Syntax) -> Option<SimpaStx> {
    if !syntax::is_of_kind(stx, SIMPA.get()) {
        return None;
    }
    let tk = syntax::arg(stx, 0);
    let squeeze = opt1(&syntax::arg(stx, 1))?;
    let unfold = opt1(&syntax::arg(stx, 2))?;
    let rest = syntax::arg(stx, 3);
    if !syntax::is_of_kind(&rest, SIMPA_ARGS_REST.get()) {
        return None;
    }
    let cfg = syntax::arg(&rest, 0);
    if !syntax::is_of_kind(&cfg, OPT_CONFIG.get()) {
        return None;
    }
    let disch = opt1(&syntax::arg(&rest, 1))?;
    let only = opt1(&syntax::arg(&rest, 2))?;
    let args_stx = syntax::arg(&rest, 3);
    let args = if syntax::is_none(&args_stx) {
        None
    } else if slean_init::core_data::init::prelude::syntax_matches_null(
        args_stx.clone(),
        &Nat::small(1),
    ) {
        let a = syntax::arg(&args_stx, 0);
        if !syntax::is_of_kind(&a, SIMP_ARGS.get()) {
            return None;
        }
        Some(syntax::args(&syntax::arg(&a, 1)))
    } else {
        return None;
    };
    let using_stx = syntax::arg(&rest, 4);
    let (using_tk, using_arg) = if syntax::is_none(&using_stx) {
        (None, None)
    } else if slean_init::core_data::init::prelude::syntax_matches_null(
        using_stx.clone(),
        &Nat::small(2),
    ) {
        (
            Some(syntax::arg(&using_stx, 0)),
            Some(syntax::arg(&using_stx, 1)),
        )
    } else {
        return None;
    };
    Some(SimpaStx {
        tk,
        squeeze,
        unfold,
        cfg,
        disch,
        only,
        args,
        using_tk,
        using_arg,
    })
}

/// `$(x)?`: an empty or one-element null node.
fn opt_node(i: &lean_types::init::prelude::SourceInfo, x: &Option<Syntax>) -> Syntax {
    null_node(i, x.iter().cloned().collect())
}

/// `$[only%$only]?`: the `only` atom at the user's token.
fn only_node(i: &lean_types::init::prelude::SourceInfo, only: &Option<Syntax>) -> Syntax {
    null_node(i, only.iter().map(|tok| atom(&info(tok), "only")).collect())
}

/// `[$args,*]` inline (as `simp`'s own syntax has it): `[`, the arguments with their
/// separators, `]`.
fn args_inline(i: &lean_types::init::prelude::SourceInfo, args: &Option<LArray<Syntax>>) -> Syntax {
    match args {
        Some(a) => null_node(
            i,
            vec![
                atom(i, "["),
                null_node(i, a.iter().cloned().collect()),
                atom(i, "]"),
            ],
        ),
        None => null_node(i, vec![]),
    }
}

/// `(simpArgs)?` as `simpTraceArgsRest` and `simpaArgsRest` have it: a `simpArgs` node.
fn args_wrapped(
    i: &lean_types::init::prelude::SourceInfo,
    args: &Option<LArray<Syntax>>,
) -> Syntax {
    match args {
        Some(a) => null_node(
            i,
            vec![node(
                i,
                SIMP_ARGS.get(),
                vec![
                    atom(i, "["),
                    null_node(i, a.iter().cloned().collect()),
                    atom(i, "]"),
                ],
            )],
        ),
        None => null_node(i, vec![]),
    }
}

/// `mkSimpReplacement loc`: the `simp` call `simpa` would be replaced by (`simp`, `simp!`,
/// `simp?` or `simp?!` as the call had `?`/`!`), at `loc`.
fn mk_simp_replacement(
    t: &mut TacticM<'_>,
    s: &SimpaStx,
    loc: Option<Syntax>,
) -> TacticResult<TSyntax> {
    let i = info(&meta(t).inner().ref_());
    let loc = opt_node(&i, &loc);
    let stx = match (s.squeeze.is_some(), s.unfold.is_some()) {
        (false, false) => node(
            &i,
            SIMP.get(),
            vec![
                atom(&i, "simp"),
                s.cfg.clone(),
                opt_node(&i, &s.disch),
                only_node(&i, &s.only),
                args_inline(&i, &s.args),
                loc,
            ],
        ),
        (false, true) => node(
            &i,
            SIMP_AUTO_UNFOLD.get(),
            vec![
                atom(&i, "simp!"),
                s.cfg.clone(),
                opt_node(&i, &s.disch),
                only_node(&i, &s.only),
                args_inline(&i, &s.args),
                loc,
            ],
        ),
        (true, false) => node(
            &i,
            SIMP_TRACE.get(),
            vec![
                atom(&i, "simp?"),
                null_node(&i, vec![]),
                node(
                    &i,
                    SIMP_TRACE_ARGS_REST.get(),
                    vec![
                        s.cfg.clone(),
                        opt_node(&i, &s.disch),
                        only_node(&i, &s.only),
                        args_wrapped(&i, &s.args),
                        loc,
                    ],
                ),
            ],
        ),
        (true, true) => node(
            &i,
            SIMP_TRACE_BANG.get(),
            vec![
                atom(&i, "simp?!"),
                node(
                    &i,
                    SIMP_TRACE_ARGS_REST.get(),
                    vec![
                        s.cfg.clone(),
                        opt_node(&i, &s.disch),
                        only_node(&i, &s.only),
                        args_wrapped(&i, &s.args),
                        loc,
                    ],
                ),
            ],
        ),
    };
    Ok(tsyntax(stx))
}

/// `Simp.DischargeWrapper.with w x` with a Rust `x`.
fn discharge_wrapper_with(
    t: &mut TacticM<'_>,
    w: &DischargeWrapper,
    x: impl FnOnce(&mut TacticM<'_>, lean_types::Option<Obj>) -> TacticResult<Stats> + 'static,
) -> TacticResult<Stats> {
    let x = RefCell::new(Some(x));
    let k = Closure::from_monadic_fn_local::<TacticFamily>(1, move |t, args| {
        let x = x.borrow_mut().take().expect("run once");
        let d = lean_types::Option::<Obj>::from_obj(args[0].clone());
        x(t, d).map(|s| s.into_obj()).map_err(|e| e.into_obj())
    });
    ::lean_obj::retype_result(
        crate::tactic::elab::tactic::simp::exports::discharge_wrapper_with(t, w, k.into_obj()),
    )
}

/// `withSimpDiagnostics x` with a Rust `x`.
fn with_simp_diagnostics(
    t: &mut TacticM<'_>,
    x: impl FnOnce(
        &mut TacticM<'_>,
    ) -> TacticResult<lean_types::lean::meta::tactic::simp::types::Diagnostics>
    + 'static,
) -> TacticResult<()> {
    let x = RefCell::new(Some(x));
    let k = Closure::from_monadic_fn_local::<TacticFamily>(0, move |t, _| {
        let x = x.borrow_mut().take().expect("run once");
        x(t).map(|d| d.into_obj()).map_err(|e| e.into_obj())
    });
    crate::tactic::elab::tactic::simp::exports::with_simp_diagnostics(t, k.into_obj()).map(drop)
}

/// `{} : Simp.Stats`.
fn empty_stats() -> Stats {
    crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
        .get()
        .clone()
}

/// `simpGoal mvarId ctx simprocs discharge? simplifyTarget fvarIdsToSimp stats`.
#[allow(clippy::too_many_arguments)]
fn simp_goal(
    m: &mut MetaM<'_>,
    g: &MVarId,
    ctx: &SimpContext,
    simprocs: &LArray<Simprocs>,
    discharge: &lean_types::Option<Obj>,
    simplify_target: bool,
    fvar_ids_to_simp: Vec<FVarId>,
    stats: Stats,
) -> TacticResult<(Option<(Vec<FVarId>, MVarId)>, Stats)> {
    let r = crate::simp::main::exports::simp_goal(
        m,
        g.clone(),
        ctx.clone(),
        simprocs.clone(),
        discharge.clone(),
        simplify_target,
        LArray::from_vec(fvar_ids_to_simp),
        stats,
    )?;
    let res = r
        .fst()
        .get()
        .map(|p| (p.fst().iter().cloned().collect(), p.snd().clone()));
    Ok((res, r.snd().clone()))
}

/// `evalSimpaCore useReducible stx`: `simpa`, the final unification of the simplified `using`
/// term with the simplified goal at reducible transparency (`simpa using h`) or at the ambient
/// transparency (`simpa using! h`).
fn eval_simpa_core(t: &mut TacticM<'_>, use_reducible: bool, stx: &Syntax) -> TacticResult<()> {
    let Some(s) = match_simpa(stx) else {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    let s = Rc::new(s);
    crate::tactic::elab::tactic::basic::focus(t, move |t| {
        with_simp_diagnostics(t, move |t| eval_simpa_body(t, use_reducible, &s))
    })
}

fn eval_simpa_body(
    t: &mut TacticM<'_>,
    use_reducible: bool,
    s: &Rc<SimpaStx>,
) -> TacticResult<lean_types::lean::meta::tactic::simp::types::Diagnostics> {
    let initial_state = t.save_state()?;
    // `simp $cfg $(disch)? $[only]? $[[$args,*]]?`
    let i = info(&meta(t).inner().ref_());
    let simp_stx = node(
        &i,
        SIMP.get(),
        vec![
            atom(&i, "simp"),
            s.cfg.clone(),
            opt_node(&i, &s.disch),
            only_node(&i, &s.only),
            args_inline(&i, &s.args),
            null_node(&i, vec![]),
        ],
    );
    let stats = {
        let r = crate::tactic::elab::tactic::basic::with_main_context(t, |t| {
            crate::tactic::elab::tactic::simp::exports::mk_simp_context(
                t,
                &simp_stx,
                false,
                lean_types::lean::elab::tactic::simp::SimpKind::from_repr(0),
                false,
                get_simp_theorems_pap().into_obj(),
            )
        })?;
        let ctx = r.ctx().clone();
        let simprocs = r.simprocs().clone();
        let discharge_wrapper = r.discharge_wrapper().clone();
        let ctx = if s.unfold.is_some() {
            crate::simp::types::exports::context_set_auto_unfold(ctx)
        } else {
            ctx
        };
        // TODO in Lean: have `simpa` fail if it doesn't use `simp`.
        let ctx = crate::simp::types::exports::context_set_fail_if_unchanged(ctx, false);
        let s2 = s.clone();
        let initial_state2 = initial_state.clone();
        discharge_wrapper_with(t, &discharge_wrapper, move |t, discharge| {
            simpa_discharged(
                t,
                use_reducible,
                &s2,
                &initial_state2,
                &ctx,
                &simprocs,
                &discharge,
            )
        })?
    };
    let opts = meta(t).inner().options().clone();
    if crate::core::rt::options::get_bool(&opts, TACTIC_SIMP_TRACE.get(), false)
        || s.squeeze.is_some()
    {
        let using_arg = s
            .using_arg
            .as_ref()
            .map(|u| slean_init::core_data::init::meta::defs::syntax_unset_trailing(u.clone()));
        let simp_only = crate::tactic::elab::tactic::simp::exports::mk_simp_only(
            meta(t),
            slean_init::core_data::init::meta::defs::syntax_unset_trailing(simp_stx.clone()),
            stats.used_theorems(),
        )?;
        let stx = mk_simpa_suggestion(t, s, use_reducible, &simp_only, using_arg)?;
        let orig_span = lean_types::Option::some(meta(t).inner().ref_());
        crate::tactic_meta::meta::tactic::try_this::add_suggestion(
            meta(t).inner_mut(),
            &s.tk,
            tactic_suggestion(&stx),
            orig_span,
            &lean_obj::LString::new("Try this:"),
            lean_types::Option::none(),
            DiffGranularity::None,
            crate::lean_globals::lean::message::NIL.get().clone(),
        )?;
    }
    Ok(stats.diag().clone())
}

/// The `simpa only [...]` suggestion, from `mkSimpOnly`'s `simp only [...]`.
fn mk_simpa_suggestion(
    t: &mut TacticM<'_>,
    s: &SimpaStx,
    use_reducible: bool,
    simp_only: &Syntax,
    using_arg: Option<Syntax>,
) -> TacticResult<TSyntax> {
    // `(tactic| simp $cfg:optConfig $(disch)? $[only%$only]? $[[$args,*]]?)`
    let matched = (|| {
        if !syntax::is_of_kind(simp_only, SIMP.get()) {
            return None;
        }
        let cfg = syntax::arg(simp_only, 1);
        let disch = opt1(&syntax::arg(simp_only, 2))?;
        let only = opt1(&syntax::arg(simp_only, 3))?;
        let args_stx = syntax::arg(simp_only, 4);
        let args = if syntax::is_none(&args_stx) {
            None
        } else if slean_init::core_data::init::prelude::syntax_matches_null(
            args_stx.clone(),
            &Nat::small(3),
        ) {
            Some(syntax::args(&syntax::arg(&args_stx, 1)))
        } else {
            return None;
        };
        if !syntax::is_none(&syntax::arg(simp_only, 5)) {
            return None;
        }
        Some((cfg, disch, only, args))
    })();
    let Some((cfg, disch, only, args)) = matched else {
        return crate::meta::imports::panic_meta(
            meta(t),
            "_private.Lean.Elab.Tactic.Simpa.0.Lean.Elab.Tactic.Simpa.evalSimpaCore",
            "Lean.Elab.Tactic.Simpa",
            160,
            15,
            "unreachable code has been reached",
        );
    };
    let i = info(&meta(t).inner().ref_());
    let rest = |using: Syntax| {
        node(
            &i,
            SIMPA_ARGS_REST.get(),
            vec![
                cfg.clone(),
                opt_node(&i, &disch),
                only_node(&i, &only),
                args_wrapped(&i, &args),
                using,
            ],
        )
    };
    let using_opt = |ua: &Option<Syntax>| match ua {
        Some(u) => null_node(&i, vec![atom(&i, "using"), u.clone()]),
        None => null_node(&i, vec![]),
    };
    let bang_rest = |ua: &Syntax| {
        node(
            &i,
            SIMPA_USING_BANG_ARGS_REST.get(),
            vec![
                cfg.clone(),
                opt_node(&i, &disch),
                only_node(&i, &only),
                args_wrapped(&i, &args),
                atom(&i, "using!"),
                ua.clone(),
            ],
        )
    };
    let stx = match (s.unfold.is_some(), use_reducible, &using_arg) {
        (true, true, _) => node(
            &i,
            SIMPA_BANG.get(),
            vec![atom(&i, "simpa!"), rest(using_opt(&using_arg))],
        ),
        (false, true, _) => node(
            &i,
            SIMPA.get(),
            vec![
                atom(&i, "simpa"),
                null_node(&i, vec![]),
                null_node(&i, vec![]),
                rest(using_opt(&using_arg)),
            ],
        ),
        (true, false, Some(ua)) => node(
            &i,
            SIMPA_USING_BANG.get(),
            vec![
                atom(&i, "simpa"),
                null_node(&i, vec![]),
                null_node(&i, vec![atom(&i, "!")]),
                bang_rest(ua),
            ],
        ),
        (false, false, Some(ua)) => node(
            &i,
            SIMPA_USING_BANG.get(),
            vec![
                atom(&i, "simpa"),
                null_node(&i, vec![]),
                null_node(&i, vec![]),
                bang_rest(ua),
            ],
        ),
        (_, false, None) => {
            // `using!` requires a term.
            return crate::meta::imports::panic_meta(
                meta(t),
                "_private.Lean.Elab.Tactic.Simpa.0.Lean.Elab.Tactic.Simpa.evalSimpaCore",
                "Lean.Elab.Tactic.Simpa",
                159,
                38,
                "unreachable code has been reached",
            );
        }
    };
    Ok(tsyntax(stx))
}

/// The body under `dischargeWrapper.with fun discharge? => ...`.
#[allow(clippy::too_many_arguments)]
fn simpa_discharged(
    t: &mut TacticM<'_>,
    use_reducible: bool,
    s: &SimpaStx,
    initial_state: &TacticSavedState,
    ctx: &SimpContext,
    simprocs: &LArray<Simprocs>,
    discharge: &lean_types::Option<Obj>,
) -> TacticResult<Stats> {
    // When there is a `using` clause we add tactic info showing the simplified goal. The span is
    // `simpa ... using`.
    let info_stx = slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(vec![
        s.tk.clone(),
        s.using_tk.clone().unwrap_or_else(syntax::missing),
    ]));
    let mk_info = crate::tactic::elab::tactic::basic::exports::mk_initial_tactic_info(t, info_stx)?;
    let main = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
    let (r, stats) = simp_goal(
        meta(t),
        &main,
        ctx,
        simprocs,
        discharge,
        true,
        Vec::new(),
        empty_stats(),
    )?;
    let Some((_, g)) = r else {
        let lopts = crate::tactic::lint::get_linter_options(meta(t));
        if get_linter_unnecessary_simpa(&lopts) {
            let r#ref = meta(t).inner().ref_();
            let replacement = mk_simp_replacement(t, s, None)?;
            log_unnecessary_simpa(t, initial_state, &r#ref, &replacement)?;
        }
        return Ok(empty_stats());
    };
    // The goal replaced; `mkInfo` captures it in the `using` case below.
    crate::tactic::elab::tactic::basic::replace_main_goal(t, &List::from_vec(vec![g.clone()]))?;
    let g2 = g.clone();
    t.with_mvar_context_tactic(&g2, |t| {
        if let Some(using_arg) = &s.using_arg {
            use crate::elab::info_tree::main::InfoTreeM;
            if t.get_info_state().enabled() {
                let trees = crate::elab::info_tree::main::get_reset_info_trees(t);
                let mk_info = mk_info.clone();
                crate::elab::info_tree::main::with_info_context(
                    t,
                    |t| {
                        // Re-nest the info trees so far into the tactic info node.
                        use lean_types::lean::elab::info_tree::types::InfoStateApi;
                        t.modify_info_state(|st| st.with_trees(trees));
                        Ok(())
                    },
                    |t| {
                        let r = lean_obj::closure::Closure::from_obj(mk_info)
                            .call(t, vec![])
                            .map_err(lean_types::lean::exception::Exception::from_obj)?;
                        Ok(lean_types::lean::elab::info_tree::types::Info::from_obj(r))
                    },
                )?;
            }
            let mvar_counter_saved = crate::tactic::calls::mvar_counter(meta(t));
            let e = crate::tactic::elab::tactic::elab_term::elab_term(t, using_arg, None, true)?;
            if !crate::meta::expr_def_eq::occurs_check(meta(t), &g, &e) {
                let msg = m!(
                    "Occurs check failed: Expression",
                    crate::core::rt::message::indent_expr(&e),
                    "\ncontains the goal ",
                    Expr::mvar(g.clone())
                );
                return crate::tactic::meta::tactic::util::throw_error(meta(t), msg);
            }
            // Copy the goal: assigning `g := g'` is deferred so that `MVarId.note` cannot partly
            // assign the goal before `logUnassignedAndAbort` reports unassigned metavariables.
            let g_type = crate::tactic::meta::tactic::util::get_type(meta(t), &g)?;
            let g_tag = crate::tactic::meta::tactic::util::get_tag(meta(t), &g)?;
            let g_copy =
                crate::tactic::calls::mk_fresh_expr_synthetic_opaque_mvar(meta(t), g_type, g_tag)?;
            let g_copy_id = crate::data::vocab::expr::mvar_id_bang(&g_copy);
            let (h, g1) = crate::tactic::meta::tactic::assert::note(
                meta(t),
                &g_copy_id,
                N_H.get().clone(),
                e.clone(),
                None,
            )?;
            let (r, stats) = simp_goal(
                meta(t),
                &g1,
                ctx,
                simprocs,
                discharge,
                false,
                vec![h.clone()],
                stats.clone(),
            )?;
            match r {
                Some((xs, g1)) => {
                    let h = xs.first().cloned().unwrap_or(h);
                    let name = crate::env::core_m_ops::mk_fresh_user_name(
                        meta(t).inner_mut(),
                        N_H.get().clone(),
                    )?;
                    let g1 = crate::tactic::meta::tactic::rename::rename(
                        meta(t),
                        &g1,
                        &h,
                        name.clone(),
                    )?;
                    let g1b = g1.clone();
                    t.with_mvar_context_tactic(&g1b, |t| {
                        let g_type = crate::tactic::meta::tactic::util::get_type(meta(t), &g1)?;
                        let h = crate::elab::term::term_elab_m::elab_term(
                            t.inner_mut(),
                            slean_init::core_data::init::meta::defs::mk_ident(name.clone())
                                .raw()
                                .clone(),
                            lean_types::Option::some(g_type.clone()),
                            true,
                            true,
                        )?;
                        crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(
                            t.inner_mut(),
                            false,
                        )?;
                        let h_type = meta(t).infer_type(h.clone())?;
                        let compatible = {
                            let m = meta(t);
                            let check = |m: &mut MetaM<'_>| {
                                crate::tactic::calls::with_assignable_synthetic_opaque(m, |m| {
                                    m.is_def_eq(g_type.clone(), h_type.clone())
                                })
                            };
                            if use_reducible {
                                m.with_transparency(
                                    crate::meta::basic::TransparencyMode::Reducible,
                                    check,
                                )?
                            } else {
                                check(m)?
                            }
                        };
                        if !compatible {
                            // `e` is still valid in this new local context.
                            let header = m!(
                                "Type mismatch: After simplification, term",
                                crate::core::rt::message::indent_expr(&e),
                                "\n"
                            );
                            return crate::elab::term::term_elab_m::throw_type_mismatch_error(
                                meta(t),
                                &lean_types::Option::some(header),
                                g_type,
                                h_type,
                                h,
                                lean_types::Option::none(),
                                &lean_types::Option::none(),
                            )
                            .map(drop);
                        }
                        let mvars =
                            crate::meta::collect_mvars::exports::get_mvars(meta(t), e.clone())?;
                        let old =
                            crate::tactic::elab::tactic::elab_term::exports::filter_old_mvars(
                                meta(t),
                                &mvars,
                                &mvar_counter_saved,
                            )?;
                        let old: Vec<MVarId> = old.iter().cloned().collect();
                        crate::tactic::elab::tactic::elab_term::log_unassigned_and_abort(t, &old)?;
                        crate::tactic::elab::tactic::basic::push_goal(t, g1.clone());
                        crate::tactic::elab::tactic::basic::exports::close_main_goal(
                            t,
                            N_SIMPA.get().clone(),
                            h,
                            false,
                        )
                        .map(drop)
                    })?;
                }
                None => {
                    let lopts = crate::tactic::lint::get_linter_options(meta(t));
                    if get_linter_unnecessary_simpa(&lopts) {
                        if let ExprView::Fvar { fvar_id } = e.view() {
                            let lctx = meta(t).lctx();
                            if let Some(name) =
                                crate::data::vocab::local_context::get_roundtripping_user_name_q(
                                    lctx.clone(),
                                    fvar_id.clone(),
                                )
                                .get()
                                .cloned()
                            {
                                let h_stx = slean_init::core_data::init::meta::defs::mk_ident(name)
                                    .raw()
                                    .clone();
                                let i1 = info(&meta(t).inner().ref_());
                                let hyp = node(
                                    &i1,
                                    LOCATION_HYP.get(),
                                    vec![null_node(&i1, vec![h_stx])],
                                );
                                let i2 = info(&meta(t).inner().ref_());
                                let loc = node(&i2, LOCATION.get(), vec![atom(&i2, "at"), hyp]);
                                let r#ref = meta(t).inner().ref_();
                                let replacement = mk_simp_replacement(t, s, Some(loc))?;
                                log_unnecessary_simpa(t, initial_state, &r#ref, &replacement)?;
                            }
                        }
                    }
                }
            }
            crate::tactic::calls::assign(meta(t), &g, g_copy);
            Ok(stats)
        } else if let Some(ldecl) =
            crate::data::vocab::local_context::find_from_user_name_q(&meta(t).lctx(), N_THIS.get())
                .get()
                .cloned()
        {
            let fv = crate::meta::basic::LocalDeclExt::fvar_id(&ldecl).clone();
            let (r, stats) = simp_goal(
                meta(t),
                &g,
                ctx,
                simprocs,
                discharge,
                false,
                vec![fv],
                stats.clone(),
            )?;
            if let Some((_, g)) = r {
                crate::tactic::meta::tactic::assumption::assumption(meta(t), &g)?;
            }
            Ok(stats)
        } else {
            crate::tactic::meta::tactic::assumption::assumption(meta(t), &g)?;
            Ok(stats)
        }
    })
}

/// `evalSimpa`: `simpa` with the final unification at reducible transparency.
pub fn eval_simpa(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    eval_simpa_core(t, true, stx)
}

/// `evalSimpaUsingBang`: `simpa ... using! e`, rewritten to the `simpa ... using e` shape and run
/// with the final unification at the ambient transparency.
pub fn eval_simpa_using_bang(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    // `(tactic| simpa%$tk $[?%$squeeze]? $[!%$unfold]? $cfg $(disch)? $[only%$only]? $[[$args,*]]?
    // using! $usingArg)`
    let matched = (|| {
        if !syntax::is_of_kind(stx, SIMPA_USING_BANG.get()) {
            return None;
        }
        let tk = syntax::arg(stx, 0);
        let squeeze = opt1(&syntax::arg(stx, 1))?;
        let unfold = opt1(&syntax::arg(stx, 2))?;
        let rest = syntax::arg(stx, 3);
        if !syntax::is_of_kind(&rest, SIMPA_USING_BANG_ARGS_REST.get()) {
            return None;
        }
        let cfg = syntax::arg(&rest, 0);
        if !syntax::is_of_kind(&cfg, OPT_CONFIG.get()) {
            return None;
        }
        let disch = opt1(&syntax::arg(&rest, 1))?;
        let only = opt1(&syntax::arg(&rest, 2))?;
        let args_stx = syntax::arg(&rest, 3);
        let args = if syntax::is_none(&args_stx) {
            None
        } else if slean_init::core_data::init::prelude::syntax_matches_null(
            args_stx.clone(),
            &Nat::small(1),
        ) {
            let a = syntax::arg(&args_stx, 0);
            if !syntax::is_of_kind(&a, SIMP_ARGS.get()) {
                return None;
            }
            Some(syntax::args(&syntax::arg(&a, 1)))
        } else {
            return None;
        };
        let using_arg = syntax::arg(&rest, 5);
        Some((tk, squeeze, unfold, cfg, disch, only, args, using_arg))
    })();
    let Some((tk, squeeze, unfold, cfg, disch, only, args, using_arg)) = matched else {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    let i = info(&meta(t).inner().ref_());
    let stx2 = node(
        &i,
        SIMPA.get(),
        vec![
            atom(&info(&tk), "simpa"),
            null_node(&i, squeeze.iter().map(|q| atom(&info(q), "?")).collect()),
            null_node(&i, unfold.iter().map(|u| atom(&info(u), "!")).collect()),
            node(
                &i,
                SIMPA_ARGS_REST.get(),
                vec![
                    cfg,
                    opt_node(&i, &disch),
                    only_node(&i, &only),
                    args_wrapped(&i, &args),
                    null_node(&i, vec![atom(&i, "using"), using_arg]),
                ],
            ),
        ],
    );
    eval_simpa_core(t, false, &stx2)
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Tactic.Simpa.getLinterUnnecessarySimpa", boxed)]
    pub fn get_linter_unnecessary_simpa(o: &lean_types::lean::linter::init::LinterOptions) -> bool {
        crate::tactic_meta::init_ports();
        super::get_linter_unnecessary_simpa(o)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Simpa.0.Lean.Elab.Tactic.Simpa.logUnnecessarySimpa",
        boxed,
        types(ret = "()")
    )]
    pub fn log_unnecessary_simpa(
        t: &mut TacticM<'_>,
        initial_state: TacticSavedState,
        r#ref: Syntax,
        replacement: TSyntax,
    ) -> TacticResult<Obj> {
        crate::tactic_meta::init_ports();
        super::log_unnecessary_simpa(t, &initial_state, &r#ref, &replacement)
            .map(|()| Obj::boxed(0))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Simpa.0.Lean.Elab.Tactic.Simpa.evalSimpaCore",
        boxed,
        types(ret = "()")
    )]
    pub fn eval_simpa_core(
        t: &mut TacticM<'_>,
        use_reducible: bool,
        stx: Syntax,
    ) -> TacticResult<Obj> {
        crate::tactic_meta::init_ports();
        super::eval_simpa_core(t, use_reducible, &stx).map(|()| Obj::boxed(0))
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.simpa",
        decl = "Lean.Elab.Tactic.Simpa.evalSimpa",
        lean_src = "Lean/Elab/Tactic/Simpa.lean:31",
        range = "31:43-90:33",
        selection = "31:47-31:56"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Simpa.evalSimpa", boxed, types(ret = "()"))]
    pub fn eval_simpa(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<Obj> {
        crate::tactic_meta::init_ports();
        super::eval_simpa(t, &stx).map(|()| Obj::boxed(0))
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.simpaUsingBang",
        decl = "Lean.Elab.Tactic.Simpa.evalSimpaUsingBang",
        lean_src = "Lean/Elab/Tactic/Simpa.lean:168"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Simpa.evalSimpaUsingBang", boxed, types(ret = "()"))]
    pub fn eval_simpa_using_bang(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<Obj> {
        crate::tactic_meta::init_ports();
        super::eval_simpa_using_bang(t, &stx).map(|()| Obj::boxed(0))
    }

    #[allow(dead_code)]
    fn _names(_: Name) {}
}
