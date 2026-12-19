//! Port of Lean v4.36.0's `Lean.Elab.Tactic.Rwa` (Lean/Elab/Tactic/Rwa.lean): `rwa` and
//! `rwa ... at h`, `rw` followed by `assumption`, with the unnecessary-`rwa` linter.

use crate::core::rt::core_m::CoreOps as _;
use crate::m;
use crate::meta::basic::MetaOps as _;
use crate::tactic::runtime::{TacticOps as _, TacticResult};
use crate::tactic::syntax;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::lean::elab::term::term_elab_m::TacticSavedState;
use lean_types::lean::expr::{Expr, FVarId};
use lean_types::lean::meta::hint::{
    DiffGranularity, Suggestion as HintSuggestion, SuggestionApi as _,
};
use lean_types::lean::meta::try_this::{
    Suggestion, SuggestionApi as _, SuggestionText, SuggestionTextApi as _,
};
use lean_types::monad::{MetaM, TacticFamily, TacticM};
use lean_types::prelude::*;

use crate::tactic_meta::quote::{atom, info, node, null_node};

crate::name! {
    RWA = "Lean.Parser.Tactic.rwa",
    RWA_AT = "Lean.Parser.Tactic.rwaAt",
    RW_RULE_SEQ = "Lean.Parser.Tactic.rwRuleSeq",
    REWRITE_SEQ = "Lean.Parser.Tactic.rewriteSeq",
    RW_SEQ = "Lean.Parser.Tactic.rwSeq",
    OPT_CONFIG = "Lean.Parser.Tactic.optConfig",
    LOCATION = "Lean.Parser.Tactic.location",
    LOCATION_HYP = "Lean.Parser.Tactic.locationHyp",
    ASSUMPTION = "Lean.Parser.Tactic.assumption",
    WITH_REDUCIBLE = "Lean.Parser.Tactic.withReducible",
    TACTIC_SEQ = "Lean.Parser.Tactic.tacticSeq",
    TACTIC_SEQ1_INDENTED = "Lean.Parser.Tactic.tacticSeq1Indented",
    TACTIC_RFL = "Lean.Parser.Tactic.tacticRfl",
    ALL_GOALS = "Lean.Parser.Tactic.allGoals",
    PAREN = "Lean.Parser.Tactic.paren",
    FIRST = "Lean.Parser.Tactic.first",
    GROUP = "group",
    SKIP = "Lean.Parser.Tactic.skip",
    TACTIC = "tactic",
    N_RWA = "rwa",
}

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

/// `tacticSeq[tacticSeq1Indented[null[tac]]]`.
fn seq(i: &lean_types::init::prelude::SourceInfo, tac: Syntax) -> Syntax {
    node(
        i,
        TACTIC_SEQ.get(),
        vec![node(
            i,
            TACTIC_SEQ1_INDENTED.get(),
            vec![null_node(i, vec![tac])],
        )],
    )
}

/// `with_reducible rfl`.
fn with_reducible_rfl(i: &lean_types::init::prelude::SourceInfo) -> Syntax {
    node(
        i,
        WITH_REDUCIBLE.get(),
        vec![
            atom(i, "with_reducible"),
            seq(i, node(i, TACTIC_RFL.get(), vec![atom(i, "rfl")])),
        ],
    )
}

/// `logUnnecessaryRwa initialState ref replacement`: "`rw` already closes the goal", with a `rw`
/// hint when the replacement replays.
fn log_unnecessary_rwa(
    t: &mut TacticM<'_>,
    initial_state: &TacticSavedState,
    r#ref: &Syntax,
    replacement: &TSyntax,
) -> TacticResult<()> {
    let lopts = crate::tactic::lint::get_linter_options(meta(t));
    if !crate::elab::linter::entries::get_linter_value(
        crate::lean_globals::lean::elab::tactic::rwa::UNNECESSARY_RWA.get(),
        &lopts,
    ) {
        return Ok(());
    }
    let mut msg = crate::core::rt::message::of_str("`rw` already closes the goal");
    if crate::tactic_meta::meta::tactic::try_this::is_valid_tactic(
        t,
        initial_state,
        replacement,
        None,
    )? {
        let suggestion = HintSuggestion::mk(
            Suggestion::mk(
                SuggestionText::tsyntax(TACTIC.get().clone(), replacement.clone()),
                lean_types::Option::none(),
                lean_types::Option::none(),
                lean_types::Option::none(),
                lean_types::Option::none(),
                lean_types::Option::none(),
            ),
            lean_types::Option::some(r#ref.clone()),
            lean_types::Option::none(),
            DiffGranularity::None,
        );
        let hint = crate::meta::hint::exports::message_data_hint(
            meta(t).inner_mut(),
            crate::core::rt::message::of_str("Use `rw` instead of `rwa`:"),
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
            crate::lean_globals::lean::elab::tactic::rwa::UNNECESSARY_RWA
                .get()
                .name(),
            r#ref,
            msg,
        )
    }
}

/// `evalRwaCore ref rewrite replacement close`: `rewrite`, then the goal closed by
/// `with_reducible rfl` (the linter then flags the `rwa`) or by `close`; whatever goals remain get
/// `all_goals (first | with_reducible rfl | assumption | skip)`.
fn eval_rwa_core<A>(
    t: &mut TacticM<'_>,
    r#ref: &Syntax,
    rewrite: impl FnOnce(&mut TacticM<'_>) -> TacticResult<A>,
    replacement: &TSyntax,
    close: impl FnOnce(&mut TacticM<'_>, A) -> TacticResult<()>,
) -> TacticResult<()> {
    crate::tactic::elab::tactic::basic::focus(t, |t| {
        let initial_state = t.save_state()?;
        let rewrite_result = rewrite(t)?;
        let closed_by_rfl = crate::tactic::elab::tactic::basic::focus(t, |t| {
            t.or_else(
                |t| {
                    let i = info(&t.inner().inner().inner().ref_());
                    let _: Obj = crate::tactic::elab::tactic::basic::exports::eval_tactic_obj(
                        t,
                        with_reducible_rfl(&i),
                    )?;
                    Ok(true)
                },
                |t| {
                    close(t, rewrite_result)?;
                    Ok(false)
                },
            )
        })?;
        let side_goals = crate::tactic::elab::tactic::basic::get_unsolved_goals(t);
        if closed_by_rfl && side_goals.iter().next().is_none() {
            log_unnecessary_rwa(t, &initial_state, r#ref, replacement)?;
        }
        // `all_goals (first | with_reducible rfl | assumption | skip)`
        let i = info(&t.inner().inner().inner().ref_());
        let group = |tac: Syntax| node(&i, GROUP.get(), vec![atom(&i, "|"), seq(&i, tac)]);
        let first = node(
            &i,
            FIRST.get(),
            vec![
                atom(&i, "first"),
                null_node(
                    &i,
                    vec![
                        group(with_reducible_rfl(&i)),
                        group(node(&i, ASSUMPTION.get(), vec![atom(&i, "assumption")])),
                        group(node(&i, SKIP.get(), vec![atom(&i, "skip")])),
                    ],
                ),
            ],
        );
        let paren = node(
            &i,
            PAREN.get(),
            vec![atom(&i, "("), seq(&i, first), atom(&i, ")")],
        );
        let all_goals = node(
            &i,
            ALL_GOALS.get(),
            vec![atom(&i, "all_goals"), seq(&i, paren)],
        );
        let _: Obj = crate::tactic::elab::tactic::basic::exports::eval_tactic_obj(t, all_goals)?;
        Ok(())
    })
}

/// `closeUsingFVar fvarId`: the main goal closed by the rewritten hypothesis, which must have the
/// goal's type.
fn close_using_fvar(t: &mut TacticM<'_>, fvar_id: &FVarId) -> TacticResult<()> {
    crate::tactic::elab::tactic::basic::with_main_context(t, |t| {
        let mvar_id = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
        let fvar = Expr::fvar(fvar_id.clone());
        let fvar_type = meta(t).infer_type(fvar.clone())?;
        let target = crate::tactic::meta::tactic::util::get_type(meta(t), &mvar_id)?;
        if !crate::tactic::calls::with_assignable_synthetic_opaque_is_def_eq(
            meta(t),
            fvar_type.clone(),
            target.clone(),
        )? {
            let expected = crate::meta::check::exports::mk_has_type_but_is_expected_msg(
                meta(t),
                fvar_type,
                target,
                lean_types::Option::none(),
                &LArray::new(),
            )?;
            let msg = m!(
                "Type mismatch: The rewritten hypothesis",
                crate::core::rt::message::indent_expr(&fvar),
                "\n",
                expected
            );
            return crate::tactic_meta::helpers::throw_error_meta(meta(t), msg);
        }
        crate::tactic::elab::tactic::basic::close_main_goal(t, N_RWA.get(), fvar, true)
    })
}

/// `optConfig[null[]]` and the empty location.
fn rw_like(
    i: &lean_types::init::prelude::SourceInfo,
    kind: &Name,
    kw: &str,
    rws: &Syntax,
    loc: Syntax,
) -> Syntax {
    node(
        i,
        kind,
        vec![
            atom(i, kw),
            node(i, OPT_CONFIG.get(), vec![null_node(i, vec![])]),
            rws.clone(),
            loc,
        ],
    )
}

/// `evalRwa`: `rwa rws` — `rewrite rws`, then `assumption`.
pub fn eval_rwa(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_of_kind(stx, RWA.get()) {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let rws = syntax::arg(stx, 1);
    if !syntax::is_of_kind(&rws, RW_RULE_SEQ.get()) {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let i = info(&t.inner().inner().inner().ref_());
    let rewrite = rw_like(
        &i,
        REWRITE_SEQ.get(),
        "rewrite",
        &rws,
        null_node(&i, vec![]),
    );
    let replacement =
        TSyntax::from_obj(rw_like(&i, RW_SEQ.get(), "rw", &rws, null_node(&i, vec![])).into_obj());
    eval_rwa_core(
        t,
        stx,
        |t| crate::tactic::elab::tactic::basic::exports::eval_tactic_export(t, rewrite).map(drop),
        &replacement,
        |t, ()| {
            let i = info(&t.inner().inner().inner().ref_());
            let tac = node(&i, ASSUMPTION.get(), vec![atom(&i, "assumption")]);
            crate::tactic::elab::tactic::basic::exports::eval_tactic_export(t, tac).map(drop)
        },
    )
}

/// `evalRwaAt`: `rwa rws at h` — `h` rewritten, then the goal closed by it.
pub fn eval_rwa_at(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_of_kind(stx, RWA_AT.get()) {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let rws = syntax::arg(stx, 1);
    if !syntax::is_of_kind(&rws, RW_RULE_SEQ.get()) {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let h = syntax::arg(stx, 3);
    let i = info(&t.inner().inner().inner().ref_());
    let loc = null_node(
        &i,
        vec![node(
            &i,
            LOCATION.get(),
            vec![
                atom(&i, "at"),
                node(&i, LOCATION_HYP.get(), vec![null_node(&i, vec![h.clone()])]),
            ],
        )],
    );
    let replacement = TSyntax::from_obj(rw_like(&i, RW_SEQ.get(), "rw", &rws, loc).into_obj());
    let tk = syntax::arg(stx, 0);
    eval_rwa_core(
        t,
        stx,
        |t| -> TacticResult<FVarId> {
            let fvar_id = crate::tactic::elab::tactic::elab_term::get_fvar_id(t, &h)?;
            let f = Closure::from_monadic_fn::<TacticFamily>(3, |t, args| {
                let fvar_id = FVarId::from_obj(args[0].clone());
                let symm = args[1].unbox() == Some(1);
                let term = Syntax::from_obj(args[2].clone());
                crate::tactic::elab::tactic::rewrite::rewrite_local_decl_core(
                    t,
                    &term,
                    symm,
                    &fvar_id,
                    &crate::tactic::elab::tactic::rewrite::default_rewrite_config(),
                )
                .map(Value::into_obj)
                .map_err(Value::into_obj)
            });
            ::lean_obj::retype_result(
                crate::tactic::elab::tactic::rewrite::exports::fold_rw_rules_seq(
                    t,
                    tk,
                    &rws,
                    ::lean_obj::retype(fvar_id),
                    f.into_obj(),
                ),
            )
        },
        &replacement,
        |t, fvar_id| close_using_fvar(t, &fvar_id),
    )
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    /// `evalRwaCore ref rewrite replacement close` (private; `rewrite` a `TacticM α` closure, `close`
    /// one over its result).
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Rwa.0.Lean.Elab.Tactic.evalRwaCore", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
    pub fn eval_rwa_core(
        t: &mut TacticM<'_>,
        r#ref: Syntax,
        rewrite: Obj,
        replacement: TSyntax,
        close: Obj,
    ) -> TacticResult<()> {
        use lean_obj::Value as _;
        let rewrite = lean_obj::closure::Closure::from_obj(rewrite);
        let close = lean_obj::closure::Closure::from_obj(close);
        super::eval_rwa_core(
            t,
            &r#ref,
            |t| {
                rewrite
                    .call(t, vec![])
                    .map_err(lean_types::lean::exception::Exception::from_obj)
            },
            &replacement,
            |t, a| {
                close
                    .call(t, vec![a])
                    .map(drop)
                    .map_err(lean_types::lean::exception::Exception::from_obj)
            },
        )
    }

    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.rwa",
        decl = "Lean.Elab.Tactic.evalRwa",
        lean_src = "Lean/Elab/Tactic/Rwa.lean:71"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalRwa", boxed)]
    pub fn eval_rwa(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        super::eval_rwa(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.rwaAt",
        decl = "Lean.Elab.Tactic.evalRwaAt",
        lean_src = "Lean/Elab/Tactic/Rwa.lean:81"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalRwaAt", boxed)]
    pub fn eval_rwa_at(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        super::eval_rwa_at(t, &stx)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Rwa.0.Lean.Elab.Tactic.closeUsingFVar",
        boxed
    )]
    pub fn close_using_fvar(t: &mut TacticM<'_>, fvar_id: FVarId) -> TacticResult<()> {
        super::close_using_fvar(t, &fvar_id)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Rwa.0.Lean.Elab.Tactic.logUnnecessaryRwa",
        boxed
    )]
    pub fn log_unnecessary_rwa(
        t: &mut TacticM<'_>,
        initial_state: TacticSavedState,
        r#ref: Syntax,
        replacement: TSyntax,
    ) -> TacticResult<()> {
        super::log_unnecessary_rwa(t, &initial_state, &r#ref, &replacement)
    }

    #[allow(dead_code)]
    fn _unused(_: LString) {}
}
