//! Port of Lean v4.37.0's `src/Lean/Elab/CheckTactic.lean` (Copyright (c) 2024 Lean FRO, LLC,
//! Apache 2.0; author Joe Hendrix): the `#check_tactic` and `#check_tactic_failure` elaborators and
//! the `#check_simp` macros.

use crate::elab::macro_m::{MResult, MacroM};
use crate::elab::quot::{arg, is_of_kind, name};
use lean_obj::LeanLazy;
use lean_types::init::prelude::{
    Context, Exception as MacroException, ExceptionApi, Name, Result as EResult, State, Syntax,
};
use lean_types::lean::elab::term::term_elab_m::TermStateApi as _;

static CHECK_SIMP: LeanLazy<Name> = LeanLazy::new(|| name(&["Lean", "Parser", "checkSimp"]));
static CHECK_SIMP_FAILURE: LeanLazy<Name> =
    LeanLazy::new(|| name(&["Lean", "Parser", "checkSimpFailure"]));
static CHECK_TACTIC: LeanLazy<Name> = LeanLazy::new(|| name(&["Lean", "Parser", "checkTactic"]));
static CHECK_TACTIC_FAILURE: LeanLazy<Name> =
    LeanLazy::new(|| name(&["Lean", "Parser", "checkTacticFailure"]));
static SIMP: LeanLazy<Name> = LeanLazy::new(|| name(&["Lean", "Parser", "Tactic", "simp"]));
static OPT_CONFIG: LeanLazy<Name> =
    LeanLazy::new(|| name(&["Lean", "Parser", "Tactic", "optConfig"]));

/// `simp` (the tactic, as the quotations write it).
fn q_simp(m: &MacroM) -> Syntax {
    let q = m.quot();
    q.node(
        SIMP.get().clone(),
        vec![
            q.atom("simp"),
            q.node(OPT_CONFIG.get().clone(), vec![q.null(vec![])]),
            q.null(vec![]),
            q.null(vec![]),
            q.null(vec![]),
            q.null(vec![]),
        ],
    )
}

/// `expandCheckSimp`: `#check_simp t ~> exp` is `#check_tactic t ~> exp by simp`.
#[lean_obj::builtin_macro(
    "Lean.Parser.checkSimp",
    decl = "Lean.Elab.CheckTactic.expandCheckSimp",
    lean_src = "Lean/Elab/CheckTactic.lean:76",
    range = "76:0-78:45",
    selection = "76:4-76:19"
)]
#[lean_obj::lean_export("Lean.Elab.CheckTactic.expandCheckSimp", boxed)]
pub fn expand_check_simp(
    stx: Syntax,
    ctx: &Context,
    st: State,
) -> EResult<MacroException, State, Syntax> {
    let m = MacroM::new(ctx, st);
    let r: MResult<Syntax> = (|| {
        // `(#check_simp $t ~> $exp)`
        if !is_of_kind(&stx, CHECK_SIMP.get()) {
            return Err(MacroException::unsupported_syntax());
        }
        let (t, exp) = (arg(&stx, 1), arg(&stx, 3));
        let q = m.quot();
        // `(command|#check_tactic $t ~> $exp by simp)`
        Ok(q.node(
            CHECK_TACTIC.get().clone(),
            vec![
                q.atom("#check_tactic"),
                t,
                q.atom("~>"),
                exp,
                q.atom("by"),
                q_simp(&m),
            ],
        ))
    })();
    m.finish(r)
}

/// `expandCheckSimpFailure`: `#check_simp t !~>` is `#check_tactic_failure t by simp`.
#[lean_obj::builtin_macro(
    "Lean.Parser.checkSimpFailure",
    decl = "Lean.Elab.CheckTactic.expandCheckSimpFailure",
    lean_src = "Lean/Elab/CheckTactic.lean:81",
    range = "81:0-83:45",
    selection = "81:4-81:26"
)]
#[lean_obj::lean_export("Lean.Elab.CheckTactic.expandCheckSimpFailure", boxed)]
pub fn expand_check_simp_failure(
    stx: Syntax,
    ctx: &Context,
    st: State,
) -> EResult<MacroException, State, Syntax> {
    let m = MacroM::new(ctx, st);
    let r: MResult<Syntax> = (|| {
        // `(#check_simp $t !~>)`
        if !is_of_kind(&stx, CHECK_SIMP_FAILURE.get()) {
            return Err(MacroException::unsupported_syntax());
        }
        let t = arg(&stx, 1);
        let q = m.quot();
        // `(command|#check_tactic_failure $t by simp)`
        Ok(q.node(
            CHECK_TACTIC_FAILURE.get().clone(),
            vec![q.atom("#check_tactic_failure"), t, q.atom("by"), q_simp(&m)],
        ))
    })();
    m.finish(r)
}

mod check_goal_imports {
    lean_obj::import! {
        /// `Lean.Meta.CheckTactic.mkCheckGoalType val type`: `CheckGoalType type val` at a fresh
        /// universe.
        pub fn mk_check_goal_type(
            m: &mut lean_types::monad::MetaM<'_>,
            val: lean_types::lean::expr::Expr,
            ty: lean_types::lean::expr::Expr,
        ) -> core::result::Result<lean_types::lean::expr::Expr, lean_types::lean::exception::Exception> =
            "l_Lean_Meta_CheckTactic_mkCheckGoalType"(val, ty, m..4);
        /// `Lean.Meta.CheckTactic.matchCheckGoalType stx goalType`: `(val, type, u)`.
        pub fn match_check_goal_type(
            m: &mut lean_types::monad::MetaM<'_>,
            stx: &lean_types::init::prelude::Syntax,
            goal_type: lean_types::lean::expr::Expr,
        ) -> core::result::Result<
            lean_types::Prod<lean_types::lean::expr::Expr, lean_types::Prod<lean_types::lean::expr::Expr, lean_types::lean::level::Level>>,
            lean_types::lean::exception::Exception,
        > = "l_Lean_Meta_CheckTactic_matchCheckGoalType"(stx, goal_type, m..4);
    }
}

use lean_types::ListApi as _;
use lean_types::OptionApi as _;
use lean_types::init::prelude::NameApi as _;
use lean_types::lean::message::MessageDataApi as _;

type TermResult<T> = core::result::Result<T, lean_types::lean::exception::Exception>;
type MessageData = lean_types::lean::message::MessageData;

/// `toMessageData "…"` (`stringToMessageData`).
fn text(s: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(s))
}

/// `m!"…"`: the interpolated pieces joined left to right.
fn msg(parts: Vec<MessageData>) -> MessageData {
    let mut it = parts.into_iter();
    let first = it.next().expect("m! has a piece");
    it.fold(first, MessageData::compose)
}

/// `throwErrorAt stx msg`.
fn throw_error_at<T>(
    m: &mut lean_types::monad::TermM<'_>,
    stx: &Syntax,
    msg: MessageData,
) -> TermResult<T> {
    crate::elab::term::term_elab_m::with_ref(m, stx, |m| {
        crate::elab::term::term_elab_m::throw_error_spec(m, msg)
    })?;
    unreachable!("throwError returns no value")
}

/// `withoutModifyingEnv x` in `CommandElabM`: [`crate::elab::recall::without_modifying_env`] (the
/// environment unlocked for `x`, as Lean's `withEnv (← getEnv).unlockAsync x`).
fn without_modifying_env(
    m: &mut lean_types::monad::CommandM<'_>,
    x: impl FnOnce(&mut lean_types::monad::CommandM<'_>) -> TermResult<lean_obj::Obj>,
) -> TermResult<lean_obj::Obj> {
    crate::elab::recall::without_modifying_env(m, x)
}

/// `runTermElabM fun _ => body` for a Rust `body` (run synchronously).
fn run_term_elab_m(
    m: &mut lean_types::monad::CommandM<'_>,
    body: impl Fn(&mut lean_types::monad::TermM<'_>) -> TermResult<()> + 'static,
) -> TermResult<lean_obj::Obj> {
    use lean_obj::Value as _;
    let f = lean_obj::closure::Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(
        1,
        move |m, _| {
            body(m)
                .map(|()| lean_obj::Obj::boxed(0))
                .map_err(|e| e.into_obj())
        },
    );
    crate::elab::command::run_term_elab_m(m, f.into_obj())
}

/// `{}` as a `Term.State`.
fn default_term_state() -> lean_types::lean::elab::term::term_elab_m::TermState {
    lean_types::lean::elab::term::term_elab_m::TermState::mk(
        lean_types::List::nil(),
        lean_obj::Obj::boxed(1),
        lean_types::List::nil(),
        lean_types::List::nil(),
        lean_types::List::nil(),
        lean_obj::Obj::boxed(1),
        lean_types::List::nil(),
        lean_obj::Obj::boxed(1),
    )
}

/// The goal `CheckGoalType type val` of `#check_tactic`/`#check_tactic_failure` (`mkCheckGoalType`,
/// then `mkFreshExprMVar`).
fn mk_check_goal(
    m: &mut lean_types::monad::TermM<'_>,
    val: lean_types::lean::expr::Expr,
    ty: lean_types::lean::expr::Expr,
) -> TermResult<lean_types::lean::expr::MVarId> {
    let check_goal_type = check_goal_imports::mk_check_goal_type(m.inner_mut(), val, ty)?;
    let mvar = crate::meta::meta_basic::mk_fresh_expr_mvar(
        m.inner_mut(),
        Some(check_goal_type),
        0,
        Name::anonymous(),
    );
    Ok(crate::data::vocab::expr::mvar_id_bang(&mvar))
}

/// `Lean.Elab.runTactic mvarId tac` (the default term context and state): the remaining goals.
fn run_check_tactic(
    m: &mut lean_types::monad::TermM<'_>,
    mvar_id: lean_types::lean::expr::MVarId,
    tac: Syntax,
) -> TermResult<lean_types::List<lean_types::lean::expr::MVarId>> {
    use lean_types::ProdApi as _;
    let r = crate::tactic_meta::elab::tactic::meta::exports::run_tactic(
        m.inner_mut(),
        mvar_id,
        tac,
        crate::elab::term::term_elab_m::default_term_context(),
        default_term_state(),
    )?;
    Ok(r.fst().clone())
}

/// `elabCheckTactic`: `#check_tactic t ~> result by tac` elaborates `t`, runs `tac` on the goal
/// `CheckGoalType type t` and checks that the one remaining goal's value is reducibly `result`
/// (the environment restored after).
#[lean_obj::builtin_command_elab(
    "Lean.Parser.checkTactic",
    decl = "Lean.Elab.CheckTactic.elabCheckTactic",
    lean_src = "Lean/Elab/CheckTactic.lean:24",
    range = "24:0-45:95",
    selection = "24:4-24:19"
)]
#[lean_obj::lean_export("Lean.Elab.CheckTactic.elabCheckTactic", boxed)]
pub fn elab_check_tactic(m: &mut lean_types::monad::CommandM<'_>, stx: Syntax) -> TermResult<()> {
    if !is_of_kind(&stx, CHECK_TACTIC.get()) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let (t, result, tac) = (arg(&stx, 1), arg(&stx, 3), arg(&stx, 5));
    without_modifying_env(m, move |m| {
        run_term_elab_m(m, move |m| {
            use crate::meta::basic::MetaOps as _;
            use lean_types::ListApi as _;
            use lean_types::ProdApi as _;
            let u = crate::elab::synthetic_m_vars::with_synthesize(
                m,
                |m| {
                    crate::elab::term::term_elab_m::elab_term(
                        m,
                        t.clone(),
                        lean_types::Option::none(),
                        true,
                        true,
                    )
                },
                1,
            )?;
            let ty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), u.clone())?;
            let mvar_id = mk_check_goal(m, u, ty.clone())?;
            let exp_term = crate::elab::term::term_elab_m::elab_term(
                m,
                result.clone(),
                lean_types::Option::some(ty),
                true,
                true,
            )?;
            let goals = run_check_tactic(m, mvar_id, tac.clone())?;
            let goals: Vec<_> = goals.iter().cloned().collect();
            let of_tac = || crate::data::vocab::message_format::of_syntax(tac.clone());
            match goals.as_slice() {
                [] => throw_error_at(
                    m,
                    &stx,
                    msg(vec![
                        of_tac(),
                        text(" closed goal, but is expected to reduce to "),
                        crate::data::vocab::message_format::indent_expr_port(exp_term),
                        text("."),
                    ]),
                ),
                [next] => {
                    let goal_ty =
                        crate::meta::tactic_util::exports::get_type(m.inner_mut(), next.clone())?;
                    let p =
                        check_goal_imports::match_check_goal_type(m.inner_mut(), &stx, goal_ty)?;
                    let val = p.fst().clone();
                    let eq = m.inner_mut().with_reducible(|mm| {
                        crate::meta::meta_basic::exports::is_expr_def_eq(
                            mm,
                            val.clone(),
                            exp_term.clone(),
                        )
                    })?;
                    if !eq {
                        // The difference is exposed at reducible transparency.
                        let expose = |mm: &mut lean_types::monad::MetaM<'_>| {
                            crate::meta::check::exports::add_pp_explicit_to_expose_diff(
                                mm,
                                val.clone(),
                                exp_term.clone(),
                            )
                        };
                        let p = m.inner_mut().with_reducible(expose)?;
                        let (val, exp_term) = (p.fst().clone(), p.snd().clone());
                        return throw_error_at(
                            m,
                            &stx,
                            msg(vec![
                                text("Term reduces to"),
                                crate::data::vocab::message_format::indent_expr_port(val),
                                text("\nbut is expected to reduce to "),
                                crate::data::vocab::message_format::indent_expr_port(exp_term),
                            ]),
                        );
                    }
                    Ok(())
                }
                _ => throw_error_at(
                    m,
                    &stx,
                    msg(vec![
                        of_tac(),
                        text(" produced multiple goals, but is expected to reduce to "),
                        crate::data::vocab::message_format::indent_expr_port(exp_term),
                        text("."),
                    ]),
                ),
            }
        })
    })?;
    Ok(())
}

/// `elabCheckTacticFailure`: `#check_tactic_failure t by tac` elaborates `t` and checks that
/// `tac` fails on the goal `CheckGoalType type t` (the environment restored after).
#[lean_obj::builtin_command_elab(
    "Lean.Parser.checkTacticFailure",
    decl = "Lean.Elab.CheckTactic.elabCheckTacticFailure",
    lean_src = "Lean/Elab/CheckTactic.lean:48",
    range = "48:0-73:30",
    selection = "48:4-48:26"
)]
#[lean_obj::lean_export("Lean.Elab.CheckTactic.elabCheckTacticFailure", boxed)]
pub fn elab_check_tactic_failure(
    m: &mut lean_types::monad::CommandM<'_>,
    stx: Syntax,
) -> TermResult<()> {
    if !is_of_kind(&stx, CHECK_TACTIC_FAILURE.get()) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let (t, tactic) = (arg(&stx, 1), arg(&stx, 3));
    without_modifying_env(m, move |m| {
        run_term_elab_m(m, move |m| {
            use lean_types::ProdApi as _;
            use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
            let val = crate::elab::term::term_elab_m::elab_term(
                m,
                t.clone(),
                lean_types::Option::none(),
                true,
                true,
            )?;
            let ty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), val.clone())?;
            let mvar_id = mk_check_goal(m, val, ty)?;
            // `try (Term.withoutErrToSorry (some <$> act)) catch _ => pure none`
            let gls = lean_obj::except::try_catch(
                m,
                |m| {
                    let ctx = m.ctx().clone().with_err_to_sorry(false);
                    m.with_ctx(&ctx, |m| {
                        run_check_tactic(m, mvar_id.clone(), tactic.clone())
                    })
                    .map(Some)
                },
                |_, _| Ok(None),
            )?;
            let Some(gls) = gls else {
                return Ok(());
            };
            let gls: Vec<_> = gls.iter().cloned().collect();
            let pp_goal = |m: &mut lean_types::monad::TermM<'_>,
                           g: &lean_types::lean::expr::MVarId|
             -> TermResult<MessageData> {
                let goal_ty =
                    crate::meta::tactic_util::exports::get_type(m.inner_mut(), g.clone())?;
                let p = check_goal_imports::match_check_goal_type(m.inner_mut(), &stx, goal_ty)?;
                Ok(crate::data::vocab::message_format::indent_expr_port(
                    p.fst().clone(),
                ))
            };
            let head = |s: &str| {
                msg(vec![
                    crate::data::vocab::message_format::of_syntax(tactic.clone()),
                    text(" expected to fail on "),
                    crate::data::vocab::message_format::of_syntax(t.clone()),
                    text(s),
                ])
            };
            let message = match gls.as_slice() {
                [] => head(", but closed goal."),
                [g] => {
                    let pg = pp_goal(m, g)?;
                    MessageData::compose(head(", but returned: "), pg)
                }
                gls => {
                    let mut acc = head(", but returned goals:");
                    for g in gls {
                        let pg = pp_goal(m, g)?;
                        acc = MessageData::compose(acc, pg);
                    }
                    acc
                }
            };
            throw_error_at(m, &stx, message)
        })
    })?;
    Ok(())
}
