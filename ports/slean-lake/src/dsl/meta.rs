//! Port of Lake's `Lake.DSL.Meta` (`src/lake/Lake/DSL/Meta.lean`): elaboration-time control flow
//! in a Lakefile, and `toExprIO`. `run_io` stays the original's. Lake code is not under a
//! heartbeat budget.

#![forbid(unsafe_code)]

use super::quote;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::{Name, Syntax, TSyntax};

/// `_private.Lake.DSL.Meta.0.Lake.DSL.expandCmdDo`: the commands of `do $cmds*` (a `group`
/// child), or the one command.
#[lean_obj::lean_export("_private.Lake.DSL.Meta.0.Lake.DSL.expandCmdDo")]
pub fn expand_cmd_do(stx: TSyntax) -> LArray<TSyntax> {
    let stx = Syntax::from_obj(stx.into_obj());
    if !quote::is_of_kind(&stx, &lean_name!("Lake.DSL.cmdDo")) {
        return LArray::new();
    }
    let c = quote::arg(&stx, 0);
    let cmds = if quote::is_of_kind(&c, &lean_name!("group")) {
        quote::args(&quote::arg(&c, 1))
    } else {
        vec![c]
    };
    LArray::from_vec(
        cmds.into_iter()
            .map(|s| TSyntax::from_obj(s.into_obj()))
            .collect(),
    )
}

lean_obj::import! {
    /// `elabCommand cmd` as a `CommandElabM` action
    pap fn elab_command_pap(cmd: Syntax) -> lean_obj::closure::Closure = "l_Lean_Elab_Command_elabCommand___boxed" / 4;
}

/// `_private.Lake.DSL.Meta.0.Lake.DSL.elabMetaIf` (`@[builtin_command_elab metaIf]`):
/// `meta if $c then $t $[else $e?]?` elaborates the commands of `t` when `c` evaluates to
/// `true`, else those of `e?`.
#[lean_obj::builtin_command_elab(
    "Lake.DSL.metaIf",
    decl = "_private.Lake.DSL.Meta.0.Lake.DSL.elabMetaIf",
    lean_src = "Lake/DSL/Meta.lean:27"
)]
#[lean_obj::lean_export("_private.Lake.DSL.Meta.0.Lake.DSL.elabMetaIf", boxed)]
pub fn elab_meta_if(
    m: &mut lean_types::monad::CommandM<'_>,
    stx: Syntax,
) -> Result<(), lean_types::lean::exception::Exception> {
    use super::decl_util::msg;
    use lean_types::lean::elab::command::ContextApi;
    use slean_lean::core::rt::monad_env::throw_error_at;
    let ill_formed = |m: &mut lean_types::monad::CommandM<'_>, stx: &Syntax| {
        throw_error_at::<_, ()>(m, stx, msg("ill-formed meta if command"))
    };
    if !quote::is_of_kind(&stx, &lean_name!("Lake.DSL.metaIf")) {
        return ill_formed(m, &stx);
    }
    let c = quote::arg(&stx, 2);
    let t = quote::arg(&stx, 4);
    let else_part = quote::arg(&stx, 5);
    let e = if slean_init::core_data::init::meta::defs::syntax_is_none(&else_part) {
        None
    } else if quote::is_of_kind(&else_part, &lean_name!("null"))
        && quote::args(&else_part).len() == 2
    {
        Some(quote::arg(&else_part, 1))
    } else {
        return ill_formed(m, &stx);
    };
    // `withRef c <| runTermElabM fun _ => unsafe evalTerm Bool (toTypeExpr Bool) c .unsafe`
    let r = slean_init::core_data::init::prelude::replace_ref(&c, m.ctx().r#ref());
    let ctx = m.ctx().clone().with_ref(r);
    let c0 = lean_obj::Shared::new(c.clone());
    let eval = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::TermFamily>(
        1,
        move |m, _vars| {
            let bool_ty = slean_lean::data::vocab::expr::mk_const(lean_name!("Bool"), {
                use lean_types::ListApi;
                lean_types::List::nil()
            });
            // `DefinitionSafety.unsafe`
            slean_lean::elab::eval::entry_eval_term(
                m,
                bool_ty,
                c0.get().clone(),
                lean_types::lean::declaration::DefinitionSafety::from_repr(0),
            )
            .map_err(|e| e.into_obj())
        },
    );
    let cond = m.with_ctx(&ctx, |m| {
        slean_lean::elab::command::run_term_elab_m(m, eval.into_obj())
    })?;
    let branch = if cond.unbox() == Some(1) { Some(t) } else { e };
    let Some(cmds) = branch else {
        return Ok(());
    };
    let cmds: Vec<Syntax> = expand_cmd_do(TSyntax::from_obj(cmds.into_obj()))
        .iter()
        .map(|c| Syntax::cast_ref(c.as_obj()).clone())
        .collect();
    let cmd = quote::mk_null_node(cmds);
    let r = m.ctx().r#ref().clone();
    slean_lean::elab::command::with_macro_expansion(
        m,
        r,
        cmd.clone(),
        elab_command_pap(cmd).into_obj(),
    )
    .map(drop)
}

lean_obj::import! {}

/// `MessageData.ofFormat (.text s)`.
fn text_msg(s: lean_obj::LString) -> lean_types::lean::message::MessageData {
    let fmt = lean_types::init::data::format::basic::Format::from_obj(
        Obj::new_ctor(3, [s.into_obj()], 0).finish(),
    );
    slean_lean::data::vocab::message::message_of_format(fmt)
}

/// `_private.Lake.DSL.Meta.0.Lake.DSL.elabRunIO` (`@[builtin_term_elab runIO]`): `run_io $t`
/// runs the `IO` action `do $t` at elaboration time and elaborates to its value (via `ToExpr`),
/// logging what it printed at `run_io`.
#[lean_obj::builtin_term_elab(
    "Lake.DSL.runIO",
    decl = "_private.Lake.DSL.Meta.0.Lake.DSL.elabRunIO",
    lean_src = "Lake/DSL/Meta.lean:43"
)]
#[lean_obj::lean_export("_private.Lake.DSL.Meta.0.Lake.DSL.elabRunIO", boxed)]
pub fn elab_run_io(
    m: &mut lean_types::monad::TermM<'_>,
    stx: Syntax,
    expected: lean_types::Option<lean_types::lean::expr::Expr>,
) -> Result<lean_types::lean::expr::Expr, lean_types::lean::exception::Exception> {
    use lean_types::containers::OptionApi;
    use lean_types::lean::core_m::ContextApi;
    use lean_types::lean::expr::Expr;
    if !quote::is_of_kind(&stx, &lean_name!("Lake.DSL.runIO")) {
        return throw_unsupported_syntax(m).map(Expr::from_obj);
    }
    let tk = quote::arg(&stx, 0);
    let t = quote::arg(&stx, 1);
    // `withRef t`
    let core_ctx = m.inner().inner().ctx().clone();
    let r = slean_init::core_data::init::prelude::replace_ref(&t, core_ctx.r#ref());
    let core_ctx = core_ctx.with_ref(r.clone());
    m.with_inner(
        |meta| meta.map_inner(|core| core.rebind(&core_ctx)),
        |m| {
            let nil = || {
                use lean_types::ListApi;
                lean_types::List::nil()
            };
            // `← mkFreshExprMVar <| mkSort <| .succ .zero` (made whether or not it is used)
            let sort = slean_lean::data::vocab::expr::mk_sort(
                slean_lean::data::vocab::level::mk_level_succ(
                    slean_lean::lean_globals::lean::level::LEVEL_ZERO
                        .get()
                        .clone(),
                ),
            );
            let mvar = slean_lean::meta::meta_basic::exports::mk_fresh_expr_mvar(
                m.inner_mut(),
                lean_types::Option::some(sort),
                lean_types::lean::metavar_context::MetavarKind::from_repr(0),
                {
                    use lean_types::init::prelude::NameApi;
                    Name::anonymous()
                },
            )?;
            let io_const = slean_lean::data::vocab::expr::mk_const(lean_name!("IO"), nil());
            let ty = expected.get().cloned().unwrap_or(mvar);
            let expected_type = slean_lean::data::vocab::expr::mk_app(io_const.clone(), ty);
            // `(do $t)`
            let info = slean_init::core_data::init::prelude::source_info_from_ref(&r, false);
            use lean_types::init::prelude::SyntaxApi;
            let do_stx = Syntax::node(
                info.clone(),
                lean_name!("Lean.Parser.Term.do"),
                LArray::from_vec(vec![
                    Syntax::atom(info, lean_obj::LString::new("do")),
                    t.clone(),
                ]),
            );
            let v = slean_lean::elab::term::term_elab_m::elab_term_ensuring_type(
                m,
                do_stx,
                lean_types::Option::some(expected_type),
                true,
                true,
                lean_types::Option::none(),
            )?;
            slean_lean::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(m, false)?;
            let v = instantiate_mvars(m.inner_mut(), v);
            let mvars =
                slean_lean::meta::collect_mvars::exports::get_mvars(m.inner_mut(), v.clone())?;
            if slean_lean::elab::term::term_elab_m::log_unassigned_using_error_infos(
                m,
                &mvars,
                lean_types::Option::none(),
            )? {
                return throw_abort_term(m).map(Expr::from_obj);
            }
            let v = slean_lean::meta::app_builder::exports::mk_app_m(
                m.inner_mut(),
                lean_name!("Lake.DSL.toExprIO"),
                LArray::from_vec(vec![v]),
            )?;
            let io_expr_ty = slean_lean::data::vocab::expr::mk_app(
                io_const,
                slean_lean::data::vocab::expr::mk_const(lean_name!("Lean.Expr"), nil()),
            );
            // `DefinitionSafety.safe`, `checkMeta := true`
            let io: Obj = slean_lean::meta::eval::exports::eval_expr(
                m.inner_mut(),
                io_expr_ty,
                v,
                lean_types::lean::declaration::DefinitionSafety::from_repr(1),
                true,
            )?;
            // `io.toBaseIO`, lifted to `TermElabM`
            let io = lean_obj::Shared::new(io);
            let run = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::TermFamily>(
                0,
                move |m, _| {
                    let r = lean_obj::closure::Closure::cast_ref(io.get())
                        .call(m.inner_mut().inner_mut().inner_mut(), vec![]);
                    // not a Lean exception: the action's `IO` error (`io.toBaseIO`).
                    Ok(match r {
                        Ok(x) => Obj::new_ctor(1, [x], 0).finish(),
                        Err(e) => Obj::new_ctor(0, [e], 0).finish(),
                    })
                },
            );
            let out_x = with_isolated_streams(m, run.into_obj(), true)?;
            let c = out_x.ctor().expect("a pair");
            let out = lean_obj::LString::cast_ref(c.field(0)).clone();
            let x = c.field(1).clone();
            if !out.as_str().is_empty() {
                log_info_at(m, &tk, text_msg(out))?;
            }
            let xc = x.ctor().expect("an Except");
            if xc.tag() == 1 {
                Ok(Expr::cast_ref(xc.field(0)).clone())
            } else {
                let e = slean_init::system::init::system::io_error::to_string(
                    lean_types::init::system::io_error::Error::cast_ref(xc.field(0)).clone(),
                );
                throw_error_at_term(m, &tk, text_msg(e)).map(Expr::from_obj)
            }
        },
    )
}

/// `instantiateMVars e` at `MetaM`: `e` unchanged without metavariables, else
/// `instantiateMVarsCore` with the metavariable context updated.
fn instantiate_mvars(
    m: &mut lean_types::monad::MetaM<'_>,
    e: lean_types::lean::expr::Expr,
) -> lean_types::lean::expr::Expr {
    use lean_types::containers::ProdApi;
    use lean_types::lean::meta::basic::StateApi;
    if !slean_lean::data::vocab::expr::has_mvar(&e) {
        return e;
    }
    let mut out = None;
    m.state().update(|s| {
        let r = slean_lean::data::vocab::metavar_context::instantiate::instantiate_mvars_core(
            s.mctx().clone(),
            e,
        );
        out = Some(r.fst().clone());
        s.with_mctx(r.snd().clone())
    });
    out.expect("set by the update")
}

/// `throwUnsupportedSyntax` at `TermElabM`.
fn throw_unsupported_syntax(
    _m: &mut lean_types::monad::TermM<'_>,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    Err(slean_lean::elab::exception::unsupported_syntax_exception())
}

/// `IO.FS.withIsolatedStreams x isolateStderr` at `TermElabM`.
fn with_isolated_streams(
    m: &mut lean_types::monad::TermM<'_>,
    x: Obj,
    isolate_stderr: bool,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    slean_lean::elab::isolated_streams::with_isolated_streams(m, x, isolate_stderr as u8)
}

/// `throwErrorAt ref msg` at `TermElabM`.
fn throw_error_at_term(
    m: &mut lean_types::monad::TermM<'_>,
    r: &Syntax,
    msg: lean_types::lean::message::MessageData,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    slean_lean::core::rt::monad_env::throw_error_at(m, r, msg)
}

/// `logInfoAt ref msg` at `TermElabM`.
fn log_info_at(
    m: &mut lean_types::monad::TermM<'_>,
    r: &Syntax,
    msg: lean_types::lean::message::MessageData,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    slean_lean::core::rt::log::log_info_at(m, r, msg).map(|()| Obj::boxed(0))
}

/// `throwAbortTerm` at `TermElabM`.
fn throw_abort_term(
    _m: &mut lean_types::monad::TermM<'_>,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    Err(slean_lean::elab::exception::abort_term_exception())
}

/// `Lake.DSL.toExprIO x`: `toExpr <$> x` (`run_io`'s action, run by `evalExpr`).
#[lean_obj::lean_export("Lake.DSL.toExprIO", erased = [0], io, boxed, red_arg(x1, x2, void), red_arg_boxed)]
pub fn to_expr_io(
    inst: lean_types::lean::to_expr::ToExpr<Obj>,
    x: Obj,
) -> Result<lean_types::lean::expr::Expr, lean_types::init::system::io_error::Error> {
    use lean_obj::closure::{Closure, decode_est_out};
    use lean_types::lean::to_expr::ToExprApi;
    let a = decode_est_out(Closure::from_obj(x).into_apply1(Obj::boxed(0)))
        .map_err(lean_types::init::system::io_error::Error::from_obj)?;
    Ok(lean_types::lean::expr::Expr::from_obj(
        Closure::cast_ref(inst.to_expr()).apply1(a),
    ))
}
