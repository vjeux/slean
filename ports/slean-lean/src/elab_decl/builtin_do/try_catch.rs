//! Port of Lean v4.37.0's `src/Lean/Elab/BuiltinDo/TryCatch.lean` (Copyright (c) 2025 Lean FRO
//! LLC, Apache 2.0; author Sebastian Graf): `try … catch … finally`. A `catch` of match
//! alternatives reaches `elabDoTry`'s syntax quotation, so such a `try` is handed to the compiled
//! original before any effect.

use crate::elab_decl::dm::{self, DoElabM, R, name_of, text};
use crate::elab_decl::do_::basic::{
    arg, check_mut_vars_for_shadowing, do_elem_cont_mk_bind_unless_pure, do_elem_cont_mk_pure,
    do_elem_cont_with_dead_code_from_info, elab_do_seq, enter_finally_r, infer_type,
    mk_fresh_result_type_n, mk_lambda_fvars, throw_error, throw_unsupported_syntax,
};
use crate::elab_decl::do_::control::{
    effect_forwarder_lift_r, effect_forwarder_of_cont, effect_forwarder_restore_cont,
};
use crate::elab_decl::do_::pattern_var::is_kind;
use lean_obj::{LArray, LeanLazy, Nat, Value};
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::lean::elab::r#do::basic::{ContextApi, DoElemCont, MonadInfoApi};
use lean_types::lean::elab::r#do::control::{EffectForwarder, EffectForwarderApi};
use lean_types::lean::expr::Expr;
use lean_types::{List, ListApi, Option as LOption, OptionApi};

static K_DO_TRY: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doTry"]));
static K_DO_CATCH: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doCatch"]));
static K_DO_MATCH: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doMatch"]));
static K_MATCH_DISCR: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "matchDiscr"]));
static K_DO_SEQ_INDENT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doSeqIndent"]));
static K_DO_SEQ_ITEM: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doSeqItem"]));
static K_DO_CATCH_MATCH: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doCatchMatch"]));
static K_DO_FINALLY: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doFinally"]));
static K_IDENT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["ident"]));

fn t(s: Syntax) -> TSyntax {
    TSyntax::from_obj(s.into_obj())
}

fn raw<T: Value>(s: &T) -> Syntax {
    Syntax::cast_ref(s.as_obj()).clone()
}

fn matches_null(s: &Syntax, n: usize) -> bool {
    slean_init::core_data::init::prelude::syntax_matches_null(s.clone(), &Nat::small(n))
}

/// `$[: $t]?`: `Ok(None)`, `Ok(Some(t))` or `Err(())` when the node has another shape.
fn opt_type(s: &Syntax) -> Result<Option<Syntax>, ()> {
    if slean_init::core_data::init::meta::defs::syntax_is_none(s) {
        Ok(None)
    } else if matches_null(s, 2) {
        Ok(Some(arg(s, 1)))
    } else {
        Err(())
    }
}

fn c(parts: &[&str], us: Vec<lean_types::lean::level::Level>) -> Expr {
    crate::data::vocab::expr::mk_const(name_of(parts), List::from_vec(us))
}

/// `elabDoCatch lifter body catch_` (private): `tryCatch body handler` for one `catch`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinDo.TryCatch.0.Lean.Elab.Do.elabDoCatch",
    boxed
)]
pub fn elab_do_catch(
    m: &mut DoElabM<'_>,
    lifter: EffectForwarder,
    body: Expr,
    catch_: TSyntax,
) -> R<Expr> {
    let mi = dm::ctx(m).monad_info().clone();
    // `(doCatch| catch $x $[: $eType?]? => $catchSeq)`
    let s = raw(&catch_);
    if !is_kind(&s, &K_DO_CATCH) {
        return throw_unsupported_syntax();
    }
    let Ok(e_type_q) = opt_type(&arg(&s, 2)) else {
        return throw_unsupported_syntax();
    };
    let x = arg(&s, 1);
    let catch_seq = t(arg(&s, 4));
    let ty = match &e_type_q {
        Some(e_type) => t(e_type.clone()),
        None => slean_init::core_data::init::meta::defs::mk_hole(&x, false),
    };
    let binder = crate::elab::term::term_elab_m::mk_explicit_binder(t(x), ty);
    let has_type = e_type_q.is_some();
    let ctx = dm::ctx(m).clone();
    let held = (mi, catch_seq, lifter, body);
    let k = dm::term_fn(
        ctx,
        held,
        1,
        move |m, (mi, catch_seq, lifter, body), args| {
            let x = Expr::from_obj(args[0].clone());
            let eps = infer_type(m, x.clone())?;
            let u_eps = crate::meta::dec_level::exports::get_dec_level(dm::meta(m), eps.clone())?;
            let us = vec![u_eps, mi.u().clone(), mi.v().clone()];
            // First thing we do is try and resolve the instance. This might instantiate `ε` and
            // enables use of dot notation in `catch | .error .. => ..`.
            // `catcher` is `mkApp6 tryCatch… ε m inst β body`, still to be applied to the handler.
            let (head, inst) = if has_type {
                let ty = crate::data::vocab::expr::mk_app2(
                    c(&["MonadExceptOf"], us.clone()),
                    eps.clone(),
                    mi.m().clone(),
                );
                let inst =
                    crate::elab::term::term_elab_m::mk_inst_mvar(dm::term(m), ty, LOption::none())?;
                (c(&["tryCatchThe"], us), inst)
            } else {
                let ty = crate::data::vocab::expr::mk_app2(
                    c(&["MonadExcept"], us.clone()),
                    eps.clone(),
                    mi.m().clone(),
                );
                let inst =
                    crate::elab::term::term_elab_m::mk_inst_mvar(dm::term(m), ty, LOption::none())?;
                (c(&["MonadExcept", "tryCatch"], us), inst)
            };
            let catch_ = effect_forwarder_lift_r(m, lifter.clone(), |m, dec| {
                elab_do_seq(m, catch_seq, dec, true)
            })?;
            let catch_ = mk_lambda_fvars(m, &LArray::new().push(x), catch_)?;
            Ok(crate::data::vocab::expr::mk_app6(
                head,
                eps,
                mi.m().clone(),
                inst,
                lifter.lifted_do_block_result_type().clone(),
                body,
                catch_,
            )
            .into_obj())
        },
    );
    ::lean_obj::retype_result(crate::elab::binders::elab_binder(
        dm::term(m),
        binder,
        k.into_obj(),
    ))
}

/// `elabDoTry`: `try` with `catch` handlers and a `finally` block, the effects of the bodies
/// forwarded through a transformer stack (`tryCatch` and `tryFinally` are not tail-resumptive).
#[lean_obj::builtin_do_elem_elab(
    "Lean.Parser.Term.doTry",
    decl = "Lean.Elab.Do.elabDoTry",
    lean_src = "Lean/Elab/BuiltinDo/TryCatch.lean:45"
)]
#[lean_obj::lean_export("Lean.Elab.Do.elabDoTry", boxed)]
pub fn elab_do_try(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    // `(doTry| try $trySeq:doSeq $[$catches]* $[finally%$finTk? $finSeq?]?)`
    let s = raw(&stx);
    if !is_kind(&s, &K_DO_TRY) {
        return throw_unsupported_syntax();
    }
    let catches: Vec<Syntax> = slean_init::core_data::init::prelude::syntax_get_args(&arg(&s, 2))
        .iter()
        .cloned()
        .collect();
    let fin = arg(&s, 3);
    let fin_seq_q = if slean_init::core_data::init::meta::defs::syntax_is_none(&fin) {
        None
    } else if matches_null(&fin, 1) && is_kind(&arg(&fin, 0), &K_DO_FINALLY) {
        // the `finally` token, then the sequence
        Some((arg(&arg(&fin, 0), 0), t(arg(&arg(&fin, 0), 1))))
    } else {
        return throw_unsupported_syntax();
    };
    let try_seq = t(arg(&s, 1));
    // `catches.filterMap fun | `(doCatch| catch $x:ident $[: $_]? => $_) => some x | _ => none`
    let xs: LArray<TSyntax> = catches
        .iter()
        .filter(|c| {
            is_kind(*c, &K_DO_CATCH)
                && is_kind(&arg(c, 1), &K_IDENT)
                && opt_type(&arg(c, 2)).is_ok()
        })
        .fold(LArray::new(), |a, c| a.push(t(arg(c, 1))));
    check_mut_vars_for_shadowing(m, &xs)?;
    if catches.is_empty() && fin_seq_q.is_none() {
        return throw_error(
            m,
            text("Invalid `try`. There must be a `catch` or `finally`."),
        );
    }
    // We cannot use join points because `tryCatch` and `tryFinally` are never tail-resumptive,
    // so we need to pack up our effects and unpack them after the `try`.
    let mi = dm::ctx(m).monad_info().clone();
    let info =
        crate::elab_decl::do_::infer_control_info::infer_control_info_elem(dm::term(m), stx)?;
    let lifter = effect_forwarder_of_cont(m, &info, dec)?;
    let body = effect_forwarder_lift_r(m, lifter.clone(), |m, dec| {
        elab_do_seq(m, try_seq, dec, true)
    })?;
    let mut body = body;
    for catch_ in catches {
        let catch_ = if is_kind(&catch_, &K_DO_CATCH_MATCH) {
            // `(doCatchMatch| catch $matchAlts)`, then `(doCatch| catch x => match x with $matchAlts)`
            let match_alts = arg(&catch_, 1);
            let q = crate::elab_decl::quote::Q::of_core(dm::core_ctx(m));
            let x = || q.ident("x", name_of(&["x"]), vec![]);
            let mat = q.node(
                K_DO_MATCH.get(),
                vec![
                    q.atom("match"),
                    q.null(vec![]),
                    q.null(vec![]),
                    q.null(vec![]),
                    q.null(vec![q.node(K_MATCH_DISCR.get(), vec![q.null(vec![]), x()])]),
                    q.atom("with"),
                    match_alts,
                ],
            );
            let seq = q.node(
                K_DO_SEQ_INDENT.get(),
                vec![q.null(vec![q.node(K_DO_SEQ_ITEM.get(), vec![mat, q.null(vec![])])])],
            );
            q.node(
                K_DO_CATCH.get(),
                vec![q.atom("catch"), x(), q.null(vec![]), q.atom("=>"), seq],
            )
        } else {
            catch_
        };
        body = elab_do_catch(m, lifter.clone(), body, t(catch_))?;
    }
    let body = match fin_seq_q {
        None => body,
        Some((fin_tk, fin_seq)) => dm::with_ref(m, &fin_tk, |m| -> R<Expr> {
            let beta = mk_fresh_result_type_n(m, name_of(&["β"]))?;
            let beta_id = crate::data::vocab::expr::mvar_id_bang(&beta);
            crate::elab::term::term_elab_m::register_mvar_error_hole_info(
                dm::term(m),
                beta_id,
                raw(&fin_seq),
            )?;
            let pure_cont = do_elem_cont_mk_pure(dm::term(m), beta.clone())?;
            let fin = enter_finally_r(m, &fin_seq, beta.clone(), |m| {
                elab_do_seq(m, fin_seq.clone(), pure_cont, true)
            })?;
            let uv = vec![mi.u().clone(), mi.v().clone()];
            let inst_monad_finally = crate::elab::term::term_elab_m::mk_inst_mvar(
                dm::term(m),
                crate::data::vocab::expr::mk_app(c(&["MonadFinally"], uv.clone()), mi.m().clone()),
                LOption::none(),
            )?;
            let inst_functor = crate::elab::term::term_elab_m::mk_inst_mvar(
                dm::term(m),
                crate::data::vocab::expr::mk_app(c(&["Functor"], uv.clone()), mi.m().clone()),
                LOption::none(),
            )?;
            Ok(crate::data::vocab::expr::mk_app7(
                c(&["tryFinally"], uv),
                mi.m().clone(),
                lifter.lifted_do_block_result_type().clone(),
                beta,
                inst_monad_finally,
                inst_functor,
                body,
                fin,
            ))
        })?,
    };
    // `info` already combines try and catch arms via `ControlInfo.alternative`, so its
    // `noFallthrough` is the right liveness signal for the continuation.
    let rc = effect_forwarder_restore_cont(m, lifter)?;
    let rc = do_elem_cont_with_dead_code_from_info(rc, &info);
    do_elem_cont_mk_bind_unless_pure(m, rc, body)
}
