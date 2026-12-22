//! Port of Lean v4.37.0's `src/Lean/Elab/BuiltinEvalCommand.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on lean-obj's safe API: the `#eval`, `#eval!`, `run_cmd`, `run_elab`
//! and `run_meta` commands, which hand their term to `elabEvalCore` with the module's
//! `mkMessageData`; other commands pass their own `mkMessage` (v4.37).

#![forbid(unsafe_code)]

use crate::core::rt::monad_env::throw_error;
use crate::elab::macro_arg_util::command_quot;
use crate::elab::quot::{arg, is_of_kind, name};
use lean_obj::LString;
use lean_types::init::prelude::{Name, Preresolved, PreresolvedApi, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::monad::CommandM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

fn unsupported<T>() -> R<T> {
    Err(crate::elab::exception::unsupported_syntax_exception())
}

/// `#eval%$tk $term` / `#eval!%$tk $term`: `elabEvalCore bang tk term none mkMessageData`.
fn elab_eval_cmd(m: &mut CommandM<'_>, stx: &Syntax, kind: &str, bang: bool) -> R<()> {
    if !is_of_kind(stx, &name(&["Lean", "Parser", "Command", kind])) {
        return unsupported();
    }
    elab_eval_core(
        m,
        bang,
        &arg(stx, 0),
        arg(stx, 1),
        lean_types::Option::none(),
        &MkMessage::MessageData,
        true,
    )
}

/// `run_cmd`/`run_elab`/`run_meta %$tk $elems`: `elabEvalCore false tk (discard do $elems)
/// mkMessageData` at the monad's `Unit` actions, if the monad is imported.
fn elab_run(m: &mut CommandM<'_>, stx: &Syntax, kind: &str, monad: &[&str], import: &str) -> R<()> {
    use lean_types::lean::elab::command::StateApi as _;
    if !is_of_kind(stx, &name(&["Lean", kind])) {
        return unsupported();
    }
    let (tk, elems) = (arg(stx, 0), arg(stx, 1));
    let env = m.with_state(|s| s.env().clone());
    if !crate::env::environment::contains(env, name(monad), true) {
        let msg = format!("to use this command, include `import {import}`");
        crate::elab::macro_arg_util::imports::throw_error(
            m,
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(&msg)),
        )?;
        unreachable!("throwError returned");
    }
    let q = command_quot(m);
    let discard = q.ident_pre(
        "discard",
        name(&["discard"]),
        vec![Preresolved::decl(
            name(&["Functor", "discard"]),
            lean_types::List::nil(),
        )],
    );
    let do_elems = q.node(
        name(&["Lean", "Parser", "Term", "do"]),
        vec![q.atom("do"), elems],
    );
    let term = q.node(
        name(&["Lean", "Parser", "Term", "app"]),
        vec![discard, q.null(vec![do_elems])],
    );
    let ty = crate::data::vocab::expr::mk_app(
        crate::data::vocab::expr::mk_const(name(monad), lean_types::List::nil()),
        crate::data::vocab::expr::mk_const(name(&["Unit"]), lean_types::List::nil()),
    );
    elab_eval_core(
        m,
        false,
        &tk,
        term,
        lean_types::Option::some(ty),
        &MkMessage::MessageData,
        true,
    )
}

/// Port entries of `BuiltinEvalCommand`.
pub mod entries {
    use super::*;

    /// `elabEval` (a `CommandElab`).
    #[lean_obj::builtin_command_elab(
        "Lean.Parser.Command.eval",
        decl = "Lean.Elab.Command.elabEval",
        lean_src = "Lean/Elab/BuiltinEvalCommand.lean:419",
        range = "419:0-419:29",
        selection = "419:7-419:15"
    )]
    #[lean_obj::lean_export("Lean.Elab.Command.elabEval", boxed)]
    pub fn elab_eval(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
        let _full = crate::elab::info_tree::batch::enter_full_info();
        elab_eval_cmd(m, &stx, "eval", false)
    }

    /// `elabEvalBang` (a `CommandElab`).
    #[lean_obj::builtin_command_elab(
        "Lean.Parser.Command.evalBang",
        decl = "Lean.Elab.Command.elabEvalBang",
        lean_src = "Lean/Elab/BuiltinEvalCommand.lean:270"
    )]
    #[lean_obj::lean_export("Lean.Elab.Command.elabEvalBang", boxed)]
    pub fn elab_eval_bang(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
        let _full = crate::elab::info_tree::batch::enter_full_info();
        elab_eval_cmd(m, &stx, "evalBang", true)
    }

    /// `elabRunCmd` (a `CommandElab`).
    #[lean_obj::builtin_command_elab(
        "Lean.runCmd",
        decl = "Lean.Elab.Command.elabRunCmd",
        lean_src = "Lean/Elab/BuiltinEvalCommand.lean:426",
        range = "426:0-433:31",
        selection = "426:4-426:14"
    )]
    #[lean_obj::lean_export("Lean.Elab.Command.elabRunCmd", boxed)]
    pub fn elab_run_cmd(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
        let _full = crate::elab::info_tree::batch::enter_full_info();
        elab_run(
            m,
            &stx,
            "runCmd",
            &["Lean", "Elab", "Command", "CommandElabM"],
            "Lean.Elab.Command",
        )
    }

    /// `elabRunElab` (a `CommandElab`).
    #[lean_obj::builtin_command_elab(
        "Lean.runElab",
        decl = "Lean.Elab.Command.elabRunElab",
        lean_src = "Lean/Elab/BuiltinEvalCommand.lean:436",
        range = "436:0-443:31",
        selection = "436:4-436:15"
    )]
    #[lean_obj::lean_export("Lean.Elab.Command.elabRunElab", boxed)]
    pub fn elab_run_elab(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
        elab_run(
            m,
            &stx,
            "runElab",
            &["Lean", "Elab", "Term", "TermElabM"],
            "Lean.Elab.Term",
        )
    }

    /// `elabRunMeta` (a `CommandElab`).
    #[lean_obj::builtin_command_elab(
        "Lean.runMeta",
        decl = "Lean.Elab.Command.elabRunMeta",
        lean_src = "Lean/Elab/BuiltinEvalCommand.lean:446",
        range = "446:0-452:31",
        selection = "446:4-446:15"
    )]
    #[lean_obj::lean_export("Lean.Elab.Command.elabRunMeta", boxed)]
    pub fn elab_run_meta(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
        elab_run(
            m,
            &stx,
            "runMeta",
            &["Lean", "Meta", "MetaM"],
            "Lean.Meta.Basic",
        )
    }

    #[allow(dead_code)]
    fn _n(n: Name) -> Name {
        n
    }
}

// ----- `mkToString`, `mkRepr`, `mkToExpr`: `mkDeltaInstProj` at a class and its projection

/// `mkDeltaInstProj inst projFn e ty? tryReduce` (private, partial): `@projFn ty inst e`, unfolding
/// `e`'s type `ty` (`whnfCore`, then `unfoldDefinition?`) until the instance synthesizes; with
/// nothing left to unfold, once `reduce (skipTypes := false)`d when `tryReduce`, else `failure`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinEvalCommand.0.Lean.Elab.Command.mkDeltaInstProj",
    boxed
)]
pub fn mk_delta_inst_proj(
    m: &mut lean_types::monad::MetaM<'_>,
    inst: Name,
    proj_fn: Name,
    e: lean_types::lean::expr::Expr,
    ty: lean_types::Option<lean_types::lean::expr::Expr>,
    try_reduce: bool,
) -> R<lean_types::lean::expr::Expr> {
    let ty = match ty.get() {
        Some(t) => t.clone(),
        None => crate::meta::imports::infer_type(m, e.clone())?,
    };
    let cls = crate::meta::app_builder::mk_app_m(m, &inst, std::slice::from_ref(&ty))?;
    if let crate::meta::basic::LOption::Some(i) =
        crate::meta::synth_instance::try_synth_instance(m, cls, None)?
    {
        return crate::meta::app_builder::mk_app_opt_m(m, &proj_fn, &[Some(ty), Some(i), Some(e)]);
    }
    let ty = crate::meta::whnf::whnf_core(m, ty)?;
    match crate::meta::whnf::unfold_definition_q(m, &ty, false)? {
        Some(ty) => mk_delta_inst_proj(
            m,
            inst,
            proj_fn,
            e,
            lean_types::Option::some(ty),
            try_reduce,
        ),
        None => {
            if !try_reduce {
                // `guard tryReduce`: MetaM's `failure`
                return crate::meta::imports::throw_error_meta(m, crate::m!("failed"));
            }
            // a strategy `#eval` used before #5627 (lean/run/hlistOverload.lean depends on it)
            let ty = crate::meta::reduce::reduce(m, &ty, true, false, true)?;
            mk_delta_inst_proj(m, inst, proj_fn, e, lean_types::Option::some(ty), false)
        }
    }
}

/// `mkDeltaInstProj ``cls ``proj e ty?` (reducing allowed).
fn delta_proj(
    m: &mut lean_types::monad::MetaM<'_>,
    cls: &[&str],
    proj: &[&str],
    e: lean_types::lean::expr::Expr,
    ty: lean_types::Option<lean_types::lean::expr::Expr>,
) -> R<lean_types::lean::expr::Expr> {
    mk_delta_inst_proj(m, name(cls), name(proj), e, ty, true)
}

/// Port entries of the `mkDeltaInstProj` wrappers.
pub mod proj_entries {
    use super::*;

    /// `mkToString e ty?`: `toString e`, unfolding `e`'s type to find a `ToString` instance.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.BuiltinEvalCommand.0.Lean.Elab.Command.mkToString",
        boxed
    )]
    pub fn mk_to_string(
        m: &mut lean_types::monad::MetaM<'_>,
        e: lean_types::lean::expr::Expr,
        ty: lean_types::Option<lean_types::lean::expr::Expr>,
    ) -> R<lean_types::lean::expr::Expr> {
        delta_proj(m, &["ToString"], &["ToString", "toString"], e, ty)
    }

    /// `mkRepr e ty?`: `repr e`, unfolding `e`'s type to find a `Repr` instance.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.BuiltinEvalCommand.0.Lean.Elab.Command.mkRepr",
        boxed
    )]
    pub fn mk_repr(
        m: &mut lean_types::monad::MetaM<'_>,
        e: lean_types::lean::expr::Expr,
        ty: lean_types::Option<lean_types::lean::expr::Expr>,
    ) -> R<lean_types::lean::expr::Expr> {
        delta_proj(m, &["Repr"], &["repr"], e, ty)
    }

    /// `mkToExpr e ty?`: `toExpr e`, unfolding `e`'s type to find a `ToExpr` instance.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.BuiltinEvalCommand.0.Lean.Elab.Command.mkToExpr",
        boxed
    )]
    pub fn mk_to_expr(
        m: &mut lean_types::monad::MetaM<'_>,
        e: lean_types::lean::expr::Expr,
        ty: lean_types::Option<lean_types::lean::expr::Expr>,
    ) -> R<lean_types::lean::expr::Expr> {
        delta_proj(m, &["Lean", "ToExpr"], &["Lean", "ToExpr", "toExpr"], e, ty)
    }
}

// ----- `mkMessageData`

lean_obj::import! {
    /// `saveState` (MetaM).
    fn meta_save_state(m: &mut lean_types::monad::MetaM<'_>) -> Result<lean_obj::Obj, Exception> = "l_Lean_Meta_saveState"(m..4);
    /// `SavedState.restore s` (MetaM).
    fn meta_restore(m: &mut lean_types::monad::MetaM<'_>, s: lean_obj::Obj) -> Result<lean_obj::Obj, Exception> = "l_Lean_Meta_SavedState_restore"(s, m..4);
}

/// Whether `ex` must propagate through `<|>` (an interrupt or a runtime exception).
fn is_uncatchable(ex: &Exception) -> bool {
    crate::env::exception::is_interrupt(ex) || crate::env::core_m::is_runtime(ex.clone())
}

/// `mkMessageData`'s first alternative: `guard eval.pp; mkAppM ``MessageData.ofExpr #[← mkToExpr e]`.
fn message_data_of_expr(
    m: &mut lean_types::monad::MetaM<'_>,
    e: &lean_types::lean::expr::Expr,
) -> R<lean_types::lean::expr::Expr> {
    let opts = crate::env::core_m_ops::checked_options(m.inner().ctx());
    if !crate::data::data::options::get_bool(&opts, &name(&["eval", "pp"]), true) {
        // `guard`'s `failure` in MetaM.
        let msg =
            crate::data::vocab::message_format::string_to_message_data_port(LString::new("failed"));
        return throw_error(m, msg);
    }
    let te = proj_entries::mk_to_expr(m, e.clone(), lean_types::Option::none())?;
    let args = lean_obj::LArray::from_vec(vec![te]);
    crate::meta::app_builder::exports::mk_app_m(m, name(&["Lean", "MessageData", "ofExpr"]), args)
}

/// `mkMessageData e` (private): an expression for `e`'s `MessageData`: `MessageData.ofExpr
/// (toExpr e)` when `eval.pp` is set, else `MessageData.ofFormat` of `mkFormat e`, else the
/// error. Each alternative restores the state the failed one changed (`<|>` in MetaM).
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinEvalCommand.0.Lean.Elab.Command.mkMessageData",
    boxed
)]
pub fn mk_message_data(
    m: &mut lean_types::monad::MetaM<'_>,
    e: lean_types::lean::expr::Expr,
) -> R<lean_types::lean::expr::Expr> {
    let s1 = meta_save_state(m)?;
    match message_data_of_expr(m, &e) {
        Ok(r) => return Ok(r),
        Err(ex) if is_uncatchable(&ex) => return Err(ex),
        Err(_) => {
            meta_restore(m, s1)?;
        }
    }
    let s2 = meta_save_state(m)?;
    match mk_format(m, e.clone()) {
        Ok(f) => {
            let of_format = crate::data::vocab::expr::mk_const(
                name(&["Lean", "MessageData", "ofFormat"]),
                lean_types::List::nil(),
            );
            return Ok(crate::data::vocab::expr::mk_app(of_format, f));
        }
        Err(ex) if is_uncatchable(&ex) => return Err(ex),
        Err(_) => {
            meta_restore(m, s2)?;
        }
    }
    let ty = crate::meta::infer_type::exports::infer_type_imp(m, e)?;
    let msg = lean_types::lean::message::MessageData::compose(
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "Could not synthesize a `ToExpr`, `Repr`, or `ToString` instance for type",
        )),
        crate::data::vocab::message_format::indent_expr_port(ty),
    );
    throw_error(m, msg)
}

// ----- `mkFormat`

lean_obj::import! {
    /// `applyDerivingHandlers className typeNames setExpected?` as a `CommandElabM` action.
    pap fn apply_deriving_handlers_pap(cls: Name, names: lean_obj::LArray<Name>, set_expected: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Elab_applyDerivingHandlers___boxed" / 6;
    /// `liftCommandElabM cmd throwOnError` (CoreM).
    fn lift_command_elab_m(m: &mut lean_types::monad::CoreM<'_>, cmd: lean_obj::Obj, throw_on_error: u8) -> Result<lean_obj::Obj, Exception> =
        "l_Lean_liftCommandElabM___redArg"(cmd, throw_on_error, m..2);
    /// `resetSynthInstanceCache` (MetaM).
    fn reset_synth_instance_cache(m: &mut lean_types::monad::MetaM<'_>) -> Result<lean_obj::Obj, Exception> =
        "l_Lean_Meta_resetSynthInstanceCache"(m..4);
}

/// An `m!` literal chunk.
fn msg_text(s: &str) -> lean_types::lean::message::MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
}

/// `trace[Elab.eval] msg`.
fn trace_eval(
    m: &mut lean_types::monad::MetaM<'_>,
    msg: impl FnOnce() -> lean_types::lean::message::MessageData,
) -> R<()> {
    use crate::core::rt::trace::TraceM;
    let cls = name(&["Elab", "eval"]);
    if crate::core::rt::trace::is_tracing_enabled_for(m.trace_core(), &cls) {
        crate::core::rt::trace::add_trace(m, &cls, msg())?;
    }
    Ok(())
}

/// `mkFormat`'s second alternative: `mkAppM ``Std.Format.text #[← mkToString e]`.
fn format_text_of_to_string(
    m: &mut lean_types::monad::MetaM<'_>,
    e: &lean_types::lean::expr::Expr,
) -> R<lean_types::lean::expr::Expr> {
    let s = proj_entries::mk_to_string(m, e.clone(), lean_types::Option::none())?;
    let args = lean_obj::LArray::from_vec(vec![s]);
    crate::meta::app_builder::exports::mk_app_m(m, name(&["Std", "Format", "text"]), args)
}

/// The derive-and-retry step: `trace[Elab.eval] …; liftCommandElabM do applyDerivingHandlers
/// ``Repr #[name]; resetSynthInstanceCache; mkRepr e`.
fn derive_repr_and_retry(
    m: &mut lean_types::monad::MetaM<'_>,
    type_name: &Name,
    e: &lean_types::lean::expr::Expr,
) -> R<lean_types::lean::expr::Expr> {
    trace_eval(m, || {
        let parts = [
            msg_text("Attempting to derive a `Repr` instance for `"),
            crate::data::vocab::message_format::of_const_name_port(type_name.clone(), false),
            msg_text("`"),
        ];
        parts
            .into_iter()
            .reduce(lean_types::lean::message::MessageData::compose)
            .unwrap()
    })?;
    let names = lean_obj::LArray::from_vec(vec![type_name.clone()]);
    let cmd = lean_obj::Value::into_obj(apply_deriving_handlers_pap(
        name(&["Repr"]),
        names,
        lean_obj::Obj::boxed(0),
    ));
    lift_command_elab_m(m.inner_mut(), cmd, 1)?;
    reset_synth_instance_cache(m)?;
    proj_entries::mk_repr(m, e.clone(), lean_types::Option::none())
}

/// `mkFormat e` (private): an expression for `e`'s `Format`: `repr e`, else `Format.text
/// (toString e)` (each restoring the state a failed one changed), else, when
/// `eval.derive.repr` is set and `e`'s type is headed by a constant, `repr e` after deriving a
/// `Repr` instance for it, else the error.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinEvalCommand.0.Lean.Elab.Command.mkFormat",
    boxed
)]
pub fn mk_format(
    m: &mut lean_types::monad::MetaM<'_>,
    e: lean_types::lean::expr::Expr,
) -> R<lean_types::lean::expr::Expr> {
    let s1 = meta_save_state(m)?;
    match proj_entries::mk_repr(m, e.clone(), lean_types::Option::none()) {
        Ok(r) => return Ok(r),
        Err(ex) if is_uncatchable(&ex) => return Err(ex),
        Err(_) => {
            meta_restore(m, s1)?;
        }
    }
    let s2 = meta_save_state(m)?;
    match format_text_of_to_string(m, &e) {
        Ok(r) => return Ok(r),
        Err(ex) if is_uncatchable(&ex) => return Err(ex),
        Err(_) => {
            meta_restore(m, s2)?;
        }
    }
    let opts = crate::env::core_m_ops::checked_options(m.inner().ctx());
    if crate::data::data::options::get_bool(&opts, &name(&["eval", "derive", "repr"]), true) {
        let ty = crate::meta::infer_type::exports::infer_type_imp(m, e.clone())?;
        let ty = crate::meta::whnf::exports::whnf_imp(m, ty)?;
        let f = crate::data::vocab::expr::get_app_fn(&ty);
        // `.const name _` (`Expr` constructor 4).
        let head = lean_obj::Value::as_obj(&f)
            .ctor()
            .filter(|c| c.tag() == 4)
            .map(|c| <Name as lean_obj::Value>::from_obj(c.field(0).clone()));
        if let Some(type_name) = head {
            match derive_repr_and_retry(m, &type_name, &e) {
                Ok(r) => return Ok(r),
                Err(ex) if is_uncatchable(&ex) => return Err(ex),
                Err(ex) => {
                    trace_eval(m, || {
                        lean_types::lean::message::MessageData::compose(
                            msg_text("Failed to use derived `Repr` instance. Exception: "),
                            crate::env::exception::to_message_data(ex),
                        )
                    })?;
                }
            }
        }
    }
    let ty = crate::meta::infer_type::exports::infer_type_imp(m, e)?;
    let msg = lean_types::lean::message::MessageData::compose(
        msg_text("could not synthesize a `Repr` or `ToString` instance for type"),
        crate::data::vocab::message_format::indent_expr_port(ty),
    );
    throw_error(m, msg)
}

// ----- `elabTermForEval`

/// `elabTermForEval.mkFreshMonadApp n` (private): `n` applied to a fresh metavariable for its
/// first explicit argument (`n` with fresh universe levels).
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinEvalCommand.0.Lean.Elab.Command.elabTermForEval.mkFreshMonadApp",
    boxed
)]
pub fn mk_fresh_monad_app(
    m: &mut lean_types::monad::MetaM<'_>,
    n: Name,
) -> R<lean_types::lean::expr::Expr> {
    let c = crate::meta::meta_basic::exports::mk_const_with_fresh_mvar_levels(m, n)?;
    let ty = crate::meta::infer_type::exports::infer_type_imp(m, c.clone())?;
    let r = crate::meta::meta_telescope::exports::forall_meta_bounded_telescope(
        m,
        ty,
        lean_obj::Nat::from_u64(1),
        lean_types::lean::metavar_context::MetavarKind::from_repr(0),
    )?;
    let args = r.fst().clone();
    Ok(crate::data::vocab::expr::mk_app_n(c, &args))
}

/// One hint of `synthesizeWithHinting`: `if ← isDefEq ty (← mkFreshMonadApp n) then
/// synthesizeSyntheticMVarsNoPostponing; return`. `Ok(true)` when it returned.
fn try_monad_hint(
    m: &mut lean_types::monad::TermM<'_>,
    ty: &lean_types::lean::expr::Expr,
    n: Name,
) -> R<bool> {
    let app = mk_fresh_monad_app(m.inner_mut(), n)?;
    if crate::meta::basic_misc::exports::is_def_eq(m.inner_mut(), ty.clone(), app)? {
        crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(m, false)?;
        return Ok(true);
    }
    Ok(false)
}

/// `elabTermForEval.synthesizeWithHinting ty` (private): synthesize the pending metavariables,
/// hinting on failure that `ty` is a `CommandElabM`, `TermElabM` or `IO` application (each try
/// from the state before the failure); none working, the original error, from the state it left.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinEvalCommand.0.Lean.Elab.Command.elabTermForEval.synthesizeWithHinting",
    boxed
)]
pub fn synthesize_with_hinting(
    m: &mut lean_types::monad::TermM<'_>,
    ty: lean_types::lean::expr::Expr,
) -> R<()> {
    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_using_default(m)?;
    let s = crate::elab::term::term_elab_m::save_state(m)?;
    let ex = match crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(m, false)
    {
        Ok(_) => return Ok(()),
        Err(ex) if is_uncatchable(&ex) => return Err(ex),
        Err(ex) => ex,
    };
    let ex_s = crate::elab::term::term_elab_m::save_state(m)?;
    let hints = [
        name(&["Lean", "Elab", "Command", "CommandElabM"]),
        name(&["Lean", "Elab", "Term", "TermElabM"]),
        name(&["IO"]),
    ];
    for n in hints {
        crate::elab::term::term_elab_m::saved_state_restore(m, s.clone(), true)?;
        match try_monad_hint(m, &ty, n) {
            Ok(true) => return Ok(()),
            Ok(false) => {}
            Err(e) if is_uncatchable(&e) => return Err(e),
            Err(_) => {}
        }
    }
    crate::elab::term::term_elab_m::saved_state_restore(m, ex_s, true)?;
    Err(ex)
}

/// `instantiateMVars e` in TermElabM.
fn term_instantiate_m_vars(
    m: &mut lean_types::monad::TermM<'_>,
    e: lean_types::lean::expr::Expr,
) -> R<lean_types::lean::expr::Expr> {
    Ok(crate::meta::basic::MetaOps::instantiate_mvars(
        m.inner_mut(),
        e,
    ))
}

/// `elabTermForEval term expectedType?` (private): the term elaborated (against
/// `expectedType?` or a fresh type), its metavariables synthesized with monad hints and
/// instantiated, a proposition turned into its `decide`; proofs, types and unassigned
/// metavariables are errors.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinEvalCommand.0.Lean.Elab.Command.elabTermForEval",
    boxed
)]
pub fn elab_term_for_eval(
    m: &mut lean_types::monad::TermM<'_>,
    term: Syntax,
    expected_type: lean_types::Option<lean_types::lean::expr::Expr>,
) -> R<lean_types::lean::expr::Expr> {
    let ty = match expected_type.get() {
        Some(t) => t.clone(),
        None => crate::meta::meta_basic::exports::mk_fresh_type_mvar(
            m.inner_mut(),
            lean_types::lean::metavar_context::MetavarKind::from_repr(0),
            Name::anonymous(),
        )?,
    };
    let e = crate::elab::term::term_elab_m::elab_term_ensuring_type(
        m,
        term,
        lean_types::Option::some(ty.clone()),
        true,
        true,
        lean_types::Option::none(),
    )?;
    synthesize_with_hinting(m, ty)?;
    let e = term_instantiate_m_vars(m, e)?;
    let mvars = crate::meta::collect_mvars::exports::get_mvars(m.inner_mut(), e.clone())?;
    if crate::elab::term::term_elab_m::log_unassigned_using_error_infos(
        m,
        &mvars,
        lean_types::Option::none(),
    )? {
        return term_throw_abort(m);
    }
    if crate::meta::infer_type::exports::is_proof(m.inner_mut(), e.clone())? {
        return throw_error(
            m,
            msg_text("Cannot evaluate, proofs are not computationally relevant"),
        );
    }
    let e = if crate::meta::infer_type::exports::is_prop(m.inner_mut(), e.clone())? {
        crate::meta::app_builder::exports::mk_decide(m.inner_mut(), e)?
    } else {
        e
    };
    if crate::meta::infer_type::exports::is_type(m.inner_mut(), e.clone())? {
        return throw_error(
            m,
            msg_text("Cannot evaluate, types are not computationally relevant"),
        );
    }
    let cls = name(&["Elab", "eval"]);
    let enabled = {
        use crate::core::rt::trace::TraceM;
        crate::core::rt::trace::is_tracing_enabled_for(m.inner_mut().trace_core(), &cls)
    };
    if enabled {
        let msg = lean_types::lean::message::MessageData::compose(
            msg_text("elaborated term:"),
            crate::data::vocab::message_format::indent_expr_port(e.clone()),
        );
        term_add_trace(m, cls, msg)?;
    }
    Ok(e)
}

// ----- `addAndCompileExprForEval`

lean_obj::import! {
    /// `collectAxioms c` (generic: `[Monad m] [MonadEnv m]`).
    fn collect_axioms_generic(inst_monad: lean_obj::Obj, inst_env: lean_obj::Obj, c: Name) -> lean_obj::Obj = "l_Lean_collectAxioms"(_, inst_monad, inst_env, c);
}

/// `panic msg` in TermElabM: the panic message, then `()` (`TermElabM Unit`'s default).
fn term_panic(_m: &mut lean_types::monad::TermM<'_>, msg: LString) -> R<()> {
    let inst = <lean_types::init::prelude::Inhabited<lean_obj::Obj> as lean_obj::Value>::from_obj(
        lean_obj::Obj::boxed(0),
    );
    let _: lean_obj::Obj = lean_types::externs::init::prelude::panic_core(&inst, msg);
    Ok(())
}

/// `collectAxioms n` in TermElabM: the generic action run at its `CoreM` layer (it reads only
/// the environment).
fn term_collect_axioms(m: &mut lean_types::monad::TermM<'_>, n: Name) -> R<lean_obj::LArray<Name>> {
    use lean_obj::Value as _;
    let act = collect_axioms_generic(
        crate::lean_globals::lean::core_m::INST_MONAD_CORE_M
            .get()
            .clone()
            .into_obj(),
        crate::lean_globals::lean::core_m::INST_MONAD_ENV_CORE_M
            .get()
            .clone()
            .into_obj(),
        n,
    );
    let r = lean_obj::closure::Closure::cast_ref(&act)
        .call(m.inner_mut().inner_mut(), vec![])
        .map_err(Exception::from_obj)?;
    Ok(lean_obj::LArray::from_obj(r))
}

/// `def $(mkIdent (`_root_ ++ declName)) := $value` as `Parser.Command.definition` syntax (the
/// quotation's nodes, with the reference's source information).
fn eval_definition_syntax(
    info: &lean_types::init::prelude::SourceInfo,
    decl_name: &Name,
    value: Syntax,
) -> Syntax {
    use lean_types::init::prelude::SourceInfo;
    let node = |k: &[&str], args: Vec<Syntax>| {
        Syntax::node(info.clone(), name(k), lean_obj::LArray::from_vec(args))
    };
    let null = node(&["null"], vec![]);
    let id = slean_init::core_data::init::meta::defs::mk_ident(
        slean_init::core_data::init::prelude::name_append(name(&["_root_"]), decl_name.clone()),
    );
    let id = <Syntax as lean_obj::Value>::from_obj(lean_obj::Value::into_obj(id));
    let decl_id = Syntax::node(
        SourceInfo::none(),
        name(&["Lean", "Parser", "Command", "declId"]),
        lean_obj::LArray::from_vec(vec![
            id,
            Syntax::node(
                SourceInfo::none(),
                name(&["null"]),
                lean_obj::LArray::from_vec(vec![]),
            ),
        ]),
    );
    let sig = node(
        &["Lean", "Parser", "Command", "optDeclSig"],
        vec![null.clone(), null.clone()],
    );
    let suffix = node(
        &["Lean", "Parser", "Termination", "suffix"],
        vec![null.clone(), null.clone()],
    );
    let val = node(
        &["Lean", "Parser", "Command", "declValSimple"],
        vec![
            Syntax::atom(info.clone(), LString::new(":=")),
            value,
            suffix,
            null.clone(),
        ],
    );
    node(
        &["Lean", "Parser", "Command", "definition"],
        vec![
            Syntax::atom(info.clone(), LString::new("def")),
            decl_id,
            sig,
            val,
            null,
        ],
    )
}

/// `addAndCompileExprForEval declName value allowSorry` (private): `value` elaborated as the
/// private, unsafe, meta definition `declName` (through `elabMutualDef`, so `let rec` works),
/// compiled with the permissive meta-phase checks; a value depending on `sorryAx` is refused
/// unless `allowSorry`. Returns the private name.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinEvalCommand.0.Lean.Elab.Command.addAndCompileExprForEval",
    boxed
)]
pub fn add_and_compile_expr_for_eval(
    m: &mut lean_types::monad::TermM<'_>,
    decl_name: Name,
    value: lean_types::lean::expr::Expr,
    allow_sorry: bool,
) -> R<Name> {
    use lean_types::lean::elab::decl_modifiers::{ComputeKind, Modifiers, RecKind, Visibility};
    let value = crate::elab::term::term_elab_m::expr_to_syntax(m, value)?;
    let r = {
        use lean_types::lean::core_m::ContextApi as _;
        m.inner().inner().ctx().r#ref().clone()
    };
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&r, false);
    let stx = eval_definition_syntax(
        &info,
        &decl_name,
        <Syntax as lean_obj::Value>::from_obj(lean_obj::Value::into_obj(value)),
    );
    let modifiers = Modifiers::mk(
        <lean_types::init::prelude::TSyntax as lean_obj::Value>::from_obj(lean_obj::Obj::boxed(0)),
        lean_types::Option::none(),
        Visibility::Private,
        false,
        ComputeKind::Meta,
        RecKind::Default,
        true,
        lean_obj::LArray::from_vec(vec![]),
    );
    let view = crate::elab::def_view::mk_def_view_of_def(modifiers, stx);
    let env = m.inner().inner().with_state(|st| st.env().clone());
    let priv_name = crate::core::modifiers::mk_private_name(&env, decl_name);
    let scope = lean_types::lean::elab::command::scope::Scope::mk(
        LString::new(""),
        crate::lean_globals::lean::data::options::EMPTY
            .get()
            .clone(),
        Name::anonymous(),
        lean_types::List::nil(),
        lean_types::List::nil(),
        lean_obj::LArray::from_vec(vec![]),
        lean_obj::LArray::from_vec(vec![]),
        lean_types::List::nil(),
        lean_types::List::nil(),
        false,
        false,
        false,
        lean_types::List::nil(),
    );
    let views = lean_obj::LArray::from_vec(vec![view]);
    crate::elab::port_util::with_options_t(
        m,
        |opts| {
            if crate::data::data::options::get_bool(&opts, &name(&["Elab", "inServer"]), false) {
                crate::data::data::options::set_bool(opts, name(&["compiler", "checkMeta"]), false)
            } else {
                crate::data::data::options::set_bool(
                    opts,
                    name(&["compiler", "relaxedMetaCheck"]),
                    true,
                )
            }
        },
        |m| {
            crate::elab::port_util::with_options_t(
                m,
                |opts| {
                    crate::data::data::options::set_bool(
                        opts,
                        name(&["compiler", "postponeCompile"]),
                        false,
                    )
                },
                |m| {
                    crate::elab::mutual_def::term_elab_mutual_def(
                        m,
                        lean_obj::LArray::from_vec(vec![]),
                        scope,
                        views,
                    )
                },
            )
        },
    )?;
    let env = m.inner().inner().with_state(|st| st.env().clone());
    if !crate::env::environment::contains(env, priv_name.clone(), true) {
        let msg = slean_init::system::init::util::mk_panic_message_with_decl(
            &LString::new("Lean.Elab.BuiltinEvalCommand"),
            &LString::new(
                "_private.Lean.Elab.BuiltinEvalCommand.0.Lean.Elab.Command.addAndCompileExprForEval",
            ),
            lean_obj::Nat::from_u64(106),
            lean_obj::Nat::from_u64(2),
            &LString::new(
                "assertion violation: ( __do_lift._@.Lean.Elab.BuiltinEvalCommand.4170699708._hygCtx._hyg.197.0 ).contains declName\n  ",
            ),
        );
        term_panic(m, msg)?;
    }
    if !allow_sorry {
        let axioms = term_collect_axioms(m, priv_name.clone())?;
        let sorry = name(&["sorryAx"]);
        if axioms
            .iter()
            .any(|a| lean_types::externs::init::prelude::name_beq(a, &sorry))
        {
            return throw_error(
                m,
                msg_text(
                    "Aborting evaluation since the expression depends on the 'sorry' axiom, which can lead to runtime instability and crashes.\n\nTo attempt to evaluate anyway despite the risks, use the '#eval!' command.",
                ),
            );
        }
    }
    Ok(priv_name)
}

// ----- `elabEvalCoreUnsafe`: the whole pipeline (`mkAct`, `mkMAct?`, the evaluated actions) in
// Rust, no compiled lambda of this module.

/// `mkMessage` (v4.37): how `elabEvalCore` renders a value as an expression of type
/// `MessageData`: this module's `mkMessageData`, which `#eval`, `#eval!`, `run_cmd`, `run_elab`
/// and `run_meta` pass, or the Lean function `Expr → MetaM Expr` another caller passes.
#[derive(Clone)]
enum MkMessage {
    MessageData,
    Lean(lean_obj::Obj),
}

impl MkMessage {
    /// The function as a closure's captured value: `box(0)` for `mkMessageData`, else the Lean
    /// function (never a scalar).
    fn to_obj(&self) -> lean_obj::Obj {
        match self {
            MkMessage::MessageData => lean_obj::Obj::boxed(0),
            MkMessage::Lean(f) => f.clone(),
        }
    }

    /// [`MkMessage::to_obj`]'s inverse.
    fn of_obj(o: &lean_obj::Obj) -> Self {
        if o.unbox().is_some() {
            MkMessage::MessageData
        } else {
            MkMessage::Lean(o.clone())
        }
    }

    /// `mkCheckedMessage x`: `mkMessage x`, whose type must be `MessageData`, else
    /// `Term.throwTypeMismatchError none MessageData msgType msg`.
    fn checked(
        &self,
        m: &mut lean_types::monad::MetaM<'_>,
        x: lean_types::lean::expr::Expr,
    ) -> R<lean_types::lean::expr::Expr> {
        use crate::meta::basic::MetaOps as _;
        use lean_obj::Value as _;
        let msg = match self {
            MkMessage::MessageData => mk_message_data(m, x)?,
            MkMessage::Lean(f) => lean_obj::closure::Closure::cast_ref(f)
                .call(m, vec![x.into_obj()])
                .map(lean_types::lean::expr::Expr::from_obj)
                .map_err(Exception::from_obj)?,
        };
        let expected = crate::data::vocab::expr::mk_const(
            name(&["Lean", "MessageData"]),
            lean_types::List::nil(),
        );
        let msg_type = m.infer_type(msg.clone())?;
        if !m.is_def_eq(msg_type.clone(), expected.clone())? {
            crate::elab::term::term_elab_m::throw_type_mismatch_error(
                m,
                &lean_types::Option::none(),
                expected,
                msg_type,
                msg,
                lean_types::Option::none(),
                &lean_types::Option::none(),
            )?;
            unreachable!("throwTypeMismatchError returned");
        }
        Ok(msg)
    }
}

/// How `mkAct`'s value becomes a message: `MessageData` itself (`mkCheckedMessage`), or a
/// `Format` (`mkFormat`) then `MessageData.ofFormat` when `MessageData.ofFormat` is not in scope.
#[derive(Clone, Copy, PartialEq, Eq)]
enum EvalRepr {
    MessageData,
    Format,
}

impl EvalRepr {
    /// `mkT e`.
    fn mk_t(
        self,
        m: &mut lean_types::monad::MetaM<'_>,
        mk: &MkMessage,
        e: lean_types::lean::expr::Expr,
    ) -> R<lean_types::lean::expr::Expr> {
        match self {
            EvalRepr::MessageData => mk.checked(m, e),
            EvalRepr::Format => mk_format(m, e),
        }
    }

    /// `toMessageData v`: `id`, or `MessageData.ofFormat`.
    fn to_message_data(self, v: lean_obj::Obj) -> lean_obj::Obj {
        match self {
            EvalRepr::MessageData => v,
            EvalRepr::Format => crate::data::vocab::message::message_of_format(
                <lean_types::init::data::format::basic::Format as lean_obj::Value>::from_obj(v),
            )
            .into_obj(),
        }
    }
}

/// The monads `mkMAct?` tries, in this order.
#[derive(Clone, Copy, PartialEq, Eq)]
enum EvalMonad {
    Command,
    Term,
    Meta,
    Core,
    Io,
}

const EVAL_MONADS: [EvalMonad; 5] = [
    EvalMonad::Command,
    EvalMonad::Term,
    EvalMonad::Meta,
    EvalMonad::Core,
    EvalMonad::Io,
];

impl EvalMonad {
    fn name(self) -> Name {
        match self {
            EvalMonad::Command => name(&["Lean", "Elab", "Command", "CommandElabM"]),
            EvalMonad::Term => name(&["Lean", "Elab", "Term", "TermElabM"]),
            EvalMonad::Meta => name(&["Lean", "Meta", "MetaM"]),
            EvalMonad::Core => name(&["Lean", "Core", "CoreM"]),
            EvalMonad::Io => name(&["IO"]),
        }
    }

    fn of_tag(t: usize) -> Self {
        EVAL_MONADS[t]
    }
}

/// `MessageData.ofFormat ""`: a `Unit` action's message (`pure ""`).
fn empty_eval_message() -> lean_obj::Obj {
    crate::data::vocab::message::message_of_format(
        lean_types::init::data::format::basic::Format::text(LString::new("")),
    )
    .into_obj()
}

/// `MonadEvalT.monadEval mf` in `CommandElabM`, with this stage's instances: `mf` (an action of
/// `mc` that `evalConst` produced) run in `CommandElabM` itself, through `liftTermElabM` for
/// `TermElabM`, and lifted into `TermElabM` first for `MetaM`, `CoreM` and `IO` (an `IO.Error`
/// becoming an error at the reference, as `liftIO` does).
fn run_evaluated(m: &mut CommandM<'_>, mc: EvalMonad, mf: &lean_obj::Obj) -> R<lean_obj::Obj> {
    use lean_obj::Value as _;
    use lean_obj::closure::Closure;
    match mc {
        EvalMonad::Command => Closure::cast_ref(mf)
            .call(m, vec![])
            .map_err(Exception::from_obj),
        EvalMonad::Term => crate::elab::command::lift_term_elab_m(m, mf.clone()),
        EvalMonad::Meta | EvalMonad::Core | EvalMonad::Io => {
            let lifted = Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
                vec![mf.clone(), lean_obj::Obj::boxed(mc as usize)],
                0,
                |tm, caps, _args| {
                    let mf = Closure::cast_ref(&caps[0]);
                    match EvalMonad::of_tag(caps[1].unbox().unwrap_or(0)) {
                        EvalMonad::Meta => mf.call(tm.inner_mut(), vec![]),
                        EvalMonad::Core => mf.call(tm.inner_mut().inner_mut(), vec![]),
                        _ => mf.call(&mut lean_obj::monad::Io::new(), vec![]).map_err(|e| {
                            use lean_types::lean::core_m::ContextApi as _;
                            let r = tm.inner().inner().ctx().r#ref().clone();
                            let e = <lean_types::init::system::io_error::Error as lean_obj::Value>::from_obj(e);
                            let s = slean_init::system::init::system::io_error::to_string(e);
                            let msg = crate::data::vocab::message::message_of_format(
                                lean_types::init::data::format::basic::Format::text(s),
                            );
                            Exception::error(r, msg).into_obj()
                        }),
                    }
                },
            );
            crate::elab::command::lift_term_elab_m(m, lean_obj::Value::into_obj(lifted))
        }
    }
}

/// An `EvalAction`'s `eval` for `mf`: the value as a message
/// (`toMessageData <$> MonadEvalT.monadEval mf`), or `""` for a `Unit` action
/// (`do MonadEvalT.monadEval mf; pure ""`, `repr` absent).
fn eval_monadic(mc: EvalMonad, repr: Option<EvalRepr>, mf: lean_obj::Obj) -> lean_obj::Obj {
    use lean_obj::Value as _;
    let repr_tag = match repr {
        None => 0,
        Some(EvalRepr::MessageData) => 1,
        Some(EvalRepr::Format) => 2,
    };
    lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::CommandFamily>(
        vec![
            mf,
            lean_obj::Obj::boxed(mc as usize),
            lean_obj::Obj::boxed(repr_tag),
        ],
        0,
        |m, caps, _args| {
            let mc = EvalMonad::of_tag(caps[1].unbox().unwrap_or(0));
            let v = run_evaluated(m, mc, &caps[0]).map_err(|e| e.into_obj())?;
            Ok(match caps[2].unbox() {
                Some(1) => EvalRepr::MessageData.to_message_data(v),
                Some(2) => EvalRepr::Format.to_message_data(v),
                _ => empty_eval_message(),
            })
        },
    )
    .into_obj()
}

/// An `EvalAction`'s `eval` for a pure value: `pure r`.
fn eval_pure(r: lean_obj::Obj) -> lean_obj::Obj {
    use lean_obj::Value as _;
    lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::CommandFamily>(
        vec![r],
        0,
        |_m, caps, _args| Ok(caps[0].clone()),
    )
    .into_obj()
}

/// `{ eval, printVal }` (`EvalAction`, private).
fn eval_action(
    eval: lean_obj::Obj,
    print_val: Option<lean_types::lean::expr::Expr>,
) -> lean_obj::Obj {
    let pv = match print_val {
        Some(t) => lean_types::Option::some(t).into_obj(),
        None => lean_types::Option::<lean_types::lean::expr::Expr>::none().into_obj(),
    };
    lean_obj::Obj::new_ctor(0, [eval, pv], 0).finish()
}

/// `!Elab.inServer.get (← getOptions)`: `evalConst`'s `checkMeta`.
fn eval_check_meta(m: &mut lean_types::monad::TermM<'_>) -> bool {
    let opts = crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
    !crate::data::data::options::option_get_bool(opts, name(&["Elab", "inServer"]), false)
}

/// `evalConst α declName checkMeta` in TermElabM: a silent abort for a declaration whose
/// compilation failed, an evaluation error thrown as its message.
fn term_eval_const(
    m: &mut lean_types::monad::TermM<'_>,
    decl: &Name,
    check_meta: bool,
) -> R<lean_obj::Obj> {
    use lean_types::init::prelude::ExceptView;
    let env = m.inner().inner().with_state(|st| st.env().clone());
    if crate::compiler_ir::compiler::ir::compiler_m::has_compile_error(env.clone(), decl.clone()) {
        return Err(Exception::internal(
            crate::lean_globals::lean::elab::exception::ABORT_COMMAND_EXCEPTION_ID
                .get()
                .clone(),
            crate::lean_globals::lean::data::kv_map::EMPTY.get().clone(),
        ));
    }
    let opts = crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
    let r = crate::env::environment::eval_const(&env, &opts, decl, check_meta);
    match r.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => {
            let msg = crate::data::vocab::message_format::string_to_message_data_port(a0.clone());
            throw_error(m, msg)
        }
        _ => unreachable!("an Except"),
    }
}

/// `observing? x` in TermElabM: `none` (the state put back, its info trees kept) when `x` throws
/// a catchable exception.
fn term_observing<A>(
    m: &mut lean_types::monad::TermM<'_>,
    x: impl FnOnce(&mut lean_types::monad::TermM<'_>) -> R<A>,
) -> R<Option<A>> {
    let s = crate::elab::term::term_elab_m::save_state(m)?;
    match x(m) {
        Ok(a) => Ok(Some(a)),
        Err(ex) if is_uncatchable(&ex) => Err(ex),
        Err(_) => {
            crate::elab::term::term_elab_m::saved_state_restore(m, s, false)?;
            Ok(None)
        }
    }
}

/// `withLocalDeclD `x ty fun x => k x` at the `MetaM` layer.
fn with_local_x<T>(
    m: &mut lean_types::monad::MetaM<'_>,
    ty: lean_types::lean::expr::Expr,
    k: impl FnOnce(&mut lean_types::monad::MetaM<'_>, lean_types::lean::expr::Expr) -> R<T>,
) -> R<T> {
    crate::meta::scoped::with_local_decl_imp(
        m,
        name(&["x"]),
        lean_types::lean::expr::BinderInfo::Default,
        ty,
        0,
        k,
    )
}

/// `mkMAct? mc m e`: `MonadEvalT.monadEval e` elaborated for the monad `mc` (none when that
/// fails), compiled (a `Unit` action when `silenceUnit`, or mapped by `mkT` to a message
/// representation) and evaluated.
fn mk_m_act(
    m: &mut lean_types::monad::TermM<'_>,
    mc: EvalMonad,
    repr: EvalRepr,
    mk: &MkMessage,
    silence_unit: bool,
    decl_name: &Name,
    bang: bool,
    e: &lean_types::lean::expr::Expr,
) -> R<Option<lean_obj::Obj>> {
    use lean_types::lean::expr::Expr;
    let args = vec![
        lean_types::Option::<Expr>::none(),
        lean_types::Option::some(crate::data::vocab::expr::mk_const(
            mc.name(),
            lean_types::List::nil(),
        )),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::some(e.clone()),
    ];
    let Some(e2) = term_observing(m, |m| {
        crate::meta::app_builder::exports::mk_app_opt_m(
            m.inner_mut(),
            name(&["MonadEvalT", "monadEval"]),
            lean_obj::LArray::from_vec(args),
        )
    })?
    else {
        return Ok(None);
    };
    let e_type =
        crate::data::vocab::expr::app_arg_bang(&crate::data::vocab::expr::app_fn_bang(&e2));
    let unit = crate::data::vocab::expr::mk_const(name(&["Unit"]), lean_types::List::nil());
    // `pure silenceUnit <&&> isDefEq eType Unit`: no unification when `silenceUnit` is unset.
    if silence_unit && crate::meta::basic::MetaOps::is_def_eq(m.inner_mut(), e_type.clone(), unit)?
    {
        let decl = add_and_compile_expr_for_eval(m, decl_name.clone(), e2, bang)?;
        let check_meta = eval_check_meta(m);
        let mf = term_eval_const(m, &decl, check_meta)?;
        return Ok(Some(eval_action(eval_monadic(mc, None, mf), None)));
    }
    let rf = with_local_x(m.inner_mut(), e_type.clone(), |mm, x| {
        let r = repr.mk_t(mm, mk, x.clone())?;
        crate::meta::binding::exports::mk_lambda_fvars(
            mm,
            &lean_obj::LArray::from_vec(vec![x]),
            r,
            false,
            true,
            false,
            true,
            lean_types::lean::expr::BinderInfo::from_repr(1),
        )
    })?;
    let r = crate::meta::app_builder::exports::mk_app_m(
        m.inner_mut(),
        name(&["Functor", "map"]),
        lean_obj::LArray::from_vec(vec![rf, e2]),
    )?;
    let decl = add_and_compile_expr_for_eval(m, decl_name.clone(), r, bang)?;
    let check_meta = eval_check_meta(m);
    let mf = term_eval_const(m, &decl, check_meta)?;
    Ok(Some(eval_action(
        eval_monadic(mc, Some(repr), mf),
        Some(e_type),
    )))
}

/// `mkAct toMessageData mkT e`: the first monad `e` adapts to, else `e` as a pure value
/// (with a `MonadEval` diagnosis when `mkT` fails on a monadic value it could represent).
fn mk_act(
    m: &mut lean_types::monad::TermM<'_>,
    repr: EvalRepr,
    mk: &MkMessage,
    silence_unit: bool,
    decl_name: &Name,
    bang: bool,
    e: lean_types::lean::expr::Expr,
) -> R<lean_obj::Obj> {
    use crate::meta::basic::MetaOps as _;
    for mc in EVAL_MONADS {
        if let Some(act) = mk_m_act(m, mc, repr, mk, silence_unit, decl_name, bang, &e)? {
            return Ok(act);
        }
    }
    let r = match repr.mk_t(m.inner_mut(), mk, e.clone()) {
        Ok(r) => r,
        Err(ex) if is_uncatchable(&ex) => return Err(ex),
        Err(ex) => {
            // Whether the value is monadic for a representable value (`failure`/`guard` throw).
            let diag = (|| -> R<bool> {
                let ty = m.inner_mut().infer_type(e.clone())?;
                let Some(p) = crate::meta::coe::exports::is_type_app_q(m.inner_mut(), ty)?
                    .get()
                    .cloned()
                else {
                    return Ok(false);
                };
                let (mon, arg) = (p.fst().clone(), p.snd().clone());
                if crate::meta::app_builder::exports::is_monad_q(m.inner_mut(), mon)?
                    .get()
                    .is_none()
                {
                    return Ok(false);
                }
                with_local_x(m.inner_mut(), arg, |mm, x| repr.mk_t(mm, mk, x))?;
                Ok(true)
            })();
            match diag {
                Err(inner) if is_uncatchable(&inner) => return Err(inner),
                Err(_) | Ok(false) => return Err(ex),
                Ok(true) => {
                    let ty = m.inner_mut().infer_type(e.clone())?;
                    let parts = [
                        msg_text("Unable to synthesize `"),
                        crate::data::vocab::message_format::of_const_name_port(
                            name(&["MonadEval"]),
                            false,
                        ),
                        msg_text("` instance to adapt"),
                        crate::data::vocab::message_format::indent_expr_port(ty),
                        msg_text("\nto `"),
                        crate::data::vocab::message_format::of_const_name_port(
                            name(&["IO"]),
                            false,
                        ),
                        msg_text("` or `"),
                        crate::data::vocab::message_format::of_const_name_port(
                            name(&["Lean", "Elab", "Command", "CommandElabM"]),
                            false,
                        ),
                        msg_text("`."),
                    ];
                    let msg = parts
                        .into_iter()
                        .reduce(lean_types::lean::message::MessageData::compose)
                        .expect("parts");
                    return throw_error(m, msg);
                }
            }
        }
    };
    let decl = add_and_compile_expr_for_eval(m, decl_name.clone(), r, bang)?;
    let check_meta = eval_check_meta(m);
    let v = term_eval_const(m, &decl, check_meta)?;
    let r = repr.to_message_data(v);
    let ty = m.inner_mut().infer_type(e)?;
    Ok(eval_action(eval_pure(r), Some(ty)))
}

/// `CommandContextInfo.save` in TermElabM.
fn term_command_context_info(
    m: &mut lean_types::monad::TermM<'_>,
) -> lean_types::lean::elab::info_tree::types::CommandContextInfo {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _, StateApi as _};
    use lean_types::lean::elab::info_tree::types::{
        CommandContextInfo, CommandContextInfoApi as _,
    };
    use lean_types::lean::meta::basic::StateApi as _;
    let core_ctx = m.inner().inner().ctx().clone();
    let cold = core_ctx.to_cold().clone();
    let (env, ngen) = m
        .inner()
        .inner()
        .with_state(|st| (st.env().clone(), st.ngen().clone()));
    let mctx = m.inner().with_state(|st| st.mctx().clone());
    CommandContextInfo::mk(
        env,
        lean_types::Option::none(),
        cold.file_map().clone(),
        mctx,
        crate::env::core_m_ops::checked_options(&core_ctx),
        cold.curr_namespace().clone(),
        cold.open_decls().clone(),
        ngen,
    )
}

/// `withSaveInfoContext x` in TermElabM: `x`'s info trees under the command context.
fn term_with_save_info_context<A>(
    m: &mut lean_types::monad::TermM<'_>,
    x: impl FnOnce(&mut lean_types::monad::TermM<'_>) -> R<A>,
) -> R<A> {
    use lean_types::lean::elab::info_tree::types::{
        PartialContextInfo, PartialContextInfoApi as _,
    };
    crate::elab::info_tree::main::with_saved_partial_info_context(m, x, |m| {
        Ok(Some(PartialContextInfo::command_ctx(
            term_command_context_info(m),
        )))
    })
}

/// The `TermElabM` part of `#eval`: `term` elaborated (no synthetic sorry, no free variable) and
/// made an `EvalAction` under the declaration name `_eval` (made private), with the info trees
/// saved under the command context.
fn eval_term_action(
    m: &mut lean_types::monad::TermM<'_>,
    term: Syntax,
    expected_type: lean_types::Option<lean_types::lean::expr::Expr>,
    bang: bool,
    mk: &MkMessage,
    silence_unit: bool,
) -> R<lean_obj::Obj> {
    use lean_obj::Value as _;
    let decl_name = name(&["_eval"]);
    let env = m.inner().inner().with_state(|st| st.env().clone());
    let priv_name = crate::core::modifiers::mk_private_name(&env, decl_name.clone());
    let body = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
        vec![
            term.into_obj(),
            expected_type.into_obj(),
            lean_obj::Obj::boxed(bang as usize),
            mk.to_obj(),
            lean_obj::Obj::boxed(silence_unit as usize),
        ],
        0,
        |m, caps, _args| {
            let term = <Syntax as lean_obj::Value>::from_obj(caps[0].clone());
            let expected = lean_obj::Value::from_obj(caps[1].clone());
            let bang = caps[2].unbox() == Some(1);
            let mk = MkMessage::of_obj(&caps[3]);
            let silence_unit = caps[4].unbox() == Some(1);
            term_with_save_info_context(m, |m| {
                eval_term_body(m, term, expected, bang, &mk, silence_unit)
            })
            .map_err(|e| e.into_obj())
        },
    );
    crate::elab::term::term_elab_m::with_decl_name(m, priv_name, body.into_obj())
}

/// `withSaveInfoContext`'s body in `#eval`'s `TermElabM` part.
fn eval_term_body(
    m: &mut lean_types::monad::TermM<'_>,
    term: Syntax,
    expected_type: lean_types::Option<lean_types::lean::expr::Expr>,
    bang: bool,
    mk: &MkMessage,
    silence_unit: bool,
) -> R<lean_obj::Obj> {
    let e = elab_term_for_eval(m, term, expected_type)?;
    if crate::data::util::sorry::has_synthetic_sorry(&e) {
        return term_throw_abort(m);
    }
    if crate::data::vocab::expr::has_fvar(&e) {
        let st = crate::data::util::collect_fvars::collect_fvars(collect_f_vars_init(), e);
        let fvar_ids = {
            use lean_types::lean::util::collect_f_vars::StateApi as _;
            st.fvar_ids().clone()
        };
        let tick = msg_text("`");
        let items: Vec<_> = fvar_ids
            .iter()
            .map(|id| {
                let fv = crate::data::vocab::message_format::of_expr_port(
                    lean_types::lean::expr::Expr::fvar(id.clone()),
                );
                lean_types::lean::message::MessageData::compose(
                    lean_types::lean::message::MessageData::compose(tick.clone(), fv),
                    tick.clone(),
                )
            })
            .collect();
        let fvar_msg =
            crate::data::vocab::message::message_and_list(lean_types::List::from_vec(items));
        // `fvarIds.size.plural` (`""`, or `m!"s"`).
        let plural = if fvar_ids.len() == 1 {
            crate::lean_globals::lean::message::NIL.get().clone()
        } else {
            lean_types::lean::message::MessageData::compose(
                crate::lean_globals::lean::message::NIL.get().clone(),
                msg_text("s"),
            )
        };
        let msg = lean_types::lean::message::MessageData::compose(
            lean_types::lean::message::MessageData::compose(
                lean_types::lean::message::MessageData::compose(
                    msg_text("Cannot evaluate, contains free variable"),
                    plural,
                ),
                msg_text(" "),
            ),
            fvar_msg,
        );
        return throw_error(m, msg);
    }
    let env = m.inner().inner().with_state(|st| st.env().clone());
    let repr =
        if crate::env::environment::contains(env, name(&["Lean", "MessageData", "ofFormat"]), true)
        {
            EvalRepr::MessageData
        } else {
            EvalRepr::Format
        };
    mk_act(m, repr, mk, silence_unit, &name(&["_eval"]), bang, e)
}

/// `{}` for `collectFVars`: an empty visited set, fvar set and fvar list.
fn collect_f_vars_init() -> lean_types::lean::util::collect_f_vars::State {
    use lean_obj::Value as _;
    // `Std.HashSet` (`Raw.mk 0 (Array.replicate 16 .nil)`), `NameSet` (`leaf`), `#[]`.
    let buckets = lean_obj::LArray::from_vec(vec![lean_obj::Obj::boxed(0); 16]);
    let visited = lean_obj::Obj::new_ctor(
        0,
        [lean_obj::Nat::from_u64(0).into_obj(), buckets.into_obj()],
        0,
    )
    .finish();
    let fvar_ids = lean_obj::LArray::<lean_obj::Obj>::from_vec(vec![]);
    <lean_types::lean::util::collect_f_vars::State as lean_obj::Value>::from_obj(
        lean_obj::Obj::new_ctor(
            0,
            [visited, lean_obj::Obj::boxed(1), fvar_ids.into_obj()],
            0,
        )
        .finish(),
    )
}

<<<<<<< branch
/// `withoutModifyingEnv x` in CommandElabM (`withEnv (← getEnv).unlockAsync x`).
fn cmd_without_modifying_env<T>(
    m: &mut CommandM<'_>,
    x: impl FnOnce(&mut CommandM<'_>) -> R<T>,
) -> R<T> {
    use lean_types::lean::elab::command::StateApi as _;
    let saved = m.with_state(|s| s.env().clone());
    let env = crate::env::environment::unlock_async(saved.clone());
    m.state().update(|s| s.with_env(env));
    let r = x(m);
    m.state().update(|s| s.with_env(saved));
    r
}

/// `#eval`'s action in CommandElabM (v4.37's two `try` blocks): the `EvalAction` made without
/// modifying the environment, an unsupported-syntax exception from that rethrown (so that another
/// elaborator is tried: `mkMessage` may throw it), any other non-interrupt one `Sum.inl ex`; then
/// the action run, `Sum.inl ex` for a non-interrupt exception, `Sum.inr (res, printVal?)`
/// otherwise.
||||||| base
/// `withoutModifyingEnv x` in CommandElabM (`withEnv (← getEnv).unlockAsync x`).
fn cmd_without_modifying_env<T>(
    m: &mut CommandM<'_>,
    x: impl FnOnce(&mut CommandM<'_>) -> R<T>,
) -> R<T> {
    use lean_types::lean::elab::command::StateApi as _;
    let saved = m.with_state(|s| s.env().clone());
    let env = crate::env::environment::unlock_async(saved.clone());
    m.state().update(|s| s.with_env(env));
    let r = x(m);
    m.state().update(|s| s.with_env(saved));
    r
}

/// `#eval`'s action in CommandElabM: the `EvalAction` made without modifying the environment,
/// then run; `Sum.inl ex` for a non-interrupt exception, `Sum.inr (res, printVal?)` otherwise.
=======
/// `#eval`'s action in CommandElabM: the `EvalAction` made without modifying the environment,
/// then run; `Sum.inl ex` for a non-interrupt exception, `Sum.inr (res, printVal?)` otherwise.
>>>>>>> main
fn eval_try(
    m: &mut CommandM<'_>,
    term: Syntax,
    expected_type: lean_types::Option<lean_types::lean::expr::Expr>,
    bang: bool,
    mk: &MkMessage,
    silence_unit: bool,
) -> R<lean_obj::Obj> {
    use lean_obj::Value as _;
<<<<<<< branch
    let inl = |ex: Exception| Ok(lean_obj::Obj::new_ctor(0, [ex.into_obj()], 0).finish());
    let elab_fn = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
        vec![
            term.into_obj(),
            expected_type.into_obj(),
            lean_obj::Obj::boxed(bang as usize),
            mk.to_obj(),
            lean_obj::Obj::boxed(silence_unit as usize),
        ],
        1,
        |m, caps, _args| {
            let term = <Syntax as lean_obj::Value>::from_obj(caps[0].clone());
            let expected = lean_obj::Value::from_obj(caps[1].clone());
            let mk = MkMessage::of_obj(&caps[3]);
            let silence_unit = caps[4].unbox() == Some(1);
            eval_term_action(
                m,
                term,
                expected,
                caps[2].unbox() == Some(1),
                &mk,
                silence_unit,
            )
            .map_err(|e| e.into_obj())
        },
    );
    let act = match cmd_without_modifying_env(m, |m| {
        crate::elab::command::run_term_elab_m(m, elab_fn.into_obj())
    }) {
        Ok(act) => act,
        Err(ex)
            if crate::env::exception::is_interrupt(&ex)
                || crate::elab::exception::is_unsupported_syntax_exception(&ex) =>
        {
            return Err(ex);
        }
        Err(ex) => return inl(ex),
    };
    let c = act.ctor().expect("an EvalAction").clone();
    match lean_obj::closure::Closure::cast_ref(c.field(0))
        .call(m, vec![])
        .map_err(Exception::from_obj)
    {
        Ok(res) => {
            let p = lean_obj::Obj::new_ctor(0, [res, c.field(1).clone()], 0).finish();
            Ok(lean_obj::Obj::new_ctor(1, [p], 0).finish())
        }
||||||| base
    let r = (|| -> R<lean_obj::Obj> {
        let elab_fn =
            lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
                vec![
                    term.into_obj(),
                    expected_type.into_obj(),
                    lean_obj::Obj::boxed(bang as usize),
                ],
                1,
                |m, caps, _args| {
                    let term = <Syntax as lean_obj::Value>::from_obj(caps[0].clone());
                    let expected = lean_obj::Value::from_obj(caps[1].clone());
                    eval_term_action(m, term, expected, caps[2].unbox() == Some(1))
                        .map_err(|e| e.into_obj())
                },
            );
        let act = cmd_without_modifying_env(m, |m| {
            crate::elab::command::run_term_elab_m(m, elab_fn.into_obj())
        })?;
        let c = act.ctor().expect("an EvalAction").clone();
        let res = lean_obj::closure::Closure::cast_ref(c.field(0))
            .call(m, vec![])
            .map_err(Exception::from_obj)?;
        Ok(lean_obj::Obj::new_ctor(0, [res, c.field(1).clone()], 0).finish())
    })();
    match r {
        Ok(p) => Ok(lean_obj::Obj::new_ctor(1, [p], 0).finish()),
=======
    let r = (|| -> R<lean_obj::Obj> {
        let elab_fn =
            lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
                vec![
                    term.into_obj(),
                    expected_type.into_obj(),
                    lean_obj::Obj::boxed(bang as usize),
                ],
                1,
                |m, caps, _args| {
                    let term = <Syntax as lean_obj::Value>::from_obj(caps[0].clone());
                    let expected = lean_obj::Value::from_obj(caps[1].clone());
                    eval_term_action(m, term, expected, caps[2].unbox() == Some(1))
                        .map_err(|e| e.into_obj())
                },
            );
        let act = crate::env::monad_env::without_modifying_env(m, |m| {
            crate::elab::command::run_term_elab_m(m, elab_fn.into_obj())
        })?;
        let c = act.ctor().expect("an EvalAction").clone();
        let res = lean_obj::closure::Closure::cast_ref(c.field(0))
            .call(m, vec![])
            .map_err(Exception::from_obj)?;
        Ok(lean_obj::Obj::new_ctor(0, [res, c.field(1).clone()], 0).finish())
    })();
    match r {
        Ok(p) => Ok(lean_obj::Obj::new_ctor(1, [p], 0).finish()),
>>>>>>> main
        Err(ex) if crate::env::exception::is_interrupt(&ex) => Err(ex),
        Err(ex) => inl(ex),
    }
}

/// The current scope's option `n` (`Bool`, default `d`).
fn cmd_bool_option(m: &mut CommandM<'_>, n: &[&str], d: bool) -> R<bool> {
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    let opts = crate::elab::command::get_scope(m)?.opts().clone();
    Ok(crate::data::data::options::get_bool(&opts, &name(n), d))
}

/// `elabEvalCoreUnsafe bang tk term expectedType? mkMessage silenceUnit` (v4.37): `#eval` and
/// the commands like it at `tk`: the term's action built (its value rendered by `mkMessage`) and
/// run with its output streams isolated; its captured output, then its exception or its value
/// (with its type under `eval.type`) are logged.
#[lean_obj::lean_export("Lean.Elab.Command.elabEvalCoreUnsafe", boxed)]
pub fn elab_eval_core_unsafe(
    m: &mut CommandM<'_>,
    bang: bool,
    tk: &Syntax,
    term: Syntax,
    expected_type: lean_types::Option<lean_types::lean::expr::Expr>,
    mk_message: lean_obj::Obj,
    silence_unit: bool,
) -> R<()> {
    elab_eval_core(
        m,
        bang,
        tk,
        term,
        expected_type,
        &MkMessage::Lean(mk_message),
        silence_unit,
    )
}

/// [`elab_eval_core_unsafe`] with `mkMessage` as a [`MkMessage`].
fn elab_eval_core(
    m: &mut CommandM<'_>,
    bang: bool,
    tk: &Syntax,
    term: Syntax,
    expected_type: lean_types::Option<lean_types::lean::expr::Expr>,
    mk: &MkMessage,
    silence_unit: bool,
) -> R<()> {
    crate::elab::builtin_command::with_ref_cmd(m, tk, |m| {
        let isolate = cmd_bool_option(m, &["stderrAsMessages"], true)?;
        let (output, ex_or_res) =
            crate::elab::isolated_streams::with_isolated_streams_with(m, isolate, |m| {
                eval_try(m, term, expected_type, bang, mk, silence_unit)
            })?;
        if !output.as_str().is_empty() {
            let msg = crate::data::vocab::message::message_of_format(
                lean_types::init::data::format::basic::Format::text(output),
            );
            crate::elab::log_at::log_info_at_cmd(m, tk, msg)?;
        }
        let s = ex_or_res.ctor().expect("a Sum");
        if s.tag() == 0 {
            crate::elab::log_at::log_exception_cmd(m, Exception::from_obj(s.field(0).clone()))?;
            return Ok(());
        }
        let p = s.field(0).ctor().expect("a pair").clone();
        let res = lean_types::lean::message::MessageData::from_obj(p.field(0).clone());
        let Some(ty) = p.field(1).ctor().map(|t| t.field(0).clone()) else {
            return Ok(());
        };
        if cmd_bool_option(m, &["eval", "type"], false)? {
            let ty = lean_types::lean::expr::Expr::from_obj(ty);
            let msg = lean_types::lean::message::MessageData::compose(
                lean_types::lean::message::MessageData::compose(res, msg_text(" : ")),
                crate::data::vocab::message_format::of_expr_port(ty),
            );
            crate::elab::log_at::log_info_cmd(m, msg)?;
        } else {
            crate::elab::log_at::log_info_cmd(m, res)?;
        }
        Ok(())
    })
}

// ----- `throwError`/`throwAbortTerm`/`addTrace` in Rust (no compiled specializations)

/// `throwAbortTerm`.
fn term_throw_abort<T>(_m: &mut lean_types::monad::TermM<'_>) -> R<T> {
    Err(crate::elab::exception::abort_term_exception())
}

/// `addTrace cls msg` in TermElabM.
fn term_add_trace(
    m: &mut lean_types::monad::TermM<'_>,
    cls: Name,
    msg: lean_types::lean::message::MessageData,
) -> R<()> {
    crate::core::rt::trace::add_trace(m, &cls, msg)
}
