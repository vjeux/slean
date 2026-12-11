//! Port of Lean v4.36.0's `src/Lean/Elab/BuiltinEvalCommand.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on lean-obj's safe API: the `#eval`, `#eval!`, `run_cmd`, `run_elab`
//! and `run_meta` commands, which hand their term to `elabEvalCore`.

#![forbid(unsafe_code)]

use crate::macro_arg_util::command_quot;
use crate::quot::{arg, is_of_kind, name};
use lean_obj::LString;
use lean_types::init::prelude::{Name, Preresolved, PreresolvedApi, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::monad::CommandM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

lean_obj::import! {
    /// `elabEvalCore bang tk term expectedType?` (this module's `elabEvalCoreUnsafe`).
    fn elab_eval_core(m: &mut CommandM<'_>, bang: u8, tk: &Syntax, term: Syntax, expected_type: lean_types::Option<lean_types::lean::expr::Expr>) -> Result<lean_obj::Obj, Exception> =
        "l_Lean_Elab_Command_elabEvalCoreUnsafe"(bang, tk, term, expected_type, m..2);
}

fn unsupported<T>() -> R<T> {
    Err(crate::exception::unsupported_syntax_exception())
}

/// `#eval%$tk $term` / `#eval!%$tk $term`: `elabEvalCore bang tk term none`.
fn elab_eval_cmd(m: &mut CommandM<'_>, stx: &Syntax, kind: &str, bang: bool) -> R<()> {
    if !is_of_kind(stx, &name(&["Lean", "Parser", "Command", kind])) {
        return unsupported();
    }
    elab_eval_core(
        m,
        bang as u8,
        &arg(stx, 0),
        arg(stx, 1),
        lean_types::Option::none(),
    )?;
    Ok(())
}

/// `run_cmd`/`run_elab`/`run_meta %$tk $elems`: `elabEvalCore false tk (discard do $elems)` at
/// the monad's `Unit` actions, if the monad is imported.
fn elab_run(m: &mut CommandM<'_>, stx: &Syntax, kind: &str, monad: &[&str], import: &str) -> R<()> {
    use lean_types::lean::elab::command::StateApi as _;
    if !is_of_kind(stx, &name(&["Lean", kind])) {
        return unsupported();
    }
    let (tk, elems) = (arg(stx, 0), arg(stx, 1));
    let env = m.with_state(|s| s.env().clone());
    if !lean_calls::lean::environment::contains(env, name(monad), true) {
        let msg = format!("to use this command, include `import {import}`");
        crate::macro_arg_util::imports::throw_error(
            m,
            lean_calls::lean::message::string_to_message_data(LString::new(&msg)),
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
    let ty = lean_calls::lean::expr::mk_app(
        lean_calls::lean::expr::mk_const(name(monad), lean_types::List::nil()),
        lean_calls::lean::expr::mk_const(name(&["Unit"]), lean_types::List::nil()),
    );
    elab_eval_core(m, 0, &tk, term, lean_types::Option::some(ty))?;
    Ok(())
}

/// Port entries of `BuiltinEvalCommand`.
pub mod entries {
    use super::*;

    /// `elabEval` (a `CommandElab`).
    pub fn elab_eval(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
        elab_eval_cmd(m, &stx, "eval", false)
    }

    /// `elabEvalBang` (a `CommandElab`).
    pub fn elab_eval_bang(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
        elab_eval_cmd(m, &stx, "evalBang", true)
    }

    /// `elabRunCmd` (a `CommandElab`).
    pub fn elab_run_cmd(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
        elab_run(
            m,
            &stx,
            "runCmd",
            &["Lean", "Elab", "Command", "CommandElabM"],
            "Lean.Elab.Command",
        )
    }

    /// `elabRunElab` (a `CommandElab`).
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

lean_obj::import! {
    /// `mkDeltaInstProj inst projFn e ty? tryReduce` (this module's).
    fn mk_delta_inst_proj(m: &mut lean_types::monad::MetaM<'_>, inst: Name, proj_fn: Name, e: lean_types::lean::expr::Expr, ty: lean_types::Option<lean_types::lean::expr::Expr>, try_reduce: u8) -> Result<lean_types::lean::expr::Expr, Exception> =
        "l___private_Lean_Elab_BuiltinEvalCommand_0__Lean_Elab_Command_mkDeltaInstProj"(inst, proj_fn, e, ty, try_reduce, m..4);
}

/// `mkDeltaInstProj ``cls ``proj e ty?` (reducing allowed).
fn delta_proj(
    m: &mut lean_types::monad::MetaM<'_>,
    cls: &[&str],
    proj: &[&str],
    e: lean_types::lean::expr::Expr,
    ty: lean_types::Option<lean_types::lean::expr::Expr>,
) -> R<lean_types::lean::expr::Expr> {
    mk_delta_inst_proj(m, name(cls), name(proj), e, ty, 1)
}

/// Port entries of the `mkDeltaInstProj` wrappers.
pub mod proj_entries {
    use super::*;

    /// `mkToString e ty?`: `toString e`, unfolding `e`'s type to find a `ToString` instance.
    pub fn mk_to_string(
        m: &mut lean_types::monad::MetaM<'_>,
        e: lean_types::lean::expr::Expr,
        ty: lean_types::Option<lean_types::lean::expr::Expr>,
    ) -> R<lean_types::lean::expr::Expr> {
        delta_proj(m, &["ToString"], &["ToString", "toString"], e, ty)
    }

    /// `mkRepr e ty?`: `repr e`, unfolding `e`'s type to find a `Repr` instance.
    pub fn mk_repr(
        m: &mut lean_types::monad::MetaM<'_>,
        e: lean_types::lean::expr::Expr,
        ty: lean_types::Option<lean_types::lean::expr::Expr>,
    ) -> R<lean_types::lean::expr::Expr> {
        delta_proj(m, &["Repr"], &["repr"], e, ty)
    }

    /// `mkToExpr e ty?`: `toExpr e`, unfolding `e`'s type to find a `ToExpr` instance.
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
    lean_calls::lean::exception::is_interrupt(ex)
        || lean_calls::lean::core_m::is_runtime(ex.clone())
}

/// `mkMessageData`'s first alternative: `guard eval.pp; mkAppM ``MessageData.ofExpr #[← mkToExpr e]`.
fn message_data_of_expr(
    m: &mut lean_types::monad::MetaM<'_>,
    e: &lean_types::lean::expr::Expr,
) -> R<lean_types::lean::expr::Expr> {
    let opts = lean_calls::lean::core_m::checked_options(m.inner().ctx());
    if !lean_calls::lean::data::options::options_get_bool(&opts, &name(&["eval", "pp"]), true) {
        // `guard`'s `failure` in MetaM.
        let msg = lean_calls::lean::message::string_to_message_data(LString::new("failed"));
        return meta_throw_error(m, msg);
    }
    let te = proj_entries::mk_to_expr(m, e.clone(), lean_types::Option::none())?;
    let args = lean_obj::LArray::from_vec(vec![te]);
    lean_calls::lean::meta::app_builder::mk_app_m(m, name(&["Lean", "MessageData", "ofExpr"]), args)
}

/// `mkMessageData e` (private): an expression for `e`'s `MessageData`: `MessageData.ofExpr
/// (toExpr e)` when `eval.pp` is set, else `MessageData.ofFormat` of `mkFormat e`, else the
/// error. Each alternative restores the state the failed one changed (`<|>` in MetaM).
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
            let of_format = lean_calls::lean::expr::mk_const(
                name(&["Lean", "MessageData", "ofFormat"]),
                lean_types::List::nil(),
            );
            return Ok(lean_calls::lean::expr::mk_app(of_format, f));
        }
        Err(ex) if is_uncatchable(&ex) => return Err(ex),
        Err(_) => {
            meta_restore(m, s2)?;
        }
    }
    let ty = lean_calls::lean::meta::basic::infer_type(m, e)?;
    let msg = lean_types::lean::message::MessageData::compose(
        lean_calls::lean::message::string_to_message_data(LString::new(
            "Could not synthesize a `ToExpr`, `Repr`, or `ToString` instance for type",
        )),
        lean_calls::lean::message::indent_expr(ty),
    );
    meta_throw_error(m, msg)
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
    lean_calls::lean::message::string_to_message_data(LString::new(s))
}

/// `trace[Elab.eval] msg`.
fn trace_eval(
    m: &mut lean_types::monad::MetaM<'_>,
    msg: impl FnOnce() -> lean_types::lean::message::MessageData,
) -> R<()> {
    use slean_core::rt::trace::TraceM;
    let cls = name(&["Elab", "eval"]);
    if slean_core::rt::trace::is_tracing_enabled_for(m.trace_core(), &cls) {
        slean_core::rt::trace::add_trace(m, &cls, msg())?;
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
    lean_calls::lean::meta::app_builder::mk_app_m(m, name(&["Std", "Format", "text"]), args)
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
            lean_calls::lean::message::of_const_name(type_name.clone(), false),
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
    let opts = lean_calls::lean::core_m::checked_options(m.inner().ctx());
    if lean_calls::lean::data::options::options_get_bool(
        &opts,
        &name(&["eval", "derive", "repr"]),
        true,
    ) {
        let ty = lean_calls::lean::meta::basic::infer_type(m, e.clone())?;
        let ty = lean_calls::lean::meta::basic::whnf(m, ty)?;
        let f = lean_calls::lean::expr::get_app_fn(&ty);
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
                            lean_calls::lean::exception::to_message_data(ex),
                        )
                    })?;
                }
            }
        }
    }
    let ty = lean_calls::lean::meta::basic::infer_type(m, e)?;
    let msg = lean_types::lean::message::MessageData::compose(
        msg_text("could not synthesize a `Repr` or `ToString` instance for type"),
        lean_calls::lean::message::indent_expr(ty),
    );
    meta_throw_error(m, msg)
}

// ----- `elabTermForEval`

/// `elabTermForEval.mkFreshMonadApp n` (private): `n` applied to a fresh metavariable for its
/// first explicit argument (`n` with fresh universe levels).
pub fn mk_fresh_monad_app(
    m: &mut lean_types::monad::MetaM<'_>,
    n: Name,
) -> R<lean_types::lean::expr::Expr> {
    let c = lean_calls::lean::meta::basic::mk_const_with_fresh_m_var_levels(m, n)?;
    let ty = lean_calls::lean::meta::basic::infer_type(m, c.clone())?;
    let r = lean_calls::lean::meta::basic::forall_meta_bounded_telescope(
        m,
        ty,
        lean_obj::Nat::from_u64(1),
        0,
    )?;
    let args = r.fst().clone();
    Ok(lean_calls::lean::expr::mk_app_n(c, &args))
}

/// One hint of `synthesizeWithHinting`: `if ← isDefEq ty (← mkFreshMonadApp n) then
/// synthesizeSyntheticMVarsNoPostponing; return`. `Ok(true)` when it returned.
fn try_monad_hint(
    m: &mut lean_types::monad::TermM<'_>,
    ty: &lean_types::lean::expr::Expr,
    n: Name,
) -> R<bool> {
    let app = mk_fresh_monad_app(m.inner_mut(), n)?;
    if lean_calls::lean::meta::basic::is_def_eq(m.inner_mut(), ty.clone(), app)? {
        lean_calls::lean::elab::synthetic_m_vars::synthesize_synthetic_m_vars_no_postponing(
            m, false,
        )?;
        return Ok(true);
    }
    Ok(false)
}

/// `elabTermForEval.synthesizeWithHinting ty` (private): synthesize the pending metavariables,
/// hinting on failure that `ty` is a `CommandElabM`, `TermElabM` or `IO` application (each try
/// from the state before the failure); none working, the original error, from the state it left.
pub fn synthesize_with_hinting(
    m: &mut lean_types::monad::TermM<'_>,
    ty: lean_types::lean::expr::Expr,
) -> R<()> {
    use lean_calls::lean::elab::synthetic_m_vars as synth;
    use lean_calls::lean::elab::term::term_elab_m as term;
    synth::synthesize_synthetic_m_vars_using_default(m)?;
    let s = term::save_state(m)?;
    let ex = match synth::synthesize_synthetic_m_vars_no_postponing(m, false) {
        Ok(_) => return Ok(()),
        Err(ex) if is_uncatchable(&ex) => return Err(ex),
        Err(ex) => ex,
    };
    let ex_s = term::save_state(m)?;
    let hints = [
        name(&["Lean", "Elab", "Command", "CommandElabM"]),
        name(&["Lean", "Elab", "Term", "TermElabM"]),
        name(&["IO"]),
    ];
    for n in hints {
        term::restore(m, s.clone(), true)?;
        match try_monad_hint(m, &ty, n) {
            Ok(true) => return Ok(()),
            Ok(false) => {}
            Err(e) if is_uncatchable(&e) => return Err(e),
            Err(_) => {}
        }
    }
    term::restore(m, ex_s, true)?;
    Err(ex)
}

/// `instantiateMVars e` in TermElabM.
fn term_instantiate_m_vars(
    m: &mut lean_types::monad::TermM<'_>,
    e: lean_types::lean::expr::Expr,
) -> R<lean_types::lean::expr::Expr> {
    Ok(slean_meta::basic::MetaOps::instantiate_mvars(
        m.inner_mut(),
        e,
    ))
}

/// `elabTermForEval term expectedType?` (private): the term elaborated (against
/// `expectedType?` or a fresh type), its metavariables synthesized with monad hints and
/// instantiated, a proposition turned into its `decide`; proofs, types and unassigned
/// metavariables are errors.
pub fn elab_term_for_eval(
    m: &mut lean_types::monad::TermM<'_>,
    term: Syntax,
    expected_type: lean_types::Option<lean_types::lean::expr::Expr>,
) -> R<lean_types::lean::expr::Expr> {
    use lean_calls::lean::meta::infer_type as infer;
    let ty = match expected_type.get() {
        Some(t) => t.clone(),
        None => {
            lean_calls::lean::meta::basic::mk_fresh_type_m_var(m.inner_mut(), 0, Name::anonymous())?
        }
    };
    let e = lean_calls::lean::elab::term::term_elab_m::elab_term_ensuring_type(
        m,
        term,
        lean_types::Option::some(ty.clone()),
        true,
        true,
        lean_types::Option::none(),
    )?;
    synthesize_with_hinting(m, ty)?;
    let e = term_instantiate_m_vars(m, e)?;
    let mvars = lean_calls::lean::meta::collect_m_vars::get_m_vars(m.inner_mut(), e.clone())?;
    if lean_calls::lean::elab::term::term_elab_m::log_unassigned_using_error_infos(
        m,
        &mvars,
        lean_types::Option::none(),
    )? {
        return term_throw_abort(m);
    }
    if infer::is_proof(m.inner_mut(), e.clone())? {
        return term_throw_error(
            m,
            msg_text("Cannot evaluate, proofs are not computationally relevant"),
        );
    }
    let e = if infer::is_prop(m.inner_mut(), e.clone())? {
        lean_calls::lean::meta::app_builder::mk_decide(m.inner_mut(), e)?
    } else {
        e
    };
    if infer::is_type(m.inner_mut(), e.clone())? {
        return term_throw_error(
            m,
            msg_text("Cannot evaluate, types are not computationally relevant"),
        );
    }
    let cls = name(&["Elab", "eval"]);
    let enabled = {
        use slean_core::rt::trace::TraceM;
        slean_core::rt::trace::is_tracing_enabled_for(m.inner_mut().trace_core(), &cls)
    };
    if enabled {
        let msg = lean_types::lean::message::MessageData::compose(
            msg_text("elaborated term:"),
            lean_calls::lean::message::indent_expr(e.clone()),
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
    let _: lean_obj::Obj = lean_calls::init::prelude::panic_core(&inst, msg);
    Ok(())
}

/// `collectAxioms n` in TermElabM: the generic action run at its `CoreM` layer (it reads only
/// the environment).
fn term_collect_axioms(m: &mut lean_types::monad::TermM<'_>, n: Name) -> R<lean_obj::LArray<Name>> {
    use lean_obj::Value as _;
    let act = collect_axioms_generic(
        lean_calls::lean::core_m::INST_MONAD_CORE_M
            .get()
            .clone()
            .into_obj(),
        lean_calls::lean::core_m::INST_MONAD_ENV_CORE_M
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
    let id = lean_calls::init::meta::defs::lean_mk_ident(lean_calls::init::prelude::name_append(
        name(&["_root_"]),
        decl_name.clone(),
    ));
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
pub fn add_and_compile_expr_for_eval(
    m: &mut lean_types::monad::TermM<'_>,
    decl_name: Name,
    value: lean_types::lean::expr::Expr,
    allow_sorry: bool,
) -> R<Name> {
    use lean_types::lean::elab::decl_modifiers::{ComputeKind, Modifiers, RecKind, Visibility};
    let value = lean_calls::lean::elab::term::term_elab_m::expr_to_syntax(m, value)?;
    let r = {
        use lean_types::lean::core_m::ContextApi as _;
        m.inner().inner().ctx().r#ref().clone()
    };
    let info = lean_calls::init::prelude::from_ref(&r, false);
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
    let view = lean_calls::lean::elab::def_view::mk_def_view_of_def(modifiers, stx);
    let env = m.inner().inner().with_state(|st| st.env().clone());
    let priv_name = lean_calls::lean::modifiers::mk_private_name(&env, decl_name);
    let scope = lean_types::lean::elab::command::scope::Scope::mk(
        LString::new(""),
        lean_calls::lean::data::options::EMPTY.get().clone(),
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
    crate::port_util::with_options_t(
        m,
        |opts| {
            use lean_calls::lean::data::options::{options_get_bool, set_bool};
            if options_get_bool(&opts, &name(&["Elab", "inServer"]), false) {
                set_bool(opts, name(&["compiler", "checkMeta"]), false)
            } else {
                set_bool(opts, name(&["compiler", "relaxedMetaCheck"]), true)
            }
        },
        |m| {
            crate::port_util::with_options_t(
                m,
                |opts| {
                    lean_calls::lean::data::options::set_bool(
                        opts,
                        name(&["compiler", "postponeCompile"]),
                        false,
                    )
                },
                |m| {
                    lean_calls::lean::elab::mutual_def::term_elab_mutual_def(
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
    if !lean_calls::lean::environment::contains(env, priv_name.clone(), true) {
        let msg = lean_calls::init::util::mk_panic_message_with_decl(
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
            .any(|a| lean_calls::init::prelude::name_beq(a, &sorry))
        {
            return term_throw_error(
                m,
                msg_text(
                    "Aborting evaluation since the expression depends on the 'sorry' axiom, which can lead to runtime instability and crashes.\n\nTo attempt to evaluate anyway despite the risks, use the '#eval!' command.",
                ),
            );
        }
    }
    Ok(priv_name)
}

// ----- `elabEvalCoreUnsafe`

lean_obj::import! {
    pap fn eval_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_elabEvalCoreUnsafe___lam__0___boxed" / 1;
    pap fn mk_format_pap() -> lean_obj::closure::Closure = "l___private_Lean_Elab_BuiltinEvalCommand_0__Lean_Elab_Command_mkFormat___boxed" / 6;
    pap fn mk_message_data_pap() -> lean_obj::closure::Closure = "l___private_Lean_Elab_BuiltinEvalCommand_0__Lean_Elab_Command_mkMessageData___boxed" / 6;
    pap fn eval_lam_1_pap(term: lean_obj::Obj, expected: lean_obj::Obj, decl_name: lean_obj::Obj, bang: lean_obj::Obj, mk_format: lean_obj::Obj, lam_0: lean_obj::Obj, mk_message_data: lean_obj::Obj, leaf: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Elab_Command_elabEvalCoreUnsafe___lam__1___boxed" / 15;
    pap fn eval_lam_2_pap(decl_name: lean_obj::Obj, k: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Command_elabEvalCoreUnsafe___lam__2___boxed" / 10;
    pap fn run_term_elab_m_pap(e: lean_obj::Obj, k: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Command_runTermElabM___boxed" / 5;
    pap fn eval_lam_3_pap(run: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Command_elabEvalCoreUnsafe___lam__3___boxed" / 4;
}

/// The current scope's option `n` (`Bool`, default `d`).
fn cmd_bool_option(m: &mut CommandM<'_>, n: &[&str], d: bool) -> R<bool> {
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    let opts = crate::command::get_scope(m)?.opts().clone();
    Ok(lean_calls::lean::data::options::options_get_bool(
        &opts,
        &name(n),
        d,
    ))
}

/// `elabEvalCoreUnsafe bang tk term expectedType?`: `#eval`/`#eval!` at `tk`: the term's action
/// built and run with its output streams isolated (the action itself is the compiled `mkAct`
/// pipeline, run by `runTermElabM`); its captured output, then its exception or its value (with
/// its type under `eval.type`) are logged.
pub fn elab_eval_core_unsafe(
    m: &mut CommandM<'_>,
    bang: bool,
    tk: &Syntax,
    term: Syntax,
    expected_type: lean_types::Option<lean_types::lean::expr::Expr>,
) -> R<()> {
    use lean_obj::Value as _;
    let decl_name = name(&["_eval"]).into_obj();
    let lam_1 = eval_lam_1_pap(
        term.into_obj(),
        expected_type.into_obj(),
        decl_name.clone(),
        lean_obj::Obj::boxed(bang as usize),
        mk_format_pap().into_obj(),
        eval_lam_0_pap().into_obj(),
        mk_message_data_pap().into_obj(),
        // `{}` (an empty `NameSet`: the tree map's `leaf`, a nullary constructor).
        lean_obj::Obj::boxed(1),
    )
    .into_obj();
    let lam_2 = eval_lam_2_pap(decl_name, lam_1).into_obj();
    crate::builtin_command::with_ref_cmd(m, tk, |m| {
        let run = run_term_elab_m_pap(lean_obj::Obj::boxed(0), lam_2).into_obj();
        let act = eval_lam_3_pap(run).into_obj();
        let isolate = cmd_bool_option(m, &["stderrAsMessages"], true)?;
        let r = with_isolated_streams(m, act, isolate as u8)?;
        let c = r.ctor().expect("a pair");
        let (output, ex_or_res) = (c.field(0).clone(), c.field(1).clone());
        let output = LString::from_obj(output);
        if !output.as_str().is_empty() {
            let msg = lean_calls::lean::message::of_format(
                lean_types::init::data::format::basic::Format::text(output),
            );
            crate::log_at::log_info_at_cmd(m, tk, msg)?;
        }
        let s = ex_or_res.ctor().expect("a Sum");
        if s.tag() == 0 {
            crate::log_at::log_exception_cmd(m, Exception::from_obj(s.field(0).clone()))?;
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
                lean_calls::lean::message::of_expr(ty),
            );
            crate::log_at::log_info_cmd(m, msg)?;
        } else {
            crate::log_at::log_info_cmd(m, res)?;
        }
        Ok(())
    })
}

// ----- `throwError`/`throwAbortTerm`/`addTrace` in Rust (no compiled specializations)

/// The current reference (the core context's).
fn core_ref(c: &lean_types::monad::CoreM<'_>) -> Syntax {
    use lean_types::lean::core_m::ContextApi as _;
    c.ctx().r#ref().clone()
}

/// `throwError msg` in MetaM: at the current reference, with the message's context.
fn meta_throw_error<T>(
    m: &mut lean_types::monad::MetaM<'_>,
    msg: lean_types::lean::message::MessageData,
) -> R<T> {
    use slean_core::rt::trace::TraceM;
    let r = core_ref(m.inner());
    let msg = m.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

/// `throwError msg` in TermElabM.
fn term_throw_error<T>(
    m: &mut lean_types::monad::TermM<'_>,
    msg: lean_types::lean::message::MessageData,
) -> R<T> {
    use slean_core::rt::trace::TraceM;
    let r = core_ref(m.inner().inner());
    let msg = m.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

/// `throwAbortTerm`.
fn term_throw_abort<T>(_m: &mut lean_types::monad::TermM<'_>) -> R<T> {
    Err(crate::exception::abort_term_exception())
}

/// `addTrace cls msg` in TermElabM.
fn term_add_trace(
    m: &mut lean_types::monad::TermM<'_>,
    cls: Name,
    msg: lean_types::lean::message::MessageData,
) -> R<()> {
    slean_core::rt::trace::add_trace(m, &cls, msg)
}

/// `IO.FS.withIsolatedStreams act isolateStderr` in CommandElabM: `act` with stdin reading an
/// empty buffer and stdout (and stderr when `isolateStderr`) writing another, the streams put
/// back afterwards (`try … finally`); `(output, result)`, the output decoded as UTF-8 (a
/// `String.fromUTF8!` panic and `""` when invalid).
fn with_isolated_streams(
    m: &mut CommandM<'_>,
    act: lean_obj::Obj,
    isolate_stderr: u8,
) -> R<lean_obj::Obj> {
    use lean_calls::init::system::io::{of_buffer, set_stderr, set_stdin, set_stdout};
    use lean_obj::Value as _;
    // `{ : Stream.Buffer }`: `⟨ByteArray.empty, 0⟩`.
    let empty = || {
        lean_obj::Obj::new_ctor(
            0,
            [
                lean_calls::init::prelude::BYTE_ARRAY_EMPTY
                    .get()
                    .clone()
                    .into_obj(),
                lean_obj::Nat::from_u64(0).into_obj(),
            ],
            0,
        )
        .finish()
    };
    let b_in = lean_calls::init::system::st::prim_mk_ref::<lean_obj::Obj, lean_obj::Obj>(empty());
    let b_out = lean_calls::init::system::st::prim_mk_ref::<lean_obj::Obj, lean_obj::Obj>(empty());
    let s_in = of_buffer(b_in.into_obj());
    let s_out = of_buffer(b_out.clone().into_obj());
    let prev_in = set_stdin(s_in);
    let prev_out = set_stdout(s_out.clone());
    let prev_err = (isolate_stderr != 0).then(|| set_stderr(s_out));
    let r = lean_obj::closure::Closure::cast_ref(&act)
        .call(m, vec![])
        .map_err(Exception::from_obj);
    if let Some(p) = prev_err {
        set_stderr(p);
    }
    set_stdout(prev_out);
    set_stdin(prev_in);
    let r = r?;
    let buf = lean_calls::init::system::st::r_ref_get_(&b_out);
    let data = <lean_types::ByteArray as lean_obj::Value>::from_obj(
        buf.ctor().expect("a buffer").field(0).clone(),
    );
    let out = if lean_calls::init::data::string::basic::validate_utf8(&data) {
        lean_calls::init::prelude::of_byte_array(data)
    } else {
        let msg = lean_calls::init::util::mk_panic_message_with_decl(
            &LString::new("Init.Data.String.Basic"),
            &LString::new("String.fromUTF8!"),
            lean_obj::Nat::from_u64(193),
            lean_obj::Nat::from_u64(46),
            &LString::new("invalid UTF-8 string"),
        );
        let inst = <lean_types::init::prelude::Inhabited<LString> as lean_obj::Value>::from_obj(
            LString::new("").into_obj(),
        );
        lean_calls::init::prelude::panic_core(&inst, msg)
    };
    Ok(lean_obj::Obj::new_ctor(0, [out.into_obj(), r], 0).finish())
}
