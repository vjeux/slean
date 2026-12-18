//! Port of Lean v4.37.0's `src/Lean/Elab/PreDefinition/TerminationHint.lean` (Copyright
//! Microsoft Corporation, Apache 2.0): termination hint queries, `ensureNone`, and the
//! `[Monad m]`-generic `elabTerminationHints` as plain Rust in its callers' `TermElabM`, and
//! `TerminationBy.checkVars`.

use lean_obj::Nat;
use lean_types::OptionApi;
use lean_types::lean::elab::pre_definition::termination_hint::{
    PartialFixpointType, TerminationHints, TerminationHintsApi,
};
use lean_types::lean::expr::Expr;

/// `isInductiveFixpoint p`.
#[lean_obj::lean_export("Lean.Elab.isInductiveFixpoint", boxed, repr(x0 = u8))]
pub fn is_inductive_fixpoint(p: PartialFixpointType) -> bool {
    p == PartialFixpointType::InductiveFixpoint
}

/// `isCoinductiveFixpoint p`.
#[lean_obj::lean_export("Lean.Elab.isCoinductiveFixpoint", boxed, repr(x0 = u8))]
pub fn is_coinductive_fixpoint(p: PartialFixpointType) -> bool {
    p == PartialFixpointType::CoinductiveFixpoint
}

/// `isPartialFixpoint p`.
#[lean_obj::lean_export("Lean.Elab.isPartialFixpoint", boxed, repr(x0 = u8))]
pub fn is_partial_fixpoint(p: PartialFixpointType) -> bool {
    p == PartialFixpointType::PartialFixpoint
}

/// `isLatticeTheoretic p`: an inductive or coinductive fixpoint.
#[lean_obj::lean_export("Lean.Elab.isLatticeTheoretic", boxed, repr(x0 = u8))]
pub fn is_lattice_theoretic(p: PartialFixpointType) -> bool {
    is_inductive_fixpoint(p) || is_coinductive_fixpoint(p)
}

/// `TerminationHints.isNotNone hints`: whether any hint is given.
#[lean_obj::lean_export("Lean.Elab.TerminationHints.isNotNone", boxed)]
pub fn termination_hints_is_not_none(hints: &TerminationHints) -> bool {
    hints.termination_by_q_q().get().is_some()
        || hints.termination_by_q().get().is_some()
        || hints.decreasing_by_q().get().is_some()
        || hints.partial_fixpoint_q().get().is_some()
}

/// `TerminationHints.rememberExtraParams headerParams hints value`: the number of parameters
/// past the header (`value`'s head lambdas beyond `headerParams`, truncated at 0).
#[lean_obj::lean_export("Lean.Elab.TerminationHints.rememberExtraParams", boxed)]
pub fn termination_hints_remember_extra_params(
    header_params: &Nat,
    hints: TerminationHints,
    value: &Expr,
) -> TerminationHints {
    let extra = crate::data::vocab::expr2::get_num_head_lambdas(value).sub(header_params);
    hints.with_extra_params(extra)
}

/// `TerminationHints.ensureNone hints reason`: a warning for hints present on a function that
/// does not use them (when `warnIfRedundant`).
#[lean_obj::lean_export("Lean.Elab.TerminationHints.ensureNone", boxed)]
pub fn termination_hints_ensure_none(
    m: &mut lean_types::monad::CoreM<'_>,
    hints: TerminationHints,
    reason: lean_obj::LString,
) -> Result<(), lean_types::lean::exception::Exception> {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    use lean_types::lean::elab::pre_definition::termination_hint::{
        DecreasingByApi as _, PartialFixpointApi as _, TerminationByApi as _,
    };
    use lean_types::lean::message::{MessageData, MessageDataApi};
    let warn_redundant = hints.warn_if_redundant();
    if !warn_redundant {
        return Ok(());
    }
    let msg = |what: &str| {
        MessageData::compose(
            crate::data::vocab::message::message_of_format(Format::text(lean_obj::LString::new(
                &format!("unused {what}, function is "),
            ))),
            crate::data::vocab::message_format::string_to_message_data_port(reason.clone()),
        )
    };
    let warn = |m: &mut lean_types::monad::CoreM<'_>,
                r: &lean_types::init::prelude::Syntax,
                what: &str| {
        crate::core::rt::log::log_at(
            m,
            r,
            msg(what),
            lean_types::lean::message::MessageSeverity::Warning,
            false,
        )
    };
    match (
        hints.termination_by_q_q().get().cloned(),
        hints.termination_by_q().get().cloned(),
        hints.decreasing_by_q().get().cloned(),
        hints.partial_fixpoint_q().get().cloned(),
    ) {
        (None, None, None, None) => Ok(()),
        (None, None, Some(dec_by), None) => warn(m, dec_by.r#ref(), "`decreasing_by`"),
        (Some(term_by_q), None, None, None) => warn(m, &term_by_q, "`termination_by?`"),
        (None, Some(term_by), None, None) => warn(m, term_by.r#ref(), "`termination_by`"),
        (None, None, None, Some(pf)) => {
            let what = match pf.fixpoint_type() {
                PartialFixpointType::PartialFixpoint => "`partial_fixpoint`",
                PartialFixpointType::CoinductiveFixpoint => "`coinductive_fixpoint`",
                PartialFixpointType::InductiveFixpoint => "`inductive_fixpoint`",
            };
            warn(m, pf.r#ref(), what)
        }
        _ => warn(m, hints.r#ref(), "termination hints"),
    }
}

/// `elabTerminationHints stx` in `TermElabM` (its `[Monad m] [MonadError m]` callers' monad):
/// a `Termination.suffix` taken apart (`termination_by[?]`, `partial_fixpoint`,
/// `[co]inductive_fixpoint`, `decreasing_by`), as the compiled pattern match checks it.
pub fn elab_termination_hints_t(
    m: &mut lean_types::monad::TermM<'_>,
    stx: lean_types::init::prelude::Syntax,
) -> Result<TerminationHints, lean_types::lean::exception::Exception> {
    use crate::core::rt::CoreOps;
    use crate::core::rt::trace::TraceM;
    use lean_types::lean::exception::{Exception, ExceptionApi};
    let cell = std::cell::RefCell::new(m);
    // `throwErrorAt ref msg`: the message's context added where it is thrown.
    let throw = |r: &lean_types::init::prelude::Syntax,
                 msg: lean_types::lean::message::MessageData|
     -> Exception {
        let mut guard = cell.borrow_mut();
        let m: &mut lean_types::monad::TermM<'_> = &mut guard;
        let r = slean_init::core_data::init::prelude::replace_ref(r, &m.trace_core().ref_());
        match m.add_message_context(msg) {
            Ok(msg) => Exception::error(r, msg),
            Err(e) => e,
        }
    };
    elab_termination_hints_core(stx, &throw)
}

/// `elabTerminationHints stx`'s checks, each failure reported through `throw_at` (`throwErrorAt
/// ref msg` in the caller's monad), whose exception is returned.
fn elab_termination_hints_core(
    stx: lean_types::init::prelude::Syntax,
    throw_at: &dyn Fn(
        &lean_types::init::prelude::Syntax,
        lean_types::lean::message::MessageData,
    ) -> lean_types::lean::exception::Exception,
) -> Result<TerminationHints, lean_types::lean::exception::Exception> {
    use lean_types::Option as LOption;
    use lean_types::init::data::format::basic::{Format, FormatApi};
    use lean_types::init::prelude::{Syntax, SyntaxView};
    use lean_types::lean::elab::pre_definition::termination_hint::{
        DecreasingBy, DecreasingByApi as _, PartialFixpoint, PartialFixpointApi as _,
        TerminationBy, TerminationByApi as _,
    };
    use lean_types::prelude::*;
    let name = |s: &str| crate::elab::options::name_of(&["Lean", "Parser", "Termination", s]);
    let arg = |s: &Syntax, i: usize| {
        slean_init::core_data::init::prelude::syntax_get_arg(s, &Nat::from_u64(i as u64))
    };
    let kind_is = |s: &Syntax, k: &str| {
        slean_init::core_data::init::prelude::syntax_is_of_kind(s.clone(), &name(k))
    };
    let is_none = |s: &Syntax| slean_init::core_data::init::meta::defs::syntax_is_none(s);
    let matches_null = |s: &Syntax, n: usize| {
        slean_init::core_data::init::prelude::syntax_matches_null(
            s.clone(),
            &Nat::from_u64(n as u64),
        )
    };
    let text = |s: &str| {
        crate::data::vocab::message::message_of_format(Format::text(lean_obj::LString::new(s)))
    };
    let tsyntax = |s: Syntax| lean_types::init::prelude::TSyntax::from_obj(s.into_obj());
    if matches!(stx.view(), SyntaxView::Missing) {
        return Ok(mk_termination_hints(
            stx,
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            Nat::from_u64(0),
            true,
        ));
    }
    let unexpected_suffix = |stx: &Syntax| -> lean_types::lean::exception::Exception {
        let f = slean_init::core_data::init::data::format::syntax::syntax_format_stx(
            stx.clone(),
            LOption::none(),
            false,
        );
        let shown = slean_init::core_data::init::data::format::basic::pretty(
            f,
            slean_init::lean_globals::init::data::format::basic::DEF_WIDTH.get(),
            Nat::from_u64(0),
            Nat::from_u64(0),
        );
        let kind = slean_init::core_data::init::data::to_string::name::name_to_string(
            slean_init::core_data::init::prelude::syntax_get_kind(stx.clone()),
            true,
        );
        let msg = format!(
            "Unexpected Termination.suffix syntax: {} of kind {}",
            shown.as_str(),
            kind.as_str()
        );
        throw_at(stx, text(&msg))
    };
    if !kind_is(&stx, "suffix") {
        return Err(unexpected_suffix(&stx));
    }
    // `$[$t?]?`
    let t_opt = arg(&stx, 0);
    let t: Option<Syntax> = if is_none(&t_opt) {
        None
    } else if matches_null(&t_opt, 1) {
        Some(arg(&t_opt, 0))
    } else {
        return Err(unexpected_suffix(&stx));
    };
    // `$[$d?:decreasingBy]?`
    let d_opt = arg(&stx, 1);
    let d: Option<Syntax> = if is_none(&d_opt) {
        None
    } else if matches_null(&d_opt, 1) {
        let d = arg(&d_opt, 0);
        if !kind_is(&d, "decreasingBy") {
            return Err(unexpected_suffix(&stx));
        }
        Some(d)
    } else {
        return Err(unexpected_suffix(&stx));
    };
    let termination_by_q_q = match &t {
        Some(t) if kind_is(t, "terminationBy?") => LOption::some(t.clone()),
        _ => LOption::none(),
    };
    let unexpected_term_by = |t: &Syntax| {
        throw_at(
            t,
            crate::data::vocab::message_format::string_to_message_data_port(
                lean_obj::LString::new("unexpected `termination_by` syntax"),
            ),
        )
    };
    // `$[monotonicity $_]?` is a null node with nothing or two arguments
    let monotonicity_ok = |t: &Syntax| {
        let o = arg(t, 1);
        is_none(&o) || matches_null(&o, 2)
    };
    let termination_by_q: LOption<TerminationBy> = match &t {
        None => LOption::none(),
        Some(t) if kind_is(t, "terminationBy") => {
            let s_opt = arg(t, 1);
            let structural = if is_none(&s_opt) {
                false
            } else if matches_null(&s_opt, 1) {
                true
            } else {
                return Err(unexpected_term_by(t));
            };
            let binders = arg(t, 2);
            if matches_null(&binders, 2) {
                let vars = arg(&binders, 0);
                if matches_null(&vars, 0) {
                    return Err(throw_at(
                        t,
                        crate::data::vocab::message_format::string_to_message_data_port(
                            lean_obj::LString::new(
                                "no extra parameters bounds, please omit the `=>`",
                            ),
                        ),
                    ));
                }
                let vars = slean_init::core_data::init::prelude::syntax_get_args(&vars);
                LOption::some(TerminationBy::mk(
                    t.clone(),
                    structural,
                    lean_obj::Value::into_obj(vars),
                    tsyntax(arg(t, 3)),
                    false,
                ))
            } else if matches_null(&binders, 0) {
                LOption::some(TerminationBy::mk(
                    t.clone(),
                    structural,
                    lean_obj::Value::into_obj(lean_obj::LArray::<Syntax>::new()),
                    tsyntax(arg(t, 3)),
                    false,
                ))
            } else {
                return Err(unexpected_term_by(t));
            }
        }
        Some(t) if kind_is(t, "terminationBy?") => LOption::none(),
        Some(t)
            if (kind_is(t, "partialFixpoint")
                || kind_is(t, "coinductiveFixpoint")
                || kind_is(t, "inductiveFixpoint"))
                && monotonicity_ok(t) =>
        {
            LOption::none()
        }
        Some(t) => {
            return Err(unexpected_term_by(t));
        }
    };
    let partial_fixpoint_q: LOption<PartialFixpoint> = match &t {
        Some(t) => {
            let ty = if kind_is(t, "partialFixpoint") {
                Some(PartialFixpointType::PartialFixpoint)
            } else if kind_is(t, "coinductiveFixpoint") {
                Some(PartialFixpointType::CoinductiveFixpoint)
            } else if kind_is(t, "inductiveFixpoint") {
                Some(PartialFixpointType::InductiveFixpoint)
            } else {
                None
            };
            match ty {
                None => LOption::none(),
                Some(ty) => {
                    let o = arg(t, 1);
                    if is_none(&o) {
                        LOption::some(PartialFixpoint::mk(t.clone(), LOption::none(), ty))
                    } else if matches_null(&o, 2) {
                        LOption::some(PartialFixpoint::mk(
                            t.clone(),
                            LOption::some(tsyntax(arg(&o, 1))),
                            ty,
                        ))
                    } else {
                        LOption::none()
                    }
                }
            }
        }
        None => LOption::none(),
    };
    let decreasing_by_q: LOption<DecreasingBy> = match d {
        None => LOption::none(),
        Some(d) => {
            if kind_is(&d, "decreasingBy") {
                LOption::some(DecreasingBy::mk(d.clone(), tsyntax(arg(&d, 1))))
            } else {
                return Err(throw_at(
                    &d,
                    crate::data::vocab::message_format::string_to_message_data_port(
                        lean_obj::LString::new("unexpected `decreasing_by` syntax"),
                    ),
                ));
            }
        }
    };
    Ok(mk_termination_hints(
        stx,
        termination_by_q_q,
        termination_by_q,
        partial_fixpoint_q,
        decreasing_by_q,
        Nat::from_u64(0),
        true,
    ))
}

/// `elabTerminationHints stx` in any `[Monad m] [MonadError m]` (the compiled generic definition,
/// which callers in other modules reach): the hints in `pure`, or the first failed check's
/// `throwErrorAt ref msg` in `m`.
#[lean_obj::lean_export("Lean.Elab.elabTerminationHints", erased = [0], red_arg(x1, x2, x3))]
pub fn elab_termination_hints_generic(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_error: lean_types::lean::exception::MonadError<lean_obj::Obj>,
    stx: lean_types::init::prelude::TSyntax,
) -> lean_obj::Obj {
    use lean_obj::Value as _;
    use lean_types::init::prelude::{ApplicativeApi as _, MonadApi as _, PureApi as _};
    let stx = lean_types::init::prelude::Syntax::from_obj(stx.into_obj());
    use lean_types::lean::exception::{Exception, ExceptionApi as _};
    let failure: std::cell::RefCell<
        Option<(
            lean_types::init::prelude::Syntax,
            lean_types::lean::message::MessageData,
        )>,
    > = std::cell::RefCell::new(None);
    let record = |r: &lean_types::init::prelude::Syntax,
                  msg: lean_types::lean::message::MessageData|
     -> Exception {
        failure.borrow_mut().get_or_insert((r.clone(), msg.clone()));
        Exception::error(r.clone(), msg)
    };
    // not a Lean exception: the checks' own failure, which `record` built, thrown below.
    match elab_termination_hints_core(stx, &record) {
        Ok(hints) => {
            lean_obj::closure::Closure::cast_ref(inst_monad.to_applicative().to_pure().pure())
                .apply2(lean_obj::Obj::boxed(0), lean_obj::Value::into_obj(hints))
        }
        Err(_) => {
            let (r, msg) = failure
                .borrow_mut()
                .take()
                .expect("a failed check reports its error");
            crate::env::exception::throw_error_at(inst_monad, inst_error, r, msg)
        }
    }
}

/// Version-neutral `TerminationHints.mk` (`warnIfRedundant` arrived in v4.35; spec 036 FR4).
fn mk_termination_hints(
    r#ref: lean_types::init::prelude::Syntax,
    termination_by_q_q: lean_types::Option<lean_types::init::prelude::Syntax>,
    termination_by_q: lean_types::Option<
        lean_types::lean::elab::pre_definition::termination_hint::TerminationBy,
    >,
    partial_fixpoint_q: lean_types::Option<
        lean_types::lean::elab::pre_definition::termination_hint::PartialFixpoint,
    >,
    decreasing_by_q: lean_types::Option<
        lean_types::lean::elab::pre_definition::termination_hint::DecreasingBy,
    >,
    extra_params: Nat,
    warn_if_redundant: bool,
) -> TerminationHints {
    use lean_types::lean::elab::pre_definition::termination_hint::TerminationHintsApi;
    let _ = warn_if_redundant;

    TerminationHints::mk(
        r#ref,
        termination_by_q_q,
        termination_by_q,
        partial_fixpoint_q,
        decreasing_by_q,
        extra_params,
        warn_if_redundant,
    )
}

/// `TerminationHints.none`: no hints (`Inhabited`'s default as well).
#[lean_obj::lean_export(
    "Lean.Elab.TerminationHints.none",
    module = "Lean.Elab.PreDefinition.TerminationHint"
)]
pub fn termination_hints_none() -> TerminationHints {
    // version-diff 4.34..4.35 (V4_35): the field added in v4.35 is gated where the hints are
    // built (`if_else_ge_4_35!`).
    use lean_types::init::prelude::{Syntax, SyntaxApi};
    mk_termination_hints(
        Syntax::missing(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        Nat::from_u64(0),
        true,
    )
}

/// `TerminationBy.checkVars funName extraParams tb`: unless synthetic, `termination_by` binds at
/// most `extraParams` variables (with a hint when the first one names the function, as before
/// Lean v4.6.0).
#[lean_obj::lean_export("Lean.Elab.TerminationBy.checkVars", boxed)]
pub fn termination_by_check_vars(
    m: &mut lean_types::monad::MetaM<'_>,
    fun_name: lean_types::init::prelude::Name,
    extra_params: Nat,
    tb: &lean_types::lean::elab::pre_definition::termination_hint::TerminationBy,
) -> Result<(), lean_types::lean::exception::Exception> {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    use lean_types::lean::elab::pre_definition::termination_hint::TerminationByApi;
    use lean_types::lean::message::{MessageData, MessageDataApi};
    if tb.synthetic() {
        return Ok(());
    }
    let vars = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(tb.vars());
    let n = vars.len();
    if Nat::from_u64(n as u64) <= extra_params {
        return Ok(());
    }
    let s = |t: &str| {
        crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(t))
    };
    let fmt = |t: &str| {
        crate::data::vocab::message::message_of_format(Format::text(lean_obj::LString::new(t)))
    };
    // `parameters n`
    let parameters = |n: &Nat| {
        if *n == Nat::from_u64(1) {
            fmt("one parameter")
        } else {
            MessageData::compose(fmt(&n.to_string()), s(" parameters"))
        }
    };
    let head = MessageData::compose(
        parameters(&Nat::from_u64(n as u64)),
        s(" bound in `termination_by`, but the body of "),
    );
    let tail = MessageData::compose(
        MessageData::compose(
            MessageData::compose(
                crate::data::vocab::message::message_of_name(fun_name.clone()),
                s(" only binds "),
            ),
            parameters(&extra_params),
        ),
        s("."),
    );
    let mut msg = MessageData::compose(head, tail);
    if let Some(v0) = vars.get(0) {
        let v0 = lean_types::init::prelude::Syntax::from_obj(lean_obj::Value::into_obj(v0.clone()));
        if slean_init::core_data::init::prelude::syntax_is_of_kind(
            v0.clone(),
            &crate::elab::options::name_of(&["ident"]),
        ) && crate::data::data::name::is_suffix_of(
            &slean_init::core_data::init::prelude::syntax_get_id(&v0),
            &fun_name,
        ) {
            msg = MessageData::compose(
                MessageData::compose(
                    msg,
                    s(" (Since Lean v4.6.0, the `termination_by` clause no longer "),
                ),
                fmt("expects the function name here.)"),
            );
        }
    }
    crate::elab::port_util::throw_error_at(m, tb.r#ref(), msg)
}
