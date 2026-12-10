//! Port of Lean v4.36.0's `src/Lean/Elab/ErrorExplanation.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on lean-obj's safe API: the named-error macros
//! (`throwNamedError`, `logNamedWarningAt`, …), expanded to calls of the named-error functions.

#![forbid(unsafe_code)]

use crate::macro_m::{MResult, MacroM};
use crate::quot::{arg, get_id, is_of_kind, matches_null, name, quote_name};
use lean_types::init::prelude::{
    Context, Exception as MacroException, Name, Result as EResult, State, Syntax,
};

fn term(k: &str) -> Name {
    name(&["Lean", "Parser", "Term", k])
}

/// The named-error macros: their syntax kind, the function they call and whether they take a
/// reference first (`…At`).
const MACROS: [(&str, &str, bool); 6] = [
    ("throwNamedErrorMacro", "throwNamedError", false),
    ("throwNamedErrorAtMacro", "throwNamedErrorAt", true),
    ("logNamedErrorMacro", "logNamedError", false),
    ("logNamedErrorAtMacro", "logNamedErrorAt", true),
    ("logNamedWarningMacro", "logNamedWarning", false),
    ("logNamedWarningAtMacro", "logNamedWarningAt", true),
];

/// `expandNamedErrorMacro stx`: ``(Lean.<fn> $[$ref]? $(quote id.getId) m! $msg)`` for an
/// interpolated-string message, ``(Lean.<fn> $[$ref]? $(quote id.getId) $msg)`` otherwise.
pub fn expand_named_error_macro(m: &mut MacroM, stx: &Syntax) -> MResult<Syntax> {
    for (kind, f, at) in MACROS {
        if !is_of_kind(stx, &term(kind)) {
            continue;
        }
        // `identWithPartialTrailingDot`: the identifier, then no trailing `.ident`.
        let (r, id, msg) = if at {
            if !matches_null(&arg(stx, 3), 0) {
                return m.throw_unsupported();
            }
            (Some(arg(stx, 1)), arg(stx, 2), arg(stx, 4))
        } else {
            if !matches_null(&arg(stx, 2), 0) {
                return m.throw_unsupported();
            }
            (None, arg(stx, 1), arg(stx, 3))
        };
        // `throwNamedError`'s interpolated-string pattern is `$id:ident $msg:interpolatedStr`.
        let interpolated = is_of_kind(&msg, &name(&["interpolatedStrKind"]))
            && (kind != "throwNamedErrorMacro" || is_of_kind(&id, &name(&["ident"])));
        let q = m.quot();
        let f_id = q.global(&format!("Lean.{f}"), name(&["Lean", f]));
        let msg = if interpolated {
            q.node(name(&["Lean", "termM!_"]), vec![q.atom("m!"), msg])
        } else {
            msg
        };
        let mut args: Vec<Syntax> = r.into_iter().collect();
        args.push(quote_name(&get_id(&id)));
        args.push(msg);
        return Ok(q.node(term("app"), vec![f_id, q.null(args)]));
    }
    m.throw_unsupported()
}

/// Port entries of `ErrorExplanation`.
pub mod entries {
    use super::*;

    /// `expandNamedErrorMacro` (a `Macro`).
    pub fn expand_named_error_macro(
        stx: Syntax,
        ctx: &Context,
        st: State,
    ) -> EResult<MacroException, State, Syntax> {
        let mut m = MacroM::new(ctx, st);
        let r = super::expand_named_error_macro(&mut m, &stx);
        m.finish(r)
    }
}

/// `macroDeclMap` (private): each named-error macro's kind to the module and the declaration
/// its expansion needs.
pub fn macro_decl_map() -> lean_obj::Obj {
    use lean_types::prelude::*;
    let pair = |a: lean_obj::Obj, b: lean_obj::Obj| lean_obj::Obj::new_ctor(0, [a, b], 0).finish();
    let entry = |kind: &str, module: &str, decl: &str| {
        pair(
            term(kind).into_obj(),
            pair(
                name(&["Lean", module]).into_obj(),
                name(&["Lean", decl]).into_obj(),
            ),
        )
    };
    let entries = vec![
        entry("throwNamedErrorMacro", "Exception", "throwNamedError"),
        entry("throwNamedErrorAtMacro", "Exception", "throwNamedErrorAt"),
        entry("logNamedErrorMacro", "Log", "logNamedError"),
        entry("logNamedErrorAtMacro", "Log", "logNamedErrorAt"),
        entry("logNamedWarningMacro", "Log", "logNamedWarning"),
        entry("logNamedWarningAtMacro", "Log", "logNamedWarningAt"),
    ];
    let l = lean_types::List::from_vec(
        entries
            .into_iter()
            .map(lean_types::Prod::<Name, lean_obj::Obj>::from_obj)
            .collect(),
    );
    lean_calls::lean_std::data::hash_map::basic::of_list(
        lean_calls::init::prelude::INST_B_EQ.get().clone(),
        lean_calls::init::prelude::INST_HASHABLE_NAME.get().clone(),
        l,
    )
    .into_obj()
}

// ----- `elabCheckedNamedError` (the named-error macros' term elaborator)

lean_obj::import! {
    /// `liftMacroM x` at `TermElabM`, as compiled `toParserDescr.process` specializes it.
    fn lift_macro_m(m: &mut lean_types::monad::TermM<'_>, x: lean_obj::Obj) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> =
        "l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_Syntax_0__Lean_Elab_Term_toParserDescr_process_spec__0___redArg"(x, m..6);
    /// `throwError msg` at `TermElabM`, as compiled `elabCheckedNamedError` specializes it.
    fn throw_error(m: &mut lean_types::monad::TermM<'_>, msg: lean_types::lean::message::MessageData) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> =
        "l_Lean_throwError___at___00Lean_Elab_ErrorExplanation_elabCheckedNamedError_spec__7___redArg"(msg, m..6);
    /// `logWarningAt ref msg` at `TermElabM`, as compiled `elabCheckedNamedError` specializes it.
    fn log_warning_at(m: &mut lean_types::monad::TermM<'_>, r#ref: &Syntax, msg: lean_types::lean::message::MessageData) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> =
        "l_Lean_logWarningAt___at___00Lean_Elab_ErrorExplanation_elabCheckedNamedError_spec__4"(r#ref, msg, m..6);
    /// `logErrorAt ref msg` at `TermElabM`, as compiled `elabCheckedNamedError` specializes it.
    fn log_error_at(m: &mut lean_types::monad::TermM<'_>, r#ref: &Syntax, msg: lean_types::lean::message::MessageData) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> =
        "l_Lean_logErrorAt___at___00Lean_Elab_ErrorExplanation_elabCheckedNamedError_spec__5"(r#ref, msg, m..6);
    /// `expandNamedErrorMacro stx` (this module's port), as a MacroM closure.
    pap fn expand_named_error_macro_pap(stx: Syntax) -> lean_obj::closure::Closure = "l_Lean_Elab_ErrorExplanation_expandNamedErrorMacro___boxed" / 3;
}

fn md(
    parts: Vec<lean_types::lean::message::MessageData>,
) -> lean_types::lean::message::MessageData {
    use lean_types::prelude::*;
    parts
        .into_iter()
        .reduce(lean_types::lean::message::MessageData::compose)
        .unwrap()
}

fn s(t: &str) -> lean_types::lean::message::MessageData {
    lean_calls::lean::message::string_to_message_data(lean_obj::LString::new(t))
}

/// The module and the declaration a named-error macro's expansion needs (`macroDeclMap`).
fn macro_decl(kind: &Name) -> Option<(Name, Name)> {
    let (module, decl) = match MACROS.iter().find(|(k, _, _)| *kind == term(k))? {
        (_, f, _) if f.starts_with("throw") => ("Exception", *f),
        (_, f, _) => ("Log", *f),
    };
    Some((name(&["Lean", module]), name(&["Lean", decl])))
}

/// `elabCheckedNamedError stx expType?`: checks the error name (an explanation registered, not
/// removed) and that the called function is imported, records the name's info, then elaborates
/// the macro's expansion.
pub fn elab_checked_named_error(
    m: &mut lean_types::monad::TermM<'_>,
    stx: &Syntax,
    exp_type: lean_types::Option<lean_types::lean::expr::Expr>,
) -> Result<lean_types::lean::expr::Expr, lean_types::lean::exception::Exception> {
    use lean_obj::Value;
    use lean_types::lean::elab::info_tree::types::{
        CompletionInfo, CompletionInfoApi as _, ErrorNameInfo, ErrorNameInfoApi as _, Info,
        InfoApi as _,
    };
    use lean_types::lean::error_explanation::{ErrorExplanationApi as _, MetadataApi as _};
    use lean_types::prelude::*;
    let kind = lean_calls::init::prelude::get_kind(stx.clone());
    if let Some((module, decl)) = macro_decl(&kind) {
        if !lean_calls::lean::environment::contains(m_env(m), decl.clone(), true) {
            let hint = lean_calls::lean::message::hint_prime(md(vec![
                s("Add `import "),
                lean_calls::lean::message::of_name(module),
                s("` to this file's header to use this macro"),
            ]));
            let mm = md(vec![
                s("The constant `"),
                lean_calls::lean::message::of_name(decl),
                s("` has not been imported"),
                hint,
            ]);
            throw_error(m, mm)?;
            unreachable!("throwError returned");
        }
    }
    let at = [
        "throwNamedErrorAtMacro",
        "logNamedErrorAtMacro",
        "logNamedWarningAtMacro",
    ]
    .iter()
    .any(|k| kind == term(k));
    let (id, num_args_expected) = if at {
        (arg(stx, 2), 5)
    } else {
        (arg(stx, 1), 4)
    };
    // The message term is removed from the span (unless it failed to parse).
    let n = crate::quot::num_args(stx);
    let span = if n == num_args_expected {
        let args: Vec<Syntax> = crate::quot::args(stx).into_iter().take(n - 1).collect();
        lean_calls::init::syntax::set_args(stx.clone(), lean_obj::LArray::from_vec(args))
    } else {
        stx.clone()
    };
    let partial_id = arg(&span, crate::quot::num_args(&span).saturating_sub(2));
    crate::info_tree::main::add_completion_info(m, CompletionInfo::error_name(span, partial_id));
    let err_name =
        lean_calls::init::prelude::erase_macro_scopes(&lean_calls::init::prelude::get_id(&id));
    crate::info_tree::main::push_info_leaf(
        m,
        Info::of_error_name_info(ErrorNameInfo::mk(id.clone(), err_name.clone())),
    );
    match lean_calls::lean::error_explanation::get_error_explanation_raw_q(m_env(m), &err_name)
        .get()
    {
        Some(explan) => {
            if let Some(v) = explan.metadata().removed_version_q().get() {
                let mm = md(vec![
                    s("The error name `"),
                    lean_calls::lean::message::of_name(err_name.clone()),
                    s("` was removed in Lean version "),
                    lean_calls::lean::message::string_to_message_data(v.clone()),
                    s(" and should not be used."),
                ]);
                log_warning_at(m, &id, mm)?;
            }
        }
        None => {
            let mm = md(vec![
                s("There is no explanation registered with the name `"),
                lean_calls::lean::message::of_name(err_name),
                s(
                    "`. Register an explanation for this error in the `Lean.ErrorExplanation` module.",
                ),
            ]);
            log_error_at(m, &id, mm)?;
        }
    }
    let stx2 = Syntax::from_obj(lift_macro_m(
        m,
        expand_named_error_macro_pap(stx.clone()).into_obj(),
    )?);
    crate::term::term_elab_m::elab_term(m, stx2, exp_type, true, true)
}

/// The environment (`getEnv` at `TermElabM`).
fn m_env(m: &mut lean_types::monad::TermM<'_>) -> lean_types::lean::environment::LeanEnvironment {
    use lean_types::lean::core_m::StateApi as _;
    m.inner().inner().with_state(|st| st.env().clone())
}

/// Port entry of `elabCheckedNamedError`.
pub mod term_entries {
    use super::*;

    /// `elabCheckedNamedError` (a `TermElab`).
    pub fn elab_checked_named_error(
        m: &mut lean_types::monad::TermM<'_>,
        stx: Syntax,
        exp_type: lean_types::Option<lean_types::lean::expr::Expr>,
    ) -> Result<lean_types::lean::expr::Expr, lean_types::lean::exception::Exception> {
        super::elab_checked_named_error(m, &stx, exp_type)
    }
}
