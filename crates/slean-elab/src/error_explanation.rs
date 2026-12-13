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

/// `attribute [builtin_widget_module] Lean.errorDescriptionWidget` (line 20: `Lean.Log` cannot
/// import the attribute): the widget module, defined in `Lean.Log` and computed by slean-env's
/// generated constant, registered here under its own name (`addBuiltinModule declName
/// (mkConst declName)`; arity 0: its global).
#[lean_obj::builtin_registrar(
    "Lean.Widget.addBuiltinModule",
    names = "Lean.errorDescriptionWidget",
    arity = "0",
    decl = "Lean.errorDescriptionWidget",
    lean_src = "Lean/Elab/ErrorExplanation.lean:20"
)]
pub fn error_description_widget() -> lean_obj::Obj {
    // The module built here (no generated constant on <= v4.35 or v4.37; Lean/Log.lean's
    // definition is the same in all three).
    #[allow(dead_code)] // v4.36 reads its generated constant.
    fn built() -> lean_obj::Obj {
        {
            static V: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
                let js = lean_obj::Value::into_obj(lean_obj::LString::new(
                    "\nimport { createElement } from 'react';\n\nexport default function ({ code, explanationUrl }) {\n  const sansText = { fontFamily: 'var(--vscode-font-family)' }\n\n  const codeSpan = createElement('span', {}, [\n    createElement('span', { style: sansText }, 'Error code: '), code])\n  const brSpan = createElement('span', {}, '\\n')\n  const linkSpan = createElement('span', { style: sansText },\n    createElement('a', { href: explanationUrl, target: '_blank', rel: 'noreferrer noopener' },\n      'View explanation'))\n\n  const all = createElement('div', { style: { marginTop: '1em' } }, [codeSpan, brSpan, linkSpan])\n  return all\n}",
                ));
                lean_obj::Obj::new_ctor(0, [js], 8)
                    .u64(0, 14043757810349425459u64)
                    .finish()
            });
            V.get().clone()
        }
    }
    slean_version::if_else_ge_4_36!({
        slean_version::if_else_ge_4_37!({
            built()
        } else {
            slean_env::gen_constants::c_l_lean_errordescriptionwidget()
        })
    } else {
        built()
    })
}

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
    /// `recordExtraModUseFromDecl n isMeta` (generic: `[Monad m] [MonadEnv m] [MonadTrace m]
    /// [MonadOptions m] [MonadRef m] [AddMessageContext m]`): the action.
    fn record_extra_mod_use_generic(i_monad: lean_obj::Obj, i_env: lean_obj::Obj, i_trace: lean_obj::Obj, i_opts: lean_obj::Obj, i_ref: lean_obj::Obj, i_amc: lean_obj::Obj, n: Name, is_meta: u8) -> lean_obj::Obj =
        "l_Lean_recordExtraModUseFromDecl"(_, i_monad, i_env, i_trace, i_opts, i_ref, i_amc, n, is_meta);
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
            return throw_error(m, mm);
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
                crate::log_at::log_warning_at(m, &id, mm)?;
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
            crate::log_at::log_error_at(m, &id, mm)?;
        }
    }
    let stx2 = lift_expand_named_error_macro(m, stx)?;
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
    #[lean_obj::builtin_term_elab(
        "Lean.Parser.Term.throwNamedErrorMacro",
        decl = "Lean.Elab.ErrorExplanation.elabCheckedNamedError",
        lean_src = "Lean/Elab/ErrorExplanation.lean:65"
    )]
    #[lean_obj::builtin_term_elab(
        "Lean.Parser.Term.throwNamedErrorAtMacro",
        decl = "Lean.Elab.ErrorExplanation.elabCheckedNamedError",
        lean_src = "Lean/Elab/ErrorExplanation.lean:65",
        ordinal = "1"
    )]
    #[lean_obj::builtin_term_elab(
        "Lean.Parser.Term.logNamedErrorMacro",
        decl = "Lean.Elab.ErrorExplanation.elabCheckedNamedError",
        lean_src = "Lean/Elab/ErrorExplanation.lean:65",
        ordinal = "2"
    )]
    #[lean_obj::builtin_term_elab(
        "Lean.Parser.Term.logNamedErrorAtMacro",
        decl = "Lean.Elab.ErrorExplanation.elabCheckedNamedError",
        lean_src = "Lean/Elab/ErrorExplanation.lean:65",
        ordinal = "3"
    )]
    #[lean_obj::builtin_term_elab(
        "Lean.Parser.Term.logNamedWarningMacro",
        decl = "Lean.Elab.ErrorExplanation.elabCheckedNamedError",
        lean_src = "Lean/Elab/ErrorExplanation.lean:65",
        ordinal = "4"
    )]
    #[lean_obj::builtin_term_elab(
        "Lean.Parser.Term.logNamedWarningAtMacro",
        decl = "Lean.Elab.ErrorExplanation.elabCheckedNamedError",
        lean_src = "Lean/Elab/ErrorExplanation.lean:65",
        ordinal = "5"
    )]
    pub fn elab_checked_named_error(
        m: &mut lean_types::monad::TermM<'_>,
        stx: Syntax,
        exp_type: lean_types::Option<lean_types::lean::expr::Expr>,
    ) -> Result<lean_types::lean::expr::Expr, lean_types::lean::exception::Exception> {
        super::elab_checked_named_error(m, &stx, exp_type)
    }
}

// ----- `elabRegisterErrorExplanation`

lean_obj::import! {
    /// `runTermElabM k`.
    fn cmd_run_term_elab_m(m: &mut lean_types::monad::CommandM<'_>, k: lean_obj::Obj) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> =
        "l_Lean_Elab_Command_runTermElabM___redArg"(k, m..2);
    /// The metadata's elaboration and evaluation (this module's compiled lambda).
    pap fn eval_metadata_pap(ty: lean_obj::Obj, t: lean_obj::Obj, b: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Elab_ErrorExplanation_elabRegisterErrorExplanation___lam__1___boxed" / 11;
    /// `SimplePersistentEnvExtension.getState ext env`.
    fn simple_ext_state(inst: lean_obj::Obj, ext: &lean_obj::Obj, env: lean_obj::Obj, async_mode: &lean_obj::Obj, async_decl: lean_obj::Obj) -> lean_obj::Obj =
        "l_Lean_SimplePersistentEnvExtension_getState___redArg";
}

fn msg_text(s: &str) -> lean_types::lean::message::MessageData {
    lean_calls::lean::message::string_to_message_data(lean_obj::LString::new(s))
}

fn compose_all(
    parts: Vec<lean_types::lean::message::MessageData>,
) -> lean_types::lean::message::MessageData {
    use lean_types::prelude::*;
    parts
        .into_iter()
        .reduce(lean_types::lean::message::MessageData::compose)
        .unwrap()
}

/// `elabRegisterErrorExplanation`: `register_error_explanation% id t`: the error explanation
/// `id` (two components, accessible, not yet registered) with the metadata `t` evaluates to,
/// recorded at `id`'s range in the explanations extension.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.registerErrorExplanationStx",
    decl = "Lean.Elab.ErrorExplanation.elabRegisterErrorExplanation",
    lean_src = "Lean/Elab/ErrorExplanation.lean:98"
)]
pub fn elab_register_error_explanation(
    m: &mut lean_types::monad::CommandM<'_>,
    stx: Syntax,
) -> Result<(), lean_types::lean::exception::Exception> {
    use lean_obj::Value as _;
    use lean_types::lean::elab::command::{ContextApi as _, StateApi as _};
    use lean_types::prelude::*;
    if !is_of_kind(
        &stx,
        &name(&["Lean", "Parser", "Command", "registerErrorExplanationStx"]),
    ) || !matches_null(&arg(&stx, 0), 1)
    {
        return Err(crate::exception::unsupported_syntax_exception());
    }
    let id = arg(&stx, 2);
    if !is_of_kind(&id, &name(&["ident"])) {
        return Err(crate::exception::unsupported_syntax_exception());
    }
    let (cmd, t) = (arg(&stx, 1), arg(&stx, 3));
    crate::builtin_command::with_ref_cmd(m, &cmd, |m| {
        let metadata_name = name(&["Lean", "ErrorExplanation", "Metadata"]);
        let env = m.with_state(|s| s.env().clone());
        if !lean_calls::lean::environment::contains(env, metadata_name.clone(), true) {
            return crate::syntax::throw_error_cmd::<()>(
                m,
                msg_text("To use this command, add `import Lean.ErrorExplanation` to the header of this file"),
            ).map(|_| ());
        }
        cmd_record_extra_mod_use(m, metadata_name.clone(), 1)?;
        let ty = lean_calls::lean::expr::mk_const(metadata_name, lean_types::List::nil());
        let k = eval_metadata_pap(ty.into_obj(), t.into_obj(), lean_obj::Obj::boxed(1)).into_obj();
        let metadata = cmd_run_term_elab_m(m, k)?;
        let n = get_id(&id);
        if lean_calls::lean::data::name::is_anonymous(&n) {
            let msg = compose_all(vec![
                msg_text("Invalid name for error explanation: `"),
                lean_calls::lean::message::of_syntax(id.clone()),
                msg_text("`"),
            ]);
            return crate::syntax::throw_error_at_cmd::<()>(m, &id, msg);
        }
        if lean_calls::init::prelude::has_macro_scopes(&n) {
            let msg = compose_all(vec![
                msg_text("Invalid name `"),
                lean_calls::lean::message::of_syntax(id.clone()),
                msg_text(
                    "`: Error explanations cannot have inaccessible names. This error often occurs when an error explanation is generated using a macro.",
                ),
            ]);
            return crate::syntax::throw_error_at_cmd::<()>(m, &id, msg);
        }
        if lean_calls::lean::data::name::get_num_parts(&n).to_u64() != Some(2) {
            let msg = compose_all(vec![
                msg_text("Invalid name `"),
                lean_calls::lean::message::of_name(n.clone()),
                msg_text("`: Error explanation names must have two components"),
                lean_calls::lean::message::note(msg_text(
                    "The first component of an error explanation name identifies the package from which the error originates, and the second identifies the error itself.",
                )),
            ]);
            return crate::syntax::throw_error_at_cmd::<()>(m, &id, msg);
        }
        let ext = lean_calls::lean::error_explanation::ERROR_EXPLANATION_EXT
            .get()
            .clone();
        let to_ext = ext.ctor().expect("an extension").field(0).clone();
        let async_mode = to_ext.ctor().expect("an extension").field(2).clone();
        let env = m.with_state(|s| s.env().clone());
        // `{}`: the default `NameMap` (the tree map's `leaf`).
        let state = simple_ext_state(
            lean_obj::Obj::boxed(1),
            &ext,
            env.into_obj(),
            &async_mode,
            Name::anonymous().into_obj(),
        );
        if lean_calls::lean::data::name_map::basic::name_map_contains(&state, &n) {
            let msg = compose_all(vec![
                msg_text("Cannot add explanation: An error explanation already exists for `"),
                lean_calls::lean::message::of_name(n.clone()),
                msg_text("`"),
            ]);
            return crate::syntax::throw_error_at_cmd::<()>(m, &id, msg);
        }
        let file_map = m.ctx().file_map().clone();
        let start = lean_calls::init::prelude::syntax_get_pos_q(&id, false)
            .get()
            .cloned()
            .unwrap_or_else(|| lean_types::init::prelude::PosRaw::mk(lean_obj::Nat::from_u64(0)));
        let fin = lean_calls::init::prelude::syntax_get_tail_pos_q(&id, false)
            .get()
            .cloned()
            .unwrap_or_else(|| start.clone());
        let main = m.with_state(|s| lean_calls::lean::environment::main_module(s.env()));
        let range = lean_calls::lean::data::lsp::utf16::of_string_positions(file_map, &start, &fin);
        let loc = lean_obj::Obj::new_ctor(0, [main.into_obj(), range.into_obj()], 0).finish();
        let explanation = lean_obj::Obj::new_ctor(
            0,
            [
                lean_obj::LString::new("").into_obj(),
                metadata,
                lean_obj::Obj::new_ctor(1, [loc], 0).finish(),
            ],
            0,
        )
        .finish();
        let entry = lean_obj::Obj::new_ctor(0, [n.into_obj(), explanation], 0).finish();
        m.state().update(|s| {
            let env = slean_core::rt::compat::persistent_ext_add_entry::<
                lean_obj::Obj,
                lean_obj::Obj,
                lean_obj::Obj,
            >(
                lean_obj::Value::from_obj(ext.clone()),
                s.env().clone(),
                entry.clone(),
                &lean_types::lean::environment::AsyncMode::from_obj(async_mode.clone()),
                Name::anonymous(),
                lean_types::compat::write_log_missing(),
            );
            s.with_env(env)
        });
        Ok(())
    })
}

/// `elabRegisterErrorExplanation._lam_1 ty t b`: the metadata: `t` elaborated against `ty`
/// (`ErrorExplanation.Metadata`), refused when it has synthetic sorries, then evaluated
/// (`evalExpr`, safe, `checkMeta := b`).
pub fn elab_register_error_explanation_lam_1(
    m: &mut lean_types::monad::TermM<'_>,
    ty: lean_obj::Obj,
    t: lean_obj::Obj,
    b: u8,
    _vars: &lean_obj::Obj,
) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    use lean_types::prelude::*;
    let (ty, t, b) = (
        <lean_types::lean::expr::Expr as lean_obj::Value>::from_obj(ty),
        <Syntax as lean_obj::Value>::from_obj(t),
        b != 0,
    );
    let e = lean_calls::lean::elab::term::term_elab_m::elab_term_ensuring_type(
        m,
        t,
        lean_types::Option::some(ty.clone()),
        b,
        b,
        lean_types::Option::none(),
    )?;
    if lean_calls::lean::util::sorry::expr_has_synthetic_sorry(&e) {
        return Err(crate::exception::abort_term_exception());
    }
    lean_calls::lean::meta::eval::eval_expr::<lean_obj::Obj>(m.inner_mut(), ty, e, 1, b)
}

/// `throwError msg` at `TermElabM`.
fn throw_error<T>(
    m: &mut lean_types::monad::TermM<'_>,
    msg: lean_types::lean::message::MessageData,
) -> Result<T, lean_types::lean::exception::Exception> {
    crate::throw::throw_error(m, msg)
}

/// `recordExtraModUseFromDecl n isMeta` in CommandElabM (the generic action over its instances).
fn cmd_record_extra_mod_use(
    m: &mut lean_types::monad::CommandM<'_>,
    n: Name,
    is_meta: u8,
) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    use lean_calls::lean::elab::command as c;
    use lean_obj::Value as _;
    let act = record_extra_mod_use_generic(
        c::INST_MONAD_COMMAND_ELAB_M.get().clone().into_obj(),
        c::INST_MONAD_ENV_COMMAND_ELAB_M.get().clone().into_obj(),
        c::INST_MONAD_TRACE_COMMAND_ELAB_M.get().clone().into_obj(),
        c::INST_MONAD_OPTIONS_COMMAND_ELAB_M
            .get()
            .clone()
            .into_obj(),
        c::INST_MONAD_REF_COMMAND_ELAB_M.get().clone().into_obj(),
        c::INST_ADD_MESSAGE_CONTEXT_COMMAND_ELAB_M
            .get()
            .clone()
            .into_obj(),
        n,
        is_meta,
    );
    lean_obj::closure::Closure::cast_ref(&act)
        .call(m, vec![])
        .map_err(lean_types::lean::exception::Exception::from_obj)
}

/// `recordExtraModUseFromDecl n isMeta` at `CoreM`.
pub(crate) fn core_record_extra_mod_use(
    m: &mut lean_types::monad::CoreM<'_>,
    n: Name,
    is_meta: u8,
) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    use lean_calls::lean::core_m as c;
    use lean_obj::Value as _;
    let act = record_extra_mod_use_generic(
        c::INST_MONAD_CORE_M.get().clone().into_obj(),
        c::INST_MONAD_ENV_CORE_M.get().clone().into_obj(),
        c::INST_MONAD_TRACE_CORE_M.get().clone().into_obj(),
        c::INST_MONAD_OPTIONS_CORE_M.get().clone().into_obj(),
        c::INST_MONAD_REF_CORE_M.get().clone().into_obj(),
        c::INST_ADD_MESSAGE_CONTEXT_CORE_M.get().clone().into_obj(),
        n,
        is_meta,
    );
    lean_obj::closure::Closure::cast_ref(&act)
        .call(m, vec![])
        .map_err(lean_types::lean::exception::Exception::from_obj)
}

/// `liftMacroM (expandNamedErrorMacro stx)` at `TermElabM` (`src/Lean/Elab/Util.lean`): the
/// macro run on a `Macro.Context` from the core context (reference, macro scope, quotation
/// context, recursion depths) and a `Macro.State` from the next macro scope; an unsupported
/// syntax or error exception rethrown as `liftMacroM` does; on success the expanded macro
/// declarations recorded, the next macro scope stored back and the macro's trace messages
/// logged. The context's methods are `Macro.Methods`' default: this macro calls none of them.
fn lift_expand_named_error_macro(
    m: &mut lean_types::monad::TermM<'_>,
    stx: &Syntax,
) -> Result<Syntax, lean_types::lean::exception::Exception> {
    use lean_obj::Value as _;
    use lean_types::init::prelude::{ResultView, StateApi as _};
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _, StateApi as _};
    use lean_types::lean::exception::Exception;
    use lean_types::prelude::*;
    let cctx = m.inner().inner().ctx().clone();
    let cold = cctx.to_cold().clone();
    let next = m
        .inner()
        .inner()
        .with_state(|st| st.next_macro_scope().clone());
    let methods = lean_calls::init::prelude::INST_INHABITED_METHODS_DEFAULT
        .get()
        .clone()
        .into_obj();
    let ctx = <lean_types::init::prelude::Context as lean_obj::Value>::from_obj(
        lean_obj::Obj::new_ctor(
            0,
            [
                methods,
                cold.quot_context().clone().into_obj(),
                cold.curr_macro_scope().clone().into_obj(),
                cctx.curr_rec_depth().clone().into_obj(),
                cold.max_rec_depth().clone().into_obj(),
                cctx.r#ref().clone().into_obj(),
            ],
            0,
        )
        .finish(),
    );
    let st = <lean_types::init::prelude::State as lean_obj::Value>::from_obj(
        lean_obj::Obj::new_ctor(
            0,
            [
                next.into_obj(),
                lean_obj::Obj::boxed(0),
                lean_obj::Obj::boxed(0),
            ],
            0,
        )
        .finish(),
    );
    let mut mm = crate::macro_m::MacroM::new(&ctx, st);
    let r = expand_named_error_macro(&mut mm, stx);
    let res = mm.finish(r);
    match res.view() {
        ResultView::Ok { a0, a1 } => {
            let (a, s) = (a0.clone(), a1.clone());
            for n in s.expanded_macro_decls().iter() {
                core_record_extra_mod_use(m.inner_mut().inner_mut(), n.clone(), 1)?;
            }
            let scope = s.macro_scope().clone();
            m.inner_mut()
                .inner_mut()
                .state()
                .update(|st| st.with_next_macro_scope(scope));
            let msgs: Vec<_> = s.trace_msgs().iter().cloned().collect();
            for p in msgs.into_iter().rev() {
                let (cls, msg) = (p.fst().clone(), p.snd().clone());
                if slean_core::rt::trace::is_tracing_enabled_for(m.inner().inner(), &cls) {
                    let msg = lean_calls::lean::message::string_to_message_data(msg);
                    slean_core::rt::trace::add_trace(m, &cls, msg)?;
                }
            }
            Ok(a)
        }
        ResultView::Error { a0, .. } => match a0.view() {
            lean_types::init::prelude::ExceptionView::UnsupportedSyntax => {
                Err(crate::exception::unsupported_syntax_exception())
            }
            lean_types::init::prelude::ExceptionView::Error { a0: r, a1: msg } => {
                if msg.as_str()
                    == lean_calls::init::prelude::MAX_REC_DEPTH_ERROR_MESSAGE
                        .get()
                        .as_str()
                {
                    // `throwMaxRecDepthAt ref`: at `ref` itself, tagged `runtime.maxRecDepth`.
                    let f = lean_types::init::data::format::basic::Format::text(msg.clone());
                    let md = lean_types::lean::message::MessageData::tagged(
                        name(&["runtime", "maxRecDepth"]),
                        lean_calls::lean::message::of_format(f),
                    );
                    return Err(Exception::error(r.clone(), md));
                }
                let current = cctx.r#ref().clone();
                let r = lean_calls::init::prelude::replace_ref(r, &current);
                use slean_core::rt::trace::TraceM;
                let md = m.add_message_context(
                    lean_calls::lean::message::string_to_message_data(msg.clone()),
                )?;
                Err(Exception::error(r, md))
            }
            _ => unreachable!("a Macro.Exception"),
        },
        _ => unreachable!("an EStateM.Result"),
    }
}
