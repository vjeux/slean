//! Port of Lean v4.36.0's `src/Lean/Elab/Recall.lean` (Copyright Mario Carneiro, Apache 2.0):
//! the `recall` and `recall?` commands.

use lean_obj::closure::Closure;
use lean_obj::{LString, LeanLazy, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::{Name, NameApi as _, Syntax};
use lean_types::lean::declaration::ConstantInfo;
use lean_types::lean::elab::command::ContextApi as _;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi as _};
use lean_types::lean::message::{MessageData, MessageDataApi as _};
use lean_types::monad::{CommandM, MetaM};
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

lean_obj::import! {
    /// `delabConstWithSignature (universes := u)` as a delaborator.
    pap fn delab_const_with_signature(universes: Obj) -> Closure =
        "l_Lean_PrettyPrinter_Delaborator_delabConstWithSignature___boxed" / 8;
}

static K_RECALL_QUESTION: LeanLazy<Name> =
    LeanLazy::new(|| crate::elab::quot::name(&["Lean", "Parser", "Command", "recallQuestionCmd"]));
static K_IDENT: LeanLazy<Name> = LeanLazy::new(|| crate::elab::quot::name(&["ident"]));

fn text(s: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
}

fn env(m: &CommandM<'_>) -> lean_types::lean::environment::LeanEnvironment {
    use lean_types::lean::elab::command::StateApi as _;
    m.with_state(|s| s.env().clone())
}

/// `throwUnknownConstant n` at `CommandElabM`: `Unknown constant `n``, tagged as an unknown
/// identifier, thrown with the command's error context (`throwErrorAt (← getRef)`).
fn throw_unknown_constant<T>(m: &mut CommandM<'_>, n: &Name) -> R<T> {
    let msg = MessageData::compose(
        MessageData::compose(
            text("Unknown constant `"),
            crate::data::vocab::message_format::of_const_name_port(n.clone(), false),
        ),
        text("`"),
    );
    let msg = crate::core::rt::monad_env::mk_unknown_identifier_message(&env(m), msg, n);
    crate::elab::command::throw_error(m, msg)
}

/// `getConstInfo n` at `CommandElabM` (Lean/MonadEnv.lean).
fn get_const_info(m: &mut CommandM<'_>, n: &Name) -> R<ConstantInfo> {
    match crate::env::environment::find_q(env(m), n.clone(), false)
        .get()
        .cloned()
    {
        Some(c) => Ok(c),
        None => throw_unknown_constant(m, n),
    }
}

/// `mkConstWithLevelParams n` at `CommandElabM` (`getConstVal`, then the constant at its own
/// universe parameters).
fn mk_const_with_level_params(m: &mut CommandM<'_>, n: &Name) -> R<Expr> {
    use lean_types::lean::declaration::ConstantValApi as _;
    use lean_types::lean::level::{Level, LevelApi as _};
    let Some(val) = crate::env::environment::find_const_val_q(env(m), n.clone(), false)
        .get()
        .cloned()
    else {
        return throw_unknown_constant(m, n);
    };
    let levels: Vec<Level> = val
        .level_params()
        .iter()
        .map(|p| Level::param(p.clone()))
        .collect();
    Ok(Expr::r#const(n.clone(), List::from_vec(levels)))
}

/// `addConstInfo stx n` at `CommandElabM`: the constant's term info leaf (`elaborator :=
/// .anonymous`, the empty local context, no expected type).
fn add_const_info(m: &mut CommandM<'_>, stx: &Syntax, n: &Name) -> R<()> {
    use lean_types::lean::elab::info_tree::types::{
        ElabInfo, ElabInfoApi as _, Info, InfoApi as _, TermInfo, TermInfoApi as _,
    };
    let expr = mk_const_with_level_params(m, n)?;
    let info = TermInfo::mk(
        ElabInfo::mk(Name::anonymous(), stx.clone()),
        crate::lean_globals::lean::local_context::EMPTY
            .get()
            .clone(),
        lean_types::Option::none(),
        expr,
        false,
        false,
    );
    crate::elab::info_tree::main::push_info_leaf(m, Info::of_term_info(info));
    Ok(())
}

/// `withoutModifyingEnv x` at `CommandElabM` (Lean/MonadEnv.lean): `withEnv (← getEnv).unlockAsync
/// x`, the environment put back whatever `x` does.
pub(crate) fn without_modifying_env<T>(
    m: &mut CommandM<'_>,
    x: impl FnOnce(&mut CommandM<'_>) -> R<T>,
) -> R<T> {
    use lean_types::lean::elab::command::StateApi as _;
    let saved = env(m);
    let unlocked = crate::env::environment::unlock_async(saved.clone());
    m.state().update(|s| s.with_env(unlocked));
    let r = x(m);
    m.state().update(|s| s.with_env(saved));
    r
}

/// `liftTermElabM x` for a Rust `x` run at the term level.
fn lift_term_elab_m<T: Value>(
    m: &mut CommandM<'_>,
    x: impl FnOnce(&mut lean_types::monad::TermM<'_>) -> R<T> + 'static,
) -> R<T> {
    let x = std::cell::Cell::new(Some(x));
    let c = Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(0, move |tm, _| {
        let x = x.take().expect("liftTermElabM runs its action once");
        x(tm).map(Value::into_obj).map_err(Value::into_obj)
    });
    Ok(T::from_obj(crate::elab::command::lift_term_elab_m(
        m,
        c.into_obj(),
    )?))
}

/// `mkRecallSuggestion declName` (private): `recall <signature>`, the constant delaborated with
/// its signature (no universes) and pretty-printed at the default width.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Recall.0.Lean.Elab.Recall.mkRecallSuggestion",
    boxed
)]
pub fn mk_recall_suggestion(m: &mut MetaM<'_>, decl_name: Name) -> R<LString> {
    use lean_types::lean::level::{Level, LevelApi as _};
    let decl = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let levels: Vec<Level> = crate::data::vocab::declaration::level_params(&decl)
        .iter()
        .map(|p| Level::param(p.clone()))
        .collect();
    let e = Expr::r#const(decl_name, List::from_vec(levels));
    let r = crate::pp::delab_basic::entries7::delab_core(
        m,
        e,
        lean_types::lean_std::data::tree_map::basic::TreeMap::from_obj(Obj::boxed(1)),
        delab_const_with_signature(Obj::boxed(0)).into_obj(),
    )?;
    let stx = {
        use lean_types::ProdApi as _;
        r.fst().clone()
    };
    let fmt = crate::pp::pretty_printer::entries2::pp_term(
        m.inner_mut(),
        lean_types::init::prelude::TSyntax::from_obj(stx.into_obj()),
    )?;
    let sig = slean_init::core_data::init::data::format::basic::pretty(
        fmt,
        slean_init::lean_globals::init::data::format::basic::DEF_WIDTH.get(),
        lean_obj::Nat::small(0),
        lean_obj::Nat::small(0),
    );
    Ok(LString::new(&format!("recall {}", sig.as_str())))
}

/// `elabRecall?` (`recall? id`): a `recall` suggestion with the constant's signature.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.recallQuestionCmd",
    decl = "Lean.Elab.Recall.elabRecall?",
    lean_src = "Lean/Elab/Recall.lean:34"
)]
#[lean_obj::lean_export("Lean.Elab.Recall.elabRecall?", boxed)]
pub fn elab_recall_q(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
    use crate::elab::quot::{arg, get_id, is_of_kind};
    use lean_types::lean::meta::try_this::{
        Suggestion, SuggestionApi as _, SuggestionText, SuggestionTextApi as _,
    };
    if !is_of_kind(&stx, K_RECALL_QUESTION.get()) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let id = arg(&stx, 1);
    if !is_of_kind(&id, K_IDENT.get()) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let tk = arg(&stx, 0);
    let decl_name = get_id(&id);
    without_modifying_env(m, |m| {
        add_const_info(m, &id, &decl_name)?;
        get_const_info(m, &decl_name)?;
        let n = decl_name.clone();
        let suggestion: LString =
            lift_term_elab_m(m, move |tm| mk_recall_suggestion(tm.inner_mut(), n))?;
        let orig_span = m.ctx().r#ref().clone();
        let s = Suggestion::mk(
            SuggestionText::string(suggestion),
            lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::Option::none(),
        );
        lift_term_elab_m(m, move |tm| {
            crate::tactic_meta::meta::tactic::try_this::exports::add_suggestion(
                tm.inner_mut().inner_mut(),
                tk,
                s,
                lean_types::Option::some(orig_span),
                LString::new("Try this:"),
                lean_types::Option::none(),
                lean_types::lean::meta::hint::DiffGranularity::from_repr(4),
                crate::lean_globals::lean::message::NIL.get().clone(),
            )
        })?;
        Ok(())
    })
}

static K_RECALL: LeanLazy<Name> =
    LeanLazy::new(|| crate::elab::quot::name(&["Lean", "Parser", "Command", "recallCmd"]));
static K_DOC_COMMENT: LeanLazy<Name> =
    LeanLazy::new(|| crate::elab::quot::name(&["Lean", "Parser", "Command", "docComment"]));
static K_OPT_DECL_SIG: LeanLazy<Name> =
    LeanLazy::new(|| crate::elab::quot::name(&["Lean", "Parser", "Command", "optDeclSig"]));
static LINTER_UNUSED_VARIABLES: LeanLazy<Name> =
    LeanLazy::new(|| crate::elab::quot::name(&["linter", "unusedVariables"]));
static ELAB_ASYNC: LeanLazy<Name> = LeanLazy::new(|| crate::elab::quot::name(&["Elab", "async"]));

/// `withScope f x` at `CommandElabM` for an `f` changing the scope's options: `x` with the
/// current scope's options updated, the scopes put back after (also on error); no scope, no
/// change.
fn with_scope_opts<T>(
    m: &mut CommandM<'_>,
    f: impl FnOnce(lean_types::lean::data::options::Options) -> lean_types::lean::data::options::Options,
    x: impl FnOnce(&mut CommandM<'_>) -> R<T>,
) -> R<T> {
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    let scopes = m.with_state(|s| s.scopes().clone());
    let mut v: Vec<lean_types::lean::elab::command::scope::Scope> =
        scopes.iter().cloned().collect();
    let Some(h) = v.first().cloned() else {
        return x(m);
    };
    let opts = f(h.opts().clone());
    v[0] = h.with_opts(opts);
    m.state().update(|s| s.with_scopes(List::from_vec(v)));
    let r = x(m);
    m.state().update(|s| s.with_scopes(scopes));
    r
}

/// `resolveGlobalConstNoOverload id` at `CommandElabM`: the generic declaration (Rust, in
/// slean-env) run over `CommandElabM`'s instances.
fn resolve_global_const_no_overload(m: &mut CommandM<'_>, id: Syntax) -> R<Name> {
    use lean_types::lean::exception::{MonadError, MonadErrorApi as _};
    let error = MonadError::mk(
        crate::lean_globals::lean::elab::command::INST_MONAD_EXCEPT_OF_EXCEPTION_COMMAND_ELAB_M
            .get()
            .clone(),
        crate::lean_globals::lean::elab::command::INST_MONAD_REF_COMMAND_ELAB_M
            .get()
            .clone(),
        crate::lean_globals::lean::elab::command::INST_ADD_ERROR_MESSAGE_CONTEXT_COMMAND_ELAB_M
            .get()
            .clone(),
    );
    let act = crate::env::resolve_name::const_stx::resolve_global_const_no_overload(
        crate::lean_globals::lean::elab::command::INST_MONAD_COMMAND_ELAB_M
            .get()
            .clone(),
        crate::elab::command::inst_monad_resolve_name_command_elab_m(),
        crate::lean_globals::lean::elab::command::INST_MONAD_ENV_COMMAND_ELAB_M
            .get()
            .clone(),
        crate::lean_globals::lean::elab::command::INST_MONAD_OPTIONS_COMMAND_ELAB_M
            .get()
            .clone(),
        crate::lean_globals::lean::elab::command::INST_MONAD_LOG_COMMAND_ELAB_M
            .get()
            .clone(),
        crate::lean_globals::lean::elab::command::INST_ADD_MESSAGE_CONTEXT_COMMAND_ELAB_M
            .get()
            .clone(),
        error,
        id,
    );
    Closure::cast_ref(&act)
        .call(m, vec![])
        .map(Name::from_obj)
        .map_err(Exception::from_obj)
}

/// `Lean.mkFreshId` at `TermElabM`: Core's name generator's current name, the generator advanced.
fn mk_fresh_id(m: &mut lean_types::monad::TermM<'_>) -> R<Name> {
    use lean_types::init::meta_types::NameGeneratorApi as _;
    use lean_types::lean::core_m::StateApi as _;
    let core = m.inner_mut().inner_mut();
    let ngen = core.with_state(|s| s.ngen().clone());
    let r = Name::num(ngen.name_prefix().clone(), ngen.idx().clone());
    let next = ngen.clone().with_idx(lean_obj::Nat::from_u64(
        ngen.idx().to_u64().unwrap_or(u64::MAX) + 1,
    ));
    core.state().update(|s| s.with_ngen(next));
    Ok(r)
}

/// The `recall` suggestion at the command's reference (`addSuggestion stxRef suggestion
/// (origSpan? := stxRef)`), as on a type mismatch.
fn add_recall_suggestion(m: &mut MetaM<'_>, decl_name: &Name, stx_ref: &Syntax) -> R<()> {
    use lean_types::lean::meta::try_this::{
        Suggestion, SuggestionApi as _, SuggestionText, SuggestionTextApi as _,
    };
    let suggestion = mk_recall_suggestion(m, decl_name.clone())?;
    let s = Suggestion::mk(
        SuggestionText::string(suggestion),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
    );
    crate::tactic_meta::meta::tactic::try_this::exports::add_suggestion(
        m.inner_mut(),
        stx_ref.clone(),
        s,
        lean_types::Option::some(stx_ref.clone()),
        LString::new("Try this:"),
        lean_types::Option::none(),
        lean_types::lean::meta::hint::DiffGranularity::from_repr(4),
        crate::lean_globals::lean::message::NIL.get().clone(),
    )?;
    Ok(())
}

/// `levelParams.mapM fun _ => mkFreshLevelMVar`.
fn fresh_level_mvars(m: &mut MetaM<'_>, ps: &List<Name>) -> List<lean_types::lean::level::Level> {
    let mvs: Vec<_> = ps
        .iter()
        .map(|_| crate::meta::meta_basic::mk_fresh_level_mvar(m))
        .collect();
    List::from_vec(mvs)
}

/// `throwTypeMismatchError none expected given declConst`, after the `recall` suggestion.
fn suggest_and_throw_mismatch(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    stx_ref: &Syntax,
    expected: Expr,
    given: Expr,
    decl_const: Expr,
) -> R<()> {
    add_recall_suggestion(m, decl_name, stx_ref)?;
    crate::elab::term::term_elab_m::throw_type_mismatch_error(
        m,
        &lean_types::Option::none(),
        expected,
        given,
        decl_const,
        lean_types::Option::none(),
        &lean_types::Option::none(),
    )?;
    Ok(())
}

/// `elabRecall`'s check of `recall id sig := val` (its `liftTermElabM` block): the new
/// definition's type and value against the constant's, at fresh universe metavariables.
#[allow(clippy::too_many_arguments)]
fn check_recalled_value(
    tm: &mut lean_types::monad::TermM<'_>,
    info: &ConstantInfo,
    new_info: &ConstantInfo,
    info_val: Expr,
    decl_name: &Name,
    decl_const: Expr,
    stx_ref: &Syntax,
    val: &Syntax,
) -> R<()> {
    let ps = crate::data::vocab::declaration::level_params(new_info);
    let mvs = fresh_level_mvars(tm.inner_mut(), &ps);
    let info_ty = crate::data::vocab::declaration::ci_type(info);
    let new_ty = crate::data::vocab::declaration::ci_type(new_info);
    let new_type = crate::meta::level_params::exports::instantiate_level_params(
        &new_ty,
        ps.clone(),
        mvs.clone(),
    );
    if !crate::meta::basic_misc::exports::is_def_eq(tm.inner_mut(), info_ty.clone(), new_type)? {
        suggest_and_throw_mismatch(
            tm.inner_mut(),
            decl_name,
            stx_ref,
            info_ty,
            new_ty,
            decl_const.clone(),
        )?;
    }
    // `newInfo.value?.get!`
    let new_val = match crate::data::vocab::declaration::value_q(new_info.clone(), false)
        .get()
        .cloned()
    {
        Some(v) => v,
        None => lean_types::externs::init::prelude::panic_core::<Expr>(
            crate::lean_globals::lean::expr::INST_INHABITED_EXPR.get(),
            slean_init::system::init::util::mk_panic_message_with_decl(
                &LString::new("Init.Data.Option.BasicAux"),
                &LString::new("Option.get!"),
                lean_obj::Nat::small(22),
                lean_obj::Nat::small(14),
                &LString::new("value is none"),
            ),
        ),
    };
    let new_val = crate::meta::level_params::exports::instantiate_level_params(&new_val, ps, mvs);
    if !crate::meta::basic_misc::exports::is_def_eq(
        tm.inner_mut(),
        info_val.clone(),
        new_val.clone(),
    )? {
        let msg = MessageData::compose(
            MessageData::compose(
                MessageData::compose(
                    MessageData::compose(
                        MessageData::compose(
                            text("value mismatch"),
                            crate::data::vocab::message_format::indent_expr_port(decl_const),
                        ),
                        text("\nhas value"),
                    ),
                    crate::data::vocab::message_format::indent_expr_port(new_val),
                ),
                text("\nbut is expected to have value"),
            ),
            crate::data::vocab::message_format::indent_expr_port(info_val),
        );
        let val = val.clone();
        crate::elab::term::term_elab_m::with_ref(tm, &val, |tm| {
            crate::elab::term::term_elab_m::throw_error::<()>(tm, msg)
        })?;
    }
    Ok(())
}

/// `elabRecall`'s check of `recall id binders : type` (its `runTermElabM` block): the elaborated
/// signature, closed over the binders and the section variables used, against the constant's
/// type at fresh universe metavariables.
#[allow(clippy::too_many_arguments)]
fn check_recalled_type(
    tm: &mut lean_types::monad::TermM<'_>,
    vars: &lean_obj::LArray<Expr>,
    xs: &lean_obj::LArray<Expr>,
    type_stx: &Syntax,
    info: &ConstantInfo,
    decl_name: &Name,
    decl_const: &Expr,
    stx_ref: &Syntax,
) -> R<()> {
    use lean_types::lean::expr::BinderInfo;
    let xs = crate::elab::term::term_elab_m::add_auto_bound_implicits(
        tm,
        xs,
        lean_types::Option::none(),
    )?;
    let ty = crate::elab::term::term_elab_m::elab_type(tm, type_stx.clone())?;
    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(tm, false)?;
    let ty = crate::meta::binding::mk_forall_fvars(
        tm.inner_mut(),
        &xs,
        ty,
        false,
        true,
        true,
        BinderInfo::Implicit,
    )?;
    let ty = crate::meta::binding::mk_forall_fvars(
        tm.inner_mut(),
        vars,
        ty,
        true,
        true,
        true,
        BinderInfo::Implicit,
    )?;
    let ps = crate::data::vocab::declaration::level_params(info);
    let mvs = fresh_level_mvars(tm.inner_mut(), &ps);
    let info_ty = crate::data::vocab::declaration::ci_type(info);
    let info_type = crate::meta::level_params::exports::instantiate_level_params(&info_ty, ps, mvs);
    if !crate::meta::basic_misc::exports::is_def_eq(tm.inner_mut(), info_type, ty.clone())? {
        suggest_and_throw_mismatch(
            tm.inner_mut(),
            decl_name,
            stx_ref,
            info_ty,
            ty,
            decl_const.clone(),
        )?;
    }
    Ok(())
}

/// `noncomputable def $newId $sig:optDeclSig $val`, quoted as compiled (the `declId` built by
/// `Ident`'s coercion, without source information).
fn recall_def_syntax(m: &CommandM<'_>, new_id: Syntax, sig: Syntax, val: Syntax) -> Syntax {
    use lean_obj::LArray;
    let cmd = |k: &str| crate::elab::quot::name(&["Lean", "Parser", "Command", k]);
    let q = crate::elab::macro_arg_util::command_quot(m);
    let e = || q.null(vec![]);
    let modifiers = q.node(
        cmd("declModifiers"),
        vec![
            e(),
            e(),
            e(),
            e(),
            q.null(vec![
                q.node(cmd("noncomputable"), vec![q.atom("noncomputable")]),
            ]),
            e(),
            e(),
        ],
    );
    let none =
        <lean_types::init::prelude::SourceInfo as lean_types::init::prelude::SourceInfoApi>::none;
    let decl_id = Syntax::node(
        none(),
        cmd("declId"),
        LArray::from_vec(vec![
            new_id,
            Syntax::node(
                none(),
                crate::elab::quot::null_kind(),
                LArray::from_vec(vec![]),
            ),
        ]),
    );
    let def = q.node(
        cmd("definition"),
        vec![q.atom("def"), decl_id, sig, val, e()],
    );
    q.node(cmd("declaration"), vec![modifiers, def])
}

/// `elabRecall`'s body inside `withoutModifyingEnv`.
fn elab_recall_core(m: &mut CommandM<'_>, id: Syntax, sig: Syntax, val_q: Option<Syntax>) -> R<()> {
    use lean_types::lean::level::{Level, LevelApi as _};
    let decl_name = resolve_global_const_no_overload(m, id.clone())?;
    add_const_info(m, &id, &decl_name)?;
    let info = get_const_info(m, &decl_name)?;
    let levels: Vec<Level> = crate::data::vocab::declaration::level_params(&info)
        .iter()
        .map(|p| Level::param(p.clone()))
        .collect();
    let decl_const = Expr::r#const(decl_name.clone(), List::from_vec(levels));
    let stx_ref = m.ctx().r#ref().clone();
    let fresh: Name = lift_term_elab_m(m, mk_fresh_id)?;
    match val_q {
        Some(val) => {
            let Some(info_val) = crate::data::vocab::declaration::value_q(info.clone(), true)
                .get()
                .cloned()
            else {
                let msg = MessageData::compose(
                    MessageData::compose(
                        text("constant '"),
                        crate::data::vocab::message::message_of_name(decl_name.clone()),
                    ),
                    text("' has no defined value"),
                );
                return crate::elab::macro_rules::cmd_with_ref(m, &val, |m| {
                    crate::elab::command::throw_error(m, msg)
                });
            };
            let recall_name = Name::str(
                Name::anonymous(),
                LString::new(&format!(
                    "_recall_{}",
                    slean_init::core_data::init::data::to_string::name::name_to_string(fresh, true)
                        .as_str()
                )),
            );
            let new_id = Syntax::from_obj(
                slean_init::core_data::init::meta::defs::mk_ident_from(&id, recall_name, false)
                    .into_obj(),
            );
            let (nid, s, v) = (new_id.clone(), sig.clone(), val.clone());
            with_scope_opts(
                m,
                |o| crate::data::data::options::set_bool(o, ELAB_ASYNC.get().clone(), false),
                move |m| {
                    let cmd = recall_def_syntax(m, nid, s, v);
                    crate::elab::command::elab_command(m, cmd)
                },
            )?;
            let new_name = resolve_global_const_no_overload(m, new_id)?;
            let new_info = get_const_info(m, &new_name)?;
            lift_term_elab_m(m, move |tm| {
                check_recalled_value(
                    tm, &info, &new_info, info_val, &decl_name, decl_const, &stx_ref, &val,
                )
                .map(|()| Obj::boxed(0))
            })?;
            Ok(())
        }
        None => {
            let sig_parts = crate::elab::decl_util::expand_opt_decl_sig(&sig);
            let (binders, type_q) = {
                use lean_types::ProdApi as _;
                (sig_parts.fst().clone(), sig_parts.snd().get().cloned())
            };
            match type_q {
                Some(type_stx) => {
                    let binder_args = lean_obj::LArray::from_vec(crate::elab::quot::args(&binders));
                    let body = Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(
                        1,
                        move |tm, args| {
                            let vars = lean_obj::LArray::<Expr>::from_obj(args[0].clone());
                            let (type_stx, info, decl_name, decl_const, stx_ref) = (
                                type_stx.clone(),
                                info.clone(),
                                decl_name.clone(),
                                decl_const.clone(),
                                stx_ref.clone(),
                            );
                            let k = Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(
                                1,
                                move |tm, args| {
                                    let xs = lean_obj::LArray::<Expr>::cast_ref(&args[0]);
                                    check_recalled_type(
                                        tm,
                                        &vars,
                                        xs,
                                        &type_stx,
                                        &info,
                                        &decl_name,
                                        &decl_const,
                                        &stx_ref,
                                    )
                                    .map(|()| Obj::boxed(0))
                                    .map_err(Value::into_obj)
                                },
                            );
                            let binder_args = binder_args.clone();
                            let elab = Closure::from_monadic_fn_local::<
                                lean_types::monad::TermFamily,
                            >(0, move |tm, _| {
                                crate::elab::binders::elab_binders(
                                    tm,
                                    binder_args.clone(),
                                    k.clone().into_obj(),
                                )
                                .map_err(Value::into_obj)
                            });
                            crate::elab::term::term_elab_m::with_auto_bound_implicit(
                                tm,
                                elab.into_obj(),
                            )
                            .map_err(Value::into_obj)
                        },
                    );
                    crate::elab::command::run_term_elab_m(m, body.into_obj())?;
                    Ok(())
                }
                None => {
                    if crate::elab::quot::num_args(&binders) != 0 {
                        return crate::elab::command::throw_error(
                            m,
                            text("expected type after ':'"),
                        );
                    }
                    Ok(())
                }
            }
        }
    }
}

/// `elabRecall` (`recall id sig (:= val)?`): checks that the constant has this signature (and
/// value), suggesting its actual signature when the type does not match; nothing is added to the
/// environment and the unused-variables linter is off.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.recallCmd",
    decl = "Lean.Elab.Recall.elabRecall",
    lean_src = "Lean/Elab/Recall.lean:45"
)]
#[lean_obj::lean_export("Lean.Elab.Recall.elabRecall", boxed)]
pub fn elab_recall(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
    use crate::elab::quot::{arg, is_none, is_of_kind, matches_null};
    let unsupported = || Err(crate::elab::exception::unsupported_syntax_exception());
    if !is_of_kind(&stx, K_RECALL.get()) {
        return unsupported();
    }
    let d = arg(&stx, 0);
    if !is_none(&d) && !(matches_null(&d, 1) && is_of_kind(&arg(&d, 0), K_DOC_COMMENT.get())) {
        return unsupported();
    }
    let id = arg(&stx, 2);
    if !is_of_kind(&id, K_IDENT.get()) {
        return unsupported();
    }
    let sig = arg(&stx, 3);
    if !is_of_kind(&sig, K_OPT_DECL_SIG.get()) {
        return unsupported();
    }
    let v = arg(&stx, 4);
    let val_q = if is_none(&v) {
        None
    } else if matches_null(&v, 1) {
        Some(arg(&v, 0))
    } else {
        return unsupported();
    };
    with_scope_opts(
        m,
        |o| crate::data::data::options::set_bool(o, LINTER_UNUSED_VARIABLES.get().clone(), false),
        move |m| without_modifying_env(m, move |m| elab_recall_core(m, id, sig, val_q)),
    )
}
