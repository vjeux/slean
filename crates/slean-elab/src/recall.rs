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
    LeanLazy::new(|| crate::quot::name(&["Lean", "Parser", "Command", "recallQuestionCmd"]));
static K_IDENT: LeanLazy<Name> = LeanLazy::new(|| crate::quot::name(&["ident"]));

fn text(s: &str) -> MessageData {
    lean_calls::lean::message::string_to_message_data(LString::new(s))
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
            lean_calls::lean::message::of_const_name(n.clone(), false),
        ),
        text("`"),
    );
    let msg = slean_core::rt::monad_env::mk_unknown_identifier_message(&env(m), msg, n);
    crate::command::throw_error(m, msg)
}

/// `getConstInfo n` at `CommandElabM` (Lean/MonadEnv.lean).
fn get_const_info(m: &mut CommandM<'_>, n: &Name) -> R<ConstantInfo> {
    match lean_calls::lean::environment::environment_find_q_(env(m), n.clone(), false)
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
    let Some(val) = lean_calls::lean::environment::find_const_val_q(env(m), n.clone(), false)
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
        lean_calls::lean::local_context::EMPTY.get().clone(),
        lean_types::Option::none(),
        expr,
        false,
        false,
    );
    crate::info_tree::main::push_info_leaf(m, Info::of_term_info(info));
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
    let unlocked = lean_calls::lean::environment::unlock_async(saved.clone());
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
    Ok(T::from_obj(crate::command::lift_term_elab_m(
        m,
        c.into_obj(),
    )?))
}

/// `mkRecallSuggestion declName` (private): `recall <signature>`, the constant delaborated with
/// its signature (no universes) and pretty-printed at the default width.
pub fn mk_recall_suggestion(m: &mut MetaM<'_>, decl_name: Name) -> R<LString> {
    use lean_types::lean::level::{Level, LevelApi as _};
    let decl = slean_core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let levels: Vec<Level> = lean_calls::lean::declaration::level_params(&decl)
        .iter()
        .map(|p| Level::param(p.clone()))
        .collect();
    let e = Expr::r#const(decl_name, List::from_vec(levels));
    let r = lean_calls::lean::pretty_printer::delaborator::basic::delab_core::<Syntax>(
        m,
        e,
        lean_types::lean_std::data::tree_map::basic::TreeMap::from_obj(Obj::boxed(1)),
        delab_const_with_signature(Obj::boxed(0)).into_obj(),
    )?;
    let stx = {
        use lean_types::ProdApi as _;
        r.fst().clone()
    };
    let fmt = lean_calls::lean::pretty_printer::pp_term(
        m.inner_mut(),
        lean_types::init::prelude::TSyntax::from_obj(stx.into_obj()),
    )?;
    let sig = lean_calls::init::data::format::basic::pretty(
        fmt,
        lean_calls::init::data::format::basic::DEF_WIDTH.get(),
        lean_obj::Nat::small(0),
        lean_obj::Nat::small(0),
    );
    Ok(LString::new(&format!("recall {}", sig.as_str())))
}

/// `elabRecall?` (`recall? id`): a `recall` suggestion with the constant's signature.
pub fn elab_recall_q(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
    use crate::quot::{arg, get_id, is_of_kind};
    use lean_types::lean::meta::try_this::{
        Suggestion, SuggestionApi as _, SuggestionText, SuggestionTextApi as _,
    };
    if !is_of_kind(&stx, K_RECALL_QUESTION.get()) {
        return Err(crate::exception::unsupported_syntax_exception());
    }
    let id = arg(&stx, 1);
    if !is_of_kind(&id, K_IDENT.get()) {
        return Err(crate::exception::unsupported_syntax_exception());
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
            lean_calls::lean::meta::tactic::try_this::add_suggestion(
                tm.inner_mut().inner_mut(),
                tk,
                s,
                lean_types::Option::some(orig_span),
                LString::new("Try this:"),
                lean_types::Option::none(),
                4,
                lean_calls::lean::message::NIL.get().clone(),
            )
        })?;
        Ok(())
    })
}
