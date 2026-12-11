//! Port of Lean v4.36.0's `src/Lean/Elab/Arg.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): named and positional application arguments, and their `ToString`/`ToMessageData`
//! instances (built from exported Rust functions).

use lean_calls::init::prelude::{
    erase_macro_scopes, get_arg, get_args, get_id, get_kind, replace_ref,
};
use lean_calls::lean::message::{of_name, string_to_message_data};
use lean_obj::{HashEq, LArray, LString, LeanLazy, Nat, Value};
use lean_types::Boxed;
use lean_types::Prod;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
use lean_types::lean::elab::arg::{Arg, ArgApi, NamedArg, NamedArgApi};
use lean_types::lean::exception::{Exception, ExceptionApi};
use lean_types::lean::message::{
    MessageData, MessageDataApi, MessageDataContext, MessageDataContextApi,
};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

type MetaResult<T> = Result<T, Exception>;

fn name_of(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)))
}

static NAMED_ARGUMENT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "namedArgument"]));
static ELLIPSIS: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "ellipsis"]));

fn name_beq(a: &Name, b: &Name) -> bool {
    <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(a.as_obj(), b.as_obj())
}

/// `throwErrorAt ref msg` in `MetaM`: the message with its full context, at `ref` (or the
/// current reference when `ref` has no position).
fn throw_error_at<T>(m: &mut MetaM<'_>, r#ref: &Syntax, msg: MessageData) -> MetaResult<T> {
    let ctx = MessageDataContext::mk(
        // `addMessageContextFull`: rendering a message is not a dependency.
        lean_calls::lean::environment::set_recording_deps(
            m.inner().with_state(|s| s.env().clone()),
            false,
        ),
        m.with_state(|s| s.mctx().clone()),
        m.ctx().lctx().clone(),
        m.inner().ctx().to_cold().options().clone(),
    );
    let msg = MessageData::with_context(ctx, msg);
    Err(Exception::error(
        replace_ref(r#ref, m.inner().ctx().r#ref()),
        msg,
    ))
}

/// `addNamedArg namedArgs namedArg`: `namedArgs` with `namedArg`, an error if its name is set.
pub fn add_named_arg(
    m: &mut MetaM<'_>,
    named_args: LArray<NamedArg>,
    named_arg: NamedArg,
) -> MetaResult<LArray<NamedArg>> {
    if named_args
        .iter()
        .any(|a| name_beq(named_arg.name(), a.name()))
    {
        let msg = MessageData::compose(
            MessageData::compose(
                string_to_message_data(LString::new("Argument `")),
                of_name(named_arg.name().clone()),
            ),
            string_to_message_data(LString::new("` was already set")),
        );
        return throw_error_at(m, named_arg.r#ref(), msg);
    }
    Ok(named_args.push(named_arg))
}

/// `expandArgs args`: the named arguments, the positional ones, and whether `args` ends in `..`.
pub fn expand_args(
    m: &mut MetaM<'_>,
    args: LArray<Syntax>,
) -> MetaResult<Prod<LArray<NamedArg>, Prod<LArray<Arg>, Boxed<bool>>>> {
    let ellipsis = args
        .iter()
        .last()
        .is_some_and(|a| name_beq(&get_kind(a.clone()), ELLIPSIS.get()));
    let n = args.len() - ellipsis as usize;
    let mut named_args = LArray::new();
    let mut positional = LArray::new();
    for stx in args.iter().take(n) {
        let kind = get_kind(stx.clone());
        if name_beq(&kind, NAMED_ARGUMENT.get()) {
            let name = erase_macro_scopes(&get_id(&get_arg(stx, &Nat::from_u64(1))));
            let val = get_arg(stx, &Nat::from_u64(3));
            let arg = NamedArg::mk(stx.clone(), name, Arg::stx(val), Nat::from_u64(0));
            named_args = add_named_arg(m, named_args, arg)?;
        } else if name_beq(&kind, ELLIPSIS.get()) {
            return throw_error_at(
                m,
                stx,
                string_to_message_data(LString::new("unexpected '..'")),
            );
        } else {
            positional = positional.push(Arg::stx(stx.clone()));
        }
    }
    Ok(Prod::new(
        named_args,
        Prod::new(positional, Boxed::new(ellipsis)),
    ))
}

/// `expandApp stx`: an application's function, named and positional arguments, and ellipsis.
pub fn expand_app(
    m: &mut MetaM<'_>,
    stx: &Syntax,
) -> MetaResult<Prod<Syntax, Prod<LArray<NamedArg>, Prod<LArray<Arg>, Boxed<bool>>>>> {
    let r = expand_args(m, get_args(&get_arg(stx, &Nat::from_u64(1))))?;
    Ok(Prod::new(get_arg(stx, &Nat::from_u64(0)), r))
}

fn arg_to_string(a: &Arg) -> LString {
    use lean_types::lean::elab::arg::ArgView;
    match a.view() {
        ArgView::Stx { val } => {
            let f = lean_calls::init::data::format::syntax::format_stx(
                val.clone(),
                lean_types::Option::none(),
                false,
            );
            lean_calls::init::data::format::basic::pretty(
                f,
                lean_calls::init::data::format::basic::DEF_WIDTH.get(),
                Nat::from_u64(0),
                Nat::from_u64(0),
            )
        }
        ArgView::Expr { val } => lean_calls::lean::expr::dbg_to_string(val),
        _ => unreachable!("Arg has two constructors"),
    }
}

fn arg_to_message_data(a: &Arg) -> MessageData {
    use lean_types::lean::elab::arg::ArgView;
    match a.view() {
        ArgView::Stx { val } => lean_calls::lean::message::of_syntax(val.clone()),
        ArgView::Expr { val } => lean_calls::lean::message::of_expr(val.clone()),
        _ => unreachable!("Arg has two constructors"),
    }
}

/// The function of `instToStringArg`: the syntax pretty-printed, or the expression's debug form.
pub fn inst_to_string_arg_fn(a: lean_obj::Obj) -> lean_obj::Obj {
    arg_to_string(&Arg::from_obj(a)).into_obj()
}

/// The function of `instToMessageDataArg`.
pub fn inst_to_message_data_arg_fn(a: lean_obj::Obj) -> lean_obj::Obj {
    arg_to_message_data(&Arg::from_obj(a)).into_obj()
}

/// The function of `instToStringNamedArg`: `(name := val)`.
pub fn inst_to_string_named_arg_fn(s: lean_obj::Obj) -> lean_obj::Obj {
    let s = NamedArg::from_obj(s);
    let n = lean_calls::init::data::to_string::name::to_string(s.name().clone(), true);
    LString::new(&format!(
        "({} := {})",
        n.as_str(),
        arg_to_string(s.val()).as_str()
    ))
    .into_obj()
}

/// The function of `instToMessageDataNamedArg`: `(name := val)`.
pub fn inst_to_message_data_named_arg_fn(s: lean_obj::Obj) -> lean_obj::Obj {
    let s = NamedArg::from_obj(s);
    use lean_types::lean::message::MessageDataApi as _;
    let text = |t: &str| string_to_message_data(LString::new(t));
    let m = MessageData::compose(
        MessageData::compose(text("("), of_name(s.name().clone())),
        text(" := "),
    );
    MessageData::compose(
        MessageData::compose(m, arg_to_message_data(s.val())),
        text(")"),
    )
    .into_obj()
}

mod inst_paps {
    lean_obj::import! {
        pub pap fn to_string_arg() -> lean_obj::closure::Closure = "l_Lean_Elab_Term_instToStringArg___lam__0" / 1;
        pub pap fn to_message_data_arg() -> lean_obj::closure::Closure = "l_Lean_Elab_Term_instToMessageDataArg___lam__0" / 1;
        pub pap fn to_string_named_arg() -> lean_obj::closure::Closure = "l_Lean_Elab_Term_instToStringNamedArg___lam__0" / 1;
        pub pap fn to_message_data_named_arg() -> lean_obj::closure::Closure = "l_Lean_Elab_Term_instToMessageDataNamedArg___lam__0" / 1;
    }
}

/// `instToStringArg : ToString Arg` (a one-method class: the instance is its function).
pub fn inst_to_string_arg() -> lean_obj::Obj {
    inst_paps::to_string_arg().into_obj()
}

/// `instToMessageDataArg : ToMessageData Arg`.
pub fn inst_to_message_data_arg() -> lean_obj::Obj {
    inst_paps::to_message_data_arg().into_obj()
}

/// `instToStringNamedArg : ToString NamedArg`.
pub fn inst_to_string_named_arg() -> lean_obj::Obj {
    inst_paps::to_string_named_arg().into_obj()
}

/// `instToMessageDataNamedArg : ToMessageData NamedArg`.
pub fn inst_to_message_data_named_arg() -> lean_obj::Obj {
    inst_paps::to_message_data_named_arg().into_obj()
}
