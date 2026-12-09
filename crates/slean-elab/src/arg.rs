//! Port of Lean v4.36.0's `src/Lean/Elab/Arg.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): named and positional application arguments. The `ToString`/`ToMessageData` instances
//! stay compiled.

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
