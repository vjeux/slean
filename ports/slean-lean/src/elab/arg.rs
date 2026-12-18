//! Port of Lean v4.37.0's `src/Lean/Elab/Arg.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): named and positional application arguments, and their `ToString`/`ToMessageData`
//! instances (built from exported Rust functions).

use crate::core::rt::names::name as name_of;
use lean_obj::{HashEq, LArray, LString, LeanLazy, Nat, Value};
use lean_types::Boxed;
use lean_types::Prod;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::arg::{Arg, ArgApi, NamedArg, NamedArgApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_init::core_data::init::prelude::syntax_get_arg as get_arg;

type MetaResult<T> = Result<T, Exception>;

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
    // `withRef ref (throwError msg)` with slean-meta's shared MetaM `throwError`
    crate::elab::util::meta_with_ref(m, r#ref, |m| {
        crate::meta::synth_instance::throw_error(m, msg)
    })
}

/// `addNamedArg namedArgs namedArg`: `namedArgs` with `namedArg`, an error if its name is set.
#[lean_obj::lean_export("Lean.Elab.Term.addNamedArg", boxed)]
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
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    "Argument `",
                )),
                crate::data::vocab::message::message_of_name(named_arg.name().clone()),
            ),
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                "` was already set",
            )),
        );
        return throw_error_at(m, named_arg.r#ref(), msg);
    }
    Ok(named_args.push(named_arg))
}

/// `expandArgs args`: the named arguments, the positional ones, and whether `args` ends in `..`.
#[lean_obj::lean_export("Lean.Elab.Term.expandArgs", boxed)]
pub fn expand_args(
    m: &mut MetaM<'_>,
    args: LArray<Syntax>,
) -> MetaResult<Prod<LArray<NamedArg>, Prod<LArray<Arg>, Boxed<bool>>>> {
    let ellipsis = args.iter().last().is_some_and(|a| {
        name_beq(
            &slean_init::core_data::init::prelude::syntax_get_kind(a.clone()),
            ELLIPSIS.get(),
        )
    });
    let n = args.len() - ellipsis as usize;
    let mut named_args = LArray::new();
    let mut positional = LArray::new();
    for stx in args.iter().take(n) {
        let kind = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
        if name_beq(&kind, NAMED_ARGUMENT.get()) {
            let name = slean_init::core_data::init::prelude::name_erase_macro_scopes(
                &slean_init::core_data::init::prelude::syntax_get_id(
                    &slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::from_u64(1)),
                ),
            );
            let val = slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::from_u64(3));
            let arg = NamedArg::mk(stx.clone(), name, Arg::stx(val), Nat::from_u64(0));
            named_args = add_named_arg(m, named_args, arg)?;
        } else if name_beq(&kind, ELLIPSIS.get()) {
            return throw_error_at(
                m,
                stx,
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    "unexpected '..'",
                )),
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
#[lean_obj::lean_export("Lean.Elab.Term.expandApp", boxed)]
pub fn expand_app(
    m: &mut MetaM<'_>,
    stx: &Syntax,
) -> MetaResult<Prod<Syntax, Prod<LArray<NamedArg>, Prod<LArray<Arg>, Boxed<bool>>>>> {
    let r = expand_args(
        m,
        slean_init::core_data::init::prelude::syntax_get_args(&get_arg(stx, &Nat::from_u64(1))),
    )?;
    Ok(Prod::new(
        slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::from_u64(0)),
        r,
    ))
}

fn arg_to_string(a: &Arg) -> LString {
    use lean_types::lean::elab::arg::ArgView;
    match a.view() {
        ArgView::Stx { val } => {
            let f = slean_init::core_data::init::data::format::syntax::syntax_format_stx(
                val.clone(),
                lean_types::Option::none(),
                false,
            );
            slean_init::core_data::init::data::format::basic::pretty(
                f,
                slean_init::lean_globals::init::data::format::basic::DEF_WIDTH.get(),
                Nat::from_u64(0),
                Nat::from_u64(0),
            )
        }
        ArgView::Expr { val } => slean_leanobj::print::dbg_to_string(val),
        _ => unreachable!("Arg has two constructors"),
    }
}

fn arg_to_message_data(a: &Arg) -> MessageData {
    use lean_types::lean::elab::arg::ArgView;
    match a.view() {
        ArgView::Stx { val } => crate::data::vocab::message_format::of_syntax(val.clone()),
        ArgView::Expr { val } => crate::data::vocab::message_format::of_expr_port(val.clone()),
        _ => unreachable!("Arg has two constructors"),
    }
}

/// The function of `instToStringArg`: the syntax pretty-printed, or the expression's debug form.
#[lean_obj::lean_export("Lean.Elab.Term.instToStringArg._lam_0")]
pub fn inst_to_string_arg_fn(a: lean_obj::Obj) -> lean_obj::Obj {
    arg_to_string(&Arg::from_obj(a)).into_obj()
}

/// The function of `instToMessageDataArg`.
#[lean_obj::lean_export("Lean.Elab.Term.instToMessageDataArg._lam_0")]
pub fn inst_to_message_data_arg_fn(a: lean_obj::Obj) -> lean_obj::Obj {
    arg_to_message_data(&Arg::from_obj(a)).into_obj()
}

/// The function of `instToStringNamedArg`: `(name := val)`.
#[lean_obj::lean_export("Lean.Elab.Term.instToStringNamedArg._lam_0")]
pub fn inst_to_string_named_arg_fn(s: lean_obj::Obj) -> lean_obj::Obj {
    let s = NamedArg::from_obj(s);
    let n =
        slean_init::core_data::init::data::to_string::name::name_to_string(s.name().clone(), true);
    LString::new(&format!(
        "({} := {})",
        n.as_str(),
        arg_to_string(s.val()).as_str()
    ))
    .into_obj()
}

/// The function of `instToMessageDataNamedArg`: `(name := val)`.
#[lean_obj::lean_export("Lean.Elab.Term.instToMessageDataNamedArg._lam_0")]
pub fn inst_to_message_data_named_arg_fn(s: lean_obj::Obj) -> lean_obj::Obj {
    let s = NamedArg::from_obj(s);
    use lean_types::lean::message::MessageDataApi as _;
    let text =
        |t: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(t));
    let m = MessageData::compose(
        MessageData::compose(
            text("("),
            crate::data::vocab::message::message_of_name(s.name().clone()),
        ),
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
#[lean_obj::lean_export("Lean.Elab.Term.instToStringArg", module = "Lean.Elab.Arg")]
pub fn inst_to_string_arg() -> lean_obj::Obj {
    inst_paps::to_string_arg().into_obj()
}

/// `instToMessageDataArg : ToMessageData Arg`.
#[lean_obj::lean_export("Lean.Elab.Term.instToMessageDataArg", module = "Lean.Elab.Arg")]
pub fn inst_to_message_data_arg() -> lean_obj::Obj {
    inst_paps::to_message_data_arg().into_obj()
}

/// `instToStringNamedArg : ToString NamedArg`.
#[lean_obj::lean_export("Lean.Elab.Term.instToStringNamedArg", module = "Lean.Elab.Arg")]
pub fn inst_to_string_named_arg() -> lean_obj::Obj {
    inst_paps::to_string_named_arg().into_obj()
}

/// `instToMessageDataNamedArg : ToMessageData NamedArg`.
#[lean_obj::lean_export("Lean.Elab.Term.instToMessageDataNamedArg", module = "Lean.Elab.Arg")]
pub fn inst_to_message_data_named_arg() -> lean_obj::Obj {
    inst_paps::to_message_data_named_arg().into_obj()
}
