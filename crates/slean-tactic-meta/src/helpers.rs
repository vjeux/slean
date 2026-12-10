//! Small helpers shared by the ports: Lean's error and message functions at the monads the
//! ports run in.

use lean_types::init::prelude::Syntax;
use lean_types::lean::exception::Exception;
use lean_types::lean::message::MessageData;
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use slean_core::rt::core_m::{CoreOps, CoreResult};
use slean_core::rt::trace::TraceM;

/// `throwError msg` in `CoreM` (`addMessageContextPartial`).
pub fn throw_error_core<T>(c: &mut CoreM<'_>, msg: MessageData) -> CoreResult<T> {
    let r = c.ref_();
    let msg = TraceM::add_message_context(c, msg)?;
    Err(Exception::error(r, msg))
}

/// `throwErrorAt ref msg` in a traced monad: the message with its context, at `ref` (the
/// context's reference when `ref` has no position).
pub fn throw_error_at<'a, M: TraceM<'a>, T>(
    m: &mut M,
    r: &Syntax,
    msg: MessageData,
) -> CoreResult<T> {
    let r = lean_calls::init::prelude::replace_ref(r, &m.trace_core().ref_());
    let msg = m.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

/// `throw (IO.userError msg)`.
pub fn io_user_error<T>(msg: &str) -> Result<T, lean_types::init::system::io_error::Error> {
    use lean_types::init::system::io_error::{Error, ErrorApi};
    Err(Error::user_error(lean_obj::LString::new(msg)))
}

/// `toString n` for a name (`Name.toString n (escape := true)`).
pub fn name_to_string(n: &lean_types::init::prelude::Name) -> String {
    lean_calls::init::data::to_string::name::to_string(n.clone(), true)
        .as_str()
        .to_string()
}

/// `const_exprs!(TRUE_OR = "true_or")`: the closed term `mkConst n []` of each name, built once per
/// process (spec 002 FR16), as a `LeanLazy<Expr>`.
#[macro_export]
macro_rules! const_exprs {
    ($($id:ident = $s:literal),* $(,)?) => {$(
        static $id: lean_obj::statics::LeanLazy<lean_types::lean::expr::Expr> =
            lean_obj::statics::LeanLazy::new(|| {
                <lean_types::lean::expr::Expr as lean_types::lean::expr::ExprApi>::r#const(
                    slean_sym::names::make($s),
                    lean_types::List::nil(),
                )
            });
    )*};
}

/// `throwError msg` in `MetaM` (and the monads over it): an error at the current reference, with
/// the message context.
pub fn throw_error_meta<T>(
    m: &mut lean_types::monad::MetaM<'_>,
    msg: lean_types::lean::message::MessageData,
) -> slean_meta::imports::MetaResult<T> {
    let r = m.trace_core().ref_();
    let msg = m.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}
