//! Small helpers shared by the ports: Lean's error and message functions at the monads the
//! ports run in.

use crate::core::rt::core_m::{CoreOps, CoreResult};
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;
use lean_types::prelude::*;

/// `throw (IO.userError msg)`.
pub fn io_user_error<T>(msg: &str) -> Result<T, lean_types::init::system::io_error::Error> {
    use lean_types::init::system::io_error::{Error, ErrorApi};
    Err(Error::user_error(lean_obj::LString::new(msg)))
}

/// `toString n` for a name (`Name.toString n (escape := true)`).
pub fn name_to_string(n: &lean_types::init::prelude::Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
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
                    crate::sym::names::make($s),
                    lean_types::List::nil(),
                )
            });
    )*};
}

/// `ScopedEnvExtension.add ext b kind` in `CoreM`: a global, local or scoped (current namespace)
/// entry added to the environment.
pub fn scoped_env_extension_add_core(
    c: &mut CoreM<'_>,
    ext: lean_obj::Obj,
    b: lean_obj::Obj,
    kind: lean_types::lean::attributes::AttributeKind,
) {
    use lean_types::lean::attributes::AttributeKind;
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let ext = lean_types::lean::scoped_env_extension::ScopedEnvExtension::<
        lean_obj::Obj,
        lean_obj::Obj,
        lean_obj::Obj,
    >::from_obj(ext);
    match kind {
        AttributeKind::Global => {
            c.modify_env(|env| crate::env::scoped_env_extension::add_entry(ext, env, b))
        }
        AttributeKind::Local => {
            c.modify_env(|env| crate::env::scoped_env_extension::add_local_entry(ext, env, b))
        }
        AttributeKind::Scoped => {
            let ns = c.ctx().to_cold().curr_namespace().clone();
            c.modify_env(|env| crate::env::scoped_env_extension::add_scoped_entry(ext, env, ns, b))
        }
    }
}

/// `MonadLift IO CoreM` (`liftIOCore`): an IO error becomes `Exception.error ref (toString e)`.
pub fn lift_io_core<T>(
    c: &CoreM<'_>,
    r: Result<T, lean_types::init::system::io_error::Error>,
) -> CoreResult<T> {
    use lean_types::lean::core_m::ContextApi as _;
    r.map_err(|e| {
        let msg = crate::data::vocab::message::message_of_format(
            lean_types::init::data::format::basic::Format::text(
                slean_init::system::init::system::io_error::to_string(e),
            ),
        );
        Exception::error(c.ctx().r#ref().clone(), msg)
    })
}
