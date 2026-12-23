//! Kernel exceptions (`kernel/kernel_exception.h` of Lean v4.37.0) and their conversion to
//! `Except Kernel.Exception α` values (`catch_kernel_exceptions`).

use crate::environment::Environment;
use crate::local_ctx::LocalCtx;
use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::{Except, ExceptApi as _};
use lean_types::lean::environment::{Exception, ExceptionApi as _};

/// A C++ kernel exception. The variants hold the same objects the C++ classes copy.
pub(crate) enum KernelError {
    UnknownConstant {
        env: Obj,
        name: Obj,
    },
    AlreadyDeclared {
        env: Obj,
        name: Obj,
    },
    DeclTypeMismatch {
        env: Obj,
        decl: Obj,
        given_type: Obj,
    },
    DeclHasMVars {
        env: Obj,
        name: Obj,
        expr: Obj,
    },
    DeclHasFVars {
        env: Obj,
        name: Obj,
        expr: Obj,
    },
    FunExpected {
        env: Obj,
        lctx: Obj,
        expr: Obj,
    },
    TypeExpected {
        env: Obj,
        lctx: Obj,
        expr: Obj,
    },
    LetTypeMismatch {
        env: Obj,
        lctx: Obj,
        name: Obj,
        given_type: Obj,
        expected_type: Obj,
    },
    ExprTypeMismatch {
        env: Obj,
        lctx: Obj,
        expr: Obj,
        expected_type: Obj,
    },
    AppTypeMismatch {
        env: Obj,
        lctx: Obj,
        app: Obj,
        fun_type: Obj,
        arg_type: Obj,
    },
    InvalidProj {
        env: Obj,
        lctx: Obj,
        proj: Obj,
    },
    ThmTypeIsNotProp {
        env: Obj,
        name: Obj,
        ty: Obj,
    },
    /// A C++ `exception` (including a plain `kernel_exception(env, msg)`).
    Other(String),
    DeterministicTimeout,
    DeepRecursion,
    /// The check ran out of its thread's stack, or had too little of it to start: made again on a large
    /// one ([`crate::stack`]), and `deepRecursion` if that runs out too.
    OutOfStack,
    ExcessiveMemory,
    Interrupted,
}

/// Results of kernel operations.
pub(crate) type R<T> = Result<T, Box<KernelError>>;

/// `kernel_exception(env, msg)`: reported as `Kernel.Exception.other msg`.
pub(crate) fn other(_env: &Environment, msg: &str) -> Box<KernelError> {
    // The fast kernel's name for the anonymous one (`ANON_CONST_MARKER`), as Lean prints it.
    let msg = msg.replace("'\0'", "'[anonymous]'").replace("'\0.", "'");
    Box::new(KernelError::Other(msg))
}

/// A plain C++ `exception(msg)`.
pub(crate) fn exception(msg: &str) -> Box<KernelError> {
    Box::new(KernelError::Other(msg.to_string()))
}

impl KernelError {
    pub(crate) fn unknown_constant(env: &Environment, n: &Obj) -> Box<KernelError> {
        Box::new(KernelError::UnknownConstant {
            env: env.obj().clone(),
            name: n.clone(),
        })
    }
    pub(crate) fn already_declared(env: &Environment, n: &Obj) -> Box<KernelError> {
        Box::new(KernelError::AlreadyDeclared {
            env: env.obj().clone(),
            name: n.clone(),
        })
    }
    pub(crate) fn definition_type_mismatch(
        env: &Environment,
        decl: &Obj,
        given_type: &Obj,
    ) -> Box<KernelError> {
        Box::new(KernelError::DeclTypeMismatch {
            env: env.obj().clone(),
            decl: decl.clone(),
            given_type: given_type.clone(),
        })
    }
    pub(crate) fn declaration_has_metavars(
        env: &Environment,
        n: &Obj,
        e: &Obj,
    ) -> Box<KernelError> {
        Box::new(KernelError::DeclHasMVars {
            env: env.obj().clone(),
            name: n.clone(),
            expr: e.clone(),
        })
    }
    pub(crate) fn declaration_has_free_vars(
        env: &Environment,
        n: &Obj,
        e: &Obj,
    ) -> Box<KernelError> {
        Box::new(KernelError::DeclHasFVars {
            env: env.obj().clone(),
            name: n.clone(),
            expr: e.clone(),
        })
    }
    pub(crate) fn function_expected(
        env: &Environment,
        lctx: &LocalCtx,
        e: &Obj,
    ) -> Box<KernelError> {
        Box::new(KernelError::FunExpected {
            env: env.obj().clone(),
            lctx: lctx.obj().clone(),
            expr: e.clone(),
        })
    }
    pub(crate) fn type_expected(env: &Environment, lctx: &LocalCtx, e: &Obj) -> Box<KernelError> {
        Box::new(KernelError::TypeExpected {
            env: env.obj().clone(),
            lctx: lctx.obj().clone(),
            expr: e.clone(),
        })
    }
    pub(crate) fn def_type_mismatch(
        env: &Environment,
        lctx: &LocalCtx,
        n: &Obj,
        given: &Obj,
        expected: &Obj,
    ) -> Box<KernelError> {
        Box::new(KernelError::LetTypeMismatch {
            env: env.obj().clone(),
            lctx: lctx.obj().clone(),
            name: n.clone(),
            given_type: given.clone(),
            expected_type: expected.clone(),
        })
    }
    pub(crate) fn expr_type_mismatch(
        env: &Environment,
        lctx: &LocalCtx,
        e: &Obj,
        expected: &Obj,
    ) -> Box<KernelError> {
        Box::new(KernelError::ExprTypeMismatch {
            env: env.obj().clone(),
            lctx: lctx.obj().clone(),
            expr: e.clone(),
            expected_type: expected.clone(),
        })
    }
    pub(crate) fn app_type_mismatch(
        env: &Environment,
        lctx: &LocalCtx,
        app: &Obj,
        fun_type: &Obj,
        arg_type: &Obj,
    ) -> Box<KernelError> {
        Box::new(KernelError::AppTypeMismatch {
            env: env.obj().clone(),
            lctx: lctx.obj().clone(),
            app: app.clone(),
            fun_type: fun_type.clone(),
            arg_type: arg_type.clone(),
        })
    }
    pub(crate) fn invalid_proj(env: &Environment, lctx: &LocalCtx, proj: &Obj) -> Box<KernelError> {
        Box::new(KernelError::InvalidProj {
            env: env.obj().clone(),
            lctx: lctx.obj().clone(),
            proj: proj.clone(),
        })
    }
    pub(crate) fn theorem_type_is_not_prop(
        env: &Environment,
        n: &Obj,
        ty: &Obj,
    ) -> Box<KernelError> {
        Box::new(KernelError::ThmTypeIsNotProp {
            env: env.obj().clone(),
            name: n.clone(),
            ty: ty.clone(),
        })
    }

    /// The `Except.error (Kernel.Exception ...)` object (`catch_kernel_exceptions`): the
    /// exception constructor is allocated first, then the `Except.error` cell.
    pub(crate) fn into_except(self) -> Obj {
        use KernelError::*;
        fn t<T: Value>(o: Obj) -> T {
            T::from_obj(o)
        }
        let ex = match self {
            UnknownConstant { env, name } => Exception::unknown_constant(t(env), t(name)),
            AlreadyDeclared { env, name } => Exception::already_declared(t(env), t(name)),
            DeclTypeMismatch {
                env,
                decl,
                given_type,
            } => Exception::decl_type_mismatch(t(env), t(decl), t(given_type)),
            DeclHasMVars { env, name, expr } => {
                Exception::decl_has_m_vars(t(env), t(name), t(expr))
            }
            DeclHasFVars { env, name, expr } => {
                Exception::decl_has_f_vars(t(env), t(name), t(expr))
            }
            FunExpected { env, lctx, expr } => Exception::fun_expected(t(env), t(lctx), t(expr)),
            TypeExpected { env, lctx, expr } => Exception::type_expected(t(env), t(lctx), t(expr)),
            LetTypeMismatch {
                env,
                lctx,
                name,
                given_type,
                expected_type,
            } => Exception::let_type_mismatch(
                t(env),
                t(lctx),
                t(name),
                t(given_type),
                t(expected_type),
            ),
            ExprTypeMismatch {
                env,
                lctx,
                expr,
                expected_type,
            } => Exception::expr_type_mismatch(t(env), t(lctx), t(expr), t(expected_type)),
            AppTypeMismatch {
                env,
                lctx,
                app,
                fun_type,
                arg_type,
            } => Exception::app_type_mismatch(t(env), t(lctx), t(app), t(fun_type), t(arg_type)),
            InvalidProj { env, lctx, proj } => Exception::invalid_proj(t(env), t(lctx), t(proj)),
            ThmTypeIsNotProp { env, name, ty } => {
                Exception::thm_type_is_not_prop(t(env), t(name), t(ty))
            }
            Other(msg) => Exception::other(LString::new(&msg)),
            DeterministicTimeout => Exception::deterministic_timeout(),
            DeepRecursion | OutOfStack => Exception::deep_recursion(),
            ExcessiveMemory => Exception::excessive_memory(),
            Interrupted => Exception::interrupted(),
        };
        Except::<Exception, Obj>::error(ex).into_obj()
    }
}

/// `Except.ok a`.
pub(crate) fn except_ok(a: &Obj) -> Obj {
    Except::<Exception, Obj>::ok(a.clone()).into_obj()
}
