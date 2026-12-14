//! Kernel exceptions (`kernel/kernel_exception.h` of Lean v4.36.0) and their conversion to
//! `Except Kernel.Exception α` values (`catch_kernel_exceptions`).

use crate::environment::Environment;
use crate::local_ctx::LocalCtx;
use crate::obj::ObjExt as _;
use crate::obj::{Obj, mk_string};

/// A C++ kernel exception. The variants hold the same objects the C++ classes copy.
pub enum KernelError {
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
    ExcessiveMemory,
    DeepRecursion,
    Interrupted,
    /// spec 014 FR15: the reference kernel stopped a check past its handoff budget
    /// ([`crate::interrupt::with_handoff`]) for the fast kernel to take it over. Never reported:
    /// the caller that set the budget catches it.
    Handoff,
}

/// Results of kernel operations.
pub type R<T> = Result<T, Box<KernelError>>;

/// `kernel_exception(env, msg)`: reported as `Kernel.Exception.other msg`.
pub fn other(_env: &Environment, msg: &str) -> Box<KernelError> {
    Box::new(KernelError::Other(msg.to_string()))
}

/// A plain C++ `exception(msg)`.
pub fn exception(msg: &str) -> Box<KernelError> {
    Box::new(KernelError::Other(msg.to_string()))
}

impl KernelError {
    pub fn unknown_constant(env: &Environment, n: &Obj) -> Box<KernelError> {
        Box::new(KernelError::UnknownConstant {
            env: env.obj().clone(),
            name: n.clone(),
        })
    }
    pub fn already_declared(env: &Environment, n: &Obj) -> Box<KernelError> {
        Box::new(KernelError::AlreadyDeclared {
            env: env.obj().clone(),
            name: n.clone(),
        })
    }
    pub fn definition_type_mismatch(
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
    pub fn declaration_has_metavars(env: &Environment, n: &Obj, e: &Obj) -> Box<KernelError> {
        Box::new(KernelError::DeclHasMVars {
            env: env.obj().clone(),
            name: n.clone(),
            expr: e.clone(),
        })
    }
    pub fn declaration_has_free_vars(env: &Environment, n: &Obj, e: &Obj) -> Box<KernelError> {
        Box::new(KernelError::DeclHasFVars {
            env: env.obj().clone(),
            name: n.clone(),
            expr: e.clone(),
        })
    }
    pub fn function_expected(env: &Environment, lctx: &LocalCtx, e: &Obj) -> Box<KernelError> {
        Box::new(KernelError::FunExpected {
            env: env.obj().clone(),
            lctx: lctx.obj().clone(),
            expr: e.clone(),
        })
    }
    pub fn type_expected(env: &Environment, lctx: &LocalCtx, e: &Obj) -> Box<KernelError> {
        Box::new(KernelError::TypeExpected {
            env: env.obj().clone(),
            lctx: lctx.obj().clone(),
            expr: e.clone(),
        })
    }
    pub fn def_type_mismatch(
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
    pub fn expr_type_mismatch(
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
    pub fn app_type_mismatch(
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
    pub fn invalid_proj(env: &Environment, lctx: &LocalCtx, proj: &Obj) -> Box<KernelError> {
        Box::new(KernelError::InvalidProj {
            env: env.obj().clone(),
            lctx: lctx.obj().clone(),
            proj: proj.clone(),
        })
    }
    pub fn theorem_type_is_not_prop(env: &Environment, n: &Obj, ty: &Obj) -> Box<KernelError> {
        Box::new(KernelError::ThmTypeIsNotProp {
            env: env.obj().clone(),
            name: n.clone(),
            ty: ty.clone(),
        })
    }

    /// The `Except.error (Kernel.Exception ...)` object (`catch_kernel_exceptions`): the
    /// exception constructor is allocated first, then the `Except.error` cell.
    pub fn into_except(self) -> Obj {
        use KernelError::*;
        let ex = match self {
            UnknownConstant { env, name } => Obj::mk_cnstr(0, &[&env, &name]),
            AlreadyDeclared { env, name } => Obj::mk_cnstr(1, &[&env, &name]),
            DeclTypeMismatch {
                env,
                decl,
                given_type,
            } => Obj::mk_cnstr(2, &[&env, &decl, &given_type]),
            DeclHasMVars { env, name, expr } => Obj::mk_cnstr(3, &[&env, &name, &expr]),
            DeclHasFVars { env, name, expr } => Obj::mk_cnstr(4, &[&env, &name, &expr]),
            FunExpected { env, lctx, expr } => Obj::mk_cnstr(5, &[&env, &lctx, &expr]),
            TypeExpected { env, lctx, expr } => Obj::mk_cnstr(6, &[&env, &lctx, &expr]),
            LetTypeMismatch {
                env,
                lctx,
                name,
                given_type,
                expected_type,
            } => Obj::mk_cnstr(7, &[&env, &lctx, &name, &given_type, &expected_type]),
            ExprTypeMismatch {
                env,
                lctx,
                expr,
                expected_type,
            } => Obj::mk_cnstr(8, &[&env, &lctx, &expr, &expected_type]),
            AppTypeMismatch {
                env,
                lctx,
                app,
                fun_type,
                arg_type,
            } => Obj::mk_cnstr(9, &[&env, &lctx, &app, &fun_type, &arg_type]),
            InvalidProj { env, lctx, proj } => Obj::mk_cnstr(10, &[&env, &lctx, &proj]),
            ThmTypeIsNotProp { env, name, ty } => Obj::mk_cnstr(11, &[&env, &name, &ty]),
            Other(msg) => {
                let s = mk_string(&msg);
                Obj::mk_cnstr(12, &[&s])
            }
            DeterministicTimeout => Obj::boxed(13),
            ExcessiveMemory => Obj::boxed(14),
            DeepRecursion => Obj::boxed(15),
            // Caught where the budget is set; were one to escape, an interruption.
            Interrupted | Handoff => Obj::boxed(16),
        };
        Obj::mk_cnstr(0, &[&ex])
    }
}

/// `Except.ok a` (`mk_cnstr(1, a)`).
pub fn except_ok(a: &Obj) -> Obj {
    Obj::mk_cnstr(1, &[a])
}
