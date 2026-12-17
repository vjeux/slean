//! Port of `Lean.Compiler.LCNF.Util` (`src/Lean/Compiler/LCNF/Util.lean`, Copyright Lean FRO,
//! Apache 2.0) on lean-obj's safe API: small helpers of the code generator (mdata relevance,
//! `lcCast` recognition, constructor arities, the runtime's builtin types).

use crate::core::rt::monad_env::get_const_info;
use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::data::kv_map::KVMap;
use lean_types::lean::declaration::{ConstantInfoView, ConstructorValApi as _};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::CoreM;
use lean_types::prelude::*;

/// `isCompilerRelevantMData _mdata`: no `MData` is preserved yet.
pub fn is_compiler_relevant_mdata(_mdata: &KVMap) -> bool {
    false
}

/// `isLcCast? e`: the cast argument of an `lcCast` application.
pub fn is_lc_cast_q(e: &Expr) -> Option<Expr> {
    // `e.isAppOfArity ``lcCast 3`.
    let mut args = 0usize;
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        args += 1;
        f = r#fn;
    }
    let ExprView::Const { decl_name, .. } = f.view() else {
        return None;
    };
    if args != 3 || !is_simple(decl_name, "lcCast") {
        return None;
    }
    match e.view() {
        ExprView::App { arg, .. } => Some(arg.clone()),
        _ => None,
    }
}

/// `n == .str .anonymous s`.
fn is_simple(n: &Name, s: &str) -> bool {
    match n.view() {
        NameView::Str { pre, str } => {
            matches!(pre.view(), NameView::Anonymous) && str.as_str() == s
        }
        _ => false,
    }
}

/// `getCtorArity? declName`: `numParams + numFields` of a constructor.
pub fn get_ctor_arity_q(m: &mut CoreM<'_>, decl_name: &Name) -> Result<Option<Nat>, Exception> {
    let info = get_const_info(m, decl_name.clone())?;
    let ConstantInfoView::CtorInfo { val } = info.view() else {
        return Ok(None);
    };
    Ok(Some(val.num_params().add(val.num_fields())))
}

/// The names of `builtinRuntimeTypes`, in order (each a single component but the ones with a
/// namespace).
const BUILTIN_RUNTIME_TYPES: &[&str] = &[
    "String",
    "UInt8",
    "UInt16",
    "UInt32",
    "UInt64",
    "USize",
    "Float",
    "Float32",
    "Thunk",
    "Task",
    "Array",
    "ByteArray",
    "FloatArray",
    "Nat",
    "Int",
];

/// `builtinRuntimeTypes`.
pub fn builtin_runtime_types() -> LArray<Name> {
    LArray::from_vec(
        BUILTIN_RUNTIME_TYPES
            .iter()
            .map(|s| Name::str(Name::anonymous(), LString::new(s)))
            .collect(),
    )
}

/// `isRuntimeBuiltinType declName`.
pub fn is_runtime_builtin_type(decl_name: &Name) -> bool {
    match decl_name.view() {
        NameView::Str { pre, str } if matches!(pre.view(), NameView::Anonymous) => {
            BUILTIN_RUNTIME_TYPES.contains(&str.as_str())
        }
        _ => false,
    }
}

/// Port entries of `Lean.Compiler.LCNF.Util`.
pub mod entries {
    use super::*;

    /// `isCompilerRelevantMData`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.isCompilerRelevantMData",
        boxed,
        red_arg(void),
        red_arg_boxed
    )]
    pub fn is_compiler_relevant_mdata(mdata: &KVMap) -> bool {
        super::is_compiler_relevant_mdata(mdata)
    }
    /// `isLcCast?`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.isLcCast?", boxed)]
    pub fn is_lc_cast_q(e: &Expr) -> lean_types::Option<Expr> {
        match super::is_lc_cast_q(e) {
            Some(a) => lean_types::Option::some(a),
            None => lean_types::Option::none(),
        }
    }
    /// `getCtorArity?`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.getCtorArity?", boxed)]
    pub fn get_ctor_arity_q(
        m: &mut CoreM<'_>,
        decl_name: Name,
    ) -> Result<lean_types::Option<Nat>, Exception> {
        Ok(match super::get_ctor_arity_q(m, &decl_name)? {
            Some(a) => lean_types::Option::some(a),
            None => lean_types::Option::none(),
        })
    }
    /// `builtinRuntimeTypes`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.builtinRuntimeTypes",
        module = "Lean.Compiler.LCNF.Util"
    )]
    pub fn builtin_runtime_types() -> LArray<Name> {
        super::builtin_runtime_types()
    }
    /// `isRuntimeBuiltinType`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.isRuntimeBuiltinType", boxed)]
    pub fn is_runtime_builtin_type(decl_name: &Name) -> bool {
        super::is_runtime_builtin_type(decl_name)
    }
}
