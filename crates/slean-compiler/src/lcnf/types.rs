//! Port of `Lean.Compiler.LCNF.Types` (`src/Lean/Compiler/LCNF/Types.lean`, Copyright Lean FRO,
//! Apache 2.0) on lean-obj's safe API: LCNF types' erased/any markers, type joins, type-former and
//! predicate tests, class tests, boxed names and the impure phase's scalar/object types.

use lean_obj::{LString, Nat};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::lean::level::LevelView;
use lean_types::monad::CoreM;
use lean_types::prelude::*;

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

fn konst(parts: &[&str]) -> Expr {
    Expr::r#const(name(parts), lean_types::List::nil())
}

/// `erasedExpr`: `lcErased`.
pub fn erased_expr() -> Expr {
    konst(&["lcErased"])
}

/// `anyExpr`: `lcAny`.
pub fn any_expr() -> Expr {
    konst(&["lcAny"])
}

/// `Expr.isVoid`.
pub fn is_void(e: &Expr) -> bool {
    lean_calls::lean::expr::is_app_of(e, &name(&["lcVoid"]))
}

/// `Expr.isErased`.
pub fn is_erased(e: &Expr) -> bool {
    lean_calls::lean::expr::is_app_of(e, &name(&["lcErased"]))
}

/// `Expr.isAny`.
pub fn is_any(e: &Expr) -> bool {
    lean_calls::lean::expr::is_app_of(e, &name(&["lcAny"]))
}

fn is_sort_zero(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Sort { u } if matches!(u.view(), LevelView::Zero))
}

/// `isPropFormerTypeQuick`: `Prop` under foralls, syntactically.
pub fn is_prop_former_type_quick(e: &Expr) -> bool {
    match e.view() {
        ExprView::ForallE { body, .. } => is_prop_former_type_quick(body),
        _ => is_sort_zero(e),
    }
}

fn beq(a: &Expr, b: &Expr) -> bool {
    lean_calls::lean::expr::eqv(a, b)
}

fn head_beta(e: &Expr) -> Expr {
    lean_calls::lean::expr::head_beta(e.clone())
}

/// `joinTypes a b`: `joinTypes? a b`, else `lcAny`.
pub fn join_types(a: &Expr, b: &Expr) -> Expr {
    join_types_q(a, b).unwrap_or_else(any_expr)
}

/// `joinTypes? a b`: the least LCNF type above both, `◾` when either is erased.
pub fn join_types_q(a: &Expr, b: &Expr) -> Option<Expr> {
    if is_erased(a) || is_erased(b) {
        return Some(erased_expr());
    }
    if beq(a, b) {
        return Some(a.clone());
    }
    let a2 = head_beta(a);
    let b2 = head_beta(b);
    if !beq(a, &a2) || !beq(b, &b2) {
        return join_types_q(&a2, &b2);
    }
    match (a.view(), b.view()) {
        (ExprView::Mdata { expr: a, .. }, _) => join_types_q(a, b),
        (_, ExprView::Mdata { expr: b, .. }) => join_types_q(a, b),
        (ExprView::App { r#fn: f, arg: x }, ExprView::App { r#fn: g, arg: y }) => {
            match (join_types_q(f, g), join_types_q(x, y)) {
                (Some(h), Some(z)) => Some(Expr::app(h, z)),
                _ => Some(any_expr()),
            }
        }
        (
            ExprView::ForallE {
                binder_name: n,
                binder_type: d1,
                body: b1,
                ..
            },
            ExprView::ForallE {
                binder_type: d2,
                body: b2,
                ..
            },
        ) => match join_types_q(d1, d2) {
            Some(d) => Some(Expr::forall_e(
                n.clone(),
                d,
                join_types(b1, b2),
                BinderInfo::Default,
            )),
            None => Some(any_expr()),
        },
        (
            ExprView::Lam {
                binder_name: n,
                binder_type: d1,
                body: b1,
                ..
            },
            ExprView::Lam {
                binder_type: d2,
                body: b2,
                ..
            },
        ) => match join_types_q(d1, d2) {
            Some(d) => Some(Expr::lam(
                n.clone(),
                d,
                join_types(b1, b2),
                BinderInfo::Default,
            )),
            None => Some(any_expr()),
        },
        _ => Some(any_expr()),
    }
}

/// `isTypeFormerType type`: a sort under foralls (an LCNF type).
pub fn is_type_former_type(ty: &Expr) -> bool {
    let t = head_beta(ty);
    match t.view() {
        ExprView::Sort { .. } => true,
        ExprView::ForallE { body, .. } => is_type_former_type(body),
        _ => false,
    }
}

/// `instantiateForall type ps`: the LCNF forall's body instantiated with `ps`.
pub fn instantiate_forall(m: &mut CoreM<'_>, ty: &Expr, ps: &[Expr]) -> Result<Expr, Exception> {
    let mut ty = ty.clone();
    for p in ps {
        let t = head_beta(&ty);
        match t.view() {
            ExprView::ForallE { body, .. } => ty = lean_calls::lean::expr::instantiate1(body, p),
            _ => {
                let msg = lean_calls::lean::message::string_to_message_data(LString::new(
                    "invalid instantiateForall, too many parameters",
                ));
                return Err(throw_core_error(m, msg));
            }
        }
    }
    Ok(ty)
}

/// `throwError msg` in `CoreM`: the message under `addMessageContextPartial`, at the current
/// reference.
fn throw_core_error(m: &mut CoreM<'_>, msg: lean_types::lean::message::MessageData) -> Exception {
    use slean_core::rt::core_m::CoreOps;
    use slean_core::rt::trace::TraceM;
    match m.add_message_context(msg) {
        Ok(msg) => Exception::error(m.ref_(), msg),
        Err(e) => e,
    }
}

/// `isPredicateType type`: `Prop` under foralls.
pub fn is_predicate_type(ty: &Expr) -> bool {
    let t = head_beta(ty);
    match t.view() {
        ExprView::ForallE { body, .. } => is_predicate_type(body),
        _ => is_sort_zero(&t),
    }
}

/// `maybeTypeFormerType type`: a type former type, or `◾` under foralls.
pub fn maybe_type_former_type(ty: &Expr) -> bool {
    let t = head_beta(ty);
    match t.view() {
        ExprView::Sort { .. } => true,
        ExprView::ForallE { body, .. } => maybe_type_former_type(body),
        _ => is_erased(&t),
    }
}

/// `isClass? type`: the class the LCNF type is an instance of.
pub fn is_class_q(m: &mut CoreM<'_>, ty: &Expr) -> Option<Name> {
    use slean_core::rt::core_m::CoreOps;
    let f = lean_calls::lean::expr::get_app_fn(ty);
    let ExprView::Const { decl_name, .. } = f.view() else {
        return None;
    };
    lean_calls::lean::class::is_class(m.env(), decl_name).then(|| decl_name.clone())
}

/// `isArrowClass? type`: the class the type (under foralls) is an instance of.
pub fn is_arrow_class_q(m: &mut CoreM<'_>, ty: &Expr) -> Option<Name> {
    let t = head_beta(ty);
    match t.view() {
        ExprView::ForallE { body, .. } => is_arrow_class_q(m, body),
        _ => is_class_q(m, ty),
    }
}

/// `getArrowArity e`: the number of foralls.
pub fn get_arrow_arity(e: &Expr) -> Nat {
    let t = head_beta(e);
    match t.view() {
        ExprView::ForallE { body, .. } => get_arrow_arity(body).add(&Nat::small(1)),
        _ => Nat::small(0),
    }
}

/// `isInductiveWithNoCtors type`.
pub fn is_inductive_with_no_ctors(m: &mut CoreM<'_>, ty: &Expr) -> bool {
    use lean_types::lean::declaration::{ConstantInfoView, InductiveValApi as _};
    use slean_core::rt::core_m::CoreOps;
    let f = lean_calls::lean::expr::get_app_fn(ty);
    let ExprView::Const { decl_name, .. } = f.view() else {
        return false;
    };
    let found =
        lean_calls::lean::environment::environment_find_q_(m.env(), decl_name.clone(), false);
    match found.get().map(|c| c.view()) {
        // `InductiveVal.numCtors` is `ctors.length`.
        Some(ConstantInfoView::InductInfo { val }) => val.ctors().is_nil(),
        _ => false,
    }
}

/// `mkBoxedName n`: `n._boxed`.
pub fn mk_boxed_name(n: Name) -> Name {
    Name::str(n, LString::new("_boxed"))
}

/// `isBoxedName name`.
pub fn is_boxed_name(n: &Name) -> bool {
    matches!(n.view(), NameView::Str { str, .. } if str.as_str() == "_boxed")
}

/// The constant `n` without universe levels, as `ImpureType`'s match patterns test.
fn is_const0(e: &Expr, n: &[&str]) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, us } if us.is_nil() && *decl_name == name(n))
}

/// `Expr.isScalar` (ImpureType).
pub fn is_scalar(e: &Expr) -> bool {
    [
        "Float", "Float32", "UInt8", "UInt16", "UInt32", "UInt64", "USize",
    ]
    .iter()
    .any(|n| is_const0(e, &[n]))
}

/// `Expr.isObj` (ImpureType).
pub fn is_obj(e: &Expr) -> bool {
    ["obj", "tagged", "tobj", "lcVoid"]
        .iter()
        .any(|n| is_const0(e, &[n]))
}

/// `Expr.isPossibleRef` (ImpureType).
pub fn is_possible_ref(e: &Expr) -> bool {
    is_const0(e, &["obj"]) || is_const0(e, &["tobj"])
}

/// `Expr.isDefiniteRef` (ImpureType).
pub fn is_definite_ref(e: &Expr) -> bool {
    is_const0(e, &["obj"])
}

/// `Expr.boxed` (ImpureType): the boxed version of a type.
pub fn boxed(e: &Expr) -> Expr {
    if ["obj", "Float", "Float32", "UInt64"]
        .iter()
        .any(|n| is_const0(e, &[n]))
    {
        konst(&["obj"])
    } else if ["lcVoid", "tagged", "UInt8", "UInt16"]
        .iter()
        .any(|n| is_const0(e, &[n]))
    {
        konst(&["tagged"])
    } else {
        konst(&["tobj"])
    }
}

/// Port entries of `Lean.Compiler.LCNF.Types`.
pub mod entries {
    use super::*;

    /// `Expr.isVoid`.
    pub fn is_void(e: &Expr) -> bool {
        super::is_void(e)
    }
    /// `Expr.isErased`.
    pub fn is_erased(e: &Expr) -> bool {
        super::is_erased(e)
    }
    /// `Expr.isAny`.
    pub fn is_any(e: &Expr) -> bool {
        super::is_any(e)
    }
    /// `isPropFormerTypeQuick`.
    pub fn is_prop_former_type_quick(e: &Expr) -> bool {
        super::is_prop_former_type_quick(e)
    }
    /// `joinTypes`.
    pub fn join_types(a: &Expr, b: &Expr) -> Expr {
        super::join_types(a, b)
    }
    /// `joinTypes?`.
    pub fn join_types_q(a: &Expr, b: &Expr) -> lean_types::Option<Expr> {
        match super::join_types_q(a, b) {
            Some(e) => lean_types::Option::some(e),
            None => lean_types::Option::none(),
        }
    }
    /// `isTypeFormerType`.
    pub fn is_type_former_type(e: &Expr) -> bool {
        super::is_type_former_type(e)
    }
    /// `instantiateForall`.
    pub fn instantiate_forall(
        m: &mut CoreM<'_>,
        ty: Expr,
        ps: lean_obj::LArray<Expr>,
    ) -> Result<Expr, Exception> {
        super::instantiate_forall(m, &ty, &ps.iter().cloned().collect::<Vec<_>>())
    }
    /// `isPredicateType`.
    pub fn is_predicate_type(e: &Expr) -> bool {
        super::is_predicate_type(e)
    }
    /// `maybeTypeFormerType`.
    pub fn maybe_type_former_type(e: &Expr) -> bool {
        super::maybe_type_former_type(e)
    }
    /// `isClass?`.
    pub fn is_class_q(m: &mut CoreM<'_>, ty: &Expr) -> Result<lean_types::Option<Name>, Exception> {
        Ok(match super::is_class_q(m, ty) {
            Some(n) => lean_types::Option::some(n),
            None => lean_types::Option::none(),
        })
    }
    /// `isArrowClass?`.
    pub fn is_arrow_class_q(
        m: &mut CoreM<'_>,
        ty: &Expr,
    ) -> Result<lean_types::Option<Name>, Exception> {
        Ok(match super::is_arrow_class_q(m, ty) {
            Some(n) => lean_types::Option::some(n),
            None => lean_types::Option::none(),
        })
    }
    /// `getArrowArity`.
    pub fn get_arrow_arity(e: &Expr) -> Nat {
        super::get_arrow_arity(e)
    }
    /// `isInductiveWithNoCtors`.
    pub fn is_inductive_with_no_ctors(m: &mut CoreM<'_>, ty: &Expr) -> Result<bool, Exception> {
        Ok(super::is_inductive_with_no_ctors(m, ty))
    }
    /// `mkBoxedName`.
    pub fn mk_boxed_name(n: Name) -> Name {
        super::mk_boxed_name(n)
    }
    /// `isBoxedName`.
    pub fn is_boxed_name(n: &Name) -> bool {
        super::is_boxed_name(n)
    }
    /// `Expr.isScalar` (ImpureType).
    pub fn is_scalar(e: &Expr) -> bool {
        super::is_scalar(e)
    }
    /// `Expr.isObj` (ImpureType).
    pub fn is_obj(e: &Expr) -> bool {
        super::is_obj(e)
    }
    /// `Expr.isPossibleRef` (ImpureType).
    pub fn is_possible_ref(e: &Expr) -> bool {
        super::is_possible_ref(e)
    }
    /// `Expr.isDefiniteRef` (ImpureType).
    pub fn is_definite_ref(e: &Expr) -> bool {
        super::is_definite_ref(e)
    }
    /// `Expr.boxed` (ImpureType).
    pub fn boxed(e: &Expr) -> Expr {
        super::boxed(e)
    }
}
