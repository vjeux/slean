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

use crate::core::rt::names::name;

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
    crate::data::vocab::expr::is_app_of(e, LC_VOID.get())
}

// The names `isErased`, `isAny` and `isVoid` test, built once (each test is on most types).
crate::static_name! {
    LC_ERASED = "lcErased";
    LC_ANY = "lcAny";
    LC_VOID = "lcVoid";
}

/// `Expr.isErased`.
pub fn is_erased(e: &Expr) -> bool {
    crate::data::vocab::expr::is_app_of(e, LC_ERASED.get())
}

/// `Expr.isAny`.
pub fn is_any(e: &Expr) -> bool {
    crate::data::vocab::expr::is_app_of(e, LC_ANY.get())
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
    slean_leanobj::expr_eq::expr_eqv(a, b)
}

fn head_beta(e: &Expr) -> Expr {
    crate::data::vocab::expr2::head_beta(e.clone())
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
            ExprView::ForallE { body, .. } => {
                ty = slean_leanobj::instantiate::instantiate1(body, p)
            }
            _ => {
                let msg = crate::data::vocab::message_format::string_to_message_data_port(
                    LString::new("invalid instantiateForall, too many parameters"),
                );
                return Err(throw_core_error(m, msg));
            }
        }
    }
    Ok(ty)
}

/// `throwError msg` in `CoreM`: the message under `addMessageContextPartial`, at the current
/// reference.
pub(crate) fn throw_core_error(
    m: &mut CoreM<'_>,
    msg: lean_types::lean::message::MessageData,
) -> Exception {
    use crate::core::rt::core_m::CoreOps;
    use crate::core::rt::trace::TraceM;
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
    use crate::core::rt::core_m::CoreOps;
    let f = crate::data::vocab::expr::get_app_fn(ty);
    let ExprView::Const { decl_name, .. } = f.view() else {
        return None;
    };
    crate::env::class::is_class(m.env(), decl_name).then(|| decl_name.clone())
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
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::declaration::{ConstantInfoView, InductiveValApi as _};
    let f = crate::data::vocab::expr::get_app_fn(ty);
    let ExprView::Const { decl_name, .. } = f.view() else {
        return false;
    };
    let found = crate::env::environment::find_q(m.env(), decl_name.clone(), false);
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
    #[lean_obj::lean_export("Lean.Expr.isVoid", boxed)]
    pub fn is_void(e: &Expr) -> bool {
        super::is_void(e)
    }
    /// `Expr.isErased`.
    #[lean_obj::lean_export("Lean.Expr.isErased", boxed)]
    pub fn is_erased(e: &Expr) -> bool {
        super::is_erased(e)
    }
    /// `Expr.isAny`.
    #[lean_obj::lean_export("Lean.Expr.isAny", boxed)]
    pub fn is_any(e: &Expr) -> bool {
        super::is_any(e)
    }
    /// `isPropFormerTypeQuick`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.isPropFormerTypeQuick", boxed)]
    pub fn is_prop_former_type_quick(e: &Expr) -> bool {
        super::is_prop_former_type_quick(e)
    }
    /// `joinTypes`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.joinTypes")]
    pub fn join_types(a: Expr, b: Expr) -> Expr {
        super::join_types(&a, &b)
    }
    /// `joinTypes?`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.joinTypes?")]
    pub fn join_types_q(a: Expr, b: Expr) -> lean_types::Option<Expr> {
        match super::join_types_q(&a, &b) {
            Some(e) => lean_types::Option::some(e),
            None => lean_types::Option::none(),
        }
    }
    /// `isTypeFormerType`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.isTypeFormerType", boxed)]
    pub fn is_type_former_type(e: Expr) -> bool {
        super::is_type_former_type(&e)
    }
    /// `instantiateForall`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instantiateForall", boxed)]
    pub fn instantiate_forall(
        m: &mut CoreM<'_>,
        ty: Expr,
        ps: &lean_obj::LArray<Expr>,
    ) -> Result<Expr, Exception> {
        super::instantiate_forall(m, &ty, &ps.iter().cloned().collect::<Vec<_>>())
    }
    /// `isPredicateType`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.isPredicateType", boxed)]
    pub fn is_predicate_type(e: Expr) -> bool {
        super::is_predicate_type(&e)
    }
    /// `maybeTypeFormerType`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.maybeTypeFormerType", boxed)]
    pub fn maybe_type_former_type(e: Expr) -> bool {
        super::maybe_type_former_type(&e)
    }
    /// `isClass?`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.isClass?", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn is_class_q(m: &mut CoreM<'_>, ty: &Expr) -> Result<lean_types::Option<Name>, Exception> {
        Ok(match super::is_class_q(m, ty) {
            Some(n) => lean_types::Option::some(n),
            None => lean_types::Option::none(),
        })
    }
    /// `isArrowClass?`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.isArrowClass?", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn is_arrow_class_q(
        m: &mut CoreM<'_>,
        ty: Expr,
    ) -> Result<lean_types::Option<Name>, Exception> {
        Ok(match super::is_arrow_class_q(m, &ty) {
            Some(n) => lean_types::Option::some(n),
            None => lean_types::Option::none(),
        })
    }
    /// `getArrowArity`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.getArrowArity")]
    pub fn get_arrow_arity(e: Expr) -> Nat {
        super::get_arrow_arity(&e)
    }
    /// `isInductiveWithNoCtors`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.isInductiveWithNoCtors", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn is_inductive_with_no_ctors(m: &mut CoreM<'_>, ty: &Expr) -> Result<bool, Exception> {
        Ok(super::is_inductive_with_no_ctors(m, ty))
    }
    /// `mkBoxedName`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.mkBoxedName")]
    pub fn mk_boxed_name(n: Name) -> Name {
        super::mk_boxed_name(n)
    }
    /// `isBoxedName`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.isBoxedName", boxed)]
    pub fn is_boxed_name(n: &Name) -> bool {
        super::is_boxed_name(n)
    }
    /// `Expr.isScalar` (ImpureType).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.ImpureType.Lean.Expr.isScalar", boxed)]
    pub fn is_scalar(e: &Expr) -> bool {
        super::is_scalar(e)
    }
    /// `Expr.isObj` (ImpureType).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.ImpureType.Lean.Expr.isObj", boxed)]
    pub fn is_obj(e: &Expr) -> bool {
        super::is_obj(e)
    }
    /// `Expr.isPossibleRef` (ImpureType).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.ImpureType.Lean.Expr.isPossibleRef", boxed)]
    pub fn is_possible_ref(e: &Expr) -> bool {
        super::is_possible_ref(e)
    }
    /// `Expr.isDefiniteRef` (ImpureType).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.ImpureType.Lean.Expr.isDefiniteRef", boxed)]
    pub fn is_definite_ref(e: &Expr) -> bool {
        super::is_definite_ref(e)
    }
    /// `Expr.boxed` (ImpureType).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.ImpureType.Lean.Expr.boxed", boxed)]
    pub fn boxed(e: &Expr) -> Expr {
        super::boxed(e)
    }
}

// ---------------------------------------------------------------------------------------------
// MetaM: isPropFormerType, isPropFormer, toLCNFType

use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::monad::MetaM;

type R<T> = Result<T, Exception>;

/// `withLocalDecl n bi type k` at `MetaM` (`withLocalDeclImp`, the default kind).
fn with_local_decl(
    m: &mut MetaM<'_>,
    n: Name,
    bi: BinderInfo,
    ty: Expr,
    caps: Vec<Obj>,
    k: impl Fn(&mut MetaM<'_>, &[Obj], Expr) -> R<Expr> + Send + Sync + 'static,
) -> R<Expr> {
    let c =
        Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(caps, 1, move |m, c, a| {
            k(m, c, Expr::from_obj(a[0].clone()))
                .map(Value::into_obj)
                .map_err(Value::into_obj)
        });
    ::lean_obj::retype_result(crate::meta::scoped::exports::with_local_decl_imp(
        m,
        n,
        lean_types::lean::expr::BinderInfo::from_repr(bi as u8),
        ty,
        c.into_obj(),
        lean_types::lean::local_context::LocalDeclKind::from_repr(0),
    ))
}

/// `withTransparency .all (whnf e)`.
fn whnf_all(m: &mut MetaM<'_>, e: Expr) -> R<Expr> {
    use lean_types::init::meta_types::TransparencyMode;
    use lean_types::lean::meta::basic::{ConfigApi as _, ConfigWithKeyApi as _, ContextApi as _};
    if m.ctx().keyed_config().config().transparency() == TransparencyMode::All {
        return crate::meta::whnf::exports::whnf_imp(m, e);
    }
    let kc = crate::meta::basic_state::exports::config_with_key_set_transparency(
        TransparencyMode::All,
        m.ctx().keyed_config().clone(),
    );
    let ctx = crate::core::rt::core_m::copy_of(m.ctx()).with_keyed_config(kc);
    m.with_ctx(&ctx, |m| crate::meta::whnf::exports::whnf_imp(m, e))
}

fn is_prop(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
    crate::meta::infer_type::exports::is_prop(m, e.clone())
}

/// `isPropFormerType type`: `Prop`, or `As → Prop` up to `whnfD`.
pub fn is_prop_former_type(m: &mut MetaM<'_>, ty: &Expr) -> R<bool> {
    if is_prop_former_type_quick(ty) {
        return Ok(true);
    }
    is_prop_former_type_go(m, ty.clone(), Vec::new())
}

/// `isPropFormerType.go type xs`.
fn is_prop_former_type_go(m: &mut MetaM<'_>, ty: Expr, xs: Vec<Expr>) -> R<bool> {
    if is_sort_zero(&ty) {
        return Ok(true);
    }
    if let ExprView::ForallE {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = ty.view()
    {
        let d =
            slean_leanobj::instantiate::instantiate_rev(binder_type, &LArray::from_vec(xs.clone()));
        let caps = vec![
            LArray::from_vec(xs.clone()).into_obj(),
            body.clone().into_obj(),
        ];
        let r = with_local_decl(m, binder_name.clone(), binder_info, d, caps, |m, c, x| {
            let mut xs: Vec<Expr> = LArray::<Expr>::cast_ref(&c[0]).iter().cloned().collect();
            xs.push(x);
            is_prop_former_type_go(m, Expr::from_obj(c[1].clone()), xs)
                .map(|b| Expr::from_obj(Obj::boxed(b as usize)))
        })?;
        return Ok(r.as_obj().unbox() == Some(1));
    }
    let ty = slean_leanobj::instantiate::instantiate_rev(&ty, &LArray::from_vec(xs));
    let ty = crate::meta::meta_basic::exports::whnf_d(m, ty)?;
    if is_sort_zero(&ty) {
        return Ok(true);
    }
    if matches!(ty.view(), ExprView::ForallE { .. }) {
        return is_prop_former_type_go(m, ty, Vec::new());
    }
    Ok(false)
}

/// `isPropFormer e`: `e`'s type is a proposition former type.
pub fn is_prop_former(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
    let ty = crate::meta::infer_type::exports::infer_type_imp(m, e.clone())?;
    is_prop_former_type(m, &ty)
}

/// `toLCNFType.whnfEta type`.
fn whnf_eta(m: &mut MetaM<'_>, ty: Expr) -> R<Expr> {
    let mut ty = ty;
    loop {
        let t = whnf_all(m, ty)?;
        let t2 = crate::data::vocab::expr3::eta(t.clone());
        if !beq(&t2, &t) {
            ty = t2;
        } else {
            return Ok(t);
        }
    }
}

fn abstract_(e: &Expr, xs: &[Expr]) -> Expr {
    slean_leanobj::abstract_::abstract_(e, &LArray::from_vec(xs.to_vec()))
}

/// `toLCNFType.go type`.
fn to_lcnf_type_go(m: &mut MetaM<'_>, ty: Expr) -> R<Expr> {
    if is_prop(m, &ty)? {
        return Ok(erased_expr());
    }
    let ty = whnf_eta(m, ty)?;
    match ty.view() {
        ExprView::Sort { u } => Ok(Expr::sort(u.clone())),
        ExprView::Const { .. } | ExprView::Fvar { .. } => visit_app(m, ty.clone(), Vec::new()),
        ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let (n, d, b) = (binder_name.clone(), binder_type.clone(), body.clone());
            let caps = vec![n.clone().into_obj(), d.clone().into_obj(), b.into_obj()];
            with_local_decl(m, n, binder_info, d, caps, move |m, c, x| {
                let d = to_lcnf_type_go(m, Expr::from_obj(c[1].clone()))?;
                let b = slean_leanobj::instantiate::instantiate1(Expr::cast_ref(&c[2]), &x);
                let b = to_lcnf_type_go(m, b)?;
                if is_erased(&b) {
                    Ok(b)
                } else {
                    let n = Name::from_obj(c[0].clone());
                    Ok(Expr::lam(n, d, abstract_(&b, &[x]), binder_info))
                }
            })
        }
        ExprView::ForallE { .. } => visit_forall(m, ty.clone(), Vec::new()),
        ExprView::App { .. } => {
            let f = crate::data::vocab::expr::get_app_fn(&ty);
            let args: Vec<Expr> = crate::data::vocab::expr::get_app_args(ty.clone())
                .iter()
                .cloned()
                .collect();
            visit_app(m, f, args)
        }
        ExprView::Proj {
            type_name,
            idx,
            r#struct,
        } if *type_name == name(&["Subtype"]) && *idx == Nat::small(0) => match r#struct.view() {
            // v4.37 moved `Void` to `ST.Internal.Void`.
            ExprView::App { r#fn, .. } if is_const0(r#fn, &["Void", "nonemptyType"]) => {
                Ok(konst(&["lcVoid"]))
            }
            _ => Ok(any_expr()),
        },
        _ => Ok(any_expr()),
    }
}

/// `toLCNFType.visitForall e xs`.
fn visit_forall(m: &mut MetaM<'_>, e: Expr, xs: Vec<Expr>) -> R<Expr> {
    match e.view() {
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let d = slean_leanobj::instantiate::instantiate_rev(
                binder_type,
                &LArray::from_vec(xs.clone()),
            );
            let (n, b) = (binder_name.clone(), body.clone());
            let caps = vec![
                n.clone().into_obj(),
                d.clone().into_obj(),
                b.into_obj(),
                LArray::from_vec(xs.clone()).into_obj(),
            ];
            with_local_decl(m, n, binder_info, d, caps, move |m, c, x| {
                let (d, b) = (Expr::cast_ref(&c[1]), Expr::cast_ref(&c[2]));
                let xs: Vec<Expr> = LArray::<Expr>::cast_ref(&c[3]).iter().cloned().collect();
                let is_borrowed =
                    crate::compiler_ir::compiler::borrowed_annotation::is_marked_borrowed(d);
                let mut d2 = abstract_(&to_lcnf_type_go(m, d.clone())?, &xs);
                if is_borrowed {
                    d2 = crate::compiler_ir::compiler::borrowed_annotation::mark_borrowed(d2);
                }
                let mut xs2 = xs.clone();
                xs2.push(x);
                let rest = visit_forall(m, b.clone(), xs2)?;
                Ok(Expr::forall_e(
                    Name::from_obj(c[0].clone()),
                    d2,
                    rest,
                    binder_info,
                ))
            })
        }
        _ => {
            let e = to_lcnf_type_go(
                m,
                slean_leanobj::instantiate::instantiate_rev(&e, &LArray::from_vec(xs.clone())),
            )?;
            Ok(abstract_(&e, &xs))
        }
    }
}

/// `toLCNFType.visitApp f args`.
fn visit_app(m: &mut MetaM<'_>, f: Expr, args: Vec<Expr>) -> R<Expr> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::environment::LeanEnvironmentApi as _;
    let f_new = match f.view() {
        ExprView::Const { decl_name, us } => {
            let env = m.inner().env();
            if env.is_exporting() && crate::core::private_name::is_private_name(decl_name) {
                let msg = crate::data::vocab::message_format::string_to_message_data_port(
                    LString::new("internal compiler error: private in public"),
                );
                return Err(throw_meta_error(m, msg));
            }
            let info = get_const_info(m, decl_name.clone())?;
            if !matches!(
                info.view(),
                lean_types::lean::declaration::ConstantInfoView::InductInfo { .. }
            ) {
                return Ok(any_expr());
            }
            Expr::r#const(decl_name.clone(), us.clone())
        }
        ExprView::Fvar { .. } => f.clone(),
        _ => return Ok(any_expr()),
    };
    let mut result = f_new;
    for arg in args {
        if is_prop(m, &arg)? || is_prop_former(m, &arg)? {
            result = Expr::app(result, erased_expr());
        } else if crate::meta::infer_type::exports::is_type_former(m, arg.clone())? {
            let a = to_lcnf_type_go(m, arg)?;
            result = Expr::app(result, a);
        } else {
            result = Expr::app(result, any_expr());
        }
    }
    Ok(result)
}

/// `getConstInfo c` at `MetaM`: slean_core's.
pub(crate) fn get_const_info(
    m: &mut MetaM<'_>,
    c: Name,
) -> Result<lean_types::lean::declaration::ConstantInfo, Exception> {
    crate::core::rt::monad_env::get_const_info(m, c)
}
/// `throwError msg` at `MetaM`: slean_core's.
fn throw_error_meta(
    m: &mut MetaM<'_>,
    msg: lean_types::lean::message::MessageData,
) -> Result<Obj, Exception> {
    crate::core::rt::monad_env::throw_error(m, msg)
}

fn throw_meta_error(m: &mut MetaM<'_>, msg: lean_types::lean::message::MessageData) -> Exception {
    match throw_error_meta(m, msg) {
        Err(e) => e,
        Ok(_) => unreachable!("throwError returned"),
    }
}

// -------------------------------------------------------------------------------------------------
// spec 027 FR37: `toLCNFType` of a closed type, replayed.
//
// The compiler asks `toLCNFType` of the same types again and again: ToLCNF of each `let` and
// parameter type (its `typeCache` lives one declaration), `structProjCases` of a structure's
// constructor type at each projection, `getOtherDeclBaseType`, `toDecl`, each a MetaM run from
// Lean's default state and, in a `module`, twice (`withExporting`). Of a type without free
// variables and metavariables the answer reads only the environment's constants (which never
// change), its exporting flag and module, and the options: recorded under those, a call is
// replayed, its result returned with the name generator advanced by the names it took and the
// heartbeats it charged, so later names and counts are those of the real call.

/// A recorded call: its type (kept, compared with `Expr.equal`), the exporting flag it ran under,
/// its result, how many names it took, the heartbeats it charged and the recursion depth it
/// started at (a replay must not skip a `maxRecDepth` error).
struct TypeEntry {
    ty: Expr,
    exporting: bool,
    result: Expr,
    taken: u64,
    heartbeats: u64,
    depth: u64,
}

/// The calls recorded under one set of options (held, so that its address stays its own).
struct OptionSet {
    options: lean_types::lean::data::options::Options,
    map: slean_leanobj::fx::FxHashMap<u64, Vec<TypeEntry>>,
    len: usize,
}

/// This thread's recorded calls, for one environment header (held: another empties the memo), by
/// the options they ran under (a command's `set_option … in` makes another set).
struct TypeMemo {
    header: lean_types::lean::environment::EnvironmentHeader,
    sets: Vec<OptionSet>,
    len: usize,
}

/// At most this many recorded calls per thread (the memo is emptied when it is full), under at
/// most this many sets of options (the oldest set goes first).
const TYPE_MEMO_MAX: usize = 1 << 15;
const TYPE_MEMO_SETS: usize = 8;

impl TypeMemo {
    /// The set recorded under options equal to `options` ([`same_options`]), which then keeps
    /// `options`, compared by address next time.
    fn set_of(&mut self, options: &lean_types::lean::data::options::Options) -> Option<usize> {
        use lean_obj::Value as _;
        if let Some(i) = self
            .sets
            .iter()
            .position(|s| s.options.as_obj().ptr_eq(options.as_obj()))
        {
            return Some(i);
        }
        let i = self.sets.iter().position(|s| {
            let mut budget = 4096;
            same_options(s.options.as_obj(), options.as_obj(), &mut budget)
        })?;
        self.sets[i].options = options.clone();
        Some(i)
    }
}

/// `toLCNFType`'s part of this thread's elaboration session ([`crate::session::ElabSession`]): a
/// [`Kept`](slean_rt::containers::regions::Kept), as its types may lie in the imports' regions.
#[derive(Default)]
pub(crate) struct Session {
    memo: std::cell::RefCell<slean_rt::containers::regions::Kept<TypeMemo>>,
}

impl Session {
    pub(crate) fn reset(&self) {
        crate::session::clear(&self.memo);
    }
}

const TYPE_MEMO: crate::session::Field<
    std::cell::RefCell<slean_rt::containers::regions::Kept<TypeMemo>>,
> = crate::session::Field(|s| &s.lcnf_type.memo);

/// Whether two option sets hold the same values: the same object, else equal constructor trees
/// (tags, scalar bytes and fields) and strings, within a budget of nodes (past it, or at any other
/// object, they count as different, which only costs a recorded call its replay).
fn same_options(a: &lean_obj::Obj, b: &lean_obj::Obj, budget: &mut u32) -> bool {
    if a.ptr_eq(b) {
        return true;
    }
    if *budget == 0 {
        return false;
    }
    *budget -= 1;
    match (a.ctor(), b.ctor()) {
        (Some(x), Some(y)) => {
            x.tag() == y.tag()
                && x.num_objs() == y.num_objs()
                && x.scalar_size() == y.scalar_size()
                && (0..x.scalar_size()).all(|i| x.u8(i) == y.u8(i))
                && x.fields()
                    .iter()
                    .zip(y.fields())
                    .all(|(p, q)| same_options(p, q, budget))
        }
        (None, None) if a.is_string() && b.is_string() => {
            LString::cast_ref(a).as_str() == LString::cast_ref(b).as_str()
        }
        _ => false,
    }
}

/// The name generator (`Core.State.ngen`): its prefix and next index (`None` past a machine word).
fn ngen_now(m: &MetaM<'_>) -> (Name, Option<u64>) {
    use lean_types::init::meta_types::{NameGenerator, NameGeneratorApi as _};
    m.inner().with_state(|s| {
        let g = s.as_obj().ctor().expect("Core.State").field(2).clone();
        let g = NameGenerator::from_obj(g);
        (g.name_prefix().clone(), g.idx().to_u64())
    })
}

/// Whether a call on `ty` may be recorded or replayed: a closed type, no tracing, no diagnostics
/// (whose counters a replay would not bump), and no heartbeat limit or at least an eighth of it
/// left (near the limit, real work decides where it is hit), as spec 027 FR12's memo.
fn replayable(m: &MetaM<'_>, ty: &Expr) -> bool {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::expr_data::ExprDataApi as _;
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    if ty.has_fvar() || ty.has_expr_mvar() || ty.has_level_mvar() {
        return false;
    }
    let core = m.inner();
    if core.options().has_trace() || core.is_diagnostics_enabled() {
        return false;
    }
    let cold = core.ctx().to_cold();
    let max = cold.max_heartbeats().to_u64().unwrap_or(u64::MAX);
    if max == 0 {
        return true;
    }
    let limit = cold
        .init_heartbeats()
        .to_u64()
        .unwrap_or(u64::MAX)
        .saturating_add(max);
    limit.saturating_sub(slean_leanobj::abi::heartbeats()) >= max / 8
}

/// `toLCNFType type`: the LCNF type of a Lean type. In a `module`, the type must also be the one
/// inferred with only exported declarations visible. Of a closed type, a recorded call is
/// replayed (spec 027 FR37).
pub fn to_lcnf_type(m: &mut MetaM<'_>, ty: Expr) -> R<Expr> {
    use crate::core::rt::core_m::CoreOps;
    use lean_obj::Value as _;
    use lean_types::expr_data::ExprDataApi as _;
    use lean_types::lean::core_m::ContextApi as _;
    use lean_types::lean::environment::LeanEnvironmentApi as _;
    if !replayable(m, &ty) {
        return to_lcnf_type_core(m, ty);
    }
    // The lookup's comparisons charge heartbeats (`Expr.equal`), which neither path keeps.
    let hb0 = slean_leanobj::abi::heartbeats();
    let (header, exporting) = m
        .inner()
        .with_env_ref(|env| (crate::env::environment::header(env), env.is_exporting()));
    let options = m.inner().options().clone();
    let (prefix, idx) = ngen_now(m);
    let depth = m
        .inner()
        .ctx()
        .curr_rec_depth()
        .to_u64()
        .unwrap_or(u64::MAX);
    let hash = ty.hash();
    // The names a replay takes are counted, not named: under any prefix, the call takes as many.
    let hit = TYPE_MEMO.with(|c| {
        let mut kept = c.borrow_mut();
        let memo = kept.get_mut()?;
        if memo.header.as_obj().addr() != header.as_obj().addr() {
            return None;
        }
        let set = memo.set_of(&options)?;
        memo.sets[set]
            .map
            .get(&hash)?
            .iter()
            .find(|e| {
                e.exporting == exporting
                    && depth <= e.depth
                    && slean_leanobj::expr_eq::expr_equal(&e.ty, &ty)
            })
            .map(|e| (e.result.clone(), e.taken, e.heartbeats))
    });
    if let (Some((result, taken, heartbeats)), Some(idx)) = (hit, idx)
        && let Some(next) = idx.checked_add(taken)
    {
        if taken > 0 {
            m.inner_mut().state().update(|s| {
                let g = s.ngen().clone().with_idx(Nat::from_u64(next));
                s.with_ngen(g)
            });
        }
        slean_leanobj::abi::set_heartbeats(hb0.wrapping_add(heartbeats));
        return Ok(result);
    }
    slean_leanobj::abi::set_heartbeats(hb0);
    let result = to_lcnf_type_core(m, ty.clone())?;
    let heartbeats = slean_leanobj::abi::heartbeats().wrapping_sub(hb0);
    let (prefix1, idx1) = ngen_now(m);
    if let (Some(idx), Some(idx1)) = (idx, idx1)
        && idx1 >= idx
        && prefix1 == prefix
    {
        let entry = TypeEntry {
            ty,
            exporting,
            result: result.clone(),
            taken: idx1 - idx,
            heartbeats,
            depth,
        };
        let old = TYPE_MEMO.with(|c| record(&mut c.borrow_mut(), header, options, hash, entry));
        // What the memo let go of is released (or forgotten, regions freed) outside the borrow.
        drop(old);
    }
    Ok(result)
}

/// Records `entry` (of `hash`) under `header` and `options`: what it replaces or evicts comes back,
/// to be released outside the memo's borrow.
fn record(
    kept: &mut slean_rt::containers::regions::Kept<TypeMemo>,
    header: lean_types::lean::environment::EnvironmentHeader,
    options: lean_types::lean::data::options::Options,
    hash: u64,
    entry: TypeEntry,
) -> (
    Option<slean_rt::containers::regions::Kept<TypeMemo>>,
    Option<OptionSet>,
) {
    use lean_obj::Value as _;
    let fresh = |header, options, entry| {
        let mut map = slean_leanobj::fx::FxHashMap::default();
        map.insert(hash, vec![entry]);
        TypeMemo {
            header,
            sets: vec![OptionSet {
                options,
                map,
                len: 1,
            }],
            len: 1,
        }
    };
    let Some(memo) = kept
        .get_mut()
        .filter(|m| m.len < TYPE_MEMO_MAX && m.header.as_obj().ptr_eq(header.as_obj()))
    else {
        return (Some(kept.replace(fresh(header, options, entry))), None);
    };
    let mut evicted = None;
    let set = match memo.set_of(&options) {
        Some(i) => i,
        None => {
            if memo.sets.len() == TYPE_MEMO_SETS {
                let s = memo.sets.remove(0);
                memo.len -= s.len;
                evicted = Some(s);
            }
            memo.sets.push(OptionSet {
                options,
                map: slean_leanobj::fx::FxHashMap::default(),
                len: 0,
            });
            memo.sets.len() - 1
        }
    };
    let s = &mut memo.sets[set];
    s.map.entry(hash).or_default().push(entry);
    s.len += 1;
    memo.len += 1;
    (None, evicted)
}

/// `toLCNFType type` itself (the memo's real call).
fn to_lcnf_type_core(m: &mut MetaM<'_>, ty: Expr) -> R<Expr> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::environment::EnvironmentHeaderApi as _;
    let res = to_lcnf_type_go(m, ty.clone())?;
    let env = m.inner().env();
    if !crate::env::environment::header(&env).is_module() {
        return Ok(res);
    }
    // `observing`: the error is a value, the state kept.
    match crate::meta::imports::with_exporting(m, true, |m| to_lcnf_type_go(m, ty.clone())) {
        Ok(res2) if !beq(&res, &res2) => Err(module_mismatch_error(m, &ty, &res, &res2)),
        Err(e) if !caught(&e) => Err(e),
        _ => Ok(res),
    }
}

/// The error `toLCNFType` throws when the type inferred with only exported declarations visible
/// differs, naming the definitions whose unfolding was blocked.
fn module_mismatch_error(m: &mut MetaM<'_>, ty: &Expr, res: &Expr, res2: &Expr) -> Exception {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::meta::basic::{DiagnosticsApi as _, StateApi as _};
    let s =
        |t: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(t));
    let indent = |e: &Expr| {
        crate::data::vocab::message::indent_d(crate::data::vocab::message_format::of_expr_port(
            e.clone(),
        ))
    };
    let compose = lean_types::lean::message::MessageData::compose;
    let mut reason = compose(
        compose(
            compose(
                compose(s("locally inferred compilation type"), indent(res)),
                s("\ndiffers from type"),
            ),
            indent(res2),
        ),
        s(
            "\nthat would be inferred in other modules. This usually means that a type `def` involved with the mentioned declarations needs to be `@[expose]`d. ",
        ),
    );
    let orig_diag = m.get_state().diag().clone();
    // `withOptions (diagnostics.set · true) <| withExporting <| go type`, observed.
    let observed = with_options_meta(
        m,
        |o| crate::data::data::options::set_bool(o, name(&["diagnostics"]), true),
        |m| crate::meta::imports::with_exporting(m, true, |m| to_lcnf_type_go(m, ty.clone())),
    );
    if let Err(e) = observed {
        if !caught(&e) {
            m.state().update(|st| st.with_diag(orig_diag));
            return e;
        }
    }
    let env = m.inner().env();
    let new_diag = m.get_state().diag().clone();
    let orig =
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Name, Nat>::from_obj(
            orig_diag.unfold_axiom_counter().clone(),
        );
    let counts =
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Name, Nat>::from_obj(
            new_diag.unfold_axiom_counter().clone(),
        );
    let mut blocked = Vec::new();
    use slean_rt::containers::PersistentHashMapExt;
    // `PersistentHashMap.toList`: `foldl (fun ps k v => (k, v) :: ps) []`.
    let mut entries: Vec<(Name, Nat)> = counts.foldl(Vec::new(), |mut v, k, c| {
        v.push((k.clone(), c.clone()));
        v
    });
    entries.reverse();
    for (n, count) in entries {
        let before = orig.find(&n).cloned().unwrap_or_else(|| Nat::small(0));
        let count = count.sub(&before);
        let kind =
            crate::core::original_const_kind::get_original_const_kind_q(env.clone(), n.clone());
        let is_defn = kind
            .get()
            .map(|k| k.get() == lean_types::lean::environment::ConstantKind::Defn)
            .unwrap_or(false);
        if count > Nat::small(0) && is_defn {
            let nat_msg = |k: Nat| {
                use lean_types::init::data::format::basic::{Format, FormatApi};
                crate::data::vocab::message::message_of_format(Format::text(
                    slean_init::core_data::init::data::repr::nat_repr_fast(k),
                ))
            };
            blocked.push(compose(
                compose(
                    crate::data::vocab::message_format::of_const_name_port(n, false),
                    s(" ↦ "),
                ),
                nat_msg(count),
            ));
        }
    }
    if !blocked.is_empty() {
        use lean_types::init::data::format::basic::{Format, FormatApi};
        let sep = crate::data::vocab::message::message_of_format(Format::line());
        let joined =
            crate::data::vocab::message::message_join_sep(lean_types::List::from_vec(blocked), sep);
        reason = compose(
            compose(
                s(
                    "locally inferred compilation type differs from type that would be inferred in other modules. Some of the following definitions may need to be `@[expose]`d to fix this mismatch: ",
                ),
                crate::data::vocab::message::indent_d(joined),
            ),
            s("\n"),
        );
    }
    // `finally modify ({ · with diag := origDiag })`.
    m.state().update(|st| st.with_diag(orig_diag));
    let msg = compose(
        compose(s("Compilation failed, "), reason),
        s("This is a current compiler limitation for `module`s that may be lifted in the future."),
    );
    throw_meta_error(m, msg)
}

/// `withOptions f x` at `MetaM` (Core's `withOptions`): the options, their flags and `maxRecDepth`
/// replaced, and the kernel's diagnostics switched to match.
fn with_options_meta<T>(
    m: &mut MetaM<'_>,
    f: impl FnOnce(lean_types::lean::data::options::Options) -> lean_types::lean::data::options::Options,
    k: impl FnOnce(&mut MetaM<'_>) -> T,
) -> T {
    use crate::core::rt::core_m::CoreOps;
    use crate::core::rt::imports as lean;
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let options = f(m.inner().options().clone());
    let flags = lean::option_flags_of_options(&options);
    let diag = flags & crate::core::rt::core_m::OPTION_FLAG_DIAG != 0;
    if lean::kernel_is_diagnostics_enabled(&m.inner().env()) != diag {
        m.inner_mut()
            .modify_env(|env| lean::kernel_enable_diag(env, diag));
    }
    let (n, default) = lean::max_rec_depth_option();
    let max_rec_depth = crate::core::rt::options::get_nat(&options, &n, default);
    let ctx = m.inner().ctx().clone();
    let cold = ctx
        .to_cold()
        .clone()
        .with_options(options)
        .with_max_rec_depth(Nat::small(max_rec_depth));
    let ctx = lean_types::compat::core_ctx_with_option_flags(ctx.with_to_cold(cold), flags);
    let mut m2 = m.map_inner(|core| core.reborrow_with_ctx(&ctx));
    k(&mut m2)
}

/// Whether `try … catch` handlers see `ex` (`Core.tryCatch` rethrows interrupts and runtime
/// exceptions untouched).
pub(crate) fn caught(ex: &Exception) -> bool {
    use lean_obj::except::LeanException;
    !(ex.is_interrupt() || ex.is_runtime())
}

/// Port entries of `Lean.Compiler.LCNF.Types`' `MetaM` functions.
pub mod meta_entries {
    use super::*;

    /// `isPropFormerType`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.isPropFormerType", boxed)]
    pub fn is_prop_former_type(m: &mut MetaM<'_>, ty: Expr) -> R<bool> {
        super::is_prop_former_type(m, &ty)
    }
    /// `isPropFormer`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.isPropFormer", boxed)]
    pub fn is_prop_former(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::is_prop_former(m, &e)
    }
    /// `toLCNFType`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.toLCNFType", boxed)]
    pub fn to_lcnf_type(m: &mut MetaM<'_>, ty: Expr) -> R<Expr> {
        super::to_lcnf_type(m, ty)
    }
}

/// `withOptions f k` in `CompilerM` (the Core context's options, option flags, `maxRecDepth` and
/// the kernel's diagnostics flag, as `Core.withOptions` sets them).
pub(crate) fn with_options_compiler<T>(
    m: &mut lean_types::monad::CompilerM<'_>,
    f: impl FnOnce(lean_types::lean::data::options::Options) -> lean_types::lean::data::options::Options,
    k: impl FnOnce(&mut lean_types::monad::CompilerM<'_>) -> T,
) -> T {
    use crate::core::rt::core_m::CoreOps;
    use crate::core::rt::imports as lean;
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let options = f(m.inner().options().clone());
    let flags = lean::option_flags_of_options(&options);
    let diag = flags & crate::core::rt::core_m::OPTION_FLAG_DIAG != 0;
    if lean::kernel_is_diagnostics_enabled(&m.inner().env()) != diag {
        m.inner_mut()
            .modify_env(|env| lean::kernel_enable_diag(env, diag));
    }
    let (n, default) = lean::max_rec_depth_option();
    let max_rec_depth = crate::core::rt::options::get_nat(&options, &n, default);
    let ctx = m.inner().ctx().clone();
    let cold = ctx
        .to_cold()
        .clone()
        .with_options(options)
        .with_max_rec_depth(Nat::small(max_rec_depth));
    let ctx = lean_types::compat::core_ctx_with_option_flags(ctx.with_to_cold(cold), flags);
    let mut m2 = m.map_inner(|core| core.reborrow_with_ctx(&ctx));
    k(&mut m2)
}

/// Port entries of `Lean.Compiler.LCNF.Types`' constants and `Expr` tests.
pub mod const_entries {
    use super::*;

    fn c(parts: &[&str]) -> Expr {
        let n = parts
            .iter()
            .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)));
        Expr::r#const(n, lean_types::List::nil())
    }

    /// `erasedExpr`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.erasedExpr", module = "Lean.Compiler.LCNF.Types")]
    pub fn erased_expr() -> Expr {
        super::erased_expr()
    }
    /// `anyExpr`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.anyExpr", module = "Lean.Compiler.LCNF.Types")]
    pub fn any_expr() -> Expr {
        super::any_expr()
    }
    /// `ImpureType.float`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.ImpureType.float",
        module = "Lean.Compiler.LCNF.Types"
    )]
    pub fn impure_float() -> Expr {
        c(&["Float"])
    }
    /// `ImpureType.float32`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.ImpureType.float32",
        module = "Lean.Compiler.LCNF.Types"
    )]
    pub fn impure_float32() -> Expr {
        c(&["Float32"])
    }
    /// `ImpureType.uint8`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.ImpureType.uint8",
        module = "Lean.Compiler.LCNF.Types"
    )]
    pub fn impure_uint8() -> Expr {
        c(&["UInt8"])
    }
    /// `ImpureType.uint16`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.ImpureType.uint16",
        module = "Lean.Compiler.LCNF.Types"
    )]
    pub fn impure_uint16() -> Expr {
        c(&["UInt16"])
    }
    /// `ImpureType.uint32`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.ImpureType.uint32",
        module = "Lean.Compiler.LCNF.Types"
    )]
    pub fn impure_uint32() -> Expr {
        c(&["UInt32"])
    }
    /// `ImpureType.uint64`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.ImpureType.uint64",
        module = "Lean.Compiler.LCNF.Types"
    )]
    pub fn impure_uint64() -> Expr {
        c(&["UInt64"])
    }
    /// `ImpureType.usize`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.ImpureType.usize",
        module = "Lean.Compiler.LCNF.Types"
    )]
    pub fn impure_usize() -> Expr {
        c(&["USize"])
    }
    /// `ImpureType.erased`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.ImpureType.erased",
        module = "Lean.Compiler.LCNF.Types"
    )]
    pub fn impure_erased() -> Expr {
        c(&["lcErased"])
    }
    /// `ImpureType.object`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.ImpureType.object",
        module = "Lean.Compiler.LCNF.Types"
    )]
    pub fn impure_object() -> Expr {
        c(&["obj"])
    }
    /// `ImpureType.tobject`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.ImpureType.tobject",
        module = "Lean.Compiler.LCNF.Types"
    )]
    pub fn impure_tobject() -> Expr {
        c(&["tobj"])
    }
    /// `ImpureType.tagged`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.ImpureType.tagged",
        module = "Lean.Compiler.LCNF.Types"
    )]
    pub fn impure_tagged() -> Expr {
        c(&["tagged"])
    }
    /// `ImpureType.void`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.ImpureType.void",
        module = "Lean.Compiler.LCNF.Types"
    )]
    pub fn impure_void() -> Expr {
        c(&["lcVoid"])
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Compiler.term◾", module = "Lean.Compiler.LCNF.Types")] pub c_l_lean_compiler_term_u25fe "Lean.Compiler.«term◾»" = {
        let v107_x_1 = s("◾");
        let v108_x_1 = ctor(5, [v107_x_1.clone()], 0).finish();
        let v108_x_2 = nat(1024);
        let v105_x_1 = s("term◾");
        let v105_x_2 = s("Compiler");
        let v105_x_3 = s("Lean");
        let v108_x_3 = f_l_lean_name_mkstr3(v105_x_3.clone(), v105_x_2.clone(), v105_x_1.clone());
        ctor(3, [v108_x_3.clone(), v108_x_2.clone(), v108_x_1.clone()], 0).finish()
    } }
}
