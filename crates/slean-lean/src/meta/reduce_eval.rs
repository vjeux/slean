//! Port of Lean v4.36.0's `src/Lean/Meta/ReduceEval.lean` (Copyright Microsoft Corporation, Apache
//! 2.0) on SAFETY.md's safe API: `reduceEval`, which evaluates closed terms of simple types
//! (`Nat`, `String`, `Name`, `Bool`, lists, options, ...) by `whnf`, and its instances' bodies. An
//! instance `ReduceEval α` is a trivial structure: its value is its function `Expr → MetaM α`.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::meta_types::TransparencyMode;
use lean_types::lean::exception::Exception;

type R<T> = MetaResult<T>;

crate::static_name! {
    N_OPTION_NONE = "Option.none";
    N_OPTION_SOME = "Option.some";
    N_NAME_ANONYMOUS = "Lean.Name.anonymous";
    N_NAME_STR = "Lean.Name.str";
    N_NAME_NUM = "Lean.Name.num";
    N_LIST_NIL = "List.nil";
    N_LIST_CONS = "List.cons";
    N_FIN_MK = "Fin.mk";
    N_BITVEC_OF_FIN = "BitVec.ofFin";
    N_TRUE = "Bool.true";
    N_FALSE = "Bool.false";
    N_BI_DEFAULT = "Lean.BinderInfo.default";
    N_BI_IMPLICIT = "Lean.BinderInfo.implicit";
    N_BI_STRICT = "Lean.BinderInfo.strictImplicit";
    N_BI_INST = "Lean.BinderInfo.instImplicit";
    N_LIT_NAT = "Lean.Literal.natVal";
    N_LIT_STR = "Lean.Literal.strVal";
    N_MVARID_MK = "Lean.MVarId.mk";
    N_LMVARID_MK = "Lean.LevelMVarId.mk";
    N_FVARID_MK = "Lean.FVarId.mk";
}

/// `throwFailedToEval e`.
fn throw_failed_to_eval<T>(m: &mut MetaM<'_>, e: &Expr) -> R<T> {
    let msg = m!(
        "reduceEval: failed to evaluate argument",
        crate::core::rt::message::indent_expr(e)
    );
    crate::meta::imports::throw_error_meta(m, msg)
}

/// `reduceEval e` with the instance `body`.
fn reduce_eval_with<T>(
    m: &mut MetaM<'_>,
    e: &Expr,
    body: impl FnOnce(&mut MetaM<'_>, &Expr) -> R<T>,
) -> R<T> {
    crate::meta::imports::with_at_least_transparency(m, TransparencyMode::Default, |m| body(m, e))
}

/// `reduceEval e` with a compiled instance.
fn reduce_eval_inst(m: &mut MetaM<'_>, inst: &Obj, e: &Expr) -> R<Obj> {
    reduce_eval_with(m, e, |m, e| call_inst(m, inst, e))
}

fn call_inst(m: &mut MetaM<'_>, inst: &Obj, e: &Expr) -> R<Obj> {
    Closure::from_obj(inst.clone())
        .call(m, vec![e.clone().into_obj()])
        .map_err(Exception::from_obj)
}

fn app_of_arity(e: &Expr, n: &Name, arity: usize) -> bool {
    matches!(e.get_app_fn().view(), ExprView::Const { decl_name, .. } if decl_name == n)
        && e.get_app_num_args() == arity
}

/// `e.getArg! i` (in bounds: every caller checked the arity).
fn arg(e: &Expr, i: usize) -> Expr {
    e.get_app_args()[i].clone()
}

/// `instReduceEvalNat`'s body.
pub fn eval_nat_body(m: &mut MetaM<'_>, e: &Expr) -> R<Nat> {
    let e = m.whnf(e.clone())?;
    match crate::meta::offset::eval_nat(m, &e)? {
        Some(n) => Ok(n),
        None => throw_failed_to_eval(m, &e),
    }
}

/// `instReduceEvalString`'s body.
pub fn eval_string_body(m: &mut MetaM<'_>, e: &Expr) -> R<LString> {
    let w = m.whnf(e.clone())?;
    match w.view() {
        ExprView::Lit { a0 } => match a0.view() {
            lean_types::lean::expr::LiteralView::StrVal { val } => Ok(val.clone()),
            _ => throw_failed_to_eval(m, e),
        },
        _ => throw_failed_to_eval(m, e),
    }
}

/// `instReduceEvalOption`'s body.
pub fn eval_option_body(m: &mut MetaM<'_>, inst: &Obj, e: &Expr) -> R<lean_types::Option<Obj>> {
    let e = m.whnf(e.clone())?;
    let ExprView::Const { decl_name: c, .. } = e.get_app_fn().view() else {
        return throw_failed_to_eval(m, &e);
    };
    let c = c.clone();
    let nargs = e.get_app_num_args();
    if c == *N_OPTION_NONE.get() && nargs == 0 {
        Ok(lean_types::Option::none())
    } else if c == *N_OPTION_SOME.get() && nargs == 1 {
        let a = crate::data::vocab::expr::app_arg_bang(&e);
        Ok(lean_types::Option::some(reduce_eval_inst(m, inst, &a)?))
    } else {
        throw_failed_to_eval(m, &e)
    }
}

/// `evalName e`.
pub fn eval_name(m: &mut MetaM<'_>, e: &Expr) -> R<Name> {
    let e = m.whnf(e.clone())?;
    let ExprView::Const { decl_name: c, .. } = e.get_app_fn().view() else {
        return throw_failed_to_eval(m, &e);
    };
    let c = c.clone();
    let nargs = e.get_app_num_args();
    if c == *N_NAME_ANONYMOUS.get() && nargs == 0 {
        Ok(Name::anonymous())
    } else if c == *N_NAME_STR.get() && nargs == 2 {
        let n = eval_name(m, &arg(&e, 0))?;
        let s = reduce_eval_with(m, &arg(&e, 1), eval_string_body)?;
        Ok(Name::str(n, s))
    } else if c == *N_NAME_NUM.get() && nargs == 2 {
        let n = eval_name(m, &arg(&e, 0))?;
        let u = reduce_eval_with(m, &arg(&e, 1), eval_nat_body)?;
        Ok(Name::num(n, u))
    } else {
        throw_failed_to_eval(m, &e)
    }
}

/// `evalList e` with the elements' instance.
pub fn eval_list(m: &mut MetaM<'_>, inst: &Obj, e: &Expr) -> R<List<Obj>> {
    let e = m.whnf(e.clone())?;
    let ExprView::Const { decl_name: c, .. } = e.get_app_fn().view() else {
        return throw_failed_to_eval(m, &e);
    };
    let c = c.clone();
    let nargs = e.get_app_num_args();
    if c == *N_LIST_NIL.get() && nargs == 1 {
        Ok(List::nil())
    } else if c == *N_LIST_CONS.get() && nargs == 3 {
        let h = reduce_eval_inst(m, inst, &arg(&e, 1))?;
        let t = eval_list(m, inst, &arg(&e, 2))?;
        Ok(List::cons(h, t))
    } else {
        throw_failed_to_eval(m, &e)
    }
}

/// `instReduceEvalFinOfNeZeroNat`'s body: `Fin.ofNat n a` is `a % n` (`Fin n` is its value).
pub fn eval_fin_body(m: &mut MetaM<'_>, n: &Nat, e: &Expr) -> R<Nat> {
    let e = m.whnf(e.clone())?;
    if app_of_arity(&e, N_FIN_MK.get(), 3) {
        let a = reduce_eval_with(m, &arg(&e, 1), eval_nat_body)?;
        Ok(a.modulo(n))
    } else {
        throw_failed_to_eval(m, &e)
    }
}

/// `instReduceEvalBitVec`'s body: the value modulo `2^n` (`BitVec n` is its `Fin (2^n)`).
pub fn eval_bitvec_body(m: &mut MetaM<'_>, n: &Nat, e: &Expr) -> R<Nat> {
    let e = m.whnf(e.clone())?;
    if app_of_arity(&e, N_BITVEC_OF_FIN.get(), 2) {
        let modulus = Nat::small(1).shiftl(n);
        reduce_eval_with(m, &arg(&e, 1), |m, e| eval_fin_body(m, &modulus, e))
    } else {
        throw_failed_to_eval(m, &e)
    }
}

/// `instReduceEvalBool`'s body.
pub fn eval_bool_body(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
    let e = m.whnf(e.clone())?;
    let head = match e.get_app_fn().view() {
        ExprView::Const { decl_name, .. } => Some(decl_name.clone()),
        _ => None,
    };
    if head.as_ref() == Some(N_TRUE.get()) {
        Ok(true)
    } else if head.as_ref() == Some(N_FALSE.get()) {
        Ok(false)
    } else {
        throw_failed_to_eval(m, &e)
    }
}

/// `instReduceEvalBinderInfo`'s body.
pub fn eval_binder_info_body(m: &mut MetaM<'_>, e: &Expr) -> R<BinderInfo> {
    let w = m.whnf(e.clone())?;
    let c = match w.view() {
        ExprView::Const { decl_name, .. } => Some(decl_name.clone()),
        _ => None,
    };
    match c {
        Some(c) if c == *N_BI_DEFAULT.get() => Ok(BinderInfo::Default),
        Some(c) if c == *N_BI_IMPLICIT.get() => Ok(BinderInfo::Implicit),
        Some(c) if c == *N_BI_STRICT.get() => Ok(BinderInfo::StrictImplicit),
        Some(c) if c == *N_BI_INST.get() => Ok(BinderInfo::InstImplicit),
        _ => throw_failed_to_eval(m, e),
    }
}

/// `instReduceEvalLiteral`'s body.
pub fn eval_literal_body(m: &mut MetaM<'_>, e: &Expr) -> R<Literal> {
    let e = m.whnf(e.clone())?;
    if app_of_arity(&e, N_LIT_NAT.get(), 1) {
        Ok(Literal::nat_val(reduce_eval_with(
            m,
            &arg(&e, 0),
            eval_nat_body,
        )?))
    } else if app_of_arity(&e, N_LIT_STR.get(), 1) {
        Ok(Literal::str_val(reduce_eval_with(
            m,
            &arg(&e, 0),
            eval_string_body,
        )?))
    } else {
        throw_failed_to_eval(m, &e)
    }
}

/// The bodies of `instReduceEvalMVarId`, `instReduceEvalLevelMVarId` and `instReduceEvalFVarId`:
/// the name inside `X.mk` (each id is its name).
fn eval_id_body(m: &mut MetaM<'_>, mk: &Name, e: &Expr) -> R<Name> {
    let e = m.whnf(e.clone())?;
    if app_of_arity(&e, mk, 1) {
        reduce_eval_with(m, &arg(&e, 0), eval_name)
    } else {
        throw_failed_to_eval(m, &e)
    }
}

/// The compiled entries.
pub mod exports {
    use super::*;
    type Inst = lean_types::lean::meta::reduce_eval::ReduceEval<Obj>;

    #[lean_obj::lean_export("_private.Lean.Meta.ReduceEval.0.Lean.Meta.throwFailedToEval", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn throw_failed_to_eval(m: &mut MetaM<'_>, e: Expr) -> R<Obj> {
        super::throw_failed_to_eval(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.reduceEval", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn reduce_eval(m: &mut MetaM<'_>, inst: Inst, e: Expr) -> R<Obj> {
        super::reduce_eval_inst(m, inst.as_obj(), &e)
    }
    #[lean_obj::lean_export("Lean.Meta.instReduceEvalNat._private_1", boxed)]
    pub fn nat_body(m: &mut MetaM<'_>, e: Expr) -> R<Nat> {
        super::eval_nat_body(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.instReduceEvalString._private_1", boxed)]
    pub fn string_body(m: &mut MetaM<'_>, e: Expr) -> R<LString> {
        super::eval_string_body(m, &e)
    }
    /// `instReduceEvalNat`'s `reduceEval` (`_lam_0`, untyped): [`nat_body`].
    #[lean_obj::lean_export("Lean.Meta.instReduceEvalNat._lam_0", via = "Lean.Meta.MetaM", boxed)]
    pub fn nat_lam_0(m: &mut MetaM<'_>, e: Obj) -> R<Obj> {
        Ok(super::eval_nat_body(m, &Expr::from_obj(e))?.into_obj())
    }
    /// `instReduceEvalString`'s `reduceEval` (`_lam_0`, untyped): [`string_body`].
    #[lean_obj::lean_export(
        "Lean.Meta.instReduceEvalString._lam_0",
        via = "Lean.Meta.MetaM",
        boxed
    )]
    pub fn string_lam_0(m: &mut MetaM<'_>, e: Obj) -> R<Obj> {
        Ok(super::eval_string_body(m, &Expr::from_obj(e))?.into_obj())
    }
    #[lean_obj::lean_export("Lean.Meta.instReduceEvalOption._private_1", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn option_body(m: &mut MetaM<'_>, inst: Inst, e: Expr) -> R<lean_types::Option<Obj>> {
        super::eval_option_body(m, inst.as_obj(), &e)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ReduceEval.0.Lean.Meta.evalName", boxed)]
    pub fn eval_name(m: &mut MetaM<'_>, e: Expr) -> R<Name> {
        super::eval_name(m, &e)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ReduceEval.0.Lean.Meta.evalList", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn eval_list(m: &mut MetaM<'_>, inst: Inst, e: Expr) -> R<List<Obj>> {
        super::eval_list(m, inst.as_obj(), &e)
    }
    #[lean_obj::lean_export("Lean.Meta.instReduceEvalName._private_1", boxed)]
    pub fn name_body(m: &mut MetaM<'_>, e: Expr) -> R<Name> {
        super::eval_name(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.instReduceEvalList._private_1", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn list_body(m: &mut MetaM<'_>, inst: Inst, e: Expr) -> R<List<Obj>> {
        super::eval_list(m, inst.as_obj(), &e)
    }
    #[lean_obj::lean_export("Lean.Meta.instReduceEvalFinOfNeZeroNat._private_1", erased = [1], boxed, red_arg(x0 borrowed, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn fin_body(m: &mut MetaM<'_>, n: &Nat, e: Expr) -> R<lean_types::init::prelude::Fin> {
        Ok(lean_types::init::prelude::Fin::from_obj(
            super::eval_fin_body(m, n, &e)?.into_obj(),
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.instReduceEvalBitVec._private_1", boxed)]
    pub fn bitvec_body(
        m: &mut MetaM<'_>,
        n: &Nat,
        e: Expr,
    ) -> R<lean_types::init::prelude::BitVec> {
        Ok(lean_types::init::prelude::BitVec::from_obj(
            super::eval_bitvec_body(m, n, &e)?.into_obj(),
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.instReduceEvalBool._private_1", boxed)]
    pub fn bool_body(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::eval_bool_body(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.instReduceEvalBinderInfo._private_1", boxed, ret_repr = u8)]
    pub fn binder_info_body(m: &mut MetaM<'_>, e: Expr) -> R<BinderInfo> {
        super::eval_binder_info_body(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.instReduceEvalLiteral._private_1", boxed)]
    pub fn literal_body(m: &mut MetaM<'_>, e: Expr) -> R<Literal> {
        super::eval_literal_body(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.instReduceEvalMVarId._private_1", boxed)]
    pub fn mvar_id_body(m: &mut MetaM<'_>, e: Expr) -> R<MVarId> {
        Ok(MVarId::from_obj(
            super::eval_id_body(m, N_MVARID_MK.get(), &e)?.into_obj(),
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.instReduceEvalLevelMVarId._private_1", boxed)]
    pub fn level_mvar_id_body(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::lean::level::LevelMVarId> {
        Ok(lean_types::lean::level::LevelMVarId::from_obj(
            super::eval_id_body(m, N_LMVARID_MK.get(), &e)?.into_obj(),
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.instReduceEvalFVarId._private_1", boxed)]
    pub fn fvar_id_body(m: &mut MetaM<'_>, e: Expr) -> R<FVarId> {
        Ok(FVarId::from_obj(
            super::eval_id_body(m, N_FVARID_MK.get(), &e)?.into_obj(),
        ))
    }
}
