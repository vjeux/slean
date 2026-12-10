//! Port of Lean v4.36.0's `src/Lean/Meta/ReduceEval.lean` (Copyright Microsoft Corporation, Apache
//! 2.0) on SAFETY.md's safe API: `reduceEval`, which evaluates closed terms of simple types
//! (`Nat`, `String`, `Name`, `Bool`, lists, options, ...) by `whnf`, and its instances' bodies. An
//! instance `ReduceEval α` is a trivial structure: its value is its function `Expr → MetaM α`.

#![forbid(unsafe_code)]

use crate::basic::{MetaM, MetaOps};
use crate::imports::MetaResult;
use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::meta_types::TransparencyMode;
use lean_types::lean::exception::Exception;
use slean_core::m;
use slean_core::rt::views::*;

type R<T> = MetaResult<T>;

slean_core::static_name! {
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
        slean_core::rt::message::indent_expr(e)
    );
    crate::imports::throw_error_meta(m, msg)
}

/// `reduceEval e` with the instance `body`.
fn reduce_eval_with<T>(
    m: &mut MetaM<'_>,
    e: &Expr,
    body: impl FnOnce(&mut MetaM<'_>, &Expr) -> R<T>,
) -> R<T> {
    crate::imports::with_at_least_transparency(m, TransparencyMode::Default, |m| body(m, e))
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
    match crate::offset::eval_nat(m, &e)? {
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
        let a = lean_calls::lean::expr::app_arg_bang(&e);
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

// -------------------------------------------------------------------------------------------------
// The instances, built from source as the module's globals (spec 002 FR16). `ReduceEval` has one
// method, so each instance object is its `Expr → MetaM α` closure.

/// The closure of a `reduceEval` body.
fn inst_closure(f: fn(&mut MetaM<'_>, &Expr) -> R<Obj>) -> Closure {
    use lean_types::monad::MetaFamily;
    Closure::from_monadic_fn::<MetaFamily>(1, move |m, mut args| {
        let e = Expr::from_obj(args.remove(0));
        f(m, &e).map_err(Value::into_obj)
    })
}

/// `instance : ReduceEval Nat`.
pub fn inst_reduce_eval_nat() -> Closure {
    inst_closure(|m, e| Ok(eval_nat_body(m, e)?.into_obj()))
}
/// `instance : ReduceEval String`.
pub fn inst_reduce_eval_string() -> Closure {
    inst_closure(|m, e| Ok(eval_string_body(m, e)?.into_obj()))
}
/// `instance : ReduceEval Name := ⟨evalName⟩`.
pub fn inst_reduce_eval_name() -> Closure {
    inst_closure(|m, e| Ok(eval_name(m, e)?.into_obj()))
}
/// `instance : ReduceEval Bool`.
pub fn inst_reduce_eval_bool() -> Closure {
    inst_closure(|m, e| Ok(Obj::boxed(eval_bool_body(m, e)? as usize)))
}
/// `instance : ReduceEval BinderInfo`.
pub fn inst_reduce_eval_binder_info() -> Closure {
    inst_closure(|m, e| Ok(Obj::boxed(eval_binder_info_body(m, e)? as usize)))
}
/// `instance : ReduceEval Literal`.
pub fn inst_reduce_eval_literal() -> Closure {
    inst_closure(|m, e| Ok(eval_literal_body(m, e)?.into_obj()))
}
/// `instance : ReduceEval MVarId` (an id is its name).
pub fn inst_reduce_eval_mvar_id() -> Closure {
    inst_closure(|m, e| Ok(eval_id_body(m, N_MVARID_MK.get(), e)?.into_obj()))
}
/// `instance : ReduceEval LevelMVarId`.
pub fn inst_reduce_eval_level_mvar_id() -> Closure {
    inst_closure(|m, e| Ok(eval_id_body(m, N_LMVARID_MK.get(), e)?.into_obj()))
}
/// `instance : ReduceEval FVarId`.
pub fn inst_reduce_eval_fvar_id() -> Closure {
    inst_closure(|m, e| Ok(eval_id_body(m, N_FVARID_MK.get(), e)?.into_obj()))
}

/// The compiled entries.
pub mod exports {
    use super::*;
    type Inst = lean_types::lean::meta::reduce_eval::ReduceEval<Obj>;

    pub fn throw_failed_to_eval(m: &mut MetaM<'_>, e: Expr) -> R<Obj> {
        super::throw_failed_to_eval(m, &e)
    }
    pub fn reduce_eval(m: &mut MetaM<'_>, inst: Inst, e: Expr) -> R<Obj> {
        super::reduce_eval_inst(m, inst.as_obj(), &e)
    }
    pub fn nat_body(m: &mut MetaM<'_>, e: Expr) -> R<Nat> {
        super::eval_nat_body(m, &e)
    }
    pub fn string_body(m: &mut MetaM<'_>, e: Expr) -> R<LString> {
        super::eval_string_body(m, &e)
    }
    pub fn option_body(m: &mut MetaM<'_>, inst: Inst, e: Expr) -> R<lean_types::Option<Obj>> {
        super::eval_option_body(m, inst.as_obj(), &e)
    }
    pub fn eval_name(m: &mut MetaM<'_>, e: Expr) -> R<Name> {
        super::eval_name(m, &e)
    }
    pub fn eval_list(m: &mut MetaM<'_>, inst: Inst, e: Expr) -> R<List<Obj>> {
        super::eval_list(m, inst.as_obj(), &e)
    }
    pub fn name_body(m: &mut MetaM<'_>, e: Expr) -> R<Name> {
        super::eval_name(m, &e)
    }
    pub fn list_body(m: &mut MetaM<'_>, inst: Inst, e: Expr) -> R<List<Obj>> {
        super::eval_list(m, inst.as_obj(), &e)
    }
    pub fn fin_body(m: &mut MetaM<'_>, n: &Nat, e: Expr) -> R<lean_types::init::prelude::Fin> {
        Ok(lean_types::init::prelude::Fin::from_obj(
            super::eval_fin_body(m, n, &e)?.into_obj(),
        ))
    }
    pub fn bitvec_body(
        m: &mut MetaM<'_>,
        n: &Nat,
        e: Expr,
    ) -> R<lean_types::init::prelude::BitVec> {
        Ok(lean_types::init::prelude::BitVec::from_obj(
            super::eval_bitvec_body(m, n, &e)?.into_obj(),
        ))
    }
    pub fn bool_body(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::eval_bool_body(m, &e)
    }
    pub fn binder_info_body(m: &mut MetaM<'_>, e: Expr) -> R<BinderInfo> {
        super::eval_binder_info_body(m, &e)
    }
    pub fn literal_body(m: &mut MetaM<'_>, e: Expr) -> R<Literal> {
        super::eval_literal_body(m, &e)
    }
    pub fn mvar_id_body(m: &mut MetaM<'_>, e: Expr) -> R<MVarId> {
        Ok(MVarId::from_obj(
            super::eval_id_body(m, N_MVARID_MK.get(), &e)?.into_obj(),
        ))
    }
    pub fn level_mvar_id_body(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::lean::level::LevelMVarId> {
        Ok(lean_types::lean::level::LevelMVarId::from_obj(
            super::eval_id_body(m, N_LMVARID_MK.get(), &e)?.into_obj(),
        ))
    }
    pub fn fvar_id_body(m: &mut MetaM<'_>, e: Expr) -> R<FVarId> {
        Ok(FVarId::from_obj(
            super::eval_id_body(m, N_FVARID_MK.get(), &e)?.into_obj(),
        ))
    }
}
