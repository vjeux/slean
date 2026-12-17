//! Ports of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/Linear/Var.lean` and
//! `src/Lean/Meta/Tactic/Grind/Arith/Linear/DenoteExpr.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0), the latter for
//! `LinearM`: linarith's variables, and the terms its polynomials and constraints denote, ring
//! polynomials included (`CommRing.Poly.denoteAsIntModuleExpr`/`toIntModuleExpr`, their monomials
//! through `LinearM`'s instances, `LinearArith`, on slean-sym's `denoteMon`).
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; entries from
//! export!.

use super::linear_m::{get_one, get_struct, modify_struct_with, set_term_struct_id};
use crate::grind::handles::{Res, panic_m, throw_error};
use crate::m;
use crate::name;
use lean_containers::TreeSetExt;
use lean_containers::{PersistentArrayExt, PersistentHashMapExt};
use lean_obj::{Int, Nat, Value};
use lean_types::init::grind::ordered::linarith::{
    Expr as LinExpr, ExprView as LinExprView, Poly, PolyView,
};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::arith::linear::types::{
    DiseqCnstr, EqCnstr, IneqCnstr, Struct,
};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::LinearM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

name! {
    EQ = "Eq",
}

/// `mkVar e mark`: `e`'s variable in the current structure, created (with empty bound, disequality
/// and occurrence lists) on first use.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.mkVar", boxed)]
pub fn mk_var(m: &mut LinearM<'_>, e: Expr, mark: bool) -> Res<Nat> {
    let s = get_struct(m)?;
    if let Some(v) =
        PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.var_map()).find(&ExprPtr::mk(e.clone()))
    {
        return Ok(v.clone());
    }
    let var = Nat::small(PersistentArrayExt::size(PersistentArray::<Expr>::cast_ref(
        s.vars(),
    )));
    let (e2, var2) = (e.clone(), var.clone());
    modify_struct_with(m, move |s: Struct| {
        let vars = PersistentArray::<Expr>::cast_ref(s.vars())
            .clone()
            .push(e2.clone());
        let vm = PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.var_map())
            .clone()
            .insert(ExprPtr::mk(e2), var2);
        let lowers = PersistentArray::<PersistentArray<IneqCnstr>>::cast_ref(s.lowers())
            .clone()
            .push(PersistentArrayExt::empty());
        let uppers = PersistentArray::<PersistentArray<IneqCnstr>>::cast_ref(s.uppers())
            .clone()
            .push(PersistentArrayExt::empty());
        let diseqs = PersistentArray::<PersistentArray<DiseqCnstr>>::cast_ref(s.diseqs())
            .clone()
            .push(PersistentArrayExt::empty());
        let occurs = PersistentArray::<TreeSet<Nat>>::cast_ref(s.occurs())
            .clone()
            .push(TreeSetExt::empty());
        let elim = PersistentArray::<LOption<EqCnstr>>::cast_ref(s.elim_eqs())
            .clone()
            .push(LOption::none());
        s.with_vars(vars.into_obj())
            .with_var_map(vm.into_obj())
            .with_lowers(lowers.into_obj())
            .with_uppers(uppers.into_obj())
            .with_diseqs(diseqs.into_obj())
            .with_occurs(occurs.into_obj())
            .with_elim_eqs(elim.into_obj())
    });
    set_term_struct_id(m, e.clone())?;
    if mark {
        crate::grind::solver_ext::entry_mark_term(
            m.inner_mut(),
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(
                crate::lean_globals::lean::meta::tactic::grind::arith::linear::types::LINEAR_EXT
                    .get()
                    .clone(),
            )),
            e,
        )?;
    }
    Ok(var)
}

/// `vars[x]!` of the structure.
fn var_of(s: &Struct, x: &Nat) -> Res<Expr> {
    match x
        .to_small()
        .and_then(|i| PersistentArray::<Expr>::cast_ref(s.vars()).get(i))
    {
        Some(e) => Ok(e.clone()),
        None => panic_m("PANIC at outOfBounds Init.GetElem:18:2: index out of bounds"),
    }
}

/// `Poly.denoteExpr.denoteTerm k x`.
fn denote_term(s: &Struct, k: &Int, x: &Nat) -> Res<Expr> {
    let v = var_of(s, x)?;
    if *k == Int::from_i64(1) {
        return Ok(v);
    }
    Ok(Expr::app(
        Expr::app(
            s.zsmul_fn().clone(),
            crate::data::vocab::expr3::mk_int_lit(k),
        ),
        v,
    ))
}

/// `Poly.denoteExpr p`.
pub fn poly_denote_expr(m: &mut LinearM<'_>, p: &Poly) -> Res<Expr> {
    let s = get_struct(m)?;
    poly_denote(&s, p)
}

fn poly_denote(s: &Struct, p: &Poly) -> Res<Expr> {
    let PolyView::Add { k, v: x, p: rest } = p.view() else {
        return Ok(s.zero().clone());
    };
    let mut acc = denote_term(s, k, x)?;
    let mut p = rest;
    while let PolyView::Add { k, v: x, p: q } = p.view() {
        let t = denote_term(s, k, x)?;
        acc = Expr::app(Expr::app(s.add_fn().clone(), acc), t);
        p = q;
    }
    Ok(acc)
}

/// `Expr.denoteExpr e` (linarith's linear expressions).
pub fn lin_expr_denote_expr(m: &mut LinearM<'_>, e: &LinExpr) -> Res<Expr> {
    let s = get_struct(m)?;
    lin_denote(&s, e)
}

fn lin_denote(s: &Struct, e: &LinExpr) -> Res<Expr> {
    let app2 = |f: &Expr, a: Expr, b: Expr| Expr::app(Expr::app(f.clone(), a), b);
    Ok(match e.view() {
        LinExprView::Zero => s.zero().clone(),
        LinExprView::Var { i } => var_of(s, i)?,
        LinExprView::Add { a, b } => app2(s.add_fn(), lin_denote(s, a)?, lin_denote(s, b)?),
        LinExprView::Sub { a, b } => app2(s.sub_fn(), lin_denote(s, a)?, lin_denote(s, b)?),
        LinExprView::NatMul { k, a } => app2(
            s.nsmul_fn(),
            crate::data::vocab::expr::mk_nat_lit(k.clone()),
            lin_denote(s, a)?,
        ),
        LinExprView::IntMul { k, a } => app2(
            s.zsmul_fn(),
            crate::data::vocab::expr3::mk_int_lit(k),
            lin_denote(s, a)?,
        ),
        LinExprView::Neg { a } => Expr::app(s.neg_fn().clone(), lin_denote(s, a)?),
        LinExprView::_Phantom(..) => return panic_m("unreachable"),
    })
}

/// `mkEq a b` (private): `a = b` at the structure's type.
fn mk_eq(s: &Struct, a: Expr, b: Expr) -> Expr {
    let u = Level::succ(s.u().clone());
    [s.r#type().clone(), a, b].into_iter().fold(
        Expr::r#const(EQ.get().clone(), List::from_vec(vec![u])),
        Expr::app,
    )
}

/// `DiseqCnstr.denoteExpr c`.
pub fn diseq_cnstr_denote_expr(m: &mut LinearM<'_>, c: &DiseqCnstr) -> Res<Expr> {
    let s = get_struct(m)?;
    let p = poly_denote(&s, c.p())?;
    Ok(crate::data::vocab::expr3::mk_not(mk_eq(
        &s,
        p,
        s.of_nat_zero().clone(),
    )))
}

/// `denoteIneq p strict` (private): `p < 0` or `p ≤ 0`.
fn denote_ineq(m: &mut LinearM<'_>, p: &Poly, strict: bool) -> Res<Expr> {
    let s = get_struct(m)?;
    let f = if strict {
        match s.lt_fn_q().get() {
            Some(f) => f.clone(),
            None => {
                return throw_error(
                    m.inner_mut(),
                    m!("`grind linarith` internal error, structure is not an ordered module"),
                );
            }
        }
    } else {
        match s.le_fn_q().get() {
            Some(f) => f.clone(),
            None => {
                return throw_error(
                    m.inner_mut(),
                    m!("`grind linarith` internal error, structure is not an ordered int module"),
                );
            }
        }
    };
    let pe = poly_denote(&s, p)?;
    Ok(Expr::app(Expr::app(f, pe), s.of_nat_zero().clone()))
}

/// `IneqCnstr.denoteExpr c`.
pub fn ineq_cnstr_denote_expr(m: &mut LinearM<'_>, c: &IneqCnstr) -> Res<Expr> {
    denote_ineq(m, c.p(), c.strict())
}

/// `EqCnstr.denoteExpr c`.
pub fn eq_cnstr_denote_expr(m: &mut LinearM<'_>, c: &EqCnstr) -> Res<Expr> {
    let s = get_struct(m)?;
    let p = poly_denote(&s, c.p())?;
    Ok(mk_eq(&s, p, s.of_nat_zero().clone()))
}

/// `denoteNum k` (private): `k • 1`.
pub fn denote_num(m: &mut LinearM<'_>, k: &Int) -> Res<Expr> {
    let s = get_struct(m)?;
    let one = get_one(m)?;
    Ok(Expr::app(
        Expr::app(
            s.zsmul_fn().clone(),
            crate::data::vocab::expr3::mk_int_lit(k),
        ),
        one,
    ))
}

/// `CommRing.Poly.denoteAsIntModuleExpr p`: the ring polynomial as a module term (each monomial
/// scaled by its coefficient with `zsmul`).
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.denoteAsIntModuleExpr", boxed)]
pub fn poly_denote_as_int_module_expr(
    m: &mut LinearM<'_>,
    p: lean_types::init::grind::ring::comm_solver::Poly,
) -> Res<lean_types::lean::expr::Expr> {
    use lean_types::init::grind::ring::comm_solver::PolyView as RPolyView;
    use lean_types::lean::expr::Expr;
    use lean_types::lean::meta::tactic::grind::arith::linear::types::StructApi;
    match p.view() {
        RPolyView::Num { k } => denote_num(m, k),
        RPolyView::Add { k, v, p } => {
            let (k, v, p) = (k.clone(), v.clone(), p.clone());
            let add = get_struct(m)?.add_fn().clone();
            let zsmul = get_struct(m)?.zsmul_fn().clone();
            let mon = crate::sym::arith::denote_expr::denote_mon(&mut LinearArith(m), &v)?;
            let rest = poly_denote_as_int_module_expr(m, p)?;
            let term = Expr::app(
                Expr::app(zsmul, crate::data::vocab::expr3::mk_int_lit(&k)),
                mon,
            );
            Ok(Expr::app(Expr::app(add, term), rest))
        }
        _ => unreachable!(),
    }
}

/// `CommRing.Poly.toIntModuleExpr p generation`: the denoted term, lightly preprocessed and
/// internalized under the module's virtual parent.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.toIntModuleExpr", boxed)]
pub fn poly_to_int_module_expr(
    m: &mut LinearM<'_>,
    p: lean_types::init::grind::ring::comm_solver::Poly,
    generation: Nat,
) -> Res<lean_types::lean::expr::Expr> {
    let e = poly_denote_as_int_module_expr(m, p)?;
    let e = crate::grind::simp::preprocess_light(m.inner_mut(), e)?;
    crate::grind::internalize::internalize_impl(
        m.inner_mut(),
        e.clone(),
        generation,
        lean_types::Option::some(crate::grind::arith::util::get_int_module_virtual_parent()),
    )?;
    Ok(e)
}

/// `LinearM`'s instances (`LinearM.lean`): `MonadCanon`, `MonadRing` (the structure's ring, read
/// with `getRing?` and modified through `withRingM`) and `MonadGetVar` (the ring state's
/// variables); no `MonadCommRing`, `MonadSemiring` or `MonadMkVar`.
pub struct LinearArith<'b, 'a>(pub &'b mut LinearM<'a>);

impl<'b, 'a> crate::sym::arith::monad::ArithM<'a> for LinearArith<'b, 'a> {
    fn meta(&mut self) -> &mut lean_types::monad::MetaM<'a> {
        crate::grind::handles::meta(self.0.inner_mut())
    }
    fn canon_expr(&mut self, e: lean_types::lean::expr::Expr) -> Res<lean_types::lean::expr::Expr> {
        crate::grind::arith::comm_ring::arith_insts::goal_canon_expr(self.0.inner_mut(), e)
    }
    fn synth_instance_q(
        &mut self,
        ty: lean_types::lean::expr::Expr,
    ) -> Res<Option<lean_types::lean::expr::Expr>> {
        crate::grind::arith::comm_ring::arith_insts::goal_synth_instance_q(self.0.inner_mut(), ty)
    }
    fn get_ring(&mut self) -> Res<lean_types::lean::meta::sym::arith::types::Ring> {
        super::linear_m::linear_m_get_ring(self.0)
    }
    fn modify_ring(
        &mut self,
        f: impl FnOnce(
            lean_types::lean::meta::sym::arith::types::Ring,
        ) -> lean_types::lean::meta::sym::arith::types::Ring,
    ) -> Res<()> {
        super::linear_m::with_ring_m(self.0, |r| {
            crate::grind::arith::comm_ring::arith_insts::RingArith(r).modify_ring(f)
        })
    }
    fn get_comm_ring(&mut self) -> Res<lean_types::lean::meta::sym::arith::types::CommRing> {
        crate::sym::arith::monad::no_instance(self.meta(), "MonadCommRing LinearM")
    }
    fn modify_comm_ring(
        &mut self,
        _: impl FnOnce(
            lean_types::lean::meta::sym::arith::types::CommRing,
        ) -> lean_types::lean::meta::sym::arith::types::CommRing,
    ) -> Res<()> {
        crate::sym::arith::monad::no_instance(self.meta(), "MonadCommRing LinearM")
    }
    fn get_semiring(&mut self) -> Res<lean_types::lean::meta::sym::arith::types::Semiring> {
        crate::sym::arith::monad::no_instance(self.meta(), "MonadSemiring LinearM")
    }
    fn modify_semiring(
        &mut self,
        _: impl FnOnce(
            lean_types::lean::meta::sym::arith::types::Semiring,
        ) -> lean_types::lean::meta::sym::arith::types::Semiring,
    ) -> Res<()> {
        crate::sym::arith::monad::no_instance(self.meta(), "MonadSemiring LinearM")
    }
    fn get_comm_semiring(
        &mut self,
    ) -> Res<lean_types::lean::meta::sym::arith::types::CommSemiring> {
        crate::sym::arith::monad::no_instance(self.meta(), "MonadCommSemiring LinearM")
    }
    fn modify_comm_semiring(
        &mut self,
        _: impl FnOnce(
            lean_types::lean::meta::sym::arith::types::CommSemiring,
        ) -> lean_types::lean::meta::sym::arith::types::CommSemiring,
    ) -> Res<()> {
        crate::sym::arith::monad::no_instance(self.meta(), "MonadCommSemiring LinearM")
    }
    fn get_var(&mut self, x: &Nat) -> Res<lean_types::lean::expr::Expr> {
        // `(← getRingState).vars[x]!`, `getRingState` through `withRingM`.
        let s = super::linear_m::with_ring_m(self.0, |r| {
            crate::grind::arith::comm_ring::ring_m::get_comm_ring_state(r)
        })?;
        Ok(
            crate::grind::arith::comm_ring::arith_insts::vars_get_bang(
                <lean_types::lean::data::persistent_array::PersistentArray<
                    lean_types::lean::expr::Expr,
                > as lean_obj::Value>::cast_ref(
                    crate::grind::arith::comm_ring::types::comm_ring_state_vars(&s),
                ),
                x,
            ),
        )
    }
    fn mk_var(&mut self, _: &lean_types::lean::expr::Expr) -> Res<Nat> {
        crate::sym::arith::monad::no_instance(self.meta(), "MonadMkVar LinearM")
    }
    fn report_issue_if_verbose(&mut self, msg: lean_types::lean::message::MessageData) -> Res<()> {
        crate::grind::arith::comm_ring::arith_insts::goal_report_issue_if_verbose(
            self.0.inner_mut(),
            msg,
        )
    }
}
