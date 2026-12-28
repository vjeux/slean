//! Ports of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/Linear/Var.lean` and
//! `src/Lean/Meta/Tactic/Grind/Arith/Linear/DenoteExpr.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0), the latter for
//! `LinearM`: linarith's variables, and the terms its polynomials and constraints denote, ring
//! polynomials included (`CommRing.Poly.denoteAsIntModuleExpr`/`toIntModuleExpr`, their monomials
//! through `LinearM`'s instances, `LinearArith`, on slean-sym's `denoteMon`).
//!
//! Safe code over lean-types handles; entries from
//! export!.

use super::known::{Diseq, Eqn, Ineq};
use super::linear_m::{get_one, get_struct, modify_struct_with, set_term_struct_id};
use super::ring_poly::RingPoly;
use super::store;
use crate::grind::handles::{Res, throw_error};
use crate::m;
use lean_obj::{Int, Nat, Value};
use lean_types::List;
use lean_types::init::grind::ring::comm_solver::{Poly as LRingPoly, PolyView as RingPolyView};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::arith::linear::types::Struct;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::LinearM;
use lean_types::prelude::*;
use slean_base::linarith::{Poly, Term};
use slean_base::number::Integer;
use slean_rt::containers::TreeSetExt;
use slean_rt::containers::{PersistentArrayExt, PersistentHashMapExt};

names! {
    EQ = "Eq";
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
    let var = PersistentArrayExt::size(PersistentArray::<Expr>::cast_ref(s.vars())).clone();
    let (e2, var2) = (e.clone(), var.clone());
    modify_struct_with(m, move |s: Struct| {
        let vars = PersistentArray::<Expr>::cast_ref(s.vars())
            .clone()
            .push(e2.clone());
        let vm = PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.var_map())
            .clone()
            .insert(ExprPtr::mk(e2), var2);
        let occurs = PersistentArray::<TreeSet<Nat>>::cast_ref(s.occurs())
            .clone()
            .push(TreeSetExt::empty());
        s.with_vars(vars.into_obj())
            .with_var_map(vm.into_obj())
            .with_occurs(occurs.into_obj())
    });
    store::change(m, |c| c.add_variable())?;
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
fn var_of(s: &Struct, x: &Nat) -> Expr {
    let vars = PersistentArray::<Expr>::cast_ref(s.vars());
    crate::data::panic::persistent_expr(vars, x)
}

/// `Poly.denoteExpr.denoteTerm k x`.
fn denote_term(s: &Struct, (k, x): &Term) -> Expr {
    let v = var_of(s, &Nat::from(x));
    if *k == Integer::ONE {
        return v;
    }
    let k = crate::data::vocab::expr3::mk_int_lit(&Int::from(k));
    Expr::app(Expr::app(s.zsmul_fn().clone(), k), v)
}

/// `p.denoteExpr`.
pub(super) fn denote_poly(m: &mut LinearM<'_>, p: &Poly) -> Res<Expr> {
    Ok(denote(&get_struct(m)?, p))
}

fn denote(s: &Struct, p: &Poly) -> Expr {
    let Some((first, rest)) = p.terms().split_first() else {
        return s.zero().clone();
    };
    let add = |sum, t| Expr::app(Expr::app(s.add_fn().clone(), sum), denote_term(s, t));
    rest.iter().fold(denote_term(s, first), add)
}

/// `mkEq a b` (private): `a = b` at the structure's type.
fn mk_eq(s: &Struct, a: Expr, b: Expr) -> Expr {
    let u = Level::succ(s.u().clone());
    [s.r#type().clone(), a, b].into_iter().fold(
        Expr::r#const(EQ.get().clone(), List::from_vec(vec![u])),
        Expr::app,
    )
}

/// `c.denoteExpr`: `p ≠ 0`.
pub(super) fn denote_diseq(m: &mut LinearM<'_>, c: &Diseq) -> Res<Expr> {
    let s = get_struct(m)?;
    let eq = mk_eq(&s, denote(&s, &c.p), s.of_nat_zero().clone());
    Ok(crate::data::vocab::expr3::mk_not(eq))
}

/// `c.denoteExpr`: `p < 0` or `p ≤ 0`.
pub(super) fn denote_ineq(m: &mut LinearM<'_>, c: &Ineq) -> Res<Expr> {
    let s = get_struct(m)?;
    let (f, what) = match c.strict {
        true => (s.lt_fn_q(), "an ordered module"),
        false => (s.le_fn_q(), "an ordered int module"),
    };
    let Some(f) = f.get().cloned() else {
        let what = format!("`grind linarith` internal error, structure is not {what}");
        return throw_error(m.inner_mut(), m!(what));
    };
    let p = denote(&s, &c.p);
    Ok(Expr::app(Expr::app(f, p), s.of_nat_zero().clone()))
}

/// `c.denoteExpr`: `p = 0`.
pub(super) fn denote_eq(m: &mut LinearM<'_>, c: &Eqn) -> Res<Expr> {
    let s = get_struct(m)?;
    Ok(mk_eq(&s, denote(&s, &c.p), s.of_nat_zero().clone()))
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

/// `p.denoteAsIntModuleExpr`: the ring polynomial as a module term (each monomial scaled by its coefficient with `zsmul`).
fn denote_as_int_module(m: &mut LinearM<'_>, mut p: &LRingPoly) -> Res<Expr> {
    let mut terms = Vec::new();
    let last = loop {
        match p.view() {
            RingPolyView::Num { k } => break denote_num(m, k)?,
            RingPolyView::Add { k, v, p: rest } => {
                let s = get_struct(m)?;
                let x = crate::sym::arith::denote_expr::denote_mon(&mut LinearArith(m), v)?;
                let k = crate::data::vocab::expr3::mk_int_lit(k);
                let term = Expr::app(Expr::app(s.zsmul_fn().clone(), k), x);
                terms.push(Expr::app(s.add_fn().clone(), term));
                p = rest;
            }
            _ => unreachable!(),
        }
    };
    Ok(terms
        .into_iter()
        .rev()
        .fold(last, |rest, f| Expr::app(f, rest)))
}

/// `p.toIntModuleExpr generation`: the denoted term, lightly preprocessed and internalized under the module's virtual parent.
pub(super) fn to_int_module_expr(m: &mut LinearM<'_>, p: &RingPoly, generation: Nat) -> Res<Expr> {
    let e = denote_as_int_module(m, &p.0)?;
    let e = crate::grind::simp::preprocess_light(m.inner_mut(), e)?;
    crate::grind::internalize::internalize_impl(
        m.inner_mut(),
        e.clone(),
        generation,
        lean_types::Option::some(crate::grind::arith::util::get_int_module_virtual_parent()),
    )?;
    Ok(e)
}

/// `CommRing.Poly.denoteAsIntModuleExpr p`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.denoteAsIntModuleExpr", boxed)]
pub fn poly_denote_as_int_module_expr(m: &mut LinearM<'_>, p: LRingPoly) -> Res<Expr> {
    denote_as_int_module(m, &p)
}

/// `CommRing.Poly.toIntModuleExpr p generation`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.toIntModuleExpr", boxed)]
pub fn poly_to_int_module_expr(m: &mut LinearM<'_>, p: LRingPoly, generation: Nat) -> Res<Expr> {
    to_int_module_expr(m, &RingPoly(p), generation)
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
