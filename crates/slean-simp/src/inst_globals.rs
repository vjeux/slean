//! The hand-written instances of Lean v4.36.0's Simp modules (Copyright Microsoft Corporation and
//! Lean FRO, Apache 2.0), built from their sources as the modules' globals (spec 002 FR16):
//! `Lean/Meta/Tactic/Simp/SimpTheorems.lean`'s `ToFormat SimpTheorem` and `LT Origin`,
//! `Lean/Meta/Tactic/Simp/Simproc.lean`'s `ToFormat SimprocEntry` and
//! `Lean/Meta/Tactic/Simp/Types.lean`'s `AndThen Simproc`/`AndThen DSimproc`. Derived instances
//! are lean-derive's (PORTING.md), never built here.

#![forbid(unsafe_code)]

use lean_calls::lean as lc;
use lean_obj::closure::Closure;
use lean_obj::{LString, Obj, Value};
use lean_types::init::data::format::basic::{Format, FormatApi as _};
use lean_types::monad::MetaSimpFamily;
use slean_core::rt::views::*;

/// `format n` for a name: `ToFormat Name`'s `n.toString` as text.
fn name_format(n: &Name) -> Format {
    Format::text(lean_calls::init::data::to_string::name::to_string(
        n.clone(),
        true,
    ))
}

/// `instance : ToFormat SimpTheorem`: `format s.origin.key ++ f!":{s.priority}" ++ perm`, the
/// last `":perm"` for a permutation theorem.
pub fn inst_to_format_simp_theorem() -> Closure {
    use lean_types::lean::meta::tactic::simp::simp_theorems::{SimpTheorem, SimpTheoremApi as _};
    Closure::from_fn(1, |mut args| {
        let s = SimpTheorem::from_obj(args.remove(0));
        let perm = Format::text(LString::new(if s.perm() { ":perm" } else { "" }));
        let name = name_format(&crate::simp_theorems::origin_key(s.origin()));
        let prio = Format::append(
            Format::append(
                Format::text(LString::new(":")),
                Format::text(lean_calls::init::data::repr::repr_fast(
                    s.priority().clone(),
                )),
            ),
            Format::text(LString::new("")),
        );
        Format::append(Format::append(name, prio), perm).into_obj()
    })
}

/// `instance : LT Origin`: its only field is a proposition, so the object is the erased `box 0`.
pub fn inst_lt_origin() -> Obj {
    Obj::boxed(0)
}

/// `instance : ToFormat SimprocEntry`: `format e.declName`.
pub fn inst_to_format_simproc_entry() -> Closure {
    use lean_types::lean::meta::tactic::simp::types::{
        SimprocEntry, SimprocEntryApi as _, SimprocOLeanEntryApi as _,
    };
    Closure::from_fn(1, |mut args| {
        let e = SimprocEntry::from_obj(args.remove(0));
        name_format(e.to_simproc_o_lean_entry().decl_name()).into_obj()
    })
}

/// `instance : AndThen Simproc`: `andThen s₁ s₂ := andThen s₁ (s₂ ())`, the second simproc forced
/// when the instance is applied, as in Lean.
pub fn inst_and_then_simproc() -> Closure {
    Closure::from_fn(2, |mut args| {
        let s1 = args.remove(0);
        let s2 = Closure::from_obj(args.remove(0)).apply(vec![Obj::boxed(0)]);
        Closure::from_monadic_fn::<MetaSimpFamily>(1, move |m, mut a| {
            let e = Expr::from_obj(a.remove(0));
            lc::meta::tactic::simp::types::and_then(m, s1.clone(), s2.clone(), e)
                .map(Value::into_obj)
                .map_err(Value::into_obj)
        })
        .into_obj()
    })
}

/// `instance : AndThen DSimproc`: `andThen s₁ s₂ := dandThen s₁ (s₂ ())`.
pub fn inst_and_then_dsimproc() -> Closure {
    Closure::from_fn(2, |mut args| {
        let s1 = args.remove(0);
        let s2 = Closure::from_obj(args.remove(0)).apply(vec![Obj::boxed(0)]);
        Closure::from_monadic_fn::<MetaSimpFamily>(1, move |m, mut a| {
            let e = Expr::from_obj(a.remove(0));
            lc::meta::tactic::simp::types::dand_then(m, s1.clone(), s2.clone(), e)
                .map(Value::into_obj)
                .map_err(Value::into_obj)
        })
        .into_obj()
    })
}

// -------------------------------------------------------------------------------------------------
// Simp.Arith (Lean/Meta/Tactic/Simp/Arith/{Nat,Int}/Basic.lean)

use lean_types::lean::to_expr::{ToExpr, ToExprApi};

slean_core::static_name! {
    N_NAT_LINEAR_EXPR = "Nat.Internal.Linear.Expr";
    N_NAT_LINEAR_EXPR_CNSTR = "Nat.Internal.Linear.ExprCnstr";
    N_INT_LINEAR_POLY = "Int.Internal.Linear.Poly";
    N_INT_LINEAR_EXPR = "Int.Internal.Linear.Expr";
}

/// A `ToExpr` instance: `toExpr` the closure over `f`, `toTypeExpr` the type's constant.
fn to_expr_inst<T: Value>(f: fn(Obj) -> Expr, type_name: &Name) -> ToExpr<T>
where
    ToExpr<T>: ToExprApi<T>,
{
    let to_expr = Closure::from_fn(1, move |mut args| f(args.remove(0)).into_obj());
    ToExpr::mk(
        to_expr.into_obj(),
        Expr::r#const(type_name.clone(), lean_types::List::nil()),
    )
}

/// `instance : ToExpr LinearExpr`: `a.toExpr`, the type `Nat.Internal.Linear.Expr`.
pub fn nat_inst_to_expr_linear_expr() -> ToExpr<Obj> {
    to_expr_inst(
        |x| {
            crate::arith::nat::linear_expr_to_expr(
                &lean_types::init::data::nat::internal::linear::Expr::from_obj(x),
            )
        },
        N_NAT_LINEAR_EXPR.get(),
    )
}

/// `instance : ToExpr LinearCnstr`: `a.toExpr`, the type `Nat.Internal.Linear.ExprCnstr`.
pub fn nat_inst_to_expr_linear_cnstr() -> ToExpr<Obj> {
    to_expr_inst(
        |x| {
            crate::arith::nat::linear_cnstr_to_expr(
                &lean_types::init::data::nat::internal::linear::ExprCnstr::from_obj(x),
            )
        },
        N_NAT_LINEAR_EXPR_CNSTR.get(),
    )
}

/// `instance : ToExpr Int.Internal.Linear.Poly`: `ofPoly a`.
pub fn int_inst_to_expr_poly() -> ToExpr<Obj> {
    to_expr_inst(
        |x| crate::arith::int::of_poly(&lean_types::init::data::int::linear::Poly::from_obj(x)),
        N_INT_LINEAR_POLY.get(),
    )
}

/// `instance : ToExpr Int.Internal.Linear.Expr`: `ofLinearExpr a`.
pub fn int_inst_to_expr_expr() -> ToExpr<Obj> {
    to_expr_inst(
        |x| {
            crate::arith::int::of_linear_expr(&lean_types::init::data::int::linear::Expr::from_obj(
                x,
            ))
        },
        N_INT_LINEAR_EXPR.get(),
    )
}

// -------------------------------------------------------------------------------------------------
// MonadSimp SimpM (Lean/Meta/Tactic/Simp/Main.lean)

/// `instance : MonadSimp SimpM`: `withNewLemmas := withNewLemmas`, `dsimp := dsimp`, and `simp e`
/// returns `.rfl` when simp leaves `e` unchanged, else `.step r.expr (← r.getProof)`.
pub fn inst_monad_simp_simp_m() -> lean_types::lean::meta::monad_simp::MonadSimp<Obj> {
    use lean_types::lean::meta::monad_simp::{
        MonadSimp, MonadSimpApi as _, Result as MResult, ResultApi as _,
    };
    use lean_types::lean::meta::tactic::simp::types::ResultApi as _;
    // `withNewLemmas {α} xs k`: the erased type argument comes first.
    let with_new_lemmas = Closure::from_monadic_fn::<MetaSimpFamily>(3, |m, mut args| {
        let k = args.remove(2);
        let xs = lean_obj::LArray::<Expr>::from_obj(args.remove(1));
        crate::main::exports::with_new_lemmas_obj(m, &xs, k).map_err(Value::into_obj)
    });
    let dsimp = Closure::from_monadic_fn::<MetaSimpFamily>(1, |m, mut args| {
        let e = Expr::from_obj(args.remove(0));
        crate::types::dsimp(m, e)
            .map(Value::into_obj)
            .map_err(Value::into_obj)
    });
    let simp = Closure::from_monadic_fn::<MetaSimpFamily>(1, |m, mut args| {
        let e = Expr::from_obj(args.remove(0));
        let r = crate::types::simp(m, e.clone()).map_err(Value::into_obj)?;
        if *r.expr() == e {
            return Ok(MResult::rfl().into_obj());
        }
        let h = {
            use crate::runtime::SimpOps as _;
            crate::types::result_get_proof(m.meta_m(), &r).map_err(Value::into_obj)?
        };
        Ok(MResult::step(r.expr().clone(), h).into_obj())
    });
    MonadSimp::mk(
        with_new_lemmas.into_obj(),
        dsimp.into_obj(),
        simp.into_obj(),
    )
}
