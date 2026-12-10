//! Port of Lake's `Lake.DSL.VerLit` (`src/lake/Lake/DSL/VerLit.lean`): version literals'
//! `ToExpr` functions (`SemVerCore`, `StdVer`, `ComparatorOp`, `VerComparator`, `VerRange`,
//! `InputVer`). The `ToExpr` instances, generic `toResultExpr`, and the `eval_ver%` and `v!`
//! elaborators stay the original's. Lake code is not under a heartbeat budget.
//!
//! Layouts: `SemVerCore`: major, minor, patch; `StdVer`: the `SemVerCore`, specialDescr;
//! `VerComparator`: ver, then the bytes op and includeSuffixes; `VerRange`: toString, clauses (an
//! `Array (Array VerComparator)`); `InputVer`: 0 `none`, 1 `git rev`, 2 `ver range`.

#![forbid(unsafe_code)]

use super::quote::name;
use lean_calls::lean::expr::{mk_app, mk_app_b, mk_app3, mk_const, mk_nat_lit, mk_str_lit};
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::lean::expr::Expr;
use lean_types::lean::level::{Level, LevelApi};
use lean_types::{List, ListApi};

/// `mkConst c []`.
fn konst(c: &str) -> Expr {
    mk_const(name(c), List::nil())
}

/// `mkConst c [levelZero]`.
fn konst0(c: &str) -> Expr {
    mk_const(name(c), List::from_vec(vec![Level::zero()]))
}

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

/// `Lake.DSL.SemVerCore.toExpr`: `SemVerCore.mk major minor patch`.
pub fn semver_core_to_expr(v: Obj) -> Expr {
    let lit = |i: usize| mk_nat_lit(Nat::cast_ref(field(&v, i)).clone());
    mk_app3(konst("Lake.SemVerCore.mk"), lit(0), lit(1), lit(2))
}

/// `Lake.DSL.StdVer.toExpr`: `StdVer.mk core specialDescr`.
pub fn std_ver_to_expr(v: Obj) -> Expr {
    let core = semver_core_to_expr(field(&v, 0).clone());
    let descr = mk_str_lit(LString::cast_ref(field(&v, 1)).clone());
    mk_app_b(konst("Lake.StdVer.mk"), core, descr)
}

/// `Lake.DSL.ComparatorOp.toExpr`: the operator's constructor.
pub fn comparator_op_to_expr(op: u8) -> Expr {
    konst(match op {
        0 => "Lake.ComparatorOp.lt",
        1 => "Lake.ComparatorOp.le",
        2 => "Lake.ComparatorOp.gt",
        3 => "Lake.ComparatorOp.ge",
        4 => "Lake.ComparatorOp.eq",
        _ => "Lake.ComparatorOp.ne",
    })
}

/// `Lake.DSL.VerComparator.toExpr`: `VerComparator.mk ver op includeSuffixes`.
pub fn ver_comparator_to_expr(v: Obj) -> Expr {
    let c = v.ctor().expect("a VerComparator");
    let ver = std_ver_to_expr(c.field(0).clone());
    let op = comparator_op_to_expr(c.u8(0));
    let suffixes = konst(if c.u8(1) != 0 {
        "Bool.true"
    } else {
        "Bool.false"
    });
    mk_app3(konst("Lake.VerComparator.mk"), ver, op, suffixes)
}

/// `List.toExprAux nil cons xs` (`ToExpr (List α)`): `cons x₁ (cons x₂ … nil)`.
fn list_to_expr(nil: &Expr, cons: &Expr, xs: &[Obj], f: &impl Fn(Obj) -> Expr) -> Expr {
    xs.iter().rev().fold(nil.clone(), |rest, x| {
        mk_app_b(cons.clone(), f(x.clone()), rest)
    })
}

/// `ToExpr (Array α)`: `List.toArray (α) (toExpr a.toList)`.
fn array_to_expr(ty: Expr, xs: &[Obj], f: &impl Fn(Obj) -> Expr) -> Expr {
    let nil = mk_app(konst0("List.nil"), ty.clone());
    let cons = mk_app(konst0("List.cons"), ty.clone());
    mk_app_b(konst0("List.toArray"), ty, list_to_expr(&nil, &cons, xs, f))
}

/// `Lake.DSL.VerRange.toExpr`: `VerRange.mk toString clauses`.
pub fn ver_range_to_expr(v: Obj) -> Expr {
    let s = mk_str_lit(LString::cast_ref(field(&v, 0)).clone());
    let comparator = konst("Lake.VerComparator");
    let clause_ty = mk_app(konst0("Array"), comparator.clone());
    let clauses: Vec<Obj> = LArray::<Obj>::cast_ref(field(&v, 1))
        .iter()
        .cloned()
        .collect();
    let clause = |c: Obj| {
        let cs: Vec<Obj> = LArray::<Obj>::cast_ref(&c).iter().cloned().collect();
        array_to_expr(comparator.clone(), &cs, &ver_comparator_to_expr)
    };
    let clauses = array_to_expr(clause_ty, &clauses, &clause);
    mk_app_b(konst("Lake.VerRange.mk"), s, clauses)
}

/// `Lake.DSL.InputVer.toExpr`: `InputVer.none`, `InputVer.git rev` or `InputVer.ver range`.
pub fn input_ver_to_expr(v: Obj) -> Expr {
    match v.ctor() {
        None => konst("Lake.InputVer.none"),
        Some(c) if c.tag() == 1 => mk_app(
            konst("Lake.InputVer.git"),
            mk_str_lit(LString::cast_ref(c.field(0)).clone()),
        ),
        Some(c) => mk_app(
            konst("Lake.InputVer.ver"),
            ver_range_to_expr(c.field(0).clone()),
        ),
    }
}
