//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Arith/ToExpr.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): `ToExpr` instances for the commutative ring solver's `Power`,
//! `Mon`, `Poly` and `Expr`.

use crate::num::int_of;
use lean_abi::init::grind::ring::comm_solver::{
    Expr as RExpr, ExprView, Mon, MonView, Poly, PolyView, Power,
};
use lean_abi::{Handle, Int, Nat};
use slean_leanobj::compiled::O;
use slean_leanobj::obj::{Expr, ObjRef, mk_app, mk_const};
use slean_rt::lean::*;

const MODULE: &str = "Lean.Meta.Sym.Arith.ToExpr";

unsafe extern "C" {
    fn l_Lean_mkNatLit(n: O) -> O;
    fn l_Lean_instToExprInt_mkNat(n: O) -> O;
    fn l_Lean_Level_ofNat(n: O) -> O;
}

slean_leanobj::static_name!(POWER = "Lean.Grind.CommRing.Power");
slean_leanobj::static_name!(POWER_MK = "Lean.Grind.CommRing.Power.mk");
slean_leanobj::static_name!(MON = "Lean.Grind.CommRing.Mon");
slean_leanobj::static_name!(MON_UNIT = "Lean.Grind.CommRing.Mon.unit");
slean_leanobj::static_name!(MON_MULT = "Lean.Grind.CommRing.Mon.mult");
slean_leanobj::static_name!(POLY = "Lean.Grind.CommRing.Poly");
slean_leanobj::static_name!(POLY_NUM = "Lean.Grind.CommRing.Poly.num");
slean_leanobj::static_name!(POLY_ADD = "Lean.Grind.CommRing.Poly.add");
slean_leanobj::static_name!(EXPR = "Lean.Grind.CommRing.Expr");
slean_leanobj::static_name!(EXPR_NUM = "Lean.Grind.CommRing.Expr.num");
slean_leanobj::static_name!(EXPR_INT_CAST = "Lean.Grind.CommRing.Expr.intCast");
slean_leanobj::static_name!(EXPR_NAT_CAST = "Lean.Grind.CommRing.Expr.natCast");
slean_leanobj::static_name!(EXPR_VAR = "Lean.Grind.CommRing.Expr.var");
slean_leanobj::static_name!(EXPR_ADD = "Lean.Grind.CommRing.Expr.add");
slean_leanobj::static_name!(EXPR_MUL = "Lean.Grind.CommRing.Expr.mul");
slean_leanobj::static_name!(EXPR_SUB = "Lean.Grind.CommRing.Expr.sub");
slean_leanobj::static_name!(EXPR_NEG = "Lean.Grind.CommRing.Expr.neg");
slean_leanobj::static_name!(EXPR_POW = "Lean.Grind.CommRing.Expr.pow");
slean_leanobj::static_name!(NEG_NEG = "Neg.neg");
slean_leanobj::static_name!(INT = "Int");
slean_leanobj::static_name!(INT_INST_NEG = "Int.instNegInt");

fn expr(o: O) -> Expr {
    unsafe { Expr::from_owned(o) }
}

fn nil() -> ObjRef {
    unsafe { ObjRef::from_owned(lean_box(0)) }
}

/// `mkConst n` (no universe levels).
fn konst(n: O) -> Expr {
    let n = unsafe { ObjRef::from_borrowed(n) };
    mk_const(&n, &nil())
}

fn apps(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, a| mk_app(&f, a))
}

/// `toExpr n` for `n : Nat`: `mkNatLit n`.
fn nat_to_expr(n: &Nat) -> Expr {
    expr(unsafe { l_Lean_mkNatLit(n.clone().into_raw()) })
}

/// `toExpr i` for `i : Int` (`Lean/ToExpr.lean`): `OfNat.ofNat` of `i`, negated when `i < 0`.
fn int_to_expr(i: &Int) -> Expr {
    unsafe {
        if lean_int_dec_le(int_of(0).as_raw(), i.as_raw()) != 0 {
            return expr(l_Lean_instToExprInt_mkNat(lean_int_to_nat(
                i.clone().into_raw(),
            )));
        }
        let neg = lean_int_neg(i.as_raw());
        let n = expr(l_Lean_instToExprInt_mkNat(lean_int_to_nat(neg)));
        let levels = ObjRef::from_owned(lean_alloc_ctor(1, 2, 0));
        lean_ctor_set(levels.raw(), 0, l_Lean_Level_ofNat(lean_box(0)));
        lean_ctor_set(levels.raw(), 1, lean_box(0));
        let neg_fn = mk_const(&ObjRef::from_borrowed(NEG_NEG.get()), &levels);
        apps(neg_fn, &[konst(INT.get()), konst(INT_INST_NEG.get()), n])
    }
}

/// `ofPower p`: `Power.mk x k`.
pub fn of_power(p: &Power) -> Expr {
    apps(
        konst(POWER_MK.get()),
        &[nat_to_expr(p.x()), nat_to_expr(p.k())],
    )
}

/// `ofMon m`.
pub fn of_mon(m: &Mon) -> Expr {
    match m.view() {
        MonView::Unit => konst(MON_UNIT.get()),
        MonView::Mult { p, m } => apps(konst(MON_MULT.get()), &[of_power(p), of_mon(m)]),
    }
}

/// `ofPoly p`.
pub fn of_poly(p: &Poly) -> Expr {
    match p.view() {
        PolyView::Num { k } => apps(konst(POLY_NUM.get()), &[int_to_expr(k)]),
        PolyView::Add { k, v, p } => apps(
            konst(POLY_ADD.get()),
            &[int_to_expr(k), of_mon(v), of_poly(p)],
        ),
    }
}

/// `ofRingExpr e`.
pub fn of_ring_expr(e: &RExpr) -> Expr {
    let un = |c: O, a: Expr| apps(konst(c), &[a]);
    let bin = |c: O, a: &RExpr, b: &RExpr| apps(konst(c), &[of_ring_expr(a), of_ring_expr(b)]);
    match e.view() {
        ExprView::Num { k } => un(EXPR_NUM.get(), int_to_expr(k)),
        ExprView::IntCast { k } => un(EXPR_INT_CAST.get(), int_to_expr(k)),
        ExprView::NatCast { k } => un(EXPR_NAT_CAST.get(), nat_to_expr(k)),
        ExprView::Var { i } => un(EXPR_VAR.get(), nat_to_expr(i)),
        ExprView::Add { a, b } => bin(EXPR_ADD.get(), a, b),
        ExprView::Mul { a, b } => bin(EXPR_MUL.get(), a, b),
        ExprView::Sub { a, b } => bin(EXPR_SUB.get(), a, b),
        ExprView::Neg { a } => un(EXPR_NEG.get(), of_ring_expr(a)),
        ExprView::Pow { a, k } => apps(konst(EXPR_POW.get()), &[of_ring_expr(a), nat_to_expr(k)]),
    }
}

fn own<T: Handle>(o: O) -> T {
    unsafe { T::from_raw(o) }
}

slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.Arith.ofPower",
    fn l_Lean_Meta_Sym_Arith_ofPower(p: O) -> O, owned [p], of_power(&own(p)).into_raw());
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.Arith.ofMon",
    fn l_Lean_Meta_Sym_Arith_ofMon(m: O) -> O, owned [m], of_mon(&own(m)).into_raw());
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.Arith.ofPoly",
    fn l_Lean_Meta_Sym_Arith_ofPoly(p: O) -> O, owned [p], of_poly(&own(p)).into_raw());
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.Arith.ofRingExpr",
    fn l_Lean_Meta_Sym_Arith_ofRingExpr(e: O) -> O, owned [e], of_ring_expr(&own(e)).into_raw());

#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_Sym_Arith_instToExprPower: O = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_Sym_Arith_instToExprMon: O = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_Sym_Arith_instToExprPoly: O = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_Sym_Arith_instToExprExpr: O = std::ptr::null_mut();

/// `{ toExpr := f, toTypeExpr := mkConst ty }`, persistent.
unsafe fn instance(f: unsafe extern "C" fn(O) -> O, ty: O) -> O {
    unsafe {
        let o = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(o, 0, lean_alloc_closure(f as *mut _, 1, 0));
        lean_ctor_set(o, 1, konst(ty).into_raw());
        lean_mark_persistent(o);
        o
    }
}

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Sym_Arith_ToExpr, meta_initialize_Lean_Meta_Sym_Arith_ToExpr, initialize_Lean_Meta_Sym_Arith_ToExpr;
    imports: [
        Init_Grind_Ring_CommSemiringAdapter: runtime_initialize_Init_Grind_Ring_CommSemiringAdapter, initialize_Init_Grind_Ring_CommSemiringAdapter,
        Lean_ToExpr: runtime_initialize_Lean_ToExpr, initialize_Lean_ToExpr,
    ];
    globals: [
        l_Lean_Meta_Sym_Arith_instToExprPower,
        l_Lean_Meta_Sym_Arith_instToExprMon,
        l_Lean_Meta_Sym_Arith_instToExprPoly,
        l_Lean_Meta_Sym_Arith_instToExprExpr,
    ];
    aliases: [];
    runtime: |_| {
        unsafe {
            l_Lean_Meta_Sym_Arith_instToExprPower = instance(l_Lean_Meta_Sym_Arith_ofPower, POWER.get());
            l_Lean_Meta_Sym_Arith_instToExprMon = instance(l_Lean_Meta_Sym_Arith_ofMon, MON.get());
            l_Lean_Meta_Sym_Arith_instToExprPoly = instance(l_Lean_Meta_Sym_Arith_ofPoly, POLY.get());
            l_Lean_Meta_Sym_Arith_instToExprExpr = instance(l_Lean_Meta_Sym_Arith_ofRingExpr, EXPR.get());
        }
        None
    };
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Meta_Sym_Arith_ofPower as *const (),
        l_Lean_Meta_Sym_Arith_ofMon as *const (),
        l_Lean_Meta_Sym_Arith_ofPoly as *const (),
        l_Lean_Meta_Sym_Arith_ofRingExpr as *const (),
        runtime_initialize_Lean_Meta_Sym_Arith_ToExpr as *const (),
        meta_initialize_Lean_Meta_Sym_Arith_ToExpr as *const (),
        initialize_Lean_Meta_Sym_Arith_ToExpr as *const (),
    ]
}
