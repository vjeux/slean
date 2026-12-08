//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Arith/VarRename.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): renaming and collecting the variables of the commutative ring
//! solver's `Power`, `Mon`, `Poly` and `Expr` (`Lean.Meta.Tactic.Grind.VarRename`'s `VarRename`
//! and `VarCollector`).

use crate::num::nat_of;
use lean_abi::init::grind::ring::comm_solver::{
    Expr, ExprView, Mon, MonView, Poly, PolyView, Power,
};
use lean_abi::{Handle, Nat};
use slean_leanobj::compiled::O;
use slean_leanobj::containers::{NAT, hash_map};
use slean_rt::lean::*;

const MODULE: &str = "Lean.Meta.Sym.Arith.VarRename";

unsafe extern "C" {
    fn l_Lean_Meta_Grind_collectVar(x: O, s: O) -> O;
}

/// `f x` for `f : VarRename`, a one-field structure, so its `map : Std.HashMap Var Var` itself:
/// `f.map[x]?.getD 0`.
fn rename(f: O, x: &Nat) -> Nat {
    unsafe {
        let r = hash_map::get_opt(&NAT, f, x.as_raw());
        if lean_is_scalar(r) {
            return nat_of(0);
        }
        let v = lean_ctor_get(r, 0);
        lean_inc(v);
        lean_dec(r);
        Nat::from_raw(v)
    }
}

/// `Power.renameVars pw f`: `{ pw with x := f pw.x }`.
pub fn power_rename_vars(pw: &Power, f: O) -> Power {
    Power::mk(rename(f, pw.x()), pw.k().clone())
}

/// `Mon.renameVars m f`.
pub fn mon_rename_vars(m: &Mon, f: O) -> Mon {
    match m.view() {
        MonView::Unit => Mon::unit(),
        MonView::Mult { p, m } => Mon::mult(power_rename_vars(p, f), mon_rename_vars(m, f)),
    }
}

/// `Poly.renameVars p f`.
pub fn poly_rename_vars(p: &Poly, f: O) -> Poly {
    match p.view() {
        PolyView::Num { .. } => p.clone(),
        PolyView::Add { k, v, p } => {
            Poly::add(k.clone(), mon_rename_vars(v, f), poly_rename_vars(p, f))
        }
    }
}

/// `Expr.renameVars e f`.
pub fn expr_rename_vars(e: &Expr, f: O) -> Expr {
    match e.view() {
        ExprView::Num { .. } | ExprView::NatCast { .. } | ExprView::IntCast { .. } => e.clone(),
        ExprView::Var { i } => Expr::var(rename(f, i)),
        ExprView::Neg { a } => Expr::neg(expr_rename_vars(a, f)),
        ExprView::Add { a, b } => Expr::add(expr_rename_vars(a, f), expr_rename_vars(b, f)),
        ExprView::Sub { a, b } => Expr::sub(expr_rename_vars(a, f), expr_rename_vars(b, f)),
        ExprView::Mul { a, b } => Expr::mul(expr_rename_vars(a, f), expr_rename_vars(b, f)),
        ExprView::Pow { a, k } => Expr::pow(expr_rename_vars(a, f), k.clone()),
    }
}

/// `collectVar x s`: `s.insert x`.
fn collect_var(x: &Nat, s: O) -> O {
    unsafe { l_Lean_Meta_Grind_collectVar(x.clone().into_raw(), s) }
}

/// `Power.collectVars pw s`.
pub fn power_collect_vars(pw: &Power, s: O) -> O {
    collect_var(pw.x(), s)
}

/// `Mon.collectVars m s`: the powers' variables, in order.
pub fn mon_collect_vars(mut m: &Mon, mut s: O) -> O {
    while let MonView::Mult { p, m: rest } = m.view() {
        s = power_collect_vars(p, s);
        m = rest;
    }
    s
}

/// `Poly.collectVars p s`: the monomials' variables, in order.
pub fn poly_collect_vars(mut p: &Poly, mut s: O) -> O {
    while let PolyView::Add { v, p: rest, .. } = p.view() {
        s = mon_collect_vars(v, s);
        p = rest;
    }
    s
}

/// `Expr.collectVars e s`: the variables, left to right.
pub fn expr_collect_vars(e: &Expr, s: O) -> O {
    match e.view() {
        ExprView::Num { .. } | ExprView::NatCast { .. } | ExprView::IntCast { .. } => s,
        ExprView::Var { i } => collect_var(i, s),
        ExprView::Neg { a } | ExprView::Pow { a, .. } => expr_collect_vars(a, s),
        ExprView::Add { a, b } | ExprView::Sub { a, b } | ExprView::Mul { a, b } => {
            expr_collect_vars(b, expr_collect_vars(a, s))
        }
    }
}

fn own<T: Handle>(o: O) -> T {
    unsafe { T::from_raw(o) }
}

macro_rules! rename_entry {
    ($name:ident, $boxed:ident, $lean:literal, $f:ident) => {
        slean_leanobj::entry!(MODULE, $lean, fn $name(e: O, f: O) -> O, owned [e], $f(&own(e), f).into_raw());
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $boxed(e: O, f: O) -> O {
            unsafe {
                let r = $name(e, f);
                lean_dec(f);
                r
            }
        }
    };
}

rename_entry!(
    l_Lean_Grind_CommRing_Power_renameVars,
    l_Lean_Grind_CommRing_Power_renameVars___boxed,
    "Lean.Grind.CommRing.Power.renameVars",
    power_rename_vars
);
rename_entry!(
    l_Lean_Grind_CommRing_Mon_renameVars,
    l_Lean_Grind_CommRing_Mon_renameVars___boxed,
    "Lean.Grind.CommRing.Mon.renameVars",
    mon_rename_vars
);
rename_entry!(
    l_Lean_Grind_CommRing_Poly_renameVars,
    l_Lean_Grind_CommRing_Poly_renameVars___boxed,
    "Lean.Grind.CommRing.Poly.renameVars",
    poly_rename_vars
);
rename_entry!(
    l_Lean_Grind_CommRing_Expr_renameVars,
    l_Lean_Grind_CommRing_Expr_renameVars___boxed,
    "Lean.Grind.CommRing.Expr.renameVars",
    expr_rename_vars
);
slean_leanobj::entry!(MODULE, "Lean.Grind.CommRing.Power.collectVars",
    fn l_Lean_Grind_CommRing_Power_collectVars(e: O, s: O) -> O, owned [e, s], power_collect_vars(&own(e), s));
slean_leanobj::entry!(MODULE, "Lean.Grind.CommRing.Mon.collectVars",
    fn l_Lean_Grind_CommRing_Mon_collectVars(e: O, s: O) -> O, owned [e, s], mon_collect_vars(&own(e), s));
slean_leanobj::entry!(MODULE, "Lean.Grind.CommRing.Poly.collectVars",
    fn l_Lean_Grind_CommRing_Poly_collectVars(e: O, s: O) -> O, owned [e, s], poly_collect_vars(&own(e), s));
slean_leanobj::entry!(MODULE, "Lean.Grind.CommRing.Expr.collectVars",
    fn l_Lean_Grind_CommRing_Expr_collectVars(e: O, s: O) -> O, owned [e, s], expr_collect_vars(&own(e), s));

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Sym_Arith_VarRename, meta_initialize_Lean_Meta_Sym_Arith_VarRename, initialize_Lean_Meta_Sym_Arith_VarRename;
    imports: [
        Init_Grind_Ring_CommSemiringAdapter: runtime_initialize_Init_Grind_Ring_CommSemiringAdapter, initialize_Init_Grind_Ring_CommSemiringAdapter,
        Lean_Meta_Tactic_Grind_VarRename: runtime_initialize_Lean_Meta_Tactic_Grind_VarRename, initialize_Lean_Meta_Tactic_Grind_VarRename,
    ];
    globals: [];
    aliases: [];
    runtime: |_| None;
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Grind_CommRing_Power_renameVars as *const (),
        l_Lean_Grind_CommRing_Power_renameVars___boxed as *const (),
        l_Lean_Grind_CommRing_Mon_renameVars as *const (),
        l_Lean_Grind_CommRing_Mon_renameVars___boxed as *const (),
        l_Lean_Grind_CommRing_Poly_renameVars as *const (),
        l_Lean_Grind_CommRing_Poly_renameVars___boxed as *const (),
        l_Lean_Grind_CommRing_Expr_renameVars as *const (),
        l_Lean_Grind_CommRing_Expr_renameVars___boxed as *const (),
        l_Lean_Grind_CommRing_Power_collectVars as *const (),
        l_Lean_Grind_CommRing_Mon_collectVars as *const (),
        l_Lean_Grind_CommRing_Poly_collectVars as *const (),
        l_Lean_Grind_CommRing_Expr_collectVars as *const (),
        runtime_initialize_Lean_Meta_Sym_Arith_VarRename as *const (),
        meta_initialize_Lean_Meta_Sym_Arith_VarRename as *const (),
        initialize_Lean_Meta_Sym_Arith_VarRename as *const (),
    ]
}
