//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/Linear/ToExpr.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the `ToExpr` instances of the linarith
//! solver's polynomials and expressions (`Lean.Grind.Linarith.Poly`, `.Expr`).
//!
//! As in the compiled module, the constants are built once, at their first use
//! (`lean_obj_once`), and `toExpr` of an `Int` coefficient is `instToExprInt`'s, inlined: `mkNat
//! k.toNat`, or `@Neg.neg Int Int.instNegInt (mkNat (-k).toNat)` for a negative `k`.

use crate::util::Names;
use slean_leanobj::compiled::O;
use slean_leanobj::statics::{ObjOnce, StaticClosure};
use slean_rt::lean::*;
use std::ffi::c_void;

const MODULE: &str = "Lean.Meta.Tactic.Grind.Arith.Linear.ToExpr";

unsafe extern "C" {
    fn l_Lean_mkConst(n: *mut lean_object, ls: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Expr_const___override(n: *mut lean_object, ls: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Level_ofNat(n: *mut lean_object) -> *mut lean_object;
    fn l_Lean_mkNatLit(n: *mut lean_object) -> *mut lean_object;
    fn l_Lean_instToExprInt_mkNat(n: *mut lean_object) -> *mut lean_object;
    fn l_Int_toNat(i: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Expr_app___override(f: *mut lean_object, a: *mut lean_object) -> *mut lean_object;
    fn l_Lean_mkAppB(
        f: *mut lean_object,
        a: *mut lean_object,
        b: *mut lean_object,
    ) -> *mut lean_object;
    fn l_Lean_mkApp3(
        f: *mut lean_object,
        a: *mut lean_object,
        b: *mut lean_object,
        c: *mut lean_object,
    ) -> *mut lean_object;
}

/// The names of the module's constants, built by the runtime initializer.
static mut NAMES: [*mut lean_object; 14] = [std::ptr::null_mut(); 14];
const POLY_NIL: usize = 0;
const POLY_ADD: usize = 1;
const NEG_NEG: usize = 2;
const INT: usize = 3;
const INT_INST_NEG: usize = 4;
const EXPR_ZERO: usize = 5;
const EXPR_VAR: usize = 6;
const EXPR_ADD: usize = 7;
const EXPR_SUB: usize = 8;
const EXPR_NEG: usize = 9;
const EXPR_NAT_MUL: usize = 10;
const EXPR_INT_MUL: usize = 11;
const POLY: usize = 12;
const EXPR: usize = 13;

/// A constant without universe levels, built at its first use.
macro_rules! const_once {
    ($cell:ident, $init:ident, $name:expr, $mk:ident) => {
        static $cell: ObjOnce = ObjOnce::new();
        unsafe extern "C-unwind" fn $init() -> *mut lean_object {
            unsafe { $mk(NAMES[$name], lean_box(0)) }
        }
    };
}

const_once!(POLY_NIL_C, poly_nil_c, POLY_NIL, l_Lean_mkConst);
const_once!(POLY_ADD_C, poly_add_c, POLY_ADD, l_Lean_mkConst);
const_once!(INT_C, int_c, INT, l_Lean_Expr_const___override);
const_once!(
    INT_INST_NEG_C,
    int_inst_neg_c,
    INT_INST_NEG,
    l_Lean_Expr_const___override
);
const_once!(EXPR_ZERO_C, expr_zero_c, EXPR_ZERO, l_Lean_mkConst);
const_once!(EXPR_VAR_C, expr_var_c, EXPR_VAR, l_Lean_mkConst);
const_once!(EXPR_ADD_C, expr_add_c, EXPR_ADD, l_Lean_mkConst);
const_once!(EXPR_SUB_C, expr_sub_c, EXPR_SUB, l_Lean_mkConst);
const_once!(EXPR_NEG_C, expr_neg_c, EXPR_NEG, l_Lean_mkConst);
const_once!(EXPR_NAT_MUL_C, expr_nat_mul_c, EXPR_NAT_MUL, l_Lean_mkConst);
const_once!(EXPR_INT_MUL_C, expr_int_mul_c, EXPR_INT_MUL, l_Lean_mkConst);

/// `(0 : Int)`, `Level.ofNat 0`, `[Level.ofNat 0]` and `@Neg.neg.{0}`.
static INT_ZERO: ObjOnce = ObjOnce::new();
static LEVEL_ZERO: ObjOnce = ObjOnce::new();
static LEVELS_ZERO: ObjOnce = ObjOnce::new();
static NEG_NEG_C: ObjOnce = ObjOnce::new();

unsafe extern "C-unwind" fn int_zero() -> *mut lean_object {
    unsafe { lean_nat_to_int(lean_unsigned_to_nat(0)) }
}
unsafe extern "C-unwind" fn level_zero() -> *mut lean_object {
    unsafe { l_Lean_Level_ofNat(lean_unsigned_to_nat(0)) }
}
unsafe extern "C-unwind" fn levels_zero() -> *mut lean_object {
    unsafe {
        let l = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(l, 0, LEVEL_ZERO.get(level_zero));
        lean_ctor_set(l, 1, lean_box(0));
        l
    }
}
unsafe extern "C-unwind" fn neg_neg_c() -> *mut lean_object {
    unsafe { l_Lean_Expr_const___override(NAMES[NEG_NEG], LEVELS_ZERO.get(levels_zero)) }
}

/// `toExpr k` for an `Int` `k` (owned), as `instToExprInt` inlined into the compiled module.
unsafe fn int_to_expr(k: *mut lean_object) -> *mut lean_object {
    unsafe {
        let zero = INT_ZERO.get(int_zero);
        if lean_int_dec_le(zero, k) == 0 {
            let neg = NEG_NEG_C.get(neg_neg_c);
            let int = INT_C.get(int_c);
            let inst = INT_INST_NEG_C.get(int_inst_neg_c);
            let nk = lean_int_neg(k);
            lean_dec(k);
            let n = l_Int_toNat(nk);
            lean_dec(nk);
            l_Lean_mkApp3(neg, int, inst, l_Lean_instToExprInt_mkNat(n))
        } else {
            let n = l_Int_toNat(k);
            lean_dec(k);
            l_Lean_instToExprInt_mkNat(n)
        }
    }
}

/// `ofPoly p` (owned).
unsafe fn of_poly(p: *mut lean_object) -> *mut lean_object {
    unsafe {
        if lean_obj_tag(p) == 0 {
            return POLY_NIL_C.get(poly_nil_c);
        }
        let k = lean_ctor_get(p, 0);
        lean_inc(k);
        let v = lean_ctor_get(p, 1);
        lean_inc(v);
        let rest = lean_ctor_get(p, 2);
        lean_inc(rest);
        lean_dec_ref(p);
        let c = POLY_ADD_C.get(poly_add_c);
        let k = int_to_expr(k);
        let v = l_Lean_mkNatLit(v);
        let rest = of_poly(rest);
        l_Lean_mkApp3(c, k, v, rest)
    }
}

/// The fields of the constructor `e` (owned) with new references, `e` released.
unsafe fn take2(e: *mut lean_object) -> (*mut lean_object, *mut lean_object) {
    unsafe {
        let a = lean_ctor_get(e, 0);
        lean_inc(a);
        let b = lean_ctor_get(e, 1);
        lean_inc(b);
        lean_dec_ref(e);
        (a, b)
    }
}

unsafe fn take1(e: *mut lean_object) -> *mut lean_object {
    unsafe {
        let a = lean_ctor_get(e, 0);
        lean_inc(a);
        lean_dec_ref(e);
        a
    }
}

/// `ofLinExpr e` (owned).
unsafe fn of_lin_expr(e: *mut lean_object) -> *mut lean_object {
    unsafe {
        match lean_obj_tag(e) {
            0 => EXPR_ZERO_C.get(expr_zero_c),
            1 => {
                let i = take1(e);
                let c = EXPR_VAR_C.get(expr_var_c);
                l_Lean_Expr_app___override(c, l_Lean_mkNatLit(i))
            }
            2 | 3 => {
                let sub = lean_obj_tag(e) == 3;
                let (a, b) = take2(e);
                let c = if sub {
                    EXPR_SUB_C.get(expr_sub_c)
                } else {
                    EXPR_ADD_C.get(expr_add_c)
                };
                let a = of_lin_expr(a);
                let b = of_lin_expr(b);
                l_Lean_mkAppB(c, a, b)
            }
            4 => {
                let a = take1(e);
                let c = EXPR_NEG_C.get(expr_neg_c);
                l_Lean_Expr_app___override(c, of_lin_expr(a))
            }
            5 => {
                let (k, a) = take2(e);
                let c = EXPR_NAT_MUL_C.get(expr_nat_mul_c);
                let k = l_Lean_mkNatLit(k);
                let a = of_lin_expr(a);
                l_Lean_mkAppB(c, k, a)
            }
            _ => {
                let (k, a) = take2(e);
                let c = EXPR_INT_MUL_C.get(expr_int_mul_c);
                let k = int_to_expr(k);
                let a = of_lin_expr(a);
                l_Lean_mkAppB(c, k, a)
            }
        }
    }
}

slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Arith.Linear.ofPoly", fn l_Lean_Meta_Grind_Arith_Linear_ofPoly(p: O) -> O, owned [p], of_poly(p));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Arith.Linear.ofLinExpr", fn l_Lean_Meta_Grind_Arith_Linear_ofLinExpr(e: O) -> O, owned [e], of_lin_expr(e)
);

static OF_POLY: StaticClosure =
    StaticClosure::new(l_Lean_Meta_Grind_Arith_Linear_ofPoly as *const c_void, 1);
static OF_LIN_EXPR: StaticClosure =
    StaticClosure::new(l_Lean_Meta_Grind_Arith_Linear_ofLinExpr as *const c_void, 1);

/// `instToExprPoly` and `instToExprExpr`, built by the runtime initializer.
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_Grind_Arith_Linear_instToExprPoly: *mut lean_object =
    std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_Grind_Arith_Linear_instToExprExpr: *mut lean_object =
    std::ptr::null_mut();

/// A `ToExpr` instance: the `toExpr` closure and the type `mkConst NAMES[ty]` (persistent).
unsafe fn instance(to_expr: &'static StaticClosure, ty: usize) -> *mut lean_object {
    unsafe {
        let t = l_Lean_mkConst(NAMES[ty], lean_box(0));
        let o = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(o, 0, to_expr.get());
        lean_ctor_set(o, 1, t);
        lean_mark_persistent(o);
        o
    }
}

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_ToExpr, meta_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_ToExpr, initialize_Lean_Meta_Tactic_Grind_Arith_Linear_ToExpr;
    imports: [
        Init_Grind_Ordered_Linarith: runtime_initialize_Init_Grind_Ordered_Linarith, initialize_Init_Grind_Ordered_Linarith,
        Lean_ToExpr: runtime_initialize_Lean_ToExpr, initialize_Lean_ToExpr,
    ];
    globals: [l_Lean_Meta_Grind_Arith_Linear_instToExprPoly, l_Lean_Meta_Grind_Arith_Linear_instToExprExpr];
    aliases: [];
    once_aliases: [
        POLY_NIL_C = "l_Lean_Meta_Grind_Arith_Linear_ofPoly___closed__6",
        POLY_ADD_C = "l_Lean_Meta_Grind_Arith_Linear_ofPoly___closed__9",
        INT_ZERO = "l_Lean_Meta_Grind_Arith_Linear_ofPoly___closed__10",
        LEVEL_ZERO = "l_Lean_Meta_Grind_Arith_Linear_ofPoly___closed__14",
        LEVELS_ZERO = "l_Lean_Meta_Grind_Arith_Linear_ofPoly___closed__15",
        NEG_NEG_C = "l_Lean_Meta_Grind_Arith_Linear_ofPoly___closed__16",
        INT_C = "l_Lean_Meta_Grind_Arith_Linear_ofPoly___closed__19",
        INT_INST_NEG_C = "l_Lean_Meta_Grind_Arith_Linear_ofPoly___closed__22",
        EXPR_ZERO_C = "l_Lean_Meta_Grind_Arith_Linear_ofLinExpr___closed__3",
        EXPR_VAR_C = "l_Lean_Meta_Grind_Arith_Linear_ofLinExpr___closed__6",
        EXPR_ADD_C = "l_Lean_Meta_Grind_Arith_Linear_ofLinExpr___closed__8",
        EXPR_SUB_C = "l_Lean_Meta_Grind_Arith_Linear_ofLinExpr___closed__11",
        EXPR_NEG_C = "l_Lean_Meta_Grind_Arith_Linear_ofLinExpr___closed__13",
        EXPR_NAT_MUL_C = "l_Lean_Meta_Grind_Arith_Linear_ofLinExpr___closed__16",
        EXPR_INT_MUL_C = "l_Lean_Meta_Grind_Arith_Linear_ofLinExpr___closed__19",
    ];
    runtime: |_| {
        unsafe {
            let mut n = Names::new();
            let lin = |n: &mut Names, rest: &[&'static str]| {
                n.name(&[&["Lean", "Grind", "Linarith"][..], rest].concat())
            };
            NAMES = [
                lin(&mut n, &["Poly", "nil"]),
                lin(&mut n, &["Poly", "add"]),
                n.name(&["Neg", "neg"]),
                n.name(&["Int"]),
                n.name(&["Int", "instNegInt"]),
                lin(&mut n, &["Expr", "zero"]),
                lin(&mut n, &["Expr", "var"]),
                lin(&mut n, &["Expr", "add"]),
                lin(&mut n, &["Expr", "sub"]),
                lin(&mut n, &["Expr", "neg"]),
                lin(&mut n, &["Expr", "natMul"]),
                lin(&mut n, &["Expr", "intMul"]),
                lin(&mut n, &["Poly"]),
                lin(&mut n, &["Expr"]),
            ];
            l_Lean_Meta_Grind_Arith_Linear_instToExprPoly = instance(&OF_POLY, POLY);
            l_Lean_Meta_Grind_Arith_Linear_instToExprExpr = instance(&OF_LIN_EXPR, EXPR);
        }
        None
    };
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Meta_Grind_Arith_Linear_ofPoly as *const (),
        l_Lean_Meta_Grind_Arith_Linear_ofLinExpr as *const (),
        &raw const l_Lean_Meta_Grind_Arith_Linear_instToExprPoly as *const (),
        &raw const l_Lean_Meta_Grind_Arith_Linear_instToExprExpr as *const (),
        runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_ToExpr as *const (),
        meta_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_ToExpr as *const (),
        initialize_Lean_Meta_Tactic_Grind_Arith_Linear_ToExpr as *const (),
    ]
}
