//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/AC/ToExpr.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): the `ToExpr` instances of the AC solver's sequences and
//! expressions, which build the `Lean.Grind.AC.Seq`/`Expr` terms of grind's proofs.
//!
//! As in the compiled module, each constructor constant (`mkConst ``AC.Seq.var` …) is built once,
//! at its first use (`lean_obj_once`).

use crate::util::Names;
use slean_leanobj::compiled::O;
use slean_leanobj::statics::{ObjOnce, StaticClosure};
use slean_rt::lean::*;
use std::ffi::c_void;

const MODULE: &str = "Lean.Meta.Tactic.Grind.AC.ToExpr";

unsafe extern "C" {
    fn l_Lean_mkConst(n: *mut lean_object, ls: *mut lean_object) -> *mut lean_object;
    fn l_Lean_mkNatLit(n: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Expr_app___override(f: *mut lean_object, a: *mut lean_object) -> *mut lean_object;
    fn l_Lean_mkAppB(
        f: *mut lean_object,
        a: *mut lean_object,
        b: *mut lean_object,
    ) -> *mut lean_object;
}

/// The constructor and type names, built by the runtime initializer.
static mut NAMES: [*mut lean_object; 6] = [std::ptr::null_mut(); 6];
const SEQ_VAR: usize = 0;
const SEQ_CONS: usize = 1;
const EXPR_VAR: usize = 2;
const EXPR_OP: usize = 3;
const SEQ: usize = 4;
const EXPR: usize = 5;

/// `mkConst n` for the name `NAMES[i]`.
unsafe fn mk_const(i: usize) -> *mut lean_object {
    unsafe { l_Lean_mkConst(NAMES[i], lean_box(0)) }
}

static SEQ_VAR_CONST: ObjOnce = ObjOnce::new();
static SEQ_CONS_CONST: ObjOnce = ObjOnce::new();
static EXPR_VAR_CONST: ObjOnce = ObjOnce::new();
static EXPR_OP_CONST: ObjOnce = ObjOnce::new();

unsafe extern "C-unwind" fn seq_var_const() -> *mut lean_object {
    unsafe { mk_const(SEQ_VAR) }
}
unsafe extern "C-unwind" fn seq_cons_const() -> *mut lean_object {
    unsafe { mk_const(SEQ_CONS) }
}
unsafe extern "C-unwind" fn expr_var_const() -> *mut lean_object {
    unsafe { mk_const(EXPR_VAR) }
}
unsafe extern "C-unwind" fn expr_op_const() -> *mut lean_object {
    unsafe { mk_const(EXPR_OP) }
}

/// `ofSeq m` (owned).
unsafe fn of_seq(m: *mut lean_object) -> *mut lean_object {
    unsafe {
        let x = lean_ctor_get(m, 0);
        lean_inc(x);
        if lean_obj_tag(m) == 0 {
            lean_dec_ref(m);
            let c = SEQ_VAR_CONST.get(seq_var_const);
            return l_Lean_Expr_app___override(c, l_Lean_mkNatLit(x));
        }
        let s = lean_ctor_get(m, 1);
        lean_inc_ref(s);
        lean_dec_ref(m);
        let c = SEQ_CONS_CONST.get(seq_cons_const);
        let lit = l_Lean_mkNatLit(x);
        let rest = of_seq(s);
        l_Lean_mkAppB(c, lit, rest)
    }
}

/// `ofExpr m` (owned).
unsafe fn of_expr(m: *mut lean_object) -> *mut lean_object {
    unsafe {
        if lean_obj_tag(m) == 0 {
            let x = lean_ctor_get(m, 0);
            lean_inc(x);
            lean_dec_ref(m);
            let c = EXPR_VAR_CONST.get(expr_var_const);
            return l_Lean_Expr_app___override(c, l_Lean_mkNatLit(x));
        }
        let lhs = lean_ctor_get(m, 0);
        lean_inc_ref(lhs);
        let rhs = lean_ctor_get(m, 1);
        lean_inc_ref(rhs);
        lean_dec_ref(m);
        let c = EXPR_OP_CONST.get(expr_op_const);
        let a = of_expr(lhs);
        let b = of_expr(rhs);
        l_Lean_mkAppB(c, a, b)
    }
}

slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.AC.ofSeq", fn l_Lean_Meta_Grind_AC_ofSeq(m: O) -> O, owned [m], of_seq(m));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.AC.ofExpr", fn l_Lean_Meta_Grind_AC_ofExpr(m: O) -> O, owned [m], of_expr(m));

static OF_SEQ: StaticClosure = StaticClosure::new(l_Lean_Meta_Grind_AC_ofSeq as *const c_void, 1);
static OF_EXPR: StaticClosure = StaticClosure::new(l_Lean_Meta_Grind_AC_ofExpr as *const c_void, 1);

/// `instToExprSeq` and `instToExprExpr`: `{ toExpr, toTypeExpr := mkConst ``AC.Seq }`, built by
/// the runtime initializer as in the compiled module.
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_Grind_AC_instToExprSeq: *mut lean_object = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_Grind_AC_instToExprExpr: *mut lean_object = std::ptr::null_mut();

/// A `ToExpr` instance: the `toExpr` closure and the type `mkConst NAMES[ty]` (persistent).
unsafe fn instance(to_expr: &'static StaticClosure, ty: usize) -> *mut lean_object {
    unsafe {
        let t = mk_const(ty);
        lean_mark_persistent(t);
        let o = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(o, 0, to_expr.get());
        lean_ctor_set(o, 1, t);
        lean_mark_persistent(o);
        o
    }
}

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Tactic_Grind_AC_ToExpr, meta_initialize_Lean_Meta_Tactic_Grind_AC_ToExpr, initialize_Lean_Meta_Tactic_Grind_AC_ToExpr;
    imports: [
        Init_Grind_AC: runtime_initialize_Init_Grind_AC, initialize_Init_Grind_AC,
        Lean_ToExpr: runtime_initialize_Lean_ToExpr, initialize_Lean_ToExpr,
    ];
    globals: [l_Lean_Meta_Grind_AC_instToExprSeq, l_Lean_Meta_Grind_AC_instToExprExpr];
    aliases: [];
    once_aliases: [
        SEQ_VAR_CONST = "l_Lean_Meta_Grind_AC_ofSeq___closed__6",
        SEQ_CONS_CONST = "l_Lean_Meta_Grind_AC_ofSeq___closed__9",
        EXPR_VAR_CONST = "l_Lean_Meta_Grind_AC_ofExpr___closed__2",
        EXPR_OP_CONST = "l_Lean_Meta_Grind_AC_ofExpr___closed__5",
    ];
    runtime: |_| {
        unsafe {
            let mut names = Names::new();
            NAMES = [
                names.name(&["Lean", "Grind", "AC", "Seq", "var"]),
                names.name(&["Lean", "Grind", "AC", "Seq", "cons"]),
                names.name(&["Lean", "Grind", "AC", "Expr", "var"]),
                names.name(&["Lean", "Grind", "AC", "Expr", "op"]),
                names.name(&["Lean", "Grind", "AC", "Seq"]),
                names.name(&["Lean", "Grind", "AC", "Expr"]),
            ];
            l_Lean_Meta_Grind_AC_instToExprSeq = instance(&OF_SEQ, SEQ);
            l_Lean_Meta_Grind_AC_instToExprExpr = instance(&OF_EXPR, EXPR);
        }
        None
    };
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Meta_Grind_AC_ofSeq as *const (),
        l_Lean_Meta_Grind_AC_ofExpr as *const (),
        &raw const l_Lean_Meta_Grind_AC_instToExprSeq as *const (),
        &raw const l_Lean_Meta_Grind_AC_instToExprExpr as *const (),
        runtime_initialize_Lean_Meta_Tactic_Grind_AC_ToExpr as *const (),
        meta_initialize_Lean_Meta_Tactic_Grind_AC_ToExpr as *const (),
        initialize_Lean_Meta_Tactic_Grind_AC_ToExpr as *const (),
    ]
}
