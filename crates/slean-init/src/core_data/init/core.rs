//! Init/Core.lean (Lean 4, Apache 2.0): `flip` and `BEq (α × β)`'s compiled lambda
//! (spec 002 FR29).

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::{Prod, ProdApi};

/// `a == b` through a `BEq` closure.
fn beq_with(beq: &Obj, a: Obj, b: Obj) -> bool {
    Closure::cast_ref(beq).apply2(a, b).unbox() == Some(1)
}

/// `flip f b a`: `f a b`.
#[lean_obj::lean_export("flip", erased = [0, 1, 2], red_arg(x3, x4, x5))]
pub fn flip(f: Obj, b: Obj, a: Obj) -> Obj {
    Closure::cast_ref(&f).apply2(a, b)
}

/// `instBEqProd`'s `(a₁, b₁) == (a₂, b₂)` (`_redArg._lam_0`): the first components, then the
/// second.
#[lean_obj::lean_export("instBEqProd._redArg._lam_0", boxed)]
pub fn inst_beq_prod_lam(beq_a: Obj, beq_b: Obj, p: Obj, q: Obj) -> u8 {
    let (p, q) = (Prod::<Obj, Obj>::from_obj(p), Prod::<Obj, Obj>::from_obj(q));
    let eq = beq_with(&beq_a, p.fst().clone(), q.fst().clone())
        && beq_with(&beq_b, p.snd().clone(), q.snd().clone());
    eq as u8
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
    }
    /// `instDecidableFalse`
    #[lean_obj::lean_export("instDecidableFalse", module = "Init.Core")]
    pub fn c_l_instdecidablefalse() -> u8 {
        0u8
    }
    /// `instDecidableTrue`
    #[lean_obj::lean_export("instDecidableTrue", module = "Init.Core")]
    pub fn c_l_instdecidabletrue() -> u8 {
        1u8
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("instInhabitedProp", module = "Init.Core")] pub c_l_instinhabitedprop "instInhabitedProp" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instInhabitedPUnit", module = "Init.Core")] pub c_l_instinhabitedpunit "instInhabitedPUnit" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instInhabitedTrue", module = "Init.Core")] pub c_l_instinhabitedtrue "instInhabitedTrue" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instTransIff", module = "Init.Core")] pub c_l_insttransiff "instTransIff" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Task.Priority.dedicated", module = "Init.Core")] pub c_l_task_priority_dedicated "Task.Priority.dedicated" = { nat(9) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Task.Priority.default", module = "Init.Core")] pub c_l_task_priority_default "Task.Priority.default" = { nat(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Task.Priority.max", module = "Init.Core")] pub c_l_task_priority_max "Task.Priority.max" = { nat(8) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("term∅", module = "Init.Core")] pub c_l_term_u2205 "«term∅»" = {
        let v8118_x_1 = s("∅");
        let v8119_x_1 = ctor(5, [v8118_x_1.clone()], 0).finish();
        let v8119_x_2 = nat(1024);
        let v8116_x_1 = s("term∅");
        let v8119_x_3 = f_l_lean_name_mkstr1(v8116_x_1.clone());
        ctor(3, [v8119_x_3.clone(), v8119_x_2.clone(), v8119_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("term{}", module = "Init.Core")] pub c_l_term_x7b_x7d "«term{}»" = {
        let v8147_x_1 = s("}");
        let v8148_x_1 = ctor(5, [v8147_x_1.clone()], 0).finish();
        let v8145_x_1 = s("{");
        let v8148_x_2 = ctor(5, [v8145_x_1.clone()], 0).finish();
        let v8139_x_1 = s("andthen");
        let v8148_x_3 = f_l_lean_name_mkstr1(v8139_x_1.clone());
        let v8149_x_1 = ctor(2, [v8148_x_3.clone(), v8148_x_2.clone(), v8148_x_1.clone()], 0).finish();
        let v8149_x_2 = nat(1024);
        let v8143_x_1 = s("term{}");
        let v8149_x_3 = f_l_lean_name_mkstr1(v8143_x_1.clone());
        ctor(3, [v8149_x_3.clone(), v8149_x_2.clone(), v8149_x_1.clone()], 0).finish()
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "core/derived.rs"]
pub mod derived;
