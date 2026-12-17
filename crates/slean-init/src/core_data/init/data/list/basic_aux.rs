//! Init/Data/List/BasicAux.lean (Lean 4, Apache 2.0): `List.head!` and `List.getLast!`
//! (spec 002 FR29).

use lean_obj::{LString, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::Inhabited;
use lean_types::prelude::*;

/// Lean's `panic msg` with the `Inhabited` instance's default (an `Inhabited` is its value).
fn panic_default(inst: &Inhabited<Obj>, msg: &str) -> Obj {
    lean_obj::lean_h::panic_fn_borrowed(inst.as_obj(), LString::new(msg))
}

/// `List.head!`: the first element, else the panic `empty list`.
#[lean_obj::lean_export("List.head!", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn list_head_bang(inst: &Inhabited<Obj>, l: &List<Obj>) -> Obj {
    match l.iter().next() {
        Some(a) => a.clone(),
        None => panic_default(
            inst,
            "PANIC at List.head! Init.Data.List.BasicAux:80:12: empty list",
        ),
    }
}

/// `List.getLast!`: the last element, else the panic `empty list`.
#[lean_obj::lean_export("List.getLast!", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn list_get_last_bang(inst: &Inhabited<Obj>, l: &List<Obj>) -> Obj {
    match l.iter().last() {
        Some(a) => a.clone(),
        None => panic_default(
            inst,
            "PANIC at List.getLast! Init.Data.List.BasicAux:64:13: empty list",
        ),
    }
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr2";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("List.tacticSizeOf_list_dec", module = "Init.Data.List.BasicAux")] pub c_l_list_tacticsizeof_list_dec "List.tacticSizeOf_list_dec" = {
        let v5346_x_1 = 0u8;
        let v5346_x_2 = s("sizeOf_list_dec");
        let v5347_x_1 = ctor(6, [v5346_x_2.clone()], 1).u8(0, v5346_x_1).finish();
        let v5347_x_2 = nat(1024);
        let v5344_x_1 = s("tacticSizeOf_list_dec");
        let v5344_x_2 = s("List");
        let v5347_x_3 = f_l_lean_name_mkstr2(v5344_x_2.clone(), v5344_x_1.clone());
        ctor(3, [v5347_x_3.clone(), v5347_x_2.clone(), v5347_x_1.clone()], 0).finish()
    } }
}
