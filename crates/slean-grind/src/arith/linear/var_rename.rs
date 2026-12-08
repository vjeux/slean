//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/Linear/VarRename.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): renaming and collecting the variables of the
//! linarith solver's polynomials and expressions (`Lean.Grind.Linarith.Poly`, `.Expr`).
//!
//! Layouts: `Poly.nil` is the scalar 0, `Poly.add k x p` constructor 1 (three fields). `Expr`:
//! `zero` the scalar 0, `var` 1, `add` 2, `sub` 3 (two fields each), `neg` 4 (one), `natMul k a`
//! 5, `intMul k a` 6.

use crate::var_rename::{Field, rename_node, rename_var_node};
use crate::var_rename_entry::{collect_vars_entry, rename_vars_entry};
use slean_leanobj::statics::{StaticCtor, SyncPtr};
use slean_rt::lean::*;

const MODULE: &str = "Lean.Meta.Tactic.Grind.Arith.Linear.VarRename";

/// `.var 0`, a static closed term of the compiled module.
static VAR_ZERO: StaticCtor<1, 0> = StaticCtor::new(1, [SyncPtr::boxed(0)], []);

/// `Poly.renameVars`: `nil => p`, `add k x p => add k (f x) (renameVars p f)`.
unsafe fn poly_rename_vars(p: *mut lean_object, f: *mut lean_object) -> *mut lean_object {
    unsafe {
        if lean_obj_tag(p) == 0 {
            p
        } else {
            rename_node(
                p,
                1,
                &[Field::Keep, Field::Var, Field::Rec],
                f,
                poly_rename_vars,
            )
        }
    }
}

/// `Expr.renameVars`.
unsafe fn expr_rename_vars(e: *mut lean_object, f: *mut lean_object) -> *mut lean_object {
    unsafe {
        let rec = expr_rename_vars;
        match lean_obj_tag(e) {
            0 => e,
            1 => rename_var_node(e, 1, f, VAR_ZERO.get()),
            2 => rename_node(e, 2, &[Field::Rec, Field::Rec], f, rec),
            3 => rename_node(e, 3, &[Field::Rec, Field::Rec], f, rec),
            4 => rename_node(e, 4, &[Field::Rec], f, rec),
            5 => rename_node(e, 5, &[Field::Keep, Field::Rec], f, rec),
            _ => rename_node(e, 6, &[Field::Keep, Field::Rec], f, rec),
        }
    }
}

unsafe extern "C" {
    fn l_Lean_Meta_Grind_collectVar(x: *mut lean_object, s: *mut lean_object) -> *mut lean_object;
}

/// `Poly.collectVars`: `nil => id`, `add _ x p => collectVar x >> p.collectVars`.
unsafe fn poly_collect_vars(
    mut p: *mut lean_object,
    mut acc: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        loop {
            if lean_obj_tag(p) == 0 {
                return acc;
            }
            let x = lean_ctor_get(p, 1);
            lean_inc(x);
            let tail = lean_ctor_get(p, 2);
            lean_inc(tail);
            lean_dec_ref(p);
            acc = l_Lean_Meta_Grind_collectVar(x, acc);
            p = tail;
        }
    }
}

/// `Expr.collectVars`.
unsafe fn expr_collect_vars(
    mut e: *mut lean_object,
    mut acc: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        loop {
            // The subterm to continue with.
            let next = match lean_obj_tag(e) {
                0 => return acc,
                1 => {
                    let x = lean_ctor_get(e, 0);
                    lean_inc(x);
                    lean_dec_ref(e);
                    return l_Lean_Meta_Grind_collectVar(x, acc);
                }
                4 => lean_ctor_get(e, 0),
                5 | 6 => lean_ctor_get(e, 1),
                _ => {
                    let a = lean_ctor_get(e, 0);
                    lean_inc(a);
                    let b = lean_ctor_get(e, 1);
                    lean_inc(b);
                    lean_dec_ref(e);
                    acc = expr_collect_vars(a, acc);
                    e = b;
                    continue;
                }
            };
            lean_inc(next);
            lean_dec_ref(e);
            e = next;
        }
    }
}

rename_vars_entry!(
    MODULE,
    l_Lean_Grind_Linarith_Poly_renameVars,
    l_Lean_Grind_Linarith_Poly_renameVars___boxed,
    "Lean.Grind.Linarith.Poly.renameVars",
    poly_rename_vars
);
rename_vars_entry!(
    MODULE,
    l_Lean_Grind_Linarith_Expr_renameVars,
    l_Lean_Grind_Linarith_Expr_renameVars___boxed,
    "Lean.Grind.Linarith.Expr.renameVars",
    expr_rename_vars
);
collect_vars_entry!(
    MODULE,
    l_Lean_Grind_Linarith_Poly_collectVars,
    "Lean.Grind.Linarith.Poly.collectVars",
    poly_collect_vars
);
collect_vars_entry!(
    MODULE,
    l_Lean_Grind_Linarith_Expr_collectVars,
    "Lean.Grind.Linarith.Expr.collectVars",
    expr_collect_vars
);

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_VarRename, meta_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_VarRename, initialize_Lean_Meta_Tactic_Grind_Arith_Linear_VarRename;
    imports: [
        Init_Grind_Ordered_Linarith: runtime_initialize_Init_Grind_Ordered_Linarith, initialize_Init_Grind_Ordered_Linarith,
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
        l_Lean_Grind_Linarith_Poly_renameVars as *const (),
        l_Lean_Grind_Linarith_Poly_renameVars___boxed as *const (),
        l_Lean_Grind_Linarith_Expr_renameVars as *const (),
        l_Lean_Grind_Linarith_Expr_renameVars___boxed as *const (),
        l_Lean_Grind_Linarith_Poly_collectVars as *const (),
        l_Lean_Grind_Linarith_Expr_collectVars as *const (),
        runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_VarRename as *const (),
        meta_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_VarRename as *const (),
        initialize_Lean_Meta_Tactic_Grind_Arith_Linear_VarRename as *const (),
    ]
}
