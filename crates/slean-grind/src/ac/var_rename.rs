//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/AC/VarRename.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): renaming and collecting the variables of the AC
//! solver's sequences and expressions (`Lean.Grind.AC.Seq`, `Lean.Grind.AC.Expr`).
//!
//! Layouts: `Seq.var x` is constructor 0 (one field), `Seq.cons x s` 1 (two); `Expr.var x` is
//! constructor 0, `Expr.op a b` 1.

use crate::var_rename::{Field, rename_node, rename_var_node};
use crate::var_rename_entry::{collect_vars_entry, rename_vars_entry};
use slean_leanobj::statics::{StaticCtor, SyncPtr};
use slean_rt::lean::*;

const MODULE: &str = "Lean.Meta.Tactic.Grind.AC.VarRename";

/// `.var 0`, which the compiled module keeps as a static closed term (`Seq.var` and `Expr.var`
/// are both constructor 0 with one field).
static SEQ_VAR_ZERO: StaticCtor<1, 0> = StaticCtor::new(0, [SyncPtr::boxed(0)], []);
static EXPR_VAR_ZERO: StaticCtor<1, 0> = StaticCtor::new(0, [SyncPtr::boxed(0)], []);

/// `Seq.renameVars`: `var x => var (f x)`, `cons x s => cons (f x) (renameVars s f)`.
unsafe fn seq_rename_vars(s: *mut lean_object, f: *mut lean_object) -> *mut lean_object {
    unsafe {
        if lean_obj_tag(s) == 0 {
            rename_var_node(s, 0, f, SEQ_VAR_ZERO.get())
        } else {
            rename_node(s, 1, &[Field::Var, Field::Rec], f, seq_rename_vars)
        }
    }
}

/// `Expr.renameVars`: `var x => var (f x)`, `op a b => op (renameVars a f) (renameVars b f)`.
unsafe fn expr_rename_vars(e: *mut lean_object, f: *mut lean_object) -> *mut lean_object {
    unsafe {
        if lean_obj_tag(e) == 0 {
            rename_var_node(e, 0, f, EXPR_VAR_ZERO.get())
        } else {
            rename_node(e, 1, &[Field::Rec, Field::Rec], f, expr_rename_vars)
        }
    }
}

unsafe extern "C" {
    fn l_Lean_Meta_Grind_collectVar(x: *mut lean_object, s: *mut lean_object) -> *mut lean_object;
}

/// `Seq.collectVars`: each variable, head first.
unsafe fn seq_collect_vars(mut s: *mut lean_object, mut acc: *mut lean_object) -> *mut lean_object {
    unsafe {
        loop {
            let x = lean_ctor_get(s, 0);
            lean_inc(x);
            if lean_obj_tag(s) == 0 {
                lean_dec_ref(s);
                return l_Lean_Meta_Grind_collectVar(x, acc);
            }
            let tail = lean_ctor_get(s, 1);
            lean_inc_ref(tail);
            lean_dec_ref(s);
            acc = l_Lean_Meta_Grind_collectVar(x, acc);
            s = tail;
        }
    }
}

/// `Expr.collectVars`: the variables of `a`, then of `b`, for `op a b`.
unsafe fn expr_collect_vars(
    mut e: *mut lean_object,
    mut acc: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        loop {
            if lean_obj_tag(e) == 0 {
                let x = lean_ctor_get(e, 0);
                lean_inc(x);
                lean_dec_ref(e);
                return l_Lean_Meta_Grind_collectVar(x, acc);
            }
            let a = lean_ctor_get(e, 0);
            lean_inc_ref(a);
            let b = lean_ctor_get(e, 1);
            lean_inc_ref(b);
            lean_dec_ref(e);
            acc = expr_collect_vars(a, acc);
            e = b;
        }
    }
}

rename_vars_entry!(
    MODULE,
    l_Lean_Grind_AC_Seq_renameVars,
    l_Lean_Grind_AC_Seq_renameVars___boxed,
    "Lean.Grind.AC.Seq.renameVars",
    seq_rename_vars
);
rename_vars_entry!(
    MODULE,
    l_Lean_Grind_AC_Expr_renameVars,
    l_Lean_Grind_AC_Expr_renameVars___boxed,
    "Lean.Grind.AC.Expr.renameVars",
    expr_rename_vars
);
collect_vars_entry!(
    MODULE,
    l_Lean_Grind_AC_Seq_collectVars,
    "Lean.Grind.AC.Seq.collectVars",
    seq_collect_vars
);
collect_vars_entry!(
    MODULE,
    l_Lean_Grind_AC_Expr_collectVars,
    "Lean.Grind.AC.Expr.collectVars",
    expr_collect_vars
);

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Tactic_Grind_AC_VarRename, meta_initialize_Lean_Meta_Tactic_Grind_AC_VarRename, initialize_Lean_Meta_Tactic_Grind_AC_VarRename;
    imports: [
        Init_Grind_AC: runtime_initialize_Init_Grind_AC, initialize_Init_Grind_AC,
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
        l_Lean_Grind_AC_Seq_renameVars as *const (),
        l_Lean_Grind_AC_Seq_renameVars___boxed as *const (),
        l_Lean_Grind_AC_Expr_renameVars as *const (),
        l_Lean_Grind_AC_Expr_renameVars___boxed as *const (),
        l_Lean_Grind_AC_Seq_collectVars as *const (),
        l_Lean_Grind_AC_Expr_collectVars as *const (),
        runtime_initialize_Lean_Meta_Tactic_Grind_AC_VarRename as *const (),
        meta_initialize_Lean_Meta_Tactic_Grind_AC_VarRename as *const (),
        initialize_Lean_Meta_Tactic_Grind_AC_VarRename as *const (),
    ]
}
