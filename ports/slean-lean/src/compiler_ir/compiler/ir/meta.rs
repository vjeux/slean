//! Port of `Lean.Compiler.IR.Meta` (`src/Lean/Compiler/IR/Meta.lean`): the `meta` closure of
//! compiled declarations, and the interpreter's last check before evaluating a constant.

use crate::compiler_ir::compiler::ir::basic::{
    alt_body_ref, decl_name_ref, fn_body_body_ref, fn_body_is_terminal,
};
use crate::compiler_ir::compiler::ir::compiler_m::find_local_decl;
use crate::compiler_ir::compiler::meta_attr::{
    get_ir_phases, is_decl_meta, is_marked_meta, set_decl_meta,
};
use crate::core::rt::core_m::CoreOps;
use lean_obj::{LArray, LString, Obj};
use lean_types::OptionApi;
use lean_types::init::prelude::{Except, ExceptApi, Name};
use lean_types::lean::compiler::ir::basic::{Decl, DeclView, ExprView, FnBody, FnBodyView};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::Exception;
use lean_types::lean::setup::IRPhases;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use slean_rt::containers::TreeSetExt;
use slean_rt::containers::name::quick_cmp;

type Res<T> = Result<T, Exception>;

crate::static_name! {
    COMPILER_IR_INFER_META = "compiler.ir.inferMeta";
}

/// `Lean.IR.collectUsedFDecls.collectFnBody` (private).
fn collect_used_f_decls_collect_fn_body(b: &FnBody, s: &mut TreeSet<Name>) {
    let mut b = b;
    loop {
        match b.view() {
            FnBodyView::Vdecl { e, b: k, .. } => {
                if let ExprView::Fap { c, .. } | ExprView::Pap { c, .. } = e.view() {
                    let set = std::mem::replace(s, TreeSet::empty());
                    *s = set.insert(quick_cmp, c.clone());
                }
                b = k;
            }
            FnBodyView::Jdecl { v, b: k, .. } => {
                collect_used_f_decls_collect_fn_body(v, s);
                b = k;
            }
            FnBodyView::Case { cs, .. } => {
                for alt in cs.iter() {
                    collect_used_f_decls_collect_fn_body(alt_body_ref(alt), s);
                }
                return;
            }
            _ => {
                if fn_body_is_terminal(b) {
                    return;
                }
                b = fn_body_body_ref(b);
            }
        }
    }
}

/// `Lean.IR.collectUsedFDecls` (private): the functions `decl` applies, in `NameSet` order.
fn collect_used_f_decls(decl: &Decl) -> Vec<Name> {
    let mut s = TreeSet::<Name>::empty();
    if let DeclView::Fdecl { body, .. } = decl.view() {
        collect_used_f_decls_collect_fn_body(body, &mut s);
    }
    s.foldl(Vec::new(), |mut v, n| {
        v.push(n.clone());
        v
    })
}

/// `Lean.IR.setClosureMeta` (private): marks the local declarations `decl` uses as `meta`,
/// transitively.
fn set_closure_meta(m: &mut CoreM<'_>, decl: &Decl) -> Res<()> {
    for r in collect_used_f_decls(decl) {
        if is_decl_meta(m.env(), &r) {
            continue;
        }
        let Some(d) = find_local_decl(m, &r)?.get().cloned() else {
            continue;
        };
        crate::core::rt::trace::trace(m, COMPILER_IR_INFER_META.get(), || {
            crate::m!("Marking ", r, " as meta because it is in `meta` closure")
        })?;
        let r2 = r.clone();
        m.modify_env(|env| set_decl_meta(env, r2));
        set_closure_meta(m, &d)?;
    }
    Ok(())
}

/// `Lean.IR.setClosureMeta` (private), the exported form.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.IR.Meta.0.Lean.IR.setClosureMeta",
    boxed,
    types(ret = "()")
)]
pub fn set_closure_meta_entry(m: &mut CoreM<'_>, decl: Decl) -> Res<Obj> {
    set_closure_meta(m, &decl)?;
    Ok(Obj::boxed(0))
}

/// `Lean.IR.inferMeta`: the `meta` declarations among `decls` and their closures.
#[lean_obj::lean_export("Lean.IR.inferMeta", boxed, types(ret = "()"))]
pub fn infer_meta(m: &mut CoreM<'_>, decls: &LArray<Decl>) -> Res<Obj> {
    if !crate::env::environment::header(&m.env()).is_module() {
        return Ok(Obj::boxed(0));
    }
    for decl in decls.iter() {
        let name = decl_name_ref(decl).clone();
        if is_marked_meta(m.env(), name.clone()) {
            crate::core::rt::trace::trace(m, COMPILER_IR_INFER_META.get(), || {
                crate::m!(
                    "Marking ",
                    name,
                    " as meta because it is tagged with `meta`"
                )
            })?;
            let n2 = name.clone();
            m.modify_env(|env| set_decl_meta(env, n2));
            set_closure_meta(m, decl)?;
        }
    }
    Ok(Obj::boxed(0))
}

/// `Lean.IR.evalCheckMeta` (private, `@[export lean_eval_check_meta]`).
pub fn eval_check_meta(env: LeanEnvironment, decl_name: Name) -> Except<LString, Obj> {
    eval_check_meta_export(&env, &decl_name)
}

#[lean_obj::lean_export(
    "_private.Lean.Compiler.IR.Meta.0.Lean.IR.evalCheckMeta",
    symbol = "lean_eval_check_meta",
    boxed
)]
pub fn eval_check_meta_export(env: &LeanEnvironment, decl_name: &Name) -> Except<LString, Obj> {
    let env = env.clone();
    let decl_name = decl_name.clone();
    if get_ir_phases(env, decl_name.clone()) == IRPhases::Runtime {
        return Except::error(LString::new(&format!(
            "Cannot evaluate constant `{}` as it is neither marked nor imported as `meta`",
            crate::compiler_ir::compiler::old::name_to_string(&decl_name)
        )));
    }
    Except::ok(Obj::boxed(0))
}

/// `builtin_initialize registerTraceClass `compiler.ir.inferMeta`: its `initFn` (`ref :=
/// decl_name%`, the `initFn`'s own name).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.IR.Meta.0.Lean.IR.initFn._@.Lean.Compiler.IR.Meta.3167601923._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = crate::compiler_ir::hygienic_private_name(
        &["Lean", "Compiler", "IR", "Meta"],
        &["Lean", "IR", "initFn"],
        3167601923,
        2,
    );
    crate::data::util::trace::register_trace_class(COMPILER_IR_INFER_META.get().clone(), false, r)
}
