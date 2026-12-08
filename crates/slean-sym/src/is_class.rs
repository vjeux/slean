//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/IsClass.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): `isClass?` without reduction or metavariable instantiation.
//!
//! On lean-types' handles (SAFETY.md), calling compiled Lean through lean-calls; the entry points
//! below still take raw pointers until IR's `export!`.

use lean_calls::lean::class::is_class as env_is_class;
use lean_obj::ffi::{borrow, from_raw, into_raw};
use lean_types::Option as LOption;
use lean_types::init::prelude::Name;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::prelude::*;
use slean_leanobj::compiled::O;
use slean_rt::lean::*;

const MODULE: &str = "Lean.Meta.Sym.IsClass";

/// `isClass? env type`: the class at the head of `type`, under binders, `let`s and annotations.
pub fn is_class(env: &LeanEnvironment, ty: &Expr) -> Option<Name> {
    let mut e = ty;
    loop {
        match e.view() {
            ExprView::LetE { body, .. } => e = body,
            ExprView::ForallE { body, .. } => e = body,
            ExprView::Mdata { expr, .. } => e = expr,
            ExprView::App { r#fn, .. } => e = r#fn,
            ExprView::Const { decl_name, .. } => {
                return env_is_class(env.clone(), decl_name).then(|| decl_name.clone());
            }
            _ => return None,
        }
    }
}

slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.isClass?",
fn l_Lean_Meta_Sym_isClass_x3f(env: O, ty: O) -> O, owned [env],
{
    let env: LeanEnvironment = from_raw(env);
    into_raw(LOption::from_option(is_class(&env, borrow(&ty))))
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_Sym_isClass_x3f___boxed(env: O, ty: O) -> O {
    unsafe {
        let r = l_Lean_Meta_Sym_isClass_x3f(env, ty);
        lean_dec(ty);
        r
    }
}

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Sym_IsClass, meta_initialize_Lean_Meta_Sym_IsClass, initialize_Lean_Meta_Sym_IsClass;
    imports: [
        Lean_Meta_Sym_SymM: runtime_initialize_Lean_Meta_Sym_SymM, initialize_Lean_Meta_Sym_SymM,
    ];
    globals: [];
    aliases: [];
    runtime: |_| None;
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Meta_Sym_isClass_x3f as *const (),
        l_Lean_Meta_Sym_isClass_x3f___boxed as *const (),
        runtime_initialize_Lean_Meta_Sym_IsClass as *const (),
        meta_initialize_Lean_Meta_Sym_IsClass as *const (),
        initialize_Lean_Meta_Sym_IsClass as *const (),
    ]
}
