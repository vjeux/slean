//! Port of `Lean.Compiler.IR.Sorry` (`src/Lean/Compiler/IR/Sorry.lean`): the `sorryDep?` of
//! compiled declarations (the declaration through which each one uses `sorryAx`). The analysis'
//! state is Rust data (spec 023 FR71).

use crate::compiler_ir::compiler::ir::basic::{
    alt_body_ref, fn_body_body_ref, fn_body_is_terminal,
};
use crate::compiler_ir::compiler::ir::compiler_m::find_env_decl_ref;
use crate::core::rt::core_m::CoreOps;
use lean_obj::{LArray, Obj};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::compiler::ir::basic::{
    Decl, DeclApi, DeclInfoApi, DeclView, Expr, ExprView, FnBody, FnBodyView,
};
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;
use lean_types::{Option as LOption, OptionApi};
use rustc_hash::FxHashMap as HashMap;

type Res<T> = Result<T, Exception>;

/// `Lean.IR.Sorry.State`.
#[derive(Default)]
struct State {
    local_sorry_map: HashMap<Name, Name>,
    modified: bool,
}

/// `n == ``sorryAx`.
fn is_sorry_ax(n: &Name) -> bool {
    match n.view() {
        NameView::Str { pre, str } => {
            matches!(pre.view(), NameView::Anonymous) && str.as_str() == "sorryAx"
        }
        _ => false,
    }
}

/// `Lean.IR.Sorry.visitExpr.getSorryDepFor?`: `Err g` when `f` depends on `sorryAx` through `g`.
fn get_sorry_dep_for_q(m: &mut CoreM<'_>, s: &State, f: &Name) -> Result<(), Name> {
    let found = |g: &Name| -> Result<(), Name> {
        if is_sorry_ax(g) {
            Err(f.clone())
        } else {
            Err(g.clone())
        }
    };
    if is_sorry_ax(f) {
        return Err(f.clone());
    }
    if let Some(g) = s.local_sorry_map.get(f) {
        return found(g);
    }
    match m.with_env_ref(|env| {
        if let Some(d) = find_env_decl_ref(env, f) {
            if let DeclView::Fdecl { info, .. } = d.view() {
                if let Some(g) = info.sorry_dep_q().get() {
                    return Some(g.clone());
                }
            }
        }
        crate::compiler_ir::compiler::ir::compiler_m::find_recorded_sorry_dep_ref(env, f)
            .get()
            .cloned()
    }) {
        Some(g) => found(&g),
        None => Ok(()),
    }
}

/// `Lean.IR.Sorry.visitExpr`.
fn visit_expr(m: &mut CoreM<'_>, s: &State, e: &Expr) -> Result<(), Name> {
    match e.view() {
        ExprView::Fap { c, .. } | ExprView::Pap { c, .. } => get_sorry_dep_for_q(m, s, c),
        _ => Ok(()),
    }
}

/// `Lean.IR.Sorry.visitFnBody`.
fn visit_fn_body(m: &mut CoreM<'_>, s: &State, b: &FnBody) -> Result<(), Name> {
    let mut b = b;
    loop {
        match b.view() {
            FnBodyView::Vdecl { e, b: k, .. } => {
                visit_expr(m, s, e)?;
                b = k;
            }
            FnBodyView::Jdecl { v, b: k, .. } => {
                visit_fn_body(m, s, v)?;
                b = k;
            }
            FnBodyView::Case { cs, .. } => {
                for alt in cs.iter() {
                    visit_fn_body(m, s, alt_body_ref(alt))?;
                }
                return Ok(());
            }
            _ => {
                if fn_body_is_terminal(b) {
                    return Ok(());
                }
                b = fn_body_body_ref(b);
            }
        }
    }
}

/// `Lean.IR.Sorry.visitDecl`.
fn visit_decl(m: &mut CoreM<'_>, s: &mut State, d: &Decl) {
    if let DeclView::Fdecl { f, body, .. } = d.view() {
        if s.local_sorry_map.contains_key(f) {
            return;
        }
        if let Err(g) = visit_fn_body(m, s, body) {
            s.local_sorry_map.insert(f.clone(), g);
            s.modified = true;
        }
    }
}

/// `Lean.IR.Sorry.collect`: visits the declarations until nothing changes.
fn collect(m: &mut CoreM<'_>, s: &mut State, decls: &LArray<Decl>) {
    loop {
        s.modified = false;
        for d in decls.iter() {
            visit_decl(m, s, d);
        }
        if !s.modified {
            return;
        }
    }
}

/// `Lean.IR.updateSorryDep`: each declaration's `sorryDep?` (unchanged declarations stay the same
/// objects).
#[lean_obj::lean_export("Lean.IR.updateSorryDep", boxed)]
pub fn update_sorry_dep(m: &mut CoreM<'_>, decls: LArray<Decl>) -> Res<LArray<Decl>> {
    let mut s = State::default();
    collect(m, &mut s, &decls);
    Ok(LArray::from_vec(
        decls
            .iter()
            .map(|decl| match decl.view() {
                DeclView::Fdecl {
                    f,
                    xs,
                    r#type,
                    body,
                    info,
                } => match s.local_sorry_map.get(f) {
                    Some(g) => Decl::fdecl(
                        f.clone(),
                        xs.clone(),
                        r#type.clone(),
                        body.clone(),
                        lean_types::lean::compiler::ir::basic::DeclInfoApi::with_sorry_dep_q(
                            info.clone(),
                            LOption::some(g.clone()),
                        ),
                    ),
                    None => decl.clone(),
                },
                _ => decl.clone(),
            })
            .collect(),
    ))
}

#[allow(dead_code)]
fn _obj(_: Obj) {}
