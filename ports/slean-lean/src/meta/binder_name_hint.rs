//! Port of Lean v4.37.0's `src/Lean/Meta/BinderNameHint.lean` (Copyright Lean FRO, Apache 2.0)
//! on SAFETY.md's safe API: `Expr.hasBinderNameHint` (simp and `rw` test every rewrite's
//! theorem type) and `Expr.resolveBinderNameHint`.

#![forbid(unsafe_code)]

use crate::core::rt::core_m::{CoreM, CoreResult};
use crate::core::rt::views::*;
use lean_obj::{LArray, Nat};
use slean_leanobj::fx::FxHashSet;

crate::static_name! {
    N_BINDER_NAME_HINT = "binderNameHint";
}

/// `e.hasBinderNameHint`: whether the constant `binderNameHint` occurs in `e`.
pub fn has_binder_name_hint(e: &Expr) -> bool {
    let mut seen: FxHashSet<usize> = FxHashSet::default();
    let mut todo: Vec<Expr> = vec![e.clone()];
    while let Some(e) = todo.pop() {
        if !seen.insert(e.as_obj().addr()) {
            continue;
        }
        match e.view() {
            ExprView::Const { decl_name, .. } => {
                if decl_name == N_BINDER_NAME_HINT.get() {
                    return true;
                }
            }
            ExprView::App { r#fn, arg } => {
                todo.push(arg.clone());
                todo.push(r#fn.clone());
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                todo.push(body.clone());
                todo.push(binder_type.clone());
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                todo.push(body.clone());
                todo.push(value.clone());
                todo.push(r#type.clone());
            }
            ExprView::Mdata { expr, .. } => todo.push(expr.clone()),
            ExprView::Proj { r#struct, .. } => todo.push(r#struct.clone()),
            _ => {}
        }
    }
    false
}

/// `assert! c` in a pure helper: Lean's panic message (the value stays as it was).
fn assert_fail(decl: &str, line: usize, col: usize, cond: &str) {
    let text = format!(
        "PANIC at {decl} Lean.Meta.BinderNameHint:{line}:{col}: assertion violation: {cond}\n  "
    );
    let _: Nat = lean_types::externs::init::prelude::panic_core(
        &lean_types::init::prelude::Inhabited::mk(Nat::small(0)),
        lean_obj::LString::new(&text),
    );
}

struct Resolver {
    /// `MonadCacheT ExprStructEq Expr`: up to `Expr.equal`, as Lean keys it. A structurally equal
    /// subterm gets the result object of the first, and that sharing is observable: v4.37's
    /// budgeted inferType cache settles its candidate check, or not, depending on it (spec 036 FR5).
    cache: crate::meta::transform::Cache,
    /// The `StateT (Array Name)`: the names of the enclosing binders, innermost last.
    xs: Vec<Name>,
}

impl Resolver {
    /// `rememberName bidx name`.
    fn remember_name(&mut self, bidx: usize, name: Name) {
        if self.xs.len() > bidx {
            let i = self.xs.len() - bidx - 1;
            self.xs[i] = name;
        } else {
            assert_fail(
                "_private.Lean.Meta.BinderNameHint.0.Lean.rememberName",
                30,
                4,
                "xs.size > bidx",
            );
        }
    }

    /// `exitScope`.
    fn exit_scope(&mut self) -> Name {
        match self.xs.pop() {
            Some(n) => n,
            None => {
                assert_fail(
                    "_private.Lean.Meta.BinderNameHint.0.Lean.exitScope",
                    26,
                    4,
                    "xs.size > 0",
                );
                Name::anonymous()
            }
        }
    }

    fn go(&mut self, m: &mut CoreM<'_>, e: &Expr) -> CoreResult<Expr> {
        let key = crate::meta::transform::ExprStructEq(e.clone());
        if let Some(r) = self.cache.get(&key) {
            return Ok(r.clone());
        }
        let r = self.go_core(m, e)?;
        self.cache.insert(key, r.clone());
        Ok(r)
    }

    fn go_core(&mut self, m: &mut CoreM<'_>, e: &Expr) -> CoreResult<Expr> {
        if crate::data::vocab::expr::is_app_of_arity(e, N_BINDER_NAME_HINT.get(), Nat::small(6)) {
            let args = e.get_app_args();
            let (v, b, inner) = (&args[3], &args[4], &args[5]);
            let e2 = self.go(m, inner)?;
            if let ExprView::Bvar {
                de_bruijn_index: idx,
            } = v.view()
            {
                let bidx = idx.to_u64().unwrap_or(u64::MAX) as usize;
                match crate::data::vocab::expr2::head_beta(b.clone()).view() {
                    ExprView::Lam { binder_name, .. } | ExprView::ForallE { binder_name, .. } => {
                        self.remember_name(bidx, binder_name.clone());
                    }
                    _ => {
                        if self.xs.len() > bidx {
                            let n = self.xs[self.xs.len() - bidx - 1].clone();
                            let n2 = crate::env::core_m_ops::mk_fresh_user_name(m, n)?;
                            self.remember_name(bidx, n2);
                        } else {
                            assert_fail(
                                "Lean.Expr.resolveBinderNameHint.go",
                                72,
                                10,
                                "xs.size > bidx",
                            );
                            // `xs[…]!` out of bounds is `default`.
                            let n2 =
                                crate::env::core_m_ops::mk_fresh_user_name(m, Name::anonymous())?;
                            self.remember_name(bidx, n2);
                        }
                    }
                }
            }
            return Ok(e2);
        }
        match e.view() {
            ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let d = self.go(m, binder_type)?;
                self.xs.push(binder_name.clone());
                let b = self.go(m, body)?;
                let n = self.exit_scope();
                Ok(Expr::forall_e(n, d, b, binder_info))
            }
            ExprView::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let d = self.go(m, binder_type)?;
                self.xs.push(binder_name.clone());
                let b = self.go(m, body)?;
                let n = self.exit_scope();
                Ok(Expr::lam(n, d, b, binder_info))
            }
            ExprView::LetE {
                decl_name,
                r#type,
                value,
                body,
                nondep,
            } => {
                let t = self.go(m, r#type)?;
                let v = self.go(m, value)?;
                self.xs.push(decl_name.clone());
                let b = self.go(m, body)?;
                let n = self.exit_scope();
                Ok(Expr::let_e(n, t, v, b, nondep))
            }
            ExprView::App { r#fn, arg } => {
                let f = self.go(m, r#fn)?;
                let a = self.go(m, arg)?;
                Ok(e.update_app(f, a))
            }
            ExprView::Mdata { expr, .. } => {
                let b = self.go(m, expr)?;
                Ok(e.update_mdata(b))
            }
            ExprView::Proj { r#struct, .. } => {
                let b = self.go(m, r#struct)?;
                Ok(e.update_proj(b))
            }
            _ => Ok(e.clone()),
        }
    }
}

/// `e.resolveBinderNameHint`.
pub fn resolve_binder_name_hint(m: &mut CoreM<'_>, e: &Expr) -> CoreResult<Expr> {
    Resolver {
        cache: crate::meta::transform::Cache::default(),
        xs: Vec::new(),
    }
    .go(m, e)
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Expr.hasBinderNameHint", boxed)]
    pub fn has_binder_name_hint(e: &Expr) -> bool {
        super::has_binder_name_hint(e)
    }
    #[lean_obj::lean_export("Lean.Expr.resolveBinderNameHint", boxed)]
    pub fn resolve_binder_name_hint(m: &mut CoreM<'_>, e: Expr) -> CoreResult<Expr> {
        super::resolve_binder_name_hint(m, &e)
    }
}

#[allow(dead_code)]
fn _unused(_: LArray<Expr>) {}
