//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/ReplaceS.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): the kernel's `replace_fn` over maximally shared terms, keeping the
//! result maximally shared.
//!
//! The callback is a Rust closure for Rust callers, whose cache, keyed by the term's address and
//! the binder offset, is plain Rust (it never escapes). The compiled entries `replaceS`,
//! `replaceS'`, `visit` and `save` take a Lean closure, called in `AlphaShareBuilderM` on the
//! builder's state; `visit` and `save` keep `M`'s Lean cache (`Std.HashMap (ExprPtr × Nat) Expr`,
//! placed where Lean places its keys), since compiled code passes it in.

use crate::sym::alpha_share_builder::{
    Builder, ShareCommon, lift_builder, update_app_s, update_forall_s, update_lambda_s,
    update_let_s, update_mdata_s, update_proj_s,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::SymM;
use std::collections::HashMap;

/// `Std.HashMap (ExprPtr × Nat) Expr`: results by the term's address and binder offset; the
/// key's term is kept alive with the result, so its address is not reused.
#[derive(Default)]
pub struct ReplaceCache {
    map: HashMap<(usize, usize), (Expr, Expr)>,
}

impl ReplaceCache {
    pub fn get(&self, e: &Expr, offset: usize) -> Option<Expr> {
        self.map
            .get(&(e.obj().addr(), offset))
            .map(|(_, r)| r.clone())
    }

    /// `save key r`.
    pub fn save(&mut self, e: &Expr, offset: usize, r: Expr) -> Expr {
        self.map
            .insert((e.obj().addr(), offset), (e.clone(), r.clone()));
        r
    }
}

/// An atom: `.lit`, `.mvar`, `.bvar`, `.fvar`, `.const` or `.sort`.
pub fn is_atom(e: &Expr) -> bool {
    matches!(
        e.view(),
        ExprView::Lit { .. }
            | ExprView::Mvar { .. }
            | ExprView::Bvar { .. }
            | ExprView::Fvar { .. }
            | ExprView::Const { .. }
            | ExprView::Sort { .. }
    )
}

/// The callback: `some r` replaces the subterm at the binder offset.
pub trait ReplaceFn<B: ShareCommon>:
    FnMut(&mut B, &Expr, usize) -> Result<Option<Expr>, B::Error>
{
}
impl<B: ShareCommon, F: FnMut(&mut B, &Expr, usize) -> Result<Option<Expr>, B::Error>> ReplaceFn<B>
    for F
{
}

/// `visitChild e offset f` (private).
fn visit_child<B: ShareCommon>(
    b: &mut B,
    cache: &mut ReplaceCache,
    e: &Expr,
    offset: usize,
    f: &mut impl ReplaceFn<B>,
) -> Result<Expr, B::Error> {
    if let Some(r) = cache.get(e, offset) {
        return Ok(r);
    }
    if let Some(r) = f(b, e, offset)? {
        return Ok(cache.save(e, offset, r));
    }
    if is_atom(e) {
        return Ok(cache.save(e, offset, e.clone()));
    }
    let r = visit(b, cache, e, offset, f)?;
    Ok(cache.save(e, offset, r))
}

/// `visit e offset f` (private).
fn visit<B: ShareCommon>(
    b: &mut B,
    cache: &mut ReplaceCache,
    e: &Expr,
    offset: usize,
    f: &mut impl ReplaceFn<B>,
) -> Result<Expr, B::Error> {
    match e.view() {
        ExprView::App { r#fn, arg } => {
            let f2 = visit_child(b, cache, r#fn, offset, f)?;
            let a2 = visit_child(b, cache, arg, offset, f)?;
            update_app_s(b, e, f2, a2)
        }
        ExprView::Mdata { expr, .. } => {
            let a = visit_child(b, cache, expr, offset, f)?;
            update_mdata_s(b, e, a)
        }
        ExprView::Proj { r#struct, .. } => {
            let a = visit_child(b, cache, r#struct, offset, f)?;
            update_proj_s(b, e, a)
        }
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            let d = visit_child(b, cache, binder_type, offset, f)?;
            let bd = visit_child(b, cache, body, offset + 1, f)?;
            update_forall_s(b, e, d, bd)
        }
        ExprView::Lam {
            binder_type, body, ..
        } => {
            let d = visit_child(b, cache, binder_type, offset, f)?;
            let bd = visit_child(b, cache, body, offset + 1, f)?;
            update_lambda_s(b, e, d, bd)
        }
        ExprView::LetE {
            r#type, value, body, ..
        } => {
            let t = visit_child(b, cache, r#type, offset, f)?;
            let v = visit_child(b, cache, value, offset, f)?;
            let bd = visit_child(b, cache, body, offset + 1, f)?;
            update_let_s(b, e, t, v, bd)
        }
        _ => b.panic_default(
            "PANIC at _private.Lean.Meta.Sym.ReplaceS.0.Lean.Meta.Sym.visit Lean.Meta.Sym.ReplaceS:35:67: unreachable code has been reached",
        ),
    }
}

/// `replaceS' e f`: `f` at each subterm (with its binder offset), the result maximally shared;
/// assumes `e` is maximally shared.
pub fn replace_s_prime<B: ShareCommon>(
    b: &mut B,
    e: &Expr,
    mut f: impl ReplaceFn<B>,
) -> Result<Expr, B::Error> {
    if let Some(r) = f(b, e, 0)? {
        return Ok(r);
    }
    if is_atom(e) {
        return Ok(e.clone());
    }
    visit(b, &mut ReplaceCache::default(), e, 0, &mut f)
}

/// `replaceS e f`: [`replace_s_prime`] on the `SymM` hash-consing state.
pub fn replace_s(
    s: &mut SymM<'_>,
    e: &Expr,
    f: impl ReplaceFn<Builder>,
) -> Result<Expr, Exception> {
    lift_builder(s, |b| replace_s_prime(b, e, f))
}

// ----- The compiled entries: the callback a Lean `Expr → Nat → AlphaShareBuilderM (Option Expr)` -----

/// `M`'s state: `Std.HashMap (ExprPtr × Nat) Expr`.
pub type KeyCache = lean_types::lean_std::data::hash_map::basic::HashMap<
    lean_types::Prod<lean_types::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Nat>,
    Expr,
>;
