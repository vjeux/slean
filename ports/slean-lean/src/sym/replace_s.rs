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

type ShareCache = lean_types::lean_std::data::hash_map::basic::HashMap<
    lean_types::lean::meta::sym::expr_ptr::ExprPtr,
    Expr,
>;
type ShareState = lean_types::lean::meta::sym::alpha_share_common::AlphaShareCommonState;
type ShareCtx = lean_types::lean::meta::sym::alpha_share_common::Context;
/// `AlphaShareBuilderM α`'s result: `EStateM.Result` over the hash-consing state, its error the
/// cache.
type BuilderResult<T> = lean_types::init::prelude::Result<ShareCache, ShareState, T>;
/// `M`'s state: `Std.HashMap (ExprPtr × Nat) Expr`.
pub type KeyCache = lean_types::lean_std::data::hash_map::basic::HashMap<
    lean_types::Prod<lean_types::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Nat>,
    Expr,
>;

/// The Lean callback `f e offset` run in `AlphaShareBuilderM` on the builder's state (its debug
/// flag, the context, the hash-consing set).
fn call_lean_fn(
    b: &mut Builder,
    f: &lean_obj::Obj,
    ctx: &ShareCtx,
    e: &Expr,
    offset: usize,
) -> Result<Option<Expr>, ShareCache> {
    use lean_obj::Value as _;
    use lean_types::OptionApi as _;
    use lean_types::init::prelude::ResultView;
    use lean_types::lean::meta::sym::alpha_share_common::AlphaShareCommonStateApi as _;
    use slean_rt::containers::PersistentHashSetExt as _;
    let set = std::mem::replace(
        &mut b.set,
        crate::sym::alpha_share_common_safe::Set::empty(),
    );
    let st = ShareState::mk(set.into_obj());
    let r = lean_obj::closure::Closure::cast_ref(f).clone().apply(vec![
        e.clone().into_obj(),
        lean_obj::Nat::from_u64(offset as u64).into_obj(),
        lean_obj::Obj::boxed(b.debug as usize),
        ctx.clone().into_obj(),
        st.into_obj(),
    ]);
    let r = BuilderResult::<lean_types::Option<Expr>>::from_obj(r);
    let (out, st) = match r.view() {
        ResultView::Ok { a0, a1 } => (Ok(a0.get().cloned()), a1.clone()),
        ResultView::Error { a0, a1 } => (Err(a0.clone()), a1.clone()),
        _ => unreachable!("EStateM.Result: a constructor"),
    };
    b.set = crate::sym::alpha_share_common_safe::Set::cast_ref(st.set()).clone();
    out
}

/// `replaceS' e f` as compiled code calls it: `f` a Lean closure, run in `AlphaShareBuilderM`
/// (the debug flag, the context, the hash-consing state).
#[lean_obj::lean_export("Lean.Meta.Sym.replaceS'", boxed)]
pub fn replace_s_prime_lean(
    e: Expr,
    f: lean_obj::Obj,
    debug: bool,
    ctx: &ShareCtx,
    s: ShareState,
) -> BuilderResult<Expr> {
    Builder::run(debug, s, |b| {
        replace_s_prime(b, &e, |b: &mut Builder, e: &Expr, offset: usize| {
            call_lean_fn(b, &f, ctx, e, offset)
        })
    })
}

/// `replaceS e f` as compiled code calls it (`f` a Lean closure): [`replace_s_prime_lean`]'s walk
/// on the `SymM` hash-consing state, the callback's context the environment with no checks.
#[lean_obj::lean_export("Lean.Meta.Sym.replaceS", boxed)]
pub fn replace_s_lean(s: &mut SymM<'_>, e: Expr, f: lean_obj::Obj) -> Result<Expr, Exception> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::meta::sym::alpha_share_common::ContextApi as _;
    let env = s.inner().inner().env();
    let ctx = ShareCtx::mk(env, false, false);
    lift_builder(s, |b| {
        replace_s_prime(b, &e, |b: &mut Builder, e: &Expr, offset: usize| {
            call_lean_fn(b, &f, &ctx, e, offset)
        })
    })
}

/// `M`'s cache entry `key ↦ r` (`save`).
fn save_key(cache: &mut KeyCache, e: &Expr, offset: usize, r: Expr) -> Expr {
    use lean_types::ProdApi as _;
    use slean_rt::containers::HashMapExt as _;
    let key = lean_types::Prod::new(
        lean_types::lean::meta::sym::expr_ptr::ExprPtr::from_obj(e.clone().into_obj()),
        lean_obj::Nat::from_u64(offset as u64),
    );
    let c = std::mem::replace(cache, KeyCache::empty());
    *cache = c.insert(key, r.clone());
    r
}

/// `visitChild e offset f` (private) over `M`'s Lean cache.
fn visit_child_lean(
    b: &mut Builder,
    cache: &mut KeyCache,
    e: &Expr,
    offset: usize,
    f: &lean_obj::Obj,
    ctx: &ShareCtx,
) -> Result<Expr, ShareCache> {
    use lean_types::ProdApi as _;
    use slean_rt::containers::HashMapExt as _;
    let key = lean_types::Prod::new(
        lean_types::lean::meta::sym::expr_ptr::ExprPtr::from_obj(e.clone().into_obj()),
        lean_obj::Nat::from_u64(offset as u64),
    );
    if let Some(r) = cache.get(&key) {
        return Ok(r.clone());
    }
    if let Some(r) = call_lean_fn(b, f, ctx, e, offset)? {
        return Ok(save_key(cache, e, offset, r));
    }
    if is_atom(e) {
        return Ok(save_key(cache, e, offset, e.clone()));
    }
    let r = visit_lean(b, cache, e, offset, f, ctx)?;
    Ok(save_key(cache, e, offset, r))
}

/// `visit e offset f` (private) over `M`'s Lean cache.
fn visit_lean(
    b: &mut Builder,
    cache: &mut KeyCache,
    e: &Expr,
    offset: usize,
    f: &lean_obj::Obj,
    ctx: &ShareCtx,
) -> Result<Expr, ShareCache> {
    match e.view() {
        ExprView::App { r#fn, arg } => {
            let f2 = visit_child_lean(b, cache, r#fn, offset, f, ctx)?;
            let a2 = visit_child_lean(b, cache, arg, offset, f, ctx)?;
            update_app_s(b, e, f2, a2)
        }
        ExprView::Mdata { expr, .. } => {
            let a = visit_child_lean(b, cache, expr, offset, f, ctx)?;
            update_mdata_s(b, e, a)
        }
        ExprView::Proj { r#struct, .. } => {
            let a = visit_child_lean(b, cache, r#struct, offset, f, ctx)?;
            update_proj_s(b, e, a)
        }
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            let d = visit_child_lean(b, cache, binder_type, offset, f, ctx)?;
            let bd = visit_child_lean(b, cache, body, offset + 1, f, ctx)?;
            update_forall_s(b, e, d, bd)
        }
        ExprView::Lam {
            binder_type, body, ..
        } => {
            let d = visit_child_lean(b, cache, binder_type, offset, f, ctx)?;
            let bd = visit_child_lean(b, cache, body, offset + 1, f, ctx)?;
            update_lambda_s(b, e, d, bd)
        }
        ExprView::LetE {
            r#type, value, body, ..
        } => {
            let t = visit_child_lean(b, cache, r#type, offset, f, ctx)?;
            let v = visit_child_lean(b, cache, value, offset, f, ctx)?;
            let bd = visit_child_lean(b, cache, body, offset + 1, f, ctx)?;
            update_let_s(b, e, t, v, bd)
        }
        _ => b.panic_default(
            "PANIC at _private.Lean.Meta.Sym.ReplaceS.0.Lean.Meta.Sym.visit Lean.Meta.Sym.ReplaceS:35:67: unreachable code has been reached",
        ),
    }
}

/// `visit e offset fn` (private) as compiled code calls it: `M` (`StateT` of the Lean cache over
/// `AlphaShareBuilderM`), its result the term and the cache.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.ReplaceS.0.Lean.Meta.Sym.visit", boxed)]
pub fn visit_entry(
    e: Expr,
    offset: lean_obj::Nat,
    f: lean_obj::Obj,
    cache: KeyCache,
    debug: bool,
    ctx: &ShareCtx,
    s: ShareState,
) -> BuilderResult<lean_types::Prod<Expr, KeyCache>> {
    use lean_types::ProdApi as _;
    use slean_rt::containers::HashMapExt as _;
    let offset = offset.to_u64().map_or(usize::MAX, |v| v as usize);
    let mut cache = cache;
    Builder::run(debug, s, |b| {
        let r = visit_lean(b, &mut cache, &e, offset, &f, ctx)?;
        Ok(lean_types::Prod::new(
            r,
            std::mem::replace(&mut cache, KeyCache::empty()),
        ))
    })
}

/// `save key r` (private) as compiled code calls it: `r` cached under `key`, returned with the
/// cache.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.ReplaceS.0.Lean.Meta.Sym.save",
    boxed,
    red_arg(x0, x1, x2, x5)
)]
pub fn save_entry(
    key: lean_types::Prod<lean_types::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Nat>,
    r: Expr,
    cache: KeyCache,
    _debug: bool,
    _ctx: &ShareCtx,
    s: ShareState,
) -> BuilderResult<lean_types::Prod<Expr, KeyCache>> {
    use lean_types::ProdApi as _;
    use lean_types::init::prelude::ResultApi as _;
    use slean_rt::containers::HashMapExt as _;
    let cache = cache.insert(key, r.clone());
    BuilderResult::ok(lean_types::Prod::new(r, cache), s)
}
