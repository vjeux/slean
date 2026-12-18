//! Port of Lean v4.37.0's `src/Lean/Meta/Sym/LooseBVarsS.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): lowering and lifting loose bound variables of maximally shared
//! terms, keeping them maximally shared.
//!
//! Safe code over lean-types handles; its C entries are generated (by its
//! `#[lean_export]` attributes).

use crate::sym::alpha_share_builder::{Builder, ShareCommon, lift_builder, mk_bvar_s};
use crate::sym::replace_s::replace_s_prime;
use lean_obj::Nat;
use lean_types::init::prelude::Result as EResult;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::sym::alpha_share_common::{AlphaShareCommonState, Context as ShareCtx};
use lean_types::lean::meta::sym::expr_ptr::ExprPtr;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::SymM;
use lean_types::prelude::*;

type Cache = HashMap<ExprPtr, Expr>;

/// A Nat argument as a `usize`: indices and offsets past `usize` cannot occur (they would
/// exceed memory), and saturate.
pub fn small(n: &Nat) -> usize {
    n.to_small().unwrap_or(usize::MAX)
}

/// `.bvar idx`'s index.
fn bvar_idx(e: &Expr) -> Option<usize> {
    match e.view() {
        ExprView::Bvar { de_bruijn_index } => Some(small(de_bruijn_index)),
        _ => None,
    }
}

/// `lowerLooseBVarsS' e s d`: loose bound variables `>= s` lowered by `d`.
pub fn lower_loose_bvars_s_prime<B: ShareCommon>(
    b: &mut B,
    e: &Expr,
    s: usize,
    d: usize,
) -> Result<Expr, B::Error> {
    replace_s_prime(b, e, |b, e, offset| {
        let s1 = s.saturating_add(offset);
        if s1 >= e.loose_bvar_range() as usize {
            return Ok(Some(e.clone()));
        }
        match bvar_idx(e) {
            Some(idx) if idx >= s1 => Ok(Some(mk_bvar_s(b, Nat::small(idx.saturating_sub(d)))?)),
            _ => Ok(None),
        }
    })
}

/// `lowerLooseBVarsS e s d`.
pub fn lower_loose_bvars_s(
    s: &mut SymM<'_>,
    e: &Expr,
    start: usize,
    d: usize,
) -> Result<Expr, Exception> {
    lift_builder(s, |b| lower_loose_bvars_s_prime(b, e, start, d))
}

/// `liftLooseBVarsS' e s d`: loose bound variables `>= s` lifted by `d`.
pub fn lift_loose_bvars_s_prime<B: ShareCommon>(
    b: &mut B,
    e: &Expr,
    s: usize,
    d: usize,
) -> Result<Expr, B::Error> {
    replace_s_prime(b, e, |b, e, offset| {
        let s1 = s.saturating_add(offset);
        if s1 >= e.loose_bvar_range() as usize {
            return Ok(Some(e.clone()));
        }
        match bvar_idx(e) {
            Some(idx) if idx >= s1 => Ok(Some(mk_bvar_s(b, Nat::small(idx.saturating_add(d)))?)),
            _ => Ok(None),
        }
    })
}

/// `liftLooseBVarsS e s d`.
pub fn lift_loose_bvars_s(
    s: &mut SymM<'_>,
    e: &Expr,
    start: usize,
    d: usize,
) -> Result<Expr, Exception> {
    lift_builder(s, |b| lift_loose_bvars_s_prime(b, e, start, d))
}

/// The C entry of `lowerLooseBVarsS'` (`AlphaShareBuilderM`).
#[lean_obj::lean_export("Lean.Meta.Sym.lowerLooseBVarsS'", boxed)]
pub fn entry_lower_loose_bvars_s_prime(
    e: Expr,
    s: &Nat,
    d: &Nat,
    debug: bool,
    _ctx: &ShareCtx,
    st: AlphaShareCommonState,
) -> EResult<Cache, AlphaShareCommonState, Expr> {
    Builder::run(debug, st, |b| {
        lower_loose_bvars_s_prime(b, &e, small(s), small(d))
    })
}

/// The C entry of `lowerLooseBVarsS` (`SymM`).
#[lean_obj::lean_export("Lean.Meta.Sym.lowerLooseBVarsS", boxed)]
pub fn entry_lower_loose_bvars_s(
    s: &mut SymM<'_>,
    e: Expr,
    start: Nat,
    d: Nat,
) -> Result<Expr, Exception> {
    lower_loose_bvars_s(s, &e, small(&start), small(&d))
}

/// The C entry of `liftLooseBVarsS'` (`AlphaShareBuilderM`).
#[lean_obj::lean_export("Lean.Meta.Sym.liftLooseBVarsS'", boxed)]
pub fn entry_lift_loose_bvars_s_prime(
    e: Expr,
    s: &Nat,
    d: &Nat,
    debug: bool,
    _ctx: &ShareCtx,
    st: AlphaShareCommonState,
) -> EResult<Cache, AlphaShareCommonState, Expr> {
    Builder::run(debug, st, |b| {
        lift_loose_bvars_s_prime(b, &e, small(s), small(d))
    })
}

/// The C entry of `liftLooseBVarsS` (`SymM`).
#[lean_obj::lean_export("Lean.Meta.Sym.liftLooseBVarsS", boxed)]
pub fn entry_lift_loose_bvars_s(
    s: &mut SymM<'_>,
    e: Expr,
    start: Nat,
    d: Nat,
) -> Result<Expr, Exception> {
    lift_loose_bvars_s(s, &e, small(&start), small(&d))
}
