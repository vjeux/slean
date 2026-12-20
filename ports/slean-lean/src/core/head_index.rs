//! Port of Lean v4.37.0's `src/Lean/HeadIndex.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): the "head symbol" of an expression, the key of `KExprMap`. The derived `Repr` instance
//! stays compiled.

use lean_obj::{HashEq, LString, Lean, Nat, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::Inhabited;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::head_index::{HeadIndex, HeadIndexView};
use lean_types::prelude::*;
use slean_rt::hash::lean_uint64_mix_hash as mix_hash;

/// `hash x` by the type's `Hashable` instance.
fn lean_hash<K: HashEq>(x: &Lean<K>) -> u64 {
    K::lean_hash(x.as_obj())
}

/// `a == b` by the type's `BEq` instance.
fn lean_beq<K: HashEq>(a: &Lean<K>, b: &Lean<K>) -> bool {
    K::lean_beq(a.as_obj(), b.as_obj())
}

/// `instance : Hashable Nat := ⟨UInt64.ofNat⟩`: the number modulo 2^64.
fn hash_nat(n: &Nat) -> u64 {
    n.to_u64()
        .unwrap_or_else(|| n.limbs().and_then(|l| l.first().copied()).unwrap_or(0))
}

/// `HeadIndex.hash`
#[lean_obj::lean_export("Lean.HeadIndex.hash", boxed, slot)]
pub fn hash(i: &HeadIndex) -> u64 {
    match i.view() {
        HeadIndexView::Fvar { fvar_id } => mix_hash(11, lean_hash(fvar_id)),
        HeadIndexView::Mvar { mvar_id } => mix_hash(13, lean_hash(mvar_id)),
        HeadIndexView::Const { const_name } => mix_hash(17, lean_hash(const_name)),
        HeadIndexView::Proj { struct_name, idx } => {
            mix_hash(19, mix_hash(lean_hash(struct_name), hash_nat(idx)))
        }
        HeadIndexView::Lit { lit_val } => mix_hash(23, lean_hash(lit_val)),
        HeadIndexView::Sort => 29,
        HeadIndexView::Lam => 31,
        HeadIndexView::ForallE => 37,
    }
}

/// The derived `BEq HeadIndex`: same constructor, equal fields.
pub fn beq(a: &HeadIndex, b: &HeadIndex) -> bool {
    match (a.view(), b.view()) {
        (HeadIndexView::Fvar { fvar_id: x }, HeadIndexView::Fvar { fvar_id: y }) => lean_beq(x, y),
        (HeadIndexView::Mvar { mvar_id: x }, HeadIndexView::Mvar { mvar_id: y }) => lean_beq(x, y),
        (HeadIndexView::Const { const_name: x }, HeadIndexView::Const { const_name: y }) => {
            lean_beq(x, y)
        }
        (
            HeadIndexView::Proj {
                struct_name: s1,
                idx: i1,
            },
            HeadIndexView::Proj {
                struct_name: s2,
                idx: i2,
            },
        ) => lean_beq(s1, s2) && i1 == i2,
        (HeadIndexView::Lit { lit_val: x }, HeadIndexView::Lit { lit_val: y }) => lean_beq(x, y),
        (HeadIndexView::Sort, HeadIndexView::Sort)
        | (HeadIndexView::Lam, HeadIndexView::Lam)
        | (HeadIndexView::ForallE, HeadIndexView::ForallE) => true,
        _ => false,
    }
}

/// `Expr.headNumArgs e := go e 0`
#[lean_obj::lean_export("Lean.Expr.headNumArgs", boxed)]
pub fn head_num_args(e: &Expr) -> Nat {
    head_num_args_go(e, Nat::from_u64(0))
}

/// `Expr.headNumArgs.go`: the arguments of the head, through `let` bodies and metadata.
#[lean_obj::lean_export("_private.Lean.HeadIndex.0.Lean.Expr.headNumArgs.go", boxed)]
pub fn head_num_args_go(e: &Expr, n: Nat) -> Nat {
    let mut e = e;
    let mut n = n;
    loop {
        match e.view() {
            ExprView::App { r#fn, .. } => {
                n = n.add(&Nat::from_u64(1));
                e = r#fn;
            }
            ExprView::LetE { body, .. } => e = body,
            ExprView::Mdata { expr, .. } => e = expr,
            _ => return n,
        }
    }
}

/// `toHeadIndexQuick?`: `none` when it reaches a loose bound variable.
#[lean_obj::lean_export("_private.Lean.HeadIndex.0.Lean.Expr.toHeadIndexQuick?", boxed)]
pub fn to_head_index_quick_q(e: &Expr) -> LOption<HeadIndex> {
    let mut e = e;
    loop {
        let i = match e.view() {
            ExprView::Mvar { mvar_id } => HeadIndex::mvar(mvar_id.clone()),
            ExprView::Fvar { fvar_id } => HeadIndex::fvar(fvar_id.clone()),
            ExprView::Const { decl_name, .. } => HeadIndex::r#const(decl_name.clone()),
            ExprView::Proj { type_name, idx, .. } => {
                HeadIndex::proj(type_name.clone(), idx.clone())
            }
            ExprView::Sort { .. } => HeadIndex::sort(),
            ExprView::Lam { .. } => HeadIndex::lam(),
            ExprView::ForallE { .. } => HeadIndex::forall_e(),
            ExprView::Lit { a0 } => HeadIndex::lit(a0.clone()),
            ExprView::App { r#fn, .. } => {
                e = r#fn;
                continue;
            }
            ExprView::LetE { body, .. } => {
                e = body;
                continue;
            }
            ExprView::Mdata { expr, .. } => {
                e = expr;
                continue;
            }
            ExprView::Bvar { .. } => return LOption::none(),
        };
        return LOption::some(i);
    }
}

/// `toHeadIndexSlow`: as [`to_head_index_quick_q`], instantiating `let` bodies with their values.
#[lean_obj::lean_export("_private.Lean.HeadIndex.0.Lean.Expr.toHeadIndexSlow")]
pub fn to_head_index_slow(e: Expr) -> HeadIndex {
    let mut e = e;
    loop {
        let next = match e.view() {
            ExprView::Mvar { mvar_id } => return HeadIndex::mvar(mvar_id.clone()),
            ExprView::Fvar { fvar_id } => return HeadIndex::fvar(fvar_id.clone()),
            ExprView::Const { decl_name, .. } => return HeadIndex::r#const(decl_name.clone()),
            ExprView::Proj { type_name, idx, .. } => {
                return HeadIndex::proj(type_name.clone(), idx.clone());
            }
            ExprView::Sort { .. } => return HeadIndex::sort(),
            ExprView::Lam { .. } => return HeadIndex::lam(),
            ExprView::ForallE { .. } => return HeadIndex::forall_e(),
            ExprView::Lit { a0 } => return HeadIndex::lit(a0.clone()),
            ExprView::App { r#fn, .. } => r#fn.clone(),
            ExprView::LetE { value, body, .. } => {
                slean_leanobj::instantiate::instantiate1(body, value)
            }
            ExprView::Mdata { expr, .. } => expr.clone(),
            ExprView::Bvar { .. } => {
                let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                    &LString::new("Lean.HeadIndex"),
                    &LString::new("_private.Lean.HeadIndex.0.Lean.Expr.toHeadIndexSlow"),
                    Nat::from_u64(104),
                    Nat::from_u64(31),
                    &LString::new("unexpected expression kind"),
                );
                return lean_types::externs::init::prelude::panic_core(
                    &Inhabited::mk(crate::lean_globals::lean::head_index::DEFAULT.get().clone()),
                    msg,
                );
            }
        };
        e = next;
    }
}

/// `Expr.toHeadIndex e`: the quick version, else the slow one.
#[lean_obj::lean_export("Lean.Expr.toHeadIndex")]
pub fn to_head_index(e: Expr) -> HeadIndex {
    match to_head_index_quick_q(&e).get() {
        Some(i) => i.clone(),
        None => to_head_index_slow(e),
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_lean_headindex_hash_boxed_0() -> lean_obj::closure::Closure = "l_Lean_HeadIndex_hash___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instHashableHeadIndex", module = "Lean.HeadIndex")] pub c_l_lean_insthashableheadindex "Lean.instHashableHeadIndex" = { obj(p_l_lean_headindex_hash_boxed_0()) } }
}
