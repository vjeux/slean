//! Interned names, universe levels and expressions.
//!
//! Every name, level and expression is identified by a 32-bit id and stored once
//! (hash-consing), with cached metadata: a 64-bit structural hash computed from content
//! (never from ids), the loose bound variable range and `has_fvar` / `has_expr_mvar` /
//! `has_level_mvar` / `has_level_param` flags. Shared by the kernel, the olean reader,
//! the knowledge database and the frontend.
//!
//! # Stores
//!
//! - [`Store`]: concurrent and append-only. Any number of threads intern into it, each
//!   through its own [`Builder`] (`store.builder()`); reads never lock.
//! - [`Frozen`]: a store that no longer grows (`store.freeze()`); lookups are lock-free.
//! - [`Local`]: a single-threaded overlay on a `Frozen` base (`frozen.local()`), one per
//!   worker thread. Objects already in the base keep their base ids; new ones get local
//!   ids (top bit set) until [`Local::clear`].
//!
//! All of them implement [`Terms`] (reading) and all but `Store` and `Frozen` implement
//! [`TermsMut`] (interning). Two equal ids denote identical objects, and within one
//! base-plus-overlay view two identical objects have the same id, so structural equality
//! is id equality.
//!
//! ```
//! use slean_term::*;
//! let store = Store::new();
//! let mut b = store.builder();
//! let nat = b.mk_name_from_dotted("Nat");
//! let nat_ty = b.mk_const(nat, LevelsId::EMPTY);
//! let x = b.mk_name_from_dotted("x");
//! let body = b.mk_bvar(0);
//! let id = b.mk_lam(x, nat_ty, body, BinderInfo::Default);
//! assert_eq!(id, b.mk_lam(x, nat_ty, body, BinderInfo::Default));
//! assert_eq!(b.expr(id).loose_bvar_range(), 0);
//! let frozen = store.freeze();
//! let mut local = frozen.local();
//! assert_eq!(local.mk_lam(x, nat_ty, body, BinderInfo::Default), id);
//! ```
//!
//! Memory safety (SAFETY.md, spec 003 FR2): a tier-1 crate with an `unsafe` budget
//! (`cargo xtask unsafe-report --check`). Its `unsafe` is the store's own memory: chunk
//! allocation and reads, the contiguous expression block, expression rows read in place, and the boxed
//! entries the store owns; every block states its invariant in a `SAFETY:` comment.

#![warn(missing_docs)]
#![deny(unsafe_op_in_unsafe_fn)]

mod bulk;
mod by_number;
mod chunked;
mod cold;
pub mod decl;
mod eqv_memo;
pub mod form;
pub mod hash;
mod ids;
mod idtable;
mod local;
mod mapped;
mod mdata;
mod node;
pub mod objects;
pub mod rows;
mod store;
mod subst_memo;
mod terms;
mod zeroed;

pub use bulk::{BulkExprs, BulkWriter, Held, RawExpr};
pub use by_number::{ByNumber, EpochTable, Sparse};
pub use eqv_memo::EqvMemo;
pub use ids::*;
pub use idtable::IdTable;
pub use local::{Local, LocalParts};
pub use mapped::{Backing, TermCounts};
pub use mdata::{
    ContentHashes, DataValue, KVMap, Keeper, NatValue, Preresolved, SourceInfo, Substring,
    SyntaxNode, kvmap_hash, syntax_hash,
};
pub use node::{
    Cold, ExprKind, ExprNode, ExprView, HAS_EXPR_MVAR, HAS_FVAR, HAS_LEVEL_MVAR, HAS_LEVEL_PARAM,
    LEVEL_HAS_MVAR, LEVEL_HAS_PARAM, LevelKind, LevelNode, LevelView, NameNode, NameNumber,
    NameView, NodeEnv, RowCheck, SUPPORT_MAX_RANGE, Shape, is_big_name_number,
};
pub use slean_base::number::{Integer, Natural};
pub use store::{Builder, ExprTable, FlatExprTable, Frozen, Store};
pub use subst_memo::{Subst, SubstMemo};
pub use terms::{Terms, TermsMut, big_nat_hash, levels_hash_flags_with};
pub use zeroed::{ZeroAtomic, zeroed_atomics};

/// The bytes that a byte array literal's `digits` say, two lowercase hexadecimal ones each; `None` for any other text.
pub fn bytes_of_hex(digits: &str) -> Option<Vec<u8>> {
    let digit = |d: u8| match d {
        b'0'..=b'9' => Some(d - b'0'),
        b'a'..=b'f' => Some(d - b'a' + 10),
        _ => None,
    };
    let (pairs, rest) = digits.as_bytes().as_chunks::<2>();
    let bytes = pairs.iter().map(|&[h, l]| Some(digit(h)? << 4 | digit(l)?));
    rest.is_empty().then(|| bytes.collect()).flatten()
}

/// The digits of a byte array literal: what the stores keep of one, so that the same bytes are the same literal.
pub fn hex_of_bytes(bytes: &[u8]) -> String {
    let digit = |d: u8| char::from(b"0123456789abcdef"[usize::from(d & 15)]);
    (bytes.iter().flat_map(|b| [digit(b >> 4), digit(*b)])).collect()
}

/// The number of entry `at` of an array whose entries have 32-bit numbers below `most`: `None` from
/// `most` on, where a cast would give it another entry's number (spec 014 FR82).
#[inline(always)]
pub fn number(at: usize, most: u32) -> Option<u32> {
    u32::try_from(at).ok().filter(|&n| n < most)
}

#[cfg(test)]
mod tests;
