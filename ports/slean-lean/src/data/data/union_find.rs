//! Port of Lean v4.37.0's `src/Lean/Data/UnionFind.lean` (Copyright (c) 2026 Lean FRO, LLC,
//! Apache 2.0): a union-find over the equivalence classes `0`, `1`, … (union by rank, path
//! halving), each class also threaded on a cyclic `next` list of its members.
//!
//! `UnionFind` is a structure of one (private) field, so its value is its array of nodes.

use lean_obj::{LArray, Nat};
use lean_types::lean::data::union_find::{Node, NodeApi};
use lean_types::prelude::*;

/// `UnionFind`: its array of nodes.
pub type UnionFind = LArray<Node>;

/// A node's index as a machine word (an index past the array reads as the panic default).
fn idx(n: &Nat) -> usize {
    n.to_u64().map_or(usize::MAX, |n| n as usize)
}

/// `UnionFind.emptyWithCapacity n`.
pub fn empty_with_capacity(n: usize) -> UnionFind {
    LArray::with_capacity(n)
}

/// `UnionFind.size uf`: the number of classes.
pub fn size(uf: &UnionFind) -> usize {
    uf.len()
}

/// `UnionFind.push uf`: a new singleton class, and its identifier.
pub fn push(uf: UnionFind) -> (UnionFind, usize) {
    let new_node = uf.len();
    let n = Nat::from_u64(new_node as u64);
    (uf.push(Node::mk(n.clone(), Nat::small(0), n)), new_node)
}

/// `uf.node node` (`uf.arr[node]!`: out of bounds, the panic and `default`).
fn node(uf: &UnionFind, node: usize) -> Node {
    match uf.get(node) {
        Some(n) => n.clone(),
        None => {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            Node::mk(Nat::small(0), Nat::small(0), Nat::small(0))
        }
    }
}

/// `uf.parent node`.
fn parent(uf: &UnionFind, n: usize) -> usize {
    idx(node(uf, n).parent())
}

/// `uf.rank node`.
fn rank(uf: &UnionFind, n: usize) -> Nat {
    node(uf, n).rank().clone()
}

/// `UnionFind.next uf node`: the next member of `node`'s class.
pub fn next(uf: &UnionFind, n: usize) -> usize {
    idx(node(uf, n).next())
}

/// `arr.modify i f` (no change out of bounds).
fn modify(uf: UnionFind, i: usize, f: impl FnOnce(Node) -> Node) -> UnionFind {
    match uf.get(i) {
        Some(n) => {
            let n = f(n.clone());
            uf.set(i, n)
        }
        None => uf,
    }
}

/// `UnionFind.find! uf eqc`: the root of `eqc`'s class, every node on the way pointed at its
/// grandparent.
pub fn find(mut uf: UnionFind, mut eqc: usize) -> (UnionFind, usize) {
    loop {
        let p = parent(&uf, eqc);
        if p == eqc {
            return (uf, eqc);
        }
        let pp = Nat::from_u64(parent(&uf, p) as u64);
        uf = modify(uf, eqc, |n| n.with_parent(pp));
        eqc = p;
    }
}

/// `UnionFind.union! uf eqc1 eqc2`: the two classes merged (the root of lower rank under the
/// other, `eqc1`'s root on a tie) and their member lists spliced.
pub fn union(uf: UnionFind, eqc1: usize, eqc2: usize) -> UnionFind {
    let (uf, root1) = find(uf, eqc1);
    let (uf, root2) = find(uf, eqc2);
    if root1 == root2 {
        return uf;
    }
    let root1_rank = rank(&uf, root1);
    let root1_next = node(&uf, root1).next().clone();
    let root2_rank = rank(&uf, root2);
    let root2_next = node(&uf, root2).next().clone();
    if root1_rank < root2_rank {
        let r2 = Nat::from_u64(root2 as u64);
        let uf = modify(uf, root1, |n| n.with_parent(r2).with_next(root2_next));
        modify(uf, root2, |n| n.with_next(root1_next))
    } else {
        let offset = Nat::small((root1_rank == root2_rank) as usize);
        let r1 = Nat::from_u64(root1 as u64);
        let uf = modify(uf, root2, |n| n.with_parent(r1).with_next(root1_next));
        modify(uf, root1, |n| {
            let rank = n.rank().add(&offset);
            n.with_rank(rank).with_next(root2_next)
        })
    }
}

/// `UnionFind.root! uf eqc`: the root of `eqc`'s class, without compressing the path.
pub fn root(uf: &UnionFind, mut eqc: usize) -> usize {
    loop {
        let p = parent(uf, eqc);
        if eqc == p {
            return eqc;
        }
        eqc = p;
    }
}

/// `UnionFind.checkEquiv! uf eqc1 eqc2`: whether the two are in the same class.
pub fn check_equiv(uf: UnionFind, eqc1: usize, eqc2: usize) -> (UnionFind, bool) {
    let (uf, root1) = find(uf, eqc1);
    let (uf, root2) = find(uf, eqc2);
    (uf, root1 == root2)
}

// ----- C entries

/// `UnionFind.emptyWithCapacity n`.
#[lean_obj::lean_export("Lean.UnionFind.emptyWithCapacity", boxed)]
pub fn entry_empty_with_capacity(n: &Nat) -> UnionFind {
    empty_with_capacity(idx(n).min(1 << 20))
}

/// `instEmptyCollectionUnionFind`: `emptyWithCapacity 0`.
#[lean_obj::lean_export("Lean.UnionFind.instEmptyCollection", module = "Lean.Data.UnionFind")]
pub fn entry_inst_empty_collection() -> UnionFind {
    empty_with_capacity(0)
}

/// `instInhabitedUnionFind`: `{}`.
#[lean_obj::lean_export("Lean.UnionFind.instInhabited", module = "Lean.Data.UnionFind")]
pub fn entry_inst_inhabited() -> UnionFind {
    empty_with_capacity(0)
}

/// `UnionFind.markLinear uf`.
#[lean_obj::lean_export("Lean.UnionFind.markLinear")]
pub fn entry_mark_linear(uf: UnionFind) -> UnionFind {
    uf.mark_linear()
}

/// `UnionFind.size uf`.
#[lean_obj::lean_export("Lean.UnionFind.size", boxed)]
pub fn entry_size(uf: &UnionFind) -> Nat {
    Nat::from_u64(size(uf) as u64)
}

/// `UnionFind.push uf`.
#[lean_obj::lean_export("Lean.UnionFind.push")]
pub fn entry_push(uf: UnionFind) -> lean_types::Prod<UnionFind, Nat> {
    let (uf, n) = push(uf);
    lean_types::Prod::new(uf, Nat::from_u64(n as u64))
}

/// `UnionFind.next uf node`.
#[lean_obj::lean_export("Lean.UnionFind.next", boxed)]
pub fn entry_next(uf: &UnionFind, n: &Nat) -> Nat {
    Nat::from_u64(next(uf, idx(n)) as u64)
}

/// `UnionFind.find! uf eqc`.
#[lean_obj::lean_export("Lean.UnionFind.find!")]
pub fn entry_find(uf: UnionFind, eqc: &Nat) -> lean_types::Prod<UnionFind, Nat> {
    let (uf, r) = find(uf, idx(eqc));
    lean_types::Prod::new(uf, Nat::from_u64(r as u64))
}

/// `UnionFind.union! uf eqc1 eqc2`.
#[lean_obj::lean_export("Lean.UnionFind.union!")]
pub fn entry_union(uf: UnionFind, eqc1: &Nat, eqc2: &Nat) -> UnionFind {
    union(uf, idx(eqc1), idx(eqc2))
}

/// `UnionFind.root! uf eqc`.
#[lean_obj::lean_export("Lean.UnionFind.root!", boxed)]
pub fn entry_root(uf: &UnionFind, eqc: &Nat) -> Nat {
    Nat::from_u64(root(uf, idx(eqc)) as u64)
}

/// `UnionFind.checkEquiv! uf eqc1 eqc2`.
#[lean_obj::lean_export("Lean.UnionFind.checkEquiv!")]
pub fn entry_check_equiv(
    uf: UnionFind,
    eqc1: &Nat,
    eqc2: &Nat,
) -> lean_types::Prod<UnionFind, lean_types::Boxed<bool>> {
    let (uf, b) = check_equiv(uf, idx(eqc1), idx(eqc2));
    lean_types::Prod::new(uf, lean_types::Boxed::new(b))
}
