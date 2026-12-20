//! Lean/Data/NameTrie.lean: a `PrefixTree` keyed by a name's parts (`NamePart.str s` is
//! constructor 0, `NamePart.num n` constructor 1), ordered by `NamePart.cmp`.

use super::prefix_tree::{
    Cmp, empty_obj, find_longest_prefix_by, find_obj, fold_matching_obj, ignore_acc,
};
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::data::ord::basic::Ordering as LOrdering;
use lean_types::init::prelude::{Monad, Name, NameView};
use lean_types::prelude::*;
use slean_rt::containers::tree_map::raw as tmap;
use std::cmp::Ordering;
use std::rc::Rc;

type LOption<T> = lean_types::Option<T>;

/// `NamePart.cmp a b`: strings by `compare`, numbers by `compare`, numbers first.
fn part_cmp(a: &Obj, b: &Obj) -> Ordering {
    let (ca, cb) = (a.ctor().unwrap(), b.ctor().unwrap());
    match (ca.tag(), cb.tag()) {
        (0, 0) => LString::cast_ref(ca.field(0))
            .as_str()
            .cmp(LString::cast_ref(cb.field(0)).as_str()),
        (1, 1) => Nat::cast_ref(ca.field(0)).cmp(Nat::cast_ref(cb.field(0))),
        (1, 0) => Ordering::Less,
        _ => Ordering::Greater,
    }
}

thread_local! {
    /// `NamePart.cmp` as the prefix tree's comparator, allocated once per thread.
    static PART_CMP: Cmp = Rc::new(part_cmp);
}

fn cmp() -> Cmp {
    PART_CMP.with(Rc::clone)
}

/// `NamePart.cmp a b`.
#[lean_obj::lean_export("Lean.NamePart.cmp", boxed, ret_repr = u8)]
pub fn name_part_cmp(
    a: &lean_types::lean::data::name_trie::NamePart,
    b: &lean_types::lean::data::name_trie::NamePart,
) -> LOrdering {
    match part_cmp(a.as_obj(), b.as_obj()) {
        Ordering::Less => LOrdering::Lt,
        Ordering::Equal => LOrdering::Eq,
        Ordering::Greater => LOrdering::Gt,
    }
}

/// `toKey n`: the parts from the first.
fn to_key(n: &Name) -> Vec<Obj> {
    let mut parts = Vec::new();
    let mut cur = n;
    loop {
        match cur.view() {
            NameView::Str { pre, str } => {
                parts.push(Obj::new_ctor(0, [str.clone().into_obj()], 0).finish());
                cur = pre;
            }
            NameView::Num { pre, i } => {
                parts.push(Obj::new_ctor(1, [i.clone().into_obj()], 0).finish());
                cur = pre;
            }
            NameView::Anonymous => break,
        }
    }
    parts.reverse();
    parts
}

/// `toKey n` (private): the name's parts from the first, as `NamePart`s.
#[lean_obj::lean_export("_private.Lean.Data.NameTrie.0.Lean.toKey", boxed)]
pub fn to_key_list(n: &Name) -> lean_types::List<Obj> {
    to_key(n)
        .into_iter()
        .rev()
        .fold(lean_types::List::nil(), |acc, p| {
            lean_types::List::cons(p, acc)
        })
}

/// `toKey.loop n parts`: `n`'s parts, from the first, in front of `parts`.
#[lean_obj::lean_export("_private.Lean.Data.NameTrie.0.Lean.toKey.loop", boxed)]
pub fn to_key_loop(
    n: &Name,
    parts: lean_types::List<lean_types::lean::data::name_trie::NamePart>,
) -> lean_types::List<lean_types::lean::data::name_trie::NamePart> {
    to_key(n).into_iter().rev().fold(parts, |acc, p| {
        lean_types::List::cons(lean_obj::Value::from_obj(p), acc)
    })
}

/// `NameTrie.insert t n b`.
#[lean_obj::lean_export("Lean.NameTrie.insert", erased = [0], boxed, red_arg(x1, x2 borrowed, x3), red_arg_boxed)]
pub fn insert(t: Obj, n: &Name, b: Obj) -> Obj {
    let ks = to_key(n);
    let list = lean_types::List::from_vec(ks);
    super::prefix_tree::insert_obj(&cmp(), t, &list, b)
}
/// `NameTrie.empty`.
#[lean_obj::lean_export("Lean.NameTrie.empty", erased = [0], red_arg(void), red_arg_boxed)]
pub fn empty() -> Obj {
    empty_obj()
}
/// `NameTrie.find? t k`.
#[lean_obj::lean_export("Lean.NameTrie.find?", erased = [0], boxed, red_arg(x1, x2 borrowed), red_arg_boxed)]
pub fn find_q(t: Obj, k: &Name) -> LOption<Obj> {
    LOption::from_obj(find_obj(&cmp(), &t, &to_key(k)))
}
/// `NameTrie.findLongestPrefix? t k`. `toKey k`'s parts are read from `k`'s own nodes instead of
/// being built: [`node_part_cmp`] orders a name node's last component against a stored
/// `NamePart`. Every environment lookup that misses the kernel map asks this of the
/// asynchronous constants' trie (`AsyncConsts.findPrefix?`), so the key's `NamePart` objects
/// were allocated and freed on each name resolution.
#[lean_obj::lean_export("Lean.NameTrie.findLongestPrefix?", erased = [0], boxed, red_arg(x1, x2 borrowed), red_arg_boxed)]
pub fn find_longest_prefix_q(t: Obj, k: &Name) -> LOption<Obj> {
    let depth = name_depth(k);
    let parts = (0..depth).map(|i| name_ancestor(k, depth - 1 - i).obj());
    LOption::from_obj(find_longest_prefix_by(&node_part_cmp, &t, parts))
}

/// `NameTrie.findLongestPrefix? t (privateToUserName k)` without building the user name: the key's
/// parts are `k`'s components after its private prefix (Lean/PrivateName.lean
/// `privateToUserName`), read in place. `AsyncConsts.findPrefix?` asks this of the private name
/// that `resolvePrivateName` tries for every identifier at every enclosing namespace. One walk
/// collects `k`'s nodes, which give both the private prefix and the parts.
pub fn find_longest_prefix_user_q(t: &Obj, k: &Name) -> LOption<Obj> {
    let mut nodes = [k; MAX_NODES];
    let Some(depth) = collect_nodes(k, &mut nodes) else {
        return find_longest_prefix_user_slow(t, k);
    };
    let nodes = &nodes[..depth];
    let user = depth - private_skip(nodes);
    let parts = (0..user).rev().map(|i| nodes[i].obj());
    LOption::from_obj(find_longest_prefix_by(&node_part_cmp, t, parts))
}

/// `privateToUserName a == privateToUserName b` without building either user name: the components
/// after each private prefix, compared from the last one.
pub fn user_names_eq(a: &Name, b: &Name) -> bool {
    let (mut na, mut nb) = ([a; MAX_NODES], [b; MAX_NODES]);
    let (Some(da), Some(db)) = (collect_nodes(a, &mut na), collect_nodes(b, &mut nb)) else {
        return user_names_eq_slow(a, b);
    };
    let (na, nb) = (&na[..da], &nb[..db]);
    let len = da - private_skip(na);
    len == db - private_skip(nb) && (0..len).all(|i| same_last_component(na[i], nb[i]))
}

/// The most components [`find_longest_prefix_user_q`] and [`user_names_eq`] collect on the stack;
/// a longer name takes the walking versions.
const MAX_NODES: usize = 32;

/// `k`'s nodes from the last component to the first (`out[0]` is `k`): their number, or `None`
/// beyond [`MAX_NODES`].
fn collect_nodes<'a>(k: &'a Name, out: &mut [&'a Name; MAX_NODES]) -> Option<usize> {
    let mut n = 0;
    let mut cur = k;
    loop {
        match cur.view() {
            NameView::Str { pre, .. } | NameView::Num { pre, .. } => {
                if n == MAX_NODES {
                    return None;
                }
                out[n] = cur;
                n += 1;
                cur = pre;
            }
            NameView::Anonymous => return Some(n),
        }
    }
}

/// How many leading components `privateToUserName` drops, from a name's nodes (last component
/// first): for a private name (its first component the string `_private`, `isPrivateName`), those
/// through the `num 0` node `privateToUserNameAux` stops at, the first non-`str` node after the
/// first component (`isPrivatePrefix`: `_private`, then `str` components only, then `0`); none
/// otherwise, nor when that node is another number or missing (the auxiliary function then keeps
/// every component).
fn private_skip(nodes: &[&Name]) -> usize {
    let depth = nodes.len();
    match nodes.last().map(|n| n.view()) {
        Some(NameView::Str { str, .. }) if str.as_bytes() == b"_private" => {}
        _ => return 0,
    }
    for p in (0..depth - 1).rev() {
        match nodes[p].view() {
            NameView::Str { .. } => {}
            NameView::Num { i, .. } => return if i.is_zero() { depth - p } else { 0 },
            NameView::Anonymous => return 0,
        }
    }
    0
}

/// Whether two name nodes end with the same component.
fn same_last_component(a: &Name, b: &Name) -> bool {
    match (a.view(), b.view()) {
        (NameView::Str { str: s, .. }, NameView::Str { str: t, .. }) => s.as_str() == t.as_str(),
        (NameView::Num { i, .. }, NameView::Num { i: j, .. }) => i == j,
        _ => false,
    }
}

/// [`find_longest_prefix_user_q`] for a name beyond [`MAX_NODES`] components: one walk per part.
fn find_longest_prefix_user_slow(t: &Obj, k: &Name) -> LOption<Obj> {
    let depth = name_depth(k);
    let skip = private_prefix_depth(k, depth);
    let parts = (skip..depth).map(|i| name_ancestor(k, depth - 1 - i).obj());
    LOption::from_obj(find_longest_prefix_by(&node_part_cmp, t, parts))
}

/// [`user_names_eq`] for names beyond [`MAX_NODES`] components.
fn user_names_eq_slow(a: &Name, b: &Name) -> bool {
    let (da, db) = (name_depth(a), name_depth(b));
    let len = da - private_prefix_depth(a, da);
    if len != db - private_prefix_depth(b, db) {
        return false;
    }
    let (mut x, mut y) = (a, b);
    for _ in 0..len {
        if !same_last_component(x, y) {
            return false;
        }
        match (x.view(), y.view()) {
            (
                NameView::Str { pre: p, .. } | NameView::Num { pre: p, .. },
                NameView::Str { pre: q, .. } | NameView::Num { pre: q, .. },
            ) => {
                x = p;
                y = q;
            }
            _ => return false,
        }
    }
    true
}

/// How many leading components `privateToUserName k` drops, `k` having `depth` components (the
/// walking form of [`private_skip`]): `privateToUserNameAux` keeps the components after the
/// last-reached `num 0` node (walking from the end) whose prefix is `_private` followed by `str`
/// components only (`isPrivatePrefix`); none when `k` is not private (`isPrivateName`: its first
/// component is the string `_private`) or has no such node.
fn private_prefix_depth(k: &Name, depth: usize) -> usize {
    /// `isPrivatePrefix.go`: `_private` followed by `str` components only.
    fn private_header_strs(mut n: &Name) -> bool {
        loop {
            match n.view() {
                NameView::Str { pre, str } => {
                    if matches!(pre.view(), NameView::Anonymous) {
                        return str.as_bytes() == b"_private";
                    }
                    n = pre;
                }
                _ => return false,
            }
        }
    }
    if depth == 0 {
        return 0;
    }
    match name_ancestor(k, depth - 1).view() {
        NameView::Str { str, .. } if str.as_bytes() == b"_private" => {}
        _ => return 0,
    }
    let mut cur = k;
    let mut from_end = 0;
    loop {
        match cur.view() {
            NameView::Str { pre, .. } => cur = pre,
            NameView::Num { pre, i } => {
                if i.is_zero() && private_header_strs(pre) {
                    return depth - from_end;
                }
                cur = pre;
            }
            NameView::Anonymous => return 0,
        }
        from_end += 1;
    }
}

/// The number of components of `n`.
fn name_depth(n: &Name) -> usize {
    let mut d = 0;
    let mut cur = n;
    while let NameView::Str { pre, .. } | NameView::Num { pre, .. } = cur.view() {
        d += 1;
        cur = pre;
    }
    d
}

/// `n` with its last `j` components dropped.
fn name_ancestor(n: &Name, j: usize) -> &Name {
    let mut cur = n;
    for _ in 0..j {
        match cur.view() {
            NameView::Str { pre, .. } | NameView::Num { pre, .. } => cur = pre,
            NameView::Anonymous => break,
        }
    }
    cur
}

/// `NamePart.cmp` of a name node's last component (`Name.str _ s` is constructor 1 and
/// `Name.num _ i` constructor 2, the component in field 1) against a stored `NamePart`
/// (`str s` constructor 0, `num n` constructor 1): [`part_cmp`] without building the part.
fn node_part_cmp(node: &Obj, part: &Obj) -> Ordering {
    let (cn, cp) = (node.ctor().unwrap(), part.ctor().unwrap());
    match (cn.tag(), cp.tag()) {
        (1, 0) => LString::cast_ref(cn.field(1))
            .as_str()
            .cmp(LString::cast_ref(cp.field(0)).as_str()),
        (2, 1) => Nat::cast_ref(cn.field(1)).cmp(Nat::cast_ref(cp.field(0))),
        (2, 0) => Ordering::Less,
        _ => Ordering::Greater,
    }
}
/// `NameTrie.foldMatchingM t k init f`.
#[lean_obj::lean_export("Lean.NameTrie.foldMatchingM", erased = [0, 1, 2], boxed, red_arg(x3, x4, x5 borrowed, x6, x7), red_arg_boxed)]
pub fn fold_matching_m(inst: Monad<Obj>, t: Obj, k: &Name, init: Obj, f: Obj) -> Obj {
    let f = Closure::from_obj(f);
    fold_matching_obj(&inst, &cmp(), &t, &to_key(k), init, &f)
}
/// `NameTrie.foldM t init f`.
#[lean_obj::lean_export("Lean.NameTrie.foldM", erased = [0, 1, 2], red_arg(x3, x4, x5, x6))]
pub fn fold_m(inst: Monad<Obj>, t: Obj, init: Obj, f: Obj) -> Obj {
    let f = Closure::from_obj(f);
    fold_matching_obj(&inst, &cmp(), &t, &[], init, &f)
}
/// `NameTrie.forMatchingM t k f`.
#[lean_obj::lean_export("Lean.NameTrie.forMatchingM", erased = [0, 1], boxed, red_arg(x2, x3, x4 borrowed, x5), red_arg_boxed)]
pub fn for_matching_m(inst: Monad<Obj>, t: Obj, k: &Name, f: Obj) -> Obj {
    let f = Closure::from_obj(f);
    fold_matching_obj(&inst, &cmp(), &t, &to_key(k), Obj::boxed(0), &ignore_acc(f))
}
/// `NameTrie.forM t f`.
#[lean_obj::lean_export("Lean.NameTrie.forM", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn for_m(inst: Monad<Obj>, t: Obj, f: Obj) -> Obj {
    let f = Closure::from_obj(f);
    fold_matching_obj(&inst, &cmp(), &t, &[], Obj::boxed(0), &ignore_acc(f))
}
/// The values under the node of `ks` (the node's value, then the children in key order).
fn collect(t: &Obj, ks: &[Obj]) -> LArray<Obj> {
    let mut t = t;
    for k in ks {
        let m = t.ctor().unwrap().field(1);
        match tmap::get_entry(&part_cmp, m, k) {
            None => return LArray::new(),
            Some((_, c)) => t = c,
        }
    }
    fn go(t: &Obj, out: &mut Vec<Obj>) {
        let c = t.ctor().unwrap();
        if let Some(vc) = c.field(0).ctor() {
            out.push(vc.field(0).clone());
        }
        tmap::foldl(c.field(1), (), |(), _, child| go(child, out));
    }
    let mut out = Vec::new();
    go(t, &mut out);
    LArray::from_vec(out)
}
/// `NameTrie.matchingToArray t k`.
#[lean_obj::lean_export("Lean.NameTrie.matchingToArray", erased = [0], boxed, red_arg(x1, x2 borrowed), red_arg_boxed)]
pub fn matching_to_array(t: Obj, k: &Name) -> LArray<Obj> {
    collect(&t, &to_key(k))
}
/// `NameTrie.toArray t`.
#[lean_obj::lean_export("Lean.NameTrie.toArray", erased = [0], red_arg(x1))]
pub fn to_array(t: Obj) -> LArray<Obj> {
    collect(&t, &[])
}

// ----- NamePart's instance objects (Lean/Data/NameTrie.lean: `deriving BEq, Inhabited` and the
// hand-written `ToString`). The module's other ports made these aliases of the compiled
// originals; the all-Rust link has none, so they are globals here (spec 016: built from
// exported functions). -----

lean_obj::import! {
    pap fn name_part_beq_pap() -> lean_obj::closure::Closure = "l_Lean_instBEqNamePart_beq___boxed" / 2;
    pap fn name_part_to_string_pap() -> lean_obj::closure::Closure = "l_Lean_instToStringNamePart___lam__0___boxed" / 1;
}

/// `instBEqNamePart`: the one-field class's object is the native closure of the derived `beq`.
pub fn inst_beq_name_part() -> lean_obj::Obj {
    lean_obj::Value::into_obj(name_part_beq_pap())
}

/// `instInhabitedNamePart.default` (derived): `NamePart.str ""`.
pub fn inst_inhabited_name_part_default() -> lean_obj::Obj {
    lean_obj::Obj::new_ctor(0, [lean_obj::LString::new("").into_obj()], 0).finish()
}

/// `instInhabitedNamePart`: the one-field class's object is its default.
pub fn inst_inhabited_name_part() -> lean_obj::Obj {
    inst_inhabited_name_part_default()
}

/// `instToStringNamePart`'s `toString` (its `_lam_0`): a string part as is, a numeric one in
/// decimal (`Nat.reprFast`).
#[lean_obj::lean_export("Lean.instToStringNamePart._lam_0", boxed)]
pub fn inst_to_string_name_part_lam_0(p: &lean_obj::Obj) -> lean_obj::Obj {
    let p = p.clone();
    let c = p.ctor().expect("a NamePart");
    if c.tag() == 0 {
        c.field(0).clone()
    } else {
        lean_obj::Value::into_obj(slean_init::core_data::init::data::repr::nat_repr_fast(
            lean_obj::Nat::from_obj(c.field(0).clone()),
        ))
    }
}

/// `instToStringNamePart`: the native closure of its `toString`.
#[lean_obj::lean_export("Lean.instToStringNamePart", module = "Lean.Data.NameTrie")]
pub fn inst_to_string_name_part() -> lean_obj::Obj {
    lean_obj::Value::into_obj(name_part_to_string_pap())
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "name_trie/derived.rs"]
pub mod derived;
