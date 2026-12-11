//! Lean/Data/NameTrie.lean: a `PrefixTree` keyed by a name's parts (`NamePart.str s` is
//! constructor 0, `NamePart.num n` constructor 1), ordered by `NamePart.cmp`.

use super::prefix_tree::{
    Cmp, empty_obj, find_longest_prefix_obj, find_obj, fold_matching_obj, ignore_acc,
};
use lean_containers::tree_map::raw as tmap;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::data::ord::basic::Ordering as LOrdering;
use lean_types::init::prelude::{Monad, Name, NameView};
use lean_types::prelude::*;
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
pub fn to_key_list(n: &Name) -> lean_types::List<Obj> {
    to_key(n)
        .into_iter()
        .rev()
        .fold(lean_types::List::nil(), |acc, p| {
            lean_types::List::cons(p, acc)
        })
}

/// `toKey.loop n parts`: `n`'s parts, from the first, in front of `parts`.
pub fn to_key_loop(
    n: &Name,
    parts: lean_types::List<lean_types::lean::data::name_trie::NamePart>,
) -> lean_types::List<lean_types::lean::data::name_trie::NamePart> {
    to_key(n).into_iter().rev().fold(parts, |acc, p| {
        lean_types::List::cons(lean_obj::Value::from_obj(p), acc)
    })
}

/// `NameTrie.insert t n b`.
pub fn insert(t: Obj, n: &Name, b: Obj) -> Obj {
    let ks = to_key(n);
    let list = lean_types::List::from_vec(ks);
    super::prefix_tree::insert_obj(&cmp(), t, &list, b)
}
/// `NameTrie.empty`.
pub fn empty() -> Obj {
    empty_obj()
}
/// `NameTrie.find? t k`.
pub fn find_q(t: Obj, k: &Name) -> LOption<Obj> {
    LOption::from_obj(find_obj(&cmp(), &t, &to_key(k)))
}
/// `NameTrie.findLongestPrefix? t k`.
pub fn find_longest_prefix_q(t: Obj, k: &Name) -> LOption<Obj> {
    LOption::from_obj(find_longest_prefix_obj(&cmp(), &t, &to_key(k)))
}
/// `NameTrie.foldMatchingM t k init f`.
pub fn fold_matching_m(inst: Monad<Obj>, t: Obj, k: &Name, init: Obj, f: Obj) -> Obj {
    let f = Closure::from_obj(f);
    fold_matching_obj(&inst, &cmp(), &t, &to_key(k), init, &f)
}
/// `NameTrie.foldM t init f`.
pub fn fold_m(inst: Monad<Obj>, t: Obj, init: Obj, f: Obj) -> Obj {
    let f = Closure::from_obj(f);
    fold_matching_obj(&inst, &cmp(), &t, &[], init, &f)
}
/// `NameTrie.forMatchingM t k f`.
pub fn for_matching_m(inst: Monad<Obj>, t: Obj, k: &Name, f: Obj) -> Obj {
    let f = Closure::from_obj(f);
    fold_matching_obj(&inst, &cmp(), &t, &to_key(k), Obj::boxed(0), &ignore_acc(f))
}
/// `NameTrie.forM t f`.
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
pub fn matching_to_array(t: Obj, k: &Name) -> LArray<Obj> {
    collect(&t, &to_key(k))
}
/// `NameTrie.toArray t`.
pub fn to_array(t: Obj) -> LArray<Obj> {
    collect(&t, &[])
}

// ----- NamePart's instance objects (Lean/Data/NameTrie.lean: `deriving BEq, Inhabited` and the
// hand-written `ToString`). The module's other ports made these aliases of the compiled
// originals; the all-Rust link has none, so they are globals here (spec 016 FR16: built from
// exported functions). -----

lean_obj::import! {
    pap fn name_part_beq_pap() -> lean_obj::closure::Closure = "l_Lean_instBEqNamePart_beq___boxed" / 2;
    pap fn name_part_to_string_pap() -> lean_obj::closure::Closure = "l_Lean_instToStringNamePart___lam__0" / 1;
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
pub fn inst_to_string_name_part_lam_0(p: lean_obj::Obj) -> lean_obj::Obj {
    let c = p.ctor().expect("a NamePart");
    if c.tag() == 0 {
        c.field(0).clone()
    } else {
        lean_obj::Value::into_obj(lean_calls::init::data::repr::repr_fast(
            lean_obj::Nat::from_obj(c.field(0).clone()),
        ))
    }
}

/// `instToStringNamePart`: the native closure of its `toString`.
pub fn inst_to_string_name_part() -> lean_obj::Obj {
    lean_obj::Value::into_obj(name_part_to_string_pap())
}
