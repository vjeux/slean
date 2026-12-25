//! Lean/Data/AssocList.lean: `nil` is the scalar 0, `cons key value tail` constructor 1.

use crate::data::monad::Dict;
use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::prelude::{BEq, Monad};
use lean_types::lean::data::assoc_list::AssocList;
use lean_types::prelude::*;
use lean_types::{List, Prod};

type LOption<T> = lean_types::Option<T>;
type AList = AssocList<Obj, Obj>;

fn nil() -> Obj {
    Obj::boxed(0)
}

fn cons(k: Obj, v: Obj, t: Obj) -> Obj {
    Obj::new_ctor(1, [k, v, t], 0).finish()
}

/// A cell's key, value and tail, borrowed.
fn cell(l: &Obj) -> Option<(&Obj, &Obj, &Obj)> {
    let c = l.ctor()?;
    Some((c.field(0), c.field(1), c.field(2)))
}

/// The pairs, in order.
fn pairs(l: &Obj) -> Vec<(Obj, Obj)> {
    let mut v = Vec::new();
    let mut l = l;
    while let Some((k, x, t)) = cell(l) {
        v.push((k.clone(), x.clone()));
        l = t;
    }
    v
}

fn rebuild(ps: Vec<(Obj, Obj)>, tail: Obj) -> Obj {
    ps.into_iter().rev().fold(tail, |t, (k, v)| cons(k, v, t))
}

fn beq_fn(beq: &BEq<Obj>) -> impl Fn(&Obj, &Obj) -> bool + '_ {
    move |a, b| {
        Closure::cast_ref(beq.as_obj())
            .apply2(a.clone(), b.clone())
            .unbox()
            == Some(1)
    }
}

/// `empty`.
#[lean_obj::lean_export("Lean.AssocList.empty", erased = [0, 1], red_arg(void), red_arg_boxed)]
pub fn empty() -> AList {
    AList::from_obj(nil())
}
/// `insertNew m k v`.
#[lean_obj::lean_export("Lean.AssocList.insertNew", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn insert_new(m: AList, k: Obj, v: Obj) -> AList {
    AList::from_obj(cons(k, v, m.into_obj()))
}
/// `isEmpty l`.
#[lean_obj::lean_export("Lean.AssocList.isEmpty", erased = [0, 1], boxed, red_arg(x2 borrowed), red_arg_boxed)]
pub fn is_empty(l: &AList) -> bool {
    l.as_obj().unbox().is_some()
}
/// `foldl f init as`.
#[lean_obj::lean_export("Lean.AssocList.foldl", erased = [0, 1, 2], red_arg(x3, x4, x5))]
pub fn foldl(f: Obj, init: Obj, as_: AList) -> Obj {
    let f = Closure::from_obj(f);
    pairs(as_.as_obj())
        .into_iter()
        .fold(init, |d, (k, v)| f.apply3(d, k, v))
}
/// `foldlM f init as`.
#[lean_obj::lean_export("Lean.AssocList.foldlM", erased = [0, 1, 2, 3], red_arg(x4, x5, x6, x7))]
pub fn foldl_m(inst: Monad<Obj>, f: Obj, init: Obj, as_: AList) -> Obj {
    let items = crate::data::monad::pair_items(pairs(as_.as_obj()));
    Dict::new(&inst).fold_with(items, 0, init, vec![f], crate::data::monad::step_kv)
}
/// `forM f as`.
#[lean_obj::lean_export("Lean.AssocList.forM", erased = [0, 1, 2], red_arg(x3, x4, x5))]
pub fn for_m(inst: Monad<Obj>, f: Obj, as_: AList) -> Obj {
    let items = crate::data::monad::pair_items(pairs(as_.as_obj()));
    Dict::new(&inst).fold_with(
        items,
        0,
        Obj::boxed(0),
        vec![f],
        crate::data::monad::step_kv_unit,
    )
}
/// `toList as`.
#[lean_obj::lean_export("Lean.AssocList.toList", erased = [0, 1], boxed, red_arg(x2 borrowed), red_arg_boxed)]
pub fn to_list(as_: &AList) -> List<Prod<Obj, Obj>> {
    List::from_vec(
        pairs(as_.as_obj())
            .into_iter()
            .map(|(k, v)| Prod::new(k, v))
            .collect(),
    )
}
/// `mapKey f l`.
#[lean_obj::lean_export("Lean.AssocList.mapKey", erased = [0, 1, 2], red_arg(x3, x4))]
pub fn map_key(f: Obj, l: AList) -> AList {
    let f = Closure::from_obj(f);
    let ps = pairs(l.as_obj())
        .into_iter()
        .map(|(k, v)| (f.apply1(k), v))
        .collect();
    AList::from_obj(rebuild(ps, nil()))
}
/// `mapVal f l`.
#[lean_obj::lean_export("Lean.AssocList.mapVal", erased = [0, 1, 2], red_arg(x3, x4))]
pub fn map_val(f: Obj, l: AList) -> AList {
    let f = Closure::from_obj(f);
    let ps = pairs(l.as_obj())
        .into_iter()
        .map(|(k, v)| (k, f.apply1(v)))
        .collect();
    AList::from_obj(rebuild(ps, nil()))
}
/// The first cell whose key `k` has `k == a`.
fn position(beq: &BEq<Obj>, a: &Obj, l: &Obj) -> Option<usize> {
    let eq = beq_fn(beq);
    pairs(l).iter().position(|(k, _)| eq(k, a))
}
/// `findEntry? a l`.
#[lean_obj::lean_export("Lean.AssocList.findEntry?", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn find_entry_q(beq: BEq<Obj>, a: Obj, l: AList) -> LOption<Prod<Obj, Obj>> {
    let ps = pairs(l.as_obj());
    LOption::from_option(position(&beq, &a, l.as_obj()).map(|i| {
        let (k, v) = ps[i].clone();
        Prod::new(k, v)
    }))
}
/// `find? a l`.
#[lean_obj::lean_export("Lean.AssocList.find?", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn find_q(beq: BEq<Obj>, a: Obj, l: AList) -> LOption<Obj> {
    let ps = pairs(l.as_obj());
    LOption::from_option(position(&beq, &a, l.as_obj()).map(|i| ps[i].1.clone()))
}
/// `contains a l`.
#[lean_obj::lean_export("Lean.AssocList.contains", erased = [0, 1], boxed, red_arg(x2, x3, x4), red_arg_boxed)]
pub fn contains(beq: BEq<Obj>, a: Obj, l: AList) -> bool {
    position(&beq, &a, l.as_obj()).is_some()
}
/// `replace a b l`: the first cell of `a` gets the key `a` and the value `b`.
#[lean_obj::lean_export("Lean.AssocList.replace", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn replace(beq: BEq<Obj>, a: Obj, b: Obj, l: AList) -> AList {
    let mut ps = pairs(l.as_obj());
    match position(&beq, &a, l.as_obj()) {
        Some(i) => {
            ps[i] = (a, b);
            AList::from_obj(rebuild(ps, nil()))
        }
        None => l,
    }
}
/// `insert m k v`: `replace` when `k` is present, else `insertNew`.
#[lean_obj::lean_export("Lean.AssocList.insert", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn insert(beq: BEq<Obj>, m: AList, k: Obj, v: Obj) -> AList {
    if position(&beq, &k, m.as_obj()).is_some() {
        replace(beq, k, v, m)
    } else {
        insert_new(m, k, v)
    }
}
/// `find? k l` of a list whose keys are numbers, and how many cells stand before it.
fn find_number_at<'a>(l: &'a Obj, k: &Nat) -> Option<(usize, &'a Obj)> {
    let mut l = l;
    let mut n = 0;
    while let Some(c) = l.ctor_of(1, 3, 0) {
        let k2 = c.field(0);
        // (two small numbers are equal if their words are)
        if k2.ptr_eq(k.as_obj()) || (!k2.is_scalar() && Nat::cast_ref(k2) == k) {
            return Some((n, c.field(1)));
        }
        l = c.field(2);
        n += 1;
    }
    None
}
/// `find? k l` of a list whose keys are numbers.
pub(crate) fn find_number<'a, V: Value>(l: &'a AssocList<Nat, V>, k: &Nat) -> Option<&'a V> {
    find_number_at(l.as_obj(), k).map(|(_, v)| V::cast_ref(v))
}
/// `insert l k v` of a list whose keys are numbers: the first cell of `k` changed where it is, or a new one in front.
pub(crate) fn insert_number<V: Value>(l: AssocList<Nat, V>, k: Nat, v: V) -> AssocList<Nat, V> {
    let mut l = l.into_obj();
    let Some((before, _)) = find_number_at(&l, &k) else {
        return AssocList::from_obj(cons(k.into_obj(), v.into_obj(), l));
    };
    let mut at = &mut l;
    for _ in 0..before {
        at = at.make_mut().expect("a cons cell").field_mut(2);
    }
    let mut c = at.make_mut().expect("a cons cell");
    c.set(0, k.into_obj());
    c.set(1, v.into_obj());
    AssocList::from_obj(l)
}
/// The entries of a list whose keys are numbers, in order.
pub(crate) fn number_entries<V: Value>(l: &AssocList<Nat, V>) -> Vec<(Nat, V)> {
    let own = |(k, v)| (Nat::from_obj(k), V::from_obj(v));
    pairs(l.as_obj()).into_iter().map(own).collect()
}
/// `erase a l`: without the first cell of `a`.
#[lean_obj::lean_export("Lean.AssocList.erase", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn erase(beq: BEq<Obj>, a: Obj, l: AList) -> AList {
    let mut ps = pairs(l.as_obj());
    match position(&beq, &a, l.as_obj()) {
        Some(i) => {
            ps.remove(i);
            AList::from_obj(rebuild(ps, nil()))
        }
        None => l,
    }
}
/// `any p l`.
#[lean_obj::lean_export("Lean.AssocList.any", erased = [0, 1], boxed, red_arg(x2, x3), red_arg_boxed)]
pub fn any(p: Obj, l: AList) -> bool {
    let p = Closure::from_obj(p);
    pairs(l.as_obj())
        .into_iter()
        .any(|(k, v)| p.apply2(k, v).unbox() == Some(1))
}
/// `all p l`.
#[lean_obj::lean_export("Lean.AssocList.all", erased = [0, 1], boxed, red_arg(x2, x3), red_arg_boxed)]
pub fn all(p: Obj, l: AList) -> bool {
    let p = Closure::from_obj(p);
    pairs(l.as_obj())
        .into_iter()
        .all(|(k, v)| p.apply2(k, v).unbox() == Some(1))
}
/// `List.toAssocList' es`.
#[lean_obj::lean_export("Lean.List.toAssocList'", erased = [0, 1], boxed, red_arg(x2 borrowed), red_arg_boxed)]
pub fn list_to_assoc_list(es: &List<Prod<Obj, Obj>>) -> AList {
    let ps = es
        .iter()
        .map(|p| (p.fst().clone(), p.snd().clone()))
        .collect();
    AList::from_obj(rebuild(ps, nil()))
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "assoc_list/derived.rs"]
pub mod derived;
