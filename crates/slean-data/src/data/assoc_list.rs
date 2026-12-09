//! Lean/Data/AssocList.lean: `nil` is the scalar 0, `cons key value tail` constructor 1.

use crate::monad::Dict;
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{BEq, Monad};
use lean_types::lean::data::assoc_list::AssocList;
use lean_types::prelude::*;
use lean_types::{List, Prod};
use std::rc::Rc;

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
pub fn empty() -> AList {
    AList::from_obj(nil())
}
/// `insertNew m k v`.
pub fn insert_new(m: AList, k: Obj, v: Obj) -> AList {
    AList::from_obj(cons(k, v, m.into_obj()))
}
/// `isEmpty l`.
pub fn is_empty(l: &AList) -> bool {
    l.as_obj().unbox().is_some()
}
/// `foldl f init as`.
pub fn foldl(f: Obj, init: Obj, as_: AList) -> Obj {
    let f = Closure::from_obj(f);
    pairs(as_.as_obj())
        .into_iter()
        .fold(init, |d, (k, v)| f.apply3(d, k, v))
}
/// `foldlM f init as`.
pub fn foldl_m(inst: Monad<Obj>, f: Obj, init: Obj, as_: AList) -> Obj {
    let f = Closure::from_obj(f);
    let step: Rc<dyn Fn(&Rc<Dict>, Obj, &(Obj, Obj)) -> Obj> =
        Rc::new(move |_, d, (k, v)| f.apply3(d, k.clone(), v.clone()));
    Rc::new(Dict::new(&inst)).fold(Rc::new(pairs(as_.as_obj())), 0, init, step)
}
/// `forM f as`.
pub fn for_m(inst: Monad<Obj>, f: Obj, as_: AList) -> Obj {
    let f = Closure::from_obj(f);
    let step: Rc<dyn Fn(&Rc<Dict>, Obj, &(Obj, Obj)) -> Obj> =
        Rc::new(move |_, _, (k, v)| f.apply2(k.clone(), v.clone()));
    Rc::new(Dict::new(&inst)).fold(Rc::new(pairs(as_.as_obj())), 0, Obj::boxed(0), step)
}
/// `toList as`.
pub fn to_list(as_: &AList) -> List<Prod<Obj, Obj>> {
    List::from_vec(
        pairs(as_.as_obj())
            .into_iter()
            .map(|(k, v)| Prod::new(k, v))
            .collect(),
    )
}
/// `mapKey f l`.
pub fn map_key(f: Obj, l: AList) -> AList {
    let f = Closure::from_obj(f);
    let ps = pairs(l.as_obj())
        .into_iter()
        .map(|(k, v)| (f.apply1(k), v))
        .collect();
    AList::from_obj(rebuild(ps, nil()))
}
/// `mapVal f l`.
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
pub fn find_entry_q(beq: BEq<Obj>, a: Obj, l: AList) -> LOption<Prod<Obj, Obj>> {
    let ps = pairs(l.as_obj());
    LOption::from_option(position(&beq, &a, l.as_obj()).map(|i| {
        let (k, v) = ps[i].clone();
        Prod::new(k, v)
    }))
}
/// `find? a l`.
pub fn find_q(beq: BEq<Obj>, a: Obj, l: AList) -> LOption<Obj> {
    let ps = pairs(l.as_obj());
    LOption::from_option(position(&beq, &a, l.as_obj()).map(|i| ps[i].1.clone()))
}
/// `contains a l`.
pub fn contains(beq: BEq<Obj>, a: Obj, l: AList) -> bool {
    position(&beq, &a, l.as_obj()).is_some()
}
/// `replace a b l`: the first cell of `a` gets the key `a` and the value `b`.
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
pub fn insert(beq: BEq<Obj>, m: AList, k: Obj, v: Obj) -> AList {
    if position(&beq, &k, m.as_obj()).is_some() {
        replace(beq, k, v, m)
    } else {
        insert_new(m, k, v)
    }
}
/// `erase a l`: without the first cell of `a`.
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
pub fn any(p: Obj, l: AList) -> bool {
    let p = Closure::from_obj(p);
    pairs(l.as_obj())
        .into_iter()
        .any(|(k, v)| p.apply2(k, v).unbox() == Some(1))
}
/// `all p l`.
pub fn all(p: Obj, l: AList) -> bool {
    let p = Closure::from_obj(p);
    pairs(l.as_obj())
        .into_iter()
        .all(|(k, v)| p.apply2(k, v).unbox() == Some(1))
}
/// `List.toAssocList' es`.
pub fn list_to_assoc_list(es: &List<Prod<Obj, Obj>>) -> AList {
    let ps = es
        .iter()
        .map(|p| (p.fst().clone(), p.snd().clone()))
        .collect();
    AList::from_obj(rebuild(ps, nil()))
}
