//! Std/Data/HashMap/Basic.lean over Std/Data/DHashMap/Internal/{Defs,Index}.lean,
//! Std/Data/DHashMap/{Raw,RawDef}.lean and Std/Data/DHashMap/Internal/AssocList/Basic.lean
//! (Lean 4, Apache 2.0): `Std.HashMap`'s operations on Lean's own buckets (spec 002 FR29).
//!
//! A `HashMap`, its `DHashMap` and its `Raw` are one object (trivial structures): the size and
//! the array of buckets, each an `AssocList`. Every operation here keeps Lean's bucket layout and
//! orders exactly (the index `scrambleHash hash &&& (buckets - 1)`, a bucket's newest entry
//! first, `expand`'s reinsertion order, `AssocList.filter`'s reversal), so maps built on either
//! side iterate the same way.

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{
    ApplicativeApi, BEq, BEqApi, BindApi, Hashable, HashableApi, Inhabited, Monad, MonadApi,
    PureApi,
};
use lean_types::lean_std::data::d_hash_map::internal::assoc_list::basic::{
    AssocList, AssocListApi, AssocListView,
};
use lean_types::lean_std::data::d_hash_map::raw_def::{Raw, RawApi};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::prelude::*;
use lean_types::{Boxed, BoxedApi, List, ListApi, Prod, ProdApi};

type LOption<T> = lean_types::Option<T>;
type Al = AssocList<Obj, Obj>;
type R = Raw<Obj, Obj>;

/// A map's `BEq` and `Hashable` instances.
pub(crate) struct Inst<'a> {
    pub beq: &'a BEq<Obj>,
    pub hash: &'a Hashable<Obj>,
}

/// `k == a` through the instance.
pub(crate) fn key_eq(beq: &BEq<Obj>, k: &Obj, a: &Obj) -> bool {
    Closure::cast_ref(beq.beq())
        .apply2(k.clone(), a.clone())
        .unbox()
        == Some(1)
}

impl Inst<'_> {
    fn eq(&self, k: &Obj, a: &Obj) -> bool {
        key_eq(self.beq, k, a)
    }

    fn hash(&self, a: &Obj) -> u64 {
        Boxed::<u64>::from_obj(Closure::cast_ref(self.hash.hash()).apply1(a.clone())).get()
    }
}

/// `Std.DHashMap.Internal.scrambleHash`.
fn scramble_hash(hash: u64) -> u64 {
    let fold = hash ^ (hash >> 32);
    fold ^ (fold >> 16)
}

/// `mkIdx sz hash`: the bucket of `hash` among `sz` (a power of two).
fn mk_idx(sz: usize, hash: u64) -> usize {
    (scramble_hash(hash) as usize) & sz.wrapping_sub(1)
}

/// The entries of a bucket, newest first.
fn entries(l: &Al) -> Vec<(Obj, Obj)> {
    let mut out = Vec::new();
    let mut l = l;
    while let AssocListView::Cons { key, value, tail } = l.view() {
        out.push((key.clone(), value.clone()));
        l = tail;
    }
    out
}

/// A bucket of `entries`, the first one at its head.
fn of_entries(entries: impl DoubleEndedIterator<Item = (Obj, Obj)>) -> Al {
    entries
        .rev()
        .fold(Al::nil(), |tail, (k, v)| Al::cons(k, v, tail))
}

/// `AssocList.contains a l`.
pub(crate) fn al_contains(beq: &BEq<Obj>, a: &Obj, l: &Al) -> bool {
    let mut l = l;
    while let AssocListView::Cons { key, tail, .. } = l.view() {
        if key_eq(beq, key, a) {
            return true;
        }
        l = tail;
    }
    false
}

/// `AssocList.replace a b l`: the first entry whose key equals `a` becomes `(a, b)`.
fn al_replace(inst: &Inst, a: Obj, b: Obj, l: &Al) -> Al {
    let es = entries(l);
    match es.iter().position(|(k, _)| inst.eq(k, &a)) {
        None => l.clone(),
        Some(i) => {
            let mut rest = l;
            for _ in 0..=i {
                if let AssocListView::Cons { tail, .. } = rest.view() {
                    rest = tail;
                }
            }
            es[..i]
                .iter()
                .rev()
                .fold(Al::cons(a, b, rest.clone()), |tail, (k, v)| {
                    Al::cons(k.clone(), v.clone(), tail)
                })
        }
    }
}

/// `AssocList.get? a l` (`AssocList.getKey?` with `key`).
pub(crate) fn al_find(beq: &BEq<Obj>, a: &Obj, l: &Al) -> Option<(Obj, Obj)> {
    let mut l = l;
    while let AssocListView::Cons { key, value, tail } = l.view() {
        if key_eq(beq, key, a) {
            return Some((key.clone(), value.clone()));
        }
        l = tail;
    }
    None
}

/// `AssocList.filter f l`: the kept entries, reversed (Lean's accumulator).
fn al_filter(l: &Al, mut keep: impl FnMut(&Obj, &Obj) -> bool) -> (Al, usize) {
    let mut acc = Al::nil();
    let mut n = 0;
    let mut l = l;
    while let AssocListView::Cons { key, value, tail } = l.view() {
        if keep(key, value) {
            acc = Al::cons(key.clone(), value.clone(), acc);
            n += 1;
        }
        l = tail;
    }
    (acc, n)
}

/// `Nat.nextPowerOfTwo n`: the least power of two at least `n` (1 for 0).
fn next_power_of_two(n: usize) -> usize {
    let mut p = 1usize;
    while p < n {
        p = p.saturating_mul(2);
    }
    p
}

fn size_of(m: &R) -> usize {
    m.size().to_small().unwrap_or(usize::MAX)
}

/// `Raw₀.emptyWithCapacity capacity`.
pub(crate) fn empty_with_capacity(capacity: &Nat) -> R {
    let cap = capacity.to_small().unwrap_or(usize::MAX / 4);
    let nb = next_power_of_two(cap.saturating_mul(4) / 3);
    R::mk(Nat::small(0), LArray::from_vec(vec![Al::nil(); nb]))
}

/// `expandIfNecessary`: twice the buckets once the size passes three quarters of them, each old
/// bucket's entries reinserted head first (`expand`, `reinsertAux`).
fn expand_if_necessary(inst: &Inst, size: usize, buckets: LArray<Al>) -> R {
    let nb = buckets.len();
    if size.saturating_mul(4) / 3 <= nb {
        return R::mk(Nat::small(size), buckets);
    }
    let mut target = vec![Al::nil(); nb * 2];
    for bucket in buckets.iter() {
        for (k, v) in entries(bucket) {
            let i = mk_idx(target.len(), inst.hash(&k));
            let tail = std::mem::replace(&mut target[i], Al::nil());
            target[i] = Al::cons(k, v, tail);
        }
    }
    R::mk(Nat::small(size), LArray::from_vec(target))
}

/// `Raw₀.insert m a b`.
pub(crate) fn insert(inst: &Inst, m: R, a: Obj, b: Obj) -> R {
    let size = size_of(&m);
    let buckets = m.buckets().clone();
    let i = mk_idx(buckets.len(), inst.hash(&a));
    let bkt = buckets.as_slice()[i].clone();
    if al_contains(inst.beq, &a, &bkt) {
        let bkt = al_replace(inst, a, b, &bkt);
        R::mk(Nat::small(size), buckets.set(i, bkt))
    } else {
        let buckets = buckets.set(i, Al::cons(a, b, bkt));
        expand_if_necessary(inst, size + 1, buckets)
    }
}

/// `Raw₀.insertIfNew m a b`: `m` itself when it has `a`.
pub(crate) fn insert_if_new(inst: &Inst, m: R, a: Obj, b: Obj) -> R {
    let buckets = m.buckets().clone();
    let i = mk_idx(buckets.len(), inst.hash(&a));
    let bkt = buckets.as_slice()[i].clone();
    if al_contains(inst.beq, &a, &bkt) {
        return m;
    }
    let size = size_of(&m);
    let buckets = buckets.set(i, Al::cons(a, b, bkt));
    expand_if_necessary(inst, size + 1, buckets)
}

/// The entry of `a`: `Raw₀.Const.get?` (its value) and `Raw₀.getKey?` (its key).
pub(crate) fn find(inst: &Inst, m: &R, a: &Obj) -> Option<(Obj, Obj)> {
    let buckets = m.buckets();
    let i = mk_idx(buckets.len(), inst.hash(a));
    al_find(inst.beq, a, &buckets.as_slice()[i])
}

/// `Raw₀.contains m a`.
pub(crate) fn contains(inst: &Inst, m: &R, a: &Obj) -> bool {
    let buckets = m.buckets();
    let i = mk_idx(buckets.len(), inst.hash(a));
    al_contains(inst.beq, a, &buckets.as_slice()[i])
}

/// `Raw₀.filter f m`: each bucket filtered (and reversed), the size recomputed.
pub(crate) fn filter(m: &R, mut keep: impl FnMut(&Obj, &Obj) -> bool) -> R {
    let mut size = 0;
    let buckets: Vec<Al> = m
        .buckets()
        .iter()
        .map(|b| {
            let (b, n) = al_filter(b, &mut keep);
            size += n;
            b
        })
        .collect();
    R::mk(Nat::small(size), LArray::from_vec(buckets))
}

/// The entries in `fold`'s order: bucket by bucket, each newest first (`toList` and `keys` build
/// the same order with `foldRev`).
pub(crate) fn fold_entries(m: &R) -> Vec<(Obj, Obj)> {
    m.buckets().iter().flat_map(entries).collect()
}

/// `Raw₀.Const.alter m a f` with `f` over Rust options.
fn alter(inst: &Inst, m: R, a: Obj, f: impl FnOnce(Option<Obj>) -> Option<Obj>) -> R {
    let size = size_of(&m);
    let buckets = m.buckets().clone();
    let i = mk_idx(buckets.len(), inst.hash(&a));
    let bkt = buckets.as_slice()[i].clone();
    if al_contains(inst.beq, &a, &bkt) {
        // `AssocList.Const.alter`: the first entry whose key equals `a`
        let es = entries(&bkt);
        let j = es
            .iter()
            .position(|(k, _)| inst.eq(k, &a))
            .expect("the bucket has the key");
        let replaced = f(Some(es[j].1.clone()));
        let removed = replaced.is_none();
        let mut new: Vec<(Obj, Obj)> = es[..j].to_vec();
        if let Some(v) = replaced {
            new.push((a, v));
        }
        new.extend(es[j + 1..].iter().cloned());
        let bkt = of_entries(new.into_iter());
        let size = if removed { size - 1 } else { size };
        R::mk(Nat::small(size), buckets.set(i, bkt))
    } else {
        match f(None) {
            None => R::mk(Nat::small(size), buckets),
            Some(b) => {
                let buckets = buckets.set(i, Al::cons(a, b, bkt));
                expand_if_necessary(inst, size + 1, buckets)
            }
        }
    }
}

fn raw(m: HashMap<Obj, Obj>) -> R {
    R::from_obj(m.into_obj())
}

fn raw_ref(m: &HashMap<Obj, Obj>) -> &R {
    R::cast_ref(m.as_obj())
}

fn map(r: R) -> HashMap<Obj, Obj> {
    HashMap::from_obj(r.into_obj())
}

// ----- Std.HashMap -----

/// `Std.HashMap.emptyWithCapacity capacity`.
#[lean_obj::lean_export("Std.HashMap.emptyWithCapacity", erased = [0, 1], boxed, red_arg(x4 borrowed), red_arg_boxed)]
pub fn hash_map_empty_with_capacity(
    _beq: &BEq<Obj>,
    _hash: &Hashable<Obj>,
    capacity: &Nat,
) -> HashMap<Obj, Obj> {
    map(empty_with_capacity(capacity))
}

/// `Std.HashMap.insert m a b`.
#[lean_obj::lean_export("Std.HashMap.insert", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
pub fn hash_map_insert(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    m: HashMap<Obj, Obj>,
    a: Obj,
    b: Obj,
) -> HashMap<Obj, Obj> {
    let inst = Inst {
        beq: &beq,
        hash: &hash,
    };
    map(insert(&inst, raw(m), a, b))
}

/// `Std.HashMap.get? m a`.
#[lean_obj::lean_export("Std.HashMap.get?", erased = [0, 1], boxed, red_arg(x2, x3, x4 borrowed, x5), red_arg_boxed)]
pub fn hash_map_get_q(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    m: &HashMap<Obj, Obj>,
    a: Obj,
) -> LOption<Obj> {
    let inst = Inst {
        beq: &beq,
        hash: &hash,
    };
    LOption::from_option(find(&inst, raw_ref(m), &a).map(|(_, v)| v))
}

/// `Std.HashMap.get! m a`: the value, else the panic of `AssocList.get!` and the default.
#[lean_obj::lean_export("Std.HashMap.get!", erased = [0, 1], boxed, red_arg(x2, x3, x4 borrowed, x5 borrowed, x6), red_arg_boxed)]
pub fn hash_map_get_bang(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    default: &Inhabited<Obj>,
    m: &HashMap<Obj, Obj>,
    a: Obj,
) -> Obj {
    let inst = Inst {
        beq: &beq,
        hash: &hash,
    };
    match find(&inst, raw_ref(m), &a) {
        Some((_, v)) => v,
        None => lean_obj::lean_h::panic_fn_borrowed(
            default.as_obj(),
            LString::new(
                "PANIC at Std.DHashMap.Internal.AssocList.get! \
                 Std.Data.DHashMap.Internal.AssocList.Basic:163:11: key is not present in hash \
                 table",
            ),
        ),
    }
}

/// `Std.HashMap.size m`.
#[lean_obj::lean_export("Std.HashMap.size", erased = [0, 1], boxed, red_arg(x4 borrowed), red_arg_boxed)]
pub fn hash_map_size(_beq: &BEq<Obj>, _hash: &Hashable<Obj>, m: &HashMap<Obj, Obj>) -> Nat {
    raw_ref(m).size().clone()
}

/// `Std.HashMap.isEmpty m`.
#[lean_obj::lean_export("Std.HashMap.isEmpty", erased = [0, 1], boxed, red_arg(x4 borrowed), red_arg_boxed)]
pub fn hash_map_is_empty(_beq: &BEq<Obj>, _hash: &Hashable<Obj>, m: &HashMap<Obj, Obj>) -> bool {
    raw_ref(m).size().is_zero()
}

/// `Std.HashMap.toList m`: the entries in `fold`'s order.
#[lean_obj::lean_export("Std.HashMap.toList", erased = [0, 1], boxed, red_arg(x4))]
pub fn hash_map_to_list(
    _beq: &BEq<Obj>,
    _hash: &Hashable<Obj>,
    m: HashMap<Obj, Obj>,
) -> List<Prod<Obj, Obj>> {
    List::from_vec(
        fold_entries(raw_ref(&m))
            .into_iter()
            .map(|(k, v)| Prod::new(k, v))
            .collect(),
    )
}

/// `Std.HashMap.keys m`.
#[lean_obj::lean_export("Std.HashMap.keys", erased = [0, 1], boxed, red_arg(x4))]
pub fn hash_map_keys(_beq: &BEq<Obj>, _hash: &Hashable<Obj>, m: HashMap<Obj, Obj>) -> List<Obj> {
    List::from_vec(
        fold_entries(raw_ref(&m))
            .into_iter()
            .map(|(k, _)| k)
            .collect(),
    )
}

/// `Std.HashMap.toArray m`.
#[lean_obj::lean_export("Std.HashMap.toArray", erased = [0, 1], boxed, red_arg(x4))]
pub fn hash_map_to_array(
    _beq: &BEq<Obj>,
    _hash: &Hashable<Obj>,
    m: HashMap<Obj, Obj>,
) -> LArray<Prod<Obj, Obj>> {
    LArray::from_vec(
        fold_entries(raw_ref(&m))
            .into_iter()
            .map(|(k, v)| Prod::new(k, v))
            .collect(),
    )
}

/// `Std.HashMap.filter f m`: the entries `f k v` keeps.
#[lean_obj::lean_export("Std.HashMap.filter", erased = [0, 1], boxed, red_arg(x4, x5))]
pub fn hash_map_filter(
    _beq: &BEq<Obj>,
    _hash: &Hashable<Obj>,
    f: Obj,
    m: HashMap<Obj, Obj>,
) -> HashMap<Obj, Obj> {
    let f = Closure::cast_ref(&f);
    map(filter(raw_ref(&m), |k, v| {
        f.apply2(k.clone(), v.clone()).unbox() == Some(1)
    }))
}

/// `Std.HashMap.ofList l`: the pairs of `l` inserted in order into an empty map.
#[lean_obj::lean_export("Std.HashMap.ofList", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn hash_map_of_list(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    l: List<Prod<Obj, Obj>>,
) -> HashMap<Obj, Obj> {
    let inst = Inst {
        beq: &beq,
        hash: &hash,
    };
    let mut m = empty_with_capacity(&Nat::small(8));
    for p in l.iter() {
        m = insert(&inst, m, p.fst().clone(), p.snd().clone());
    }
    map(m)
}

/// `Array.groupByKey key xs`: the elements of `xs` grouped by `key`, in order (`alter`).
#[lean_obj::lean_export("Array.groupByKey", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn array_group_by_key(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    key: Obj,
    xs: LArray<Obj>,
) -> HashMap<Obj, LArray<Obj>> {
    let inst = Inst {
        beq: &beq,
        hash: &hash,
    };
    let key = Closure::cast_ref(&key);
    let mut m = empty_with_capacity(&Nat::small(8));
    for x in xs.iter() {
        let k = key.apply1(x.clone());
        m = alter(&inst, m, k, |g| {
            let g = g.map_or_else(LArray::<Obj>::new, LArray::<Obj>::from_obj);
            Some(g.push(x.clone()).into_obj())
        });
    }
    HashMap::from_obj(m.into_obj())
}

/// `forM`'s step `i`: `f k v` for the `i`th entry (a pair of `entries`), bound to the rest.
fn for_m_from(inst: Obj, f: Obj, entries: Obj, i: usize) -> Obj {
    let m = Monad::<Obj>::cast_ref(&inst);
    let es = LArray::<Obj>::cast_ref(&entries);
    if i >= es.len() {
        let pure = m.to_applicative().to_pure().pure();
        return Closure::cast_ref(pure).apply2(Obj::boxed(0), Obj::boxed(0));
    }
    let p = Prod::<Obj, Obj>::cast_ref(&es.as_slice()[i]);
    let x = Closure::cast_ref(&f).apply2(p.fst().clone(), p.snd().clone());
    let bind = m.to_bind().bind().clone();
    let caps = vec![
        inst.clone(),
        f,
        entries.clone(),
        Nat::small(i + 1).into_obj(),
    ];
    let next = Closure::from_fn_with(caps, 1, |c, _| {
        let i = Nat::cast_ref(&c[3]).to_small().unwrap_or(usize::MAX);
        for_m_from(c[0].clone(), c[1].clone(), c[2].clone(), i)
    });
    Closure::cast_ref(&bind).apply4(Obj::boxed(0), Obj::boxed(0), x, next.into_obj())
}

/// `Std.HashMap.forM f m`: `f k v` for each entry in `fold`'s order, through the instance's
/// `bind`.
#[lean_obj::lean_export("Std.HashMap.forM", erased = [0, 1, 4], boxed, red_arg(x5, x6, x7))]
pub fn hash_map_for_m(
    _beq: &BEq<Obj>,
    _hash: &Hashable<Obj>,
    inst: Monad<Obj>,
    f: Obj,
    m: HashMap<Obj, Obj>,
) -> Obj {
    let entries: Vec<Obj> = fold_entries(raw_ref(&m))
        .into_iter()
        .map(|(k, v)| Prod::new(k, v).into_obj())
        .collect();
    for_m_from(inst.into_obj(), f, LArray::from_vec(entries).into_obj(), 0)
}

/// `Std.HashMap.toArray`'s step (`_redArg._lam_0 acc k v`, untyped): `acc.push (k, v)`.
#[lean_obj::lean_export("Std.HashMap.toArray._redArg._lam_0")]
pub fn hash_map_to_array_lam_0(acc: Obj, k: Obj, v: Obj) -> Obj {
    LArray::<Obj>::from_obj(acc)
        .push(Prod::<Obj, Obj>::new(k, v).into_obj())
        .into_obj()
}

/// `Std.HashMap.toArray`'s bucket fold (`_redArg._lam_1 inst f init bucket`, untyped):
/// `AssocList.foldlM`.
#[lean_obj::lean_export("Std.HashMap.toArray._redArg._lam_1")]
pub fn hash_map_to_array_lam_1(inst: Obj, f: Obj, init: Obj, bucket: Obj) -> Obj {
    crate::core_data::lean_std::data::d_hash_map::internal::assoc_list::basic::assoc_list_foldl_m(
        lean_types::init::prelude::Monad::from_obj(inst),
        f,
        init,
        Al::from_obj(bucket),
    )
}

/// `hash k` through the instance.
pub(crate) fn hash_with(hash: &Hashable<Obj>, k: &Obj) -> u64 {
    Boxed::<u64>::from_obj(Closure::cast_ref(hash.hash()).apply1(k.clone())).get()
}

/// `Raw₀.expand.go hash i source target` (private, ported at d_hash_map::internal::defs): `source[i:]`'s entries reinserted into
/// `target`, each bucket's head first (`reinsertAux`).
pub(crate) fn raw0_expand_go(
    hash: Hashable<Obj>,
    i: Nat,
    source: LArray<Al>,
    target: LArray<Al>,
) -> LArray<Al> {
    let start = i.to_u64().map_or(usize::MAX, |i| i as usize);
    let mut target = target.as_slice().to_vec();
    for bucket in source.iter().skip(start) {
        for (k, v) in entries(bucket) {
            let j = mk_idx(target.len(), hash_with(&hash, &k));
            let tail = std::mem::replace(&mut target[j], Al::nil());
            target[j] = Al::cons(k, v, tail);
        }
    }
    LArray::from_vec(target)
}

/// `AssocList.length l`.
pub(crate) fn assoc_list_length(l: &Al) -> Nat {
    Nat::small(entries(l).len())
}

/// `AssocList.filter.go f acc l` (private): `l`'s entries `f` keeps, consed onto `acc` (so in
/// reverse order).
pub(crate) fn assoc_list_filter_go(f: Obj, acc: Al, l: Al) -> Al {
    let f = Closure::cast_ref(&f);
    entries(&l).into_iter().fold(acc, |acc, (k, v)| {
        if f.apply2(k.clone(), v.clone()).unbox() == Some(1) {
            Al::cons(k, v, acc)
        } else {
            acc
        }
    })
}

/// `Raw₀.filter`'s bucket step (`_redArg._lam_0 f bucket`, untyped): `AssocList.filter f`.
pub(crate) fn raw0_filter_lam_0(f: Obj, bucket: Obj) -> Obj {
    assoc_list_filter_go(f, Al::nil(), Al::from_obj(bucket)).into_obj()
}

/// `computeSize`'s step (`_redArg._lam_0 d b`, untyped): `d + b.length`.
pub(crate) fn compute_size_lam_0(d: &Obj, b: &Obj) -> Obj {
    let d = Nat::cast_ref(d);
    d.add(&assoc_list_length(Al::cast_ref(b))).into_obj()
}
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.HashMap.term_~m_", module = "Std.Data.HashMap.Basic")] pub c_l_std_hashmap_term_x7em "Std.HashMap.term_~m_" = {
        let x_1 = c_l_std_hashmap_term_x7em_00_closed_12();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_hashmap_term_x7em_00_closed_0 "Std.HashMap.term_~m_._closed_0" = {
        let x_1 = s("Std");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_hashmap_term_x7em_00_closed_1 "Std.HashMap.term_~m_._closed_1" = {
        let x_1 = s("HashMap");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_hashmap_term_x7em_00_closed_10 "Std.HashMap.term_~m_._closed_10" = {
        let x_1 = boxed(51);
        let x_2 = c_l_std_hashmap_term_x7em_00_closed_9();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_hashmap_term_x7em_00_closed_11 "Std.HashMap.term_~m_._closed_11" = {
        let x_1 = c_l_std_hashmap_term_x7em_00_closed_10();
        let x_2 = c_l_std_hashmap_term_x7em_00_closed_7();
        let x_3 = c_l_std_hashmap_term_x7em_00_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_hashmap_term_x7em_00_closed_12 "Std.HashMap.term_~m_._closed_12" = {
        let x_1 = c_l_std_hashmap_term_x7em_00_closed_11();
        let x_2 = boxed(50);
        let x_3 = c_l_std_hashmap_term_x7em_00_closed_3();
        let x_4 = ctor(4, [x_3.clone(), x_2.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_hashmap_term_x7em_00_closed_2 "Std.HashMap.term_~m_._closed_2" = {
        let x_1 = s("term_~m_");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_hashmap_term_x7em_00_closed_3 "Std.HashMap.term_~m_._closed_3" = {
        let x_1 = c_l_std_hashmap_term_x7em_00_closed_2();
        let x_2 = c_l_std_hashmap_term_x7em_00_closed_1();
        let x_3 = c_l_std_hashmap_term_x7em_00_closed_0();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_hashmap_term_x7em_00_closed_4 "Std.HashMap.term_~m_._closed_4" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_hashmap_term_x7em_00_closed_5 "Std.HashMap.term_~m_._closed_5" = {
        let x_1 = c_l_std_hashmap_term_x7em_00_closed_4();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_hashmap_term_x7em_00_closed_6 "Std.HashMap.term_~m_._closed_6" = {
        let x_1 = s(" ~m ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_hashmap_term_x7em_00_closed_7 "Std.HashMap.term_~m_._closed_7" = {
        let x_1 = c_l_std_hashmap_term_x7em_00_closed_6();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_hashmap_term_x7em_00_closed_8 "Std.HashMap.term_~m_._closed_8" = {
        let x_1 = s("term");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_hashmap_term_x7em_00_closed_9 "Std.HashMap.term_~m_._closed_9" = {
        let x_1 = c_l_std_hashmap_term_x7em_00_closed_8();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
}
