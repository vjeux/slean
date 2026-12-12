//! Port of Lake's `Lake.Toml.Data.Dict` (`src/lake/Lake/Toml/Data/Dict.lean`): `RBDict`, an
//! insertion-ordered dictionary: an array of key-value pairs and a `Std.TreeMap` from each key to
//! its index, ordered by the dictionary's comparison (a closure, the type's parameter). The
//! instances (`EmptyCollection`, `HAppend`, `Append`, `BEq`, built from these functions), the
//! `@[macro_inline]` inserts and the monad-generic `foldM` are the original's. Lake code is not
//! under a heartbeat budget.
//!
//! An `RBDict` is the structure `items` (an `Array (α × β)`), `indices` (the tree map). Rust
//! callers with a known order (`NameDict`'s `Name.quickCmp`: [`name_order`]) use the `*_by`
//! functions.

#![forbid(unsafe_code)]

use lean_containers::tree_map::TreeMapExt;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::containers::{OptionApi, ProdApi};
use lean_types::init::prelude::Name;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::{Option as LOption, Prod};
use std::cmp::Ordering;

/// The tree map of the indices.
type Indices = TreeMap<Obj, Nat>;

/// A dictionary's order on keys.
pub(crate) type Order<'a> = &'a dyn Fn(&Obj, &Obj) -> Ordering;

/// `Name.quickCmp`, `NameDict`'s order.
pub(crate) fn name_order(a: &Obj, b: &Obj) -> Ordering {
    lean_containers::name::quick_cmp(Name::cast_ref(a), Name::cast_ref(b))
}

/// A dictionary's items and indices.
fn parts(t: &Obj) -> (&LArray<Prod<Obj, Obj>>, &Indices) {
    let c = t.ctor().expect("an RBDict is a structure");
    (LArray::cast_ref(c.field(0)), Indices::cast_ref(c.field(1)))
}

/// A dictionary's items.
pub(crate) fn items(t: &Obj) -> &LArray<Prod<Obj, Obj>> {
    parts(t).0
}

/// `{items, indices}`.
fn mk(items: LArray<Prod<Obj, Obj>>, indices: Indices) -> Obj {
    Obj::new_ctor(0, [items.into_obj(), indices.into_obj()], 0).finish()
}

/// The dictionary's comparison closure, as a Rust order (`Ordering`: 0 `lt`, 1 `eq`, 2 `gt`).
fn order(cmp: &Obj) -> impl Fn(&Obj, &Obj) -> Ordering + '_ {
    move |a, b| {
        let r = Closure::from_obj(cmp.clone()).apply2(a.clone(), b.clone());
        match r.unbox() {
            Some(0) => Ordering::Less,
            Some(1) => Ordering::Equal,
            _ => Ordering::Greater,
        }
    }
}

/// `RBDict.empty`.
pub(crate) fn empty_dict() -> Obj {
    mk(LArray::new(), Indices::empty())
}

/// `Lake.Toml.RBDict.empty`.
pub fn empty(_cmp: &Obj) -> Obj {
    empty_dict()
}

/// `Lake.Toml.RBDict.mkEmpty capacity`.
pub fn mk_empty(_cmp: &Obj, _capacity: &Nat) -> Obj {
    empty_dict()
}

/// `Lake.Toml.RBDict.ofArray items`: the indices of the items (a later equal key wins).
pub fn of_array(cmp: Obj, items: LArray<Prod<Obj, Obj>>) -> Obj {
    let ord = order(&cmp);
    let mut indices = Indices::empty();
    for (i, kv) in items.iter().enumerate() {
        indices = indices.insert(&ord, kv.fst().clone(), Nat::from_u64(i as u64));
    }
    mk(items, indices)
}

/// `Lake.Toml.RBDict.beq self other`: the items are equal (the pairs' `BEq` instance, a closure).
pub fn beq(
    _cmp: &Obj,
    inst: lean_types::init::prelude::BEq<Prod<Obj, Obj>>,
    a: &Obj,
    b: &Obj,
) -> bool {
    let (xs, ys) = (parts(a).0, parts(b).0);
    // `BEq` has one method: the instance is its `beq` closure.
    let f = Closure::from_obj(inst.into_obj());
    xs.len() == ys.len()
        && xs.iter().zip(ys.iter()).all(|(x, y)| {
            f.apply2(x.clone().into_obj(), y.clone().into_obj())
                .unbox()
                .is_some_and(|r| r != 0)
        })
}

/// `Lake.Toml.RBDict.size`.
pub fn size(_cmp: &Obj, t: &Obj) -> Nat {
    Nat::from_u64(parts(t).0.len() as u64)
}

/// `Lake.Toml.RBDict.isEmpty`.
pub fn is_empty(_cmp: &Obj, t: &Obj) -> bool {
    parts(t).0.is_empty()
}

/// `Lake.Toml.RBDict.keys`.
pub fn keys(_cmp: &Obj, t: Obj) -> LArray<Obj> {
    parts(&t).0.iter().map(|kv| kv.fst().clone()).collect()
}

/// `Lake.Toml.RBDict.values`.
pub fn values(_cmp: &Obj, t: Obj) -> LArray<Obj> {
    parts(&t).0.iter().map(|kv| kv.snd().clone()).collect()
}

/// `Lake.Toml.RBDict.contains k`.
pub fn contains(cmp: Obj, k: Obj, t: Obj) -> bool {
    parts(&t).1.contains(order(&cmp), &k)
}

/// `findIdx?`: the key's index, if it is in range.
pub(crate) fn find_idx_by(ord: Order<'_>, k: &Obj, t: &Obj) -> Option<usize> {
    let (items, indices) = parts(t);
    let i = indices.get(ord, k)?.to_u64()? as usize;
    (i < items.len()).then_some(i)
}

/// `Lake.Toml.RBDict.findIdx? k`.
pub fn find_idx_q(cmp: Obj, k: Obj, t: Obj) -> LOption<Nat> {
    let i = find_idx_by(&order(&cmp), &k, &t);
    LOption::from_option(i.map(|i| Nat::from_u64(i as u64)))
}

/// `Lake.Toml.RBDict.findEntry? k`.
pub fn find_entry_q(cmp: Obj, k: Obj, t: Obj) -> LOption<Prod<Obj, Obj>> {
    let i = find_idx_by(&order(&cmp), &k, &t);
    LOption::from_option(i.map(|i| parts(&t).0.get(i).cloned().expect("in range")))
}

/// `find? k`.
pub(crate) fn find_by(ord: Order<'_>, k: &Obj, t: &Obj) -> Option<Obj> {
    find_idx_by(ord, k, t).map(|i| parts(t).0.get(i).expect("in range").snd().clone())
}

/// `Lake.Toml.RBDict.find? k`.
pub fn find_q(cmp: Obj, k: Obj, t: Obj) -> LOption<Obj> {
    LOption::from_option(find_by(&order(&cmp), &k, &t))
}

/// The parts of an owned dictionary, taken out of it (in place when it is exclusive).
fn into_parts(mut t: Obj) -> (LArray<Prod<Obj, Obj>>, Indices) {
    let mut c = t.make_mut().expect("an RBDict is a structure");
    (LArray::from_obj(c.take(0)), Indices::from_obj(c.take(1)))
}

/// `push` on the parts.
fn push_parts(
    ord: Order<'_>,
    items: LArray<Prod<Obj, Obj>>,
    indices: Indices,
    k: Obj,
    v: Obj,
) -> (LArray<Prod<Obj, Obj>>, Indices) {
    let n = Nat::from_u64(items.len() as u64);
    let indices = indices.insert(ord, k.clone(), n);
    (items.push(Prod::new(k, v)), indices)
}

/// `push k v`.
pub(crate) fn push_by(ord: Order<'_>, k: Obj, v: Obj, t: Obj) -> Obj {
    let (items, indices) = into_parts(t);
    let (items, indices) = push_parts(ord, items, indices, k, v);
    mk(items, indices)
}

/// `Lake.Toml.RBDict.push k v`: the pair at the end (the index of an equal key replaced).
pub fn push(cmp: Obj, k: Obj, v: Obj, t: Obj) -> Obj {
    push_by(&order(&cmp), k, v, t)
}

/// `alter k f`, `f` a Rust function of the old value.
pub(crate) fn alter_by(ord: Order<'_>, k: Obj, f: impl FnOnce(Option<Obj>) -> Obj, t: Obj) -> Obj {
    match find_idx_by(ord, &k, &t) {
        Some(i) => {
            // `Array.modify`: the pair taken out first, so `f` gets its value unshared.
            let (mut items, indices) = into_parts(t);
            let old = items.make_mut().take(i);
            let (k0, v0) = (old.fst().clone(), old.snd().clone());
            drop(old);
            let v = f(Some(v0));
            mk(items.set(i, Prod::new(k0, v)), indices)
        }
        None => {
            let v = f(None);
            push_by(ord, k, v, t)
        }
    }
}

/// `Lake.Toml.RBDict.alter k f`: the key's value updated by `f` (its old key kept), or `f none`
/// pushed.
pub fn alter(cmp: Obj, k: Obj, f: Obj, t: Obj) -> Obj {
    let f = Closure::from_obj(f);
    alter_by(
        &order(&cmp),
        k,
        |v| f.apply1(LOption::from_option(v).into_obj()),
        t,
    )
}

/// `insert k v`.
pub(crate) fn insert_by(ord: Order<'_>, k: Obj, v: Obj, t: Obj) -> Obj {
    match find_idx_by(ord, &k, &t) {
        Some(i) => {
            let (items, indices) = into_parts(t);
            mk(items.set(i, Prod::new(k, v)), indices)
        }
        None => push_by(ord, k, v, t),
    }
}

/// `Lake.Toml.RBDict.insert k v`: the pair replaces an equal key's, or is pushed.
pub fn insert(cmp: Obj, k: Obj, v: Obj, t: Obj) -> Obj {
    insert_by(&order(&cmp), k, v, t)
}

/// `appendArray other`.
pub(crate) fn append_array_by(ord: Order<'_>, t: Obj, other: &LArray<Prod<Obj, Obj>>) -> Obj {
    other.iter().fold(t, |t, kv| {
        insert_by(ord, kv.fst().clone(), kv.snd().clone(), t)
    })
}

/// `Lake.Toml.RBDict.appendArray other`: each pair of `other` inserted in order.
pub fn append_array(cmp: Obj, t: Obj, other: &LArray<Prod<Obj, Obj>>) -> Obj {
    append_array_by(&order(&cmp), t, other)
}

/// `Lake.Toml.RBDict.append other`: the items of `other` inserted in order.
pub fn append(cmp: Obj, t: Obj, other: &Obj) -> Obj {
    append_array_by(&order(&cmp), t, parts(other).0)
}

/// `Lake.Toml.RBDict.map f`: each value mapped by `f k v`.
pub fn map(_cmp: &Obj, f: Obj, t: Obj) -> Obj {
    let f = Closure::from_obj(f);
    let (items, indices) = into_parts(t);
    let items = items
        .iter()
        .map(|kv| {
            let k = kv.fst().clone();
            Prod::new(k.clone(), f.apply2(k, kv.snd().clone()))
        })
        .collect();
    mk(items, indices)
}

/// `Lake.Toml.RBDict.filter p`: the pairs satisfying `p k v`, pushed in order.
pub fn filter(cmp: Obj, p: Obj, t: Obj) -> Obj {
    let (ord, p) = (order(&cmp), Closure::from_obj(p));
    let (mut items, mut indices) = (LArray::new(), Indices::empty());
    for kv in parts(&t).0.iter() {
        let (k, v) = (kv.fst().clone(), kv.snd().clone());
        if p.apply2(k.clone(), v.clone())
            .unbox()
            .is_some_and(|b| b != 0)
        {
            (items, indices) = push_parts(&ord, items, indices, k, v);
        }
    }
    mk(items, indices)
}

/// `Lake.Toml.RBDict.filterMap f`: the values `f k v` gives, pushed in order.
pub fn filter_map(cmp: Obj, f: Obj, t: Obj) -> Obj {
    let (ord, f) = (order(&cmp), Closure::from_obj(f));
    let (mut items, mut indices) = (LArray::new(), Indices::empty());
    for kv in parts(&t).0.iter() {
        let k = kv.fst().clone();
        let r = LOption::<Obj>::from_obj(f.apply2(k.clone(), kv.snd().clone()));
        if let Some(v) = r.get() {
            (items, indices) = push_parts(&ord, items, indices, k, v.clone());
        }
    }
    mk(items, indices)
}

/// `Lake.Toml.RBDict.fold f init`: `f` over the pairs in order.
pub fn fold(_cmp: &Obj, f: Obj, init: Obj, t: Obj) -> Obj {
    let f = Closure::from_obj(f);
    parts(&t).0.iter().fold(init, |s, kv| {
        f.apply3(s, kv.fst().clone(), kv.snd().clone())
    })
}

/// `Lake.Toml.RBDict.empty._redArg`: without the comparison.
pub fn empty_red_arg() -> Obj {
    empty(&Obj::boxed(0))
}

/// `Lake.Toml.RBDict.size._redArg`: without the comparison.
pub fn size_red_arg(t: &Obj) -> Nat {
    size(&Obj::boxed(0), t)
}

/// `Lake.Toml.RBDict.isEmpty._redArg`: without the comparison.
pub fn is_empty_red_arg(t: &Obj) -> u8 {
    u8::from(is_empty(&Obj::boxed(0), t))
}

/// `Lake.Toml.RBDict.map._redArg f t`: without the comparison.
pub fn map_red_arg(f: Obj, t: Obj) -> Obj {
    map(&Obj::boxed(0), f, t)
}

/// `Lake.Toml.RBDict.fold._redArg f init t`: without the comparison.
pub fn fold_red_arg(f: Obj, init: Obj, t: Obj) -> Obj {
    fold(&Obj::boxed(0), f, init, t)
}

/// `Lake.Toml.RBDict.find?._redArg cmp k t`: [`find_q`] without the erased types.
pub fn find_q_red_arg(cmp: Obj, k: Obj, t: Obj) -> Obj {
    find_q(cmp, k, t).into_obj()
}

/// `Lake.Toml.RBDict.append._redArg`: [`append`] without the erased types.
pub fn append_red_arg(cmp: Obj, t: Obj, other: &Obj) -> Obj {
    append(cmp, t, other)
}

/// `Lake.Toml.RBDict.filter._redArg`: [`filter`] without the erased types.
pub fn filter_red_arg(cmp: Obj, p: Obj, t: Obj) -> Obj {
    filter(cmp, p, t)
}

/// `Lake.Toml.RBDict.filterMap._redArg`: [`filter_map`] without the erased types.
pub fn filter_map_red_arg(cmp: Obj, f: Obj, t: Obj) -> Obj {
    filter_map(cmp, f, t)
}

// ----- The conditional insertions (`@[macro_inline]` in Lean: no compiled code; Rust callers
// use these).

/// `Lake.Toml.RBDict.insertIf p k v t`: `t.insert k v` if `p`.
pub(crate) fn insert_if(ord: Order<'_>, p: bool, k: Obj, v: Obj, t: Obj) -> Obj {
    if p { insert_by(ord, k, v, t) } else { t }
}

/// `Lake.Toml.RBDict.insertUnless p k v t`: `t.insert k v` unless `p`.
pub(crate) fn insert_unless(ord: Order<'_>, p: bool, k: Obj, v: Obj, t: Obj) -> Obj {
    if p { t } else { insert_by(ord, k, v, t) }
}

/// `Lake.Toml.RBDict.insertSome k v? t`: `t.insert k v` if there is a value.
pub(crate) fn insert_some(ord: Order<'_>, k: Obj, v: Option<Obj>, t: Obj) -> Obj {
    match v {
        Some(v) => insert_by(ord, k, v, t),
        None => t,
    }
}

// ----- The instances and `foldM`

lean_obj::import! {
    pap fn beq_pap(a: Obj, b: Obj, cmp: Obj, inst: Obj) -> lean_obj::closure::Closure = "l_Lake_Toml_RBDict_beq___boxed" / 6;
    pap fn append_array_pap(a: Obj, b: Obj, cmp: Obj) -> lean_obj::closure::Closure = "l_Lake_Toml_RBDict_appendArray___boxed" / 5;
    pap fn append_pap(a: Obj, b: Obj, cmp: Obj) -> lean_obj::closure::Closure = "l_Lake_Toml_RBDict_append___boxed" / 5;
    pap fn fold_m_lam_0_pap(f: Obj) -> lean_obj::closure::Closure = "l_Lake_Toml_RBDict_foldM___redArg___lam__0" / 3;
    fn foldl_m_unsafe_fold(e1: Obj, e2: Obj, e3: Obj, monad: Obj, f: Obj, xs: Obj, i: usize, stop: usize, init: Obj) -> Obj = "l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold";
}

/// `Lake.Toml.RBDict.instEmptyCollection`: `⟨RBDict.empty⟩`.
pub fn inst_empty_collection(cmp: &Obj) -> Obj {
    empty(cmp)
}

/// `Lake.Toml.RBDict.instBEqOfProd`: `⟨RBDict.beq⟩`.
pub fn inst_beq_of_prod(cmp: Obj, inst: lean_types::init::prelude::BEq<Prod<Obj, Obj>>) -> Obj {
    beq_pap(Obj::boxed(0), Obj::boxed(0), cmp, inst.into_obj()).into_obj()
}

/// `Lake.Toml.RBDict.instHAppendArrayProd`: `⟨RBDict.appendArray⟩`.
pub fn inst_h_append_array_prod(cmp: Obj) -> Obj {
    append_array_pap(Obj::boxed(0), Obj::boxed(0), cmp).into_obj()
}

/// `Lake.Toml.RBDict.instAppend`: `⟨RBDict.append⟩`.
pub fn inst_append(cmp: Obj) -> Obj {
    append_pap(Obj::boxed(0), Obj::boxed(0), cmp).into_obj()
}

/// `Lake.Toml.RBDict.foldM f init t`: `t.items.foldlM (init := init) fun s ⟨k, v⟩ => f s k v`.
pub fn fold_m(
    _cmp: &Obj,
    monad: lean_types::init::prelude::Monad<Obj>,
    f: Obj,
    init: Obj,
    t: Obj,
) -> Obj {
    let monad = monad.into_obj();
    let items = t.ctor().expect("an RBDict").field(0).clone();
    let n = LArray::<Obj>::cast_ref(&items).len();
    if n == 0 {
        let pure = monad
            .ctor()
            .expect("a Monad")
            .field(0)
            .ctor()
            .expect("an Applicative")
            .field(1)
            .clone();
        return lean_obj::closure::Closure::cast_ref(&pure).apply(vec![Obj::boxed(0), init]);
    }
    let k = fold_m_lam_0_pap(f).into_obj();
    foldl_m_unsafe_fold(
        Obj::boxed(0),
        Obj::boxed(0),
        Obj::boxed(0),
        monad,
        k,
        items,
        0,
        n,
        init,
    )
}

/// `Lake.Toml.RBDict.foldM._redArg._lam_0 f s kv`: `f s kv.1 kv.2`.
pub fn fold_m_lam_0(f: Obj, s: Obj, kv: Obj) -> Obj {
    let c = kv.ctor().expect("a pair");
    let (k, v) = (c.field(0).clone(), c.field(1).clone());
    lean_obj::closure::Closure::cast_ref(&f).apply(vec![s, k, v])
}
