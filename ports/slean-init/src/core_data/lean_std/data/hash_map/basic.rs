//! Std/Data/HashMap/Basic.lean over Std/Data/DHashMap/Internal/{Defs,Index}.lean,
//! Std/Data/DHashMap/{Raw,RawDef}.lean and Std/Data/DHashMap/Internal/AssocList/Basic.lean
//! (Lean 4, Apache 2.0): `Std.HashMap`'s operations as compiled code calls them, with a map's `BEq`
//! and `Hashable` instances (spec 002 FR29). What they do is slean-rt's
//! ([`slean_rt::containers::hash_map::raw`]), so a map is laid out alike whoever made it (FR40).
//!
//! A `HashMap`, its `DHashMap` and its `Raw` are one object (trivial structures): the size and
//! the array of buckets, each an `AssocList`.

use crate::core_data::init::data::array::basic::array_foldl_m;
use crate::core_data::lean_std::data::d_hash_map::internal::assoc_list::basic::assoc_list_foldl_m;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{BEq, Hashable, Inhabited, Monad};
use lean_types::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::prelude::*;
use lean_types::{List, ListApi, Prod, ProdApi};
use slean_rt::containers::hash_map::{DEFAULT_CAPACITY, raw};
use slean_rt::containers::key::Instances;

type LOption<T> = lean_types::Option<T>;

/// A map's instances, as slean-rt takes them.
pub(crate) fn ops<'a>(beq: &'a BEq<Obj>, hash: &'a Hashable<Obj>) -> Instances<'a> {
    Instances {
        beq: beq.as_obj(),
        hash: hash.as_obj(),
    }
}

/// `emptyWithCapacity capacity`: more buckets than memory holds end the process, as in Lean.
pub(crate) fn empty_with_capacity(capacity: &Nat) -> Obj {
    let Some(capacity) = capacity.to_small() else {
        slean_rt::object::lean_internal_panic_out_of_memory()
    };
    raw::empty(capacity)
}

/// What `f` makes of each entry, in `fold`'s order (`toList` and `keys` build the same order with
/// `foldRev`).
pub(crate) fn entries<T>(m: &Obj, mut f: impl FnMut(&Obj, &Obj) -> T) -> Vec<T> {
    raw::fold(m, Vec::new(), |mut out, k, v| {
        out.push(f(k, v));
        out
    })
}

fn pair(k: &Obj, v: &Obj) -> Prod<Obj, Obj> {
    Prod::new(k.clone(), v.clone())
}

// ----- Std.HashMap -----

/// `Std.HashMap.emptyWithCapacity capacity`.
#[lean_obj::lean_export("Std.HashMap.emptyWithCapacity", erased = [0, 1], boxed, red_arg(x4 borrowed), red_arg_boxed)]
pub fn hash_map_empty_with_capacity(
    _beq: &BEq<Obj>,
    _hash: &Hashable<Obj>,
    capacity: &Nat,
) -> HashMap<Obj, Obj> {
    HashMap::from_obj(empty_with_capacity(capacity))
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
    HashMap::from_obj(raw::insert(&ops(&beq, &hash), m.into_obj(), a, b, true))
}

/// `Std.HashMap.get? m a`.
#[lean_obj::lean_export("Std.HashMap.get?", erased = [0, 1], boxed, red_arg(x2, x3, x4 borrowed, x5), red_arg_boxed)]
pub fn hash_map_get_q(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    m: &HashMap<Obj, Obj>,
    a: Obj,
) -> LOption<Obj> {
    let found = raw::find_entry(&ops(&beq, &hash), m.as_obj(), &a);
    LOption::from_option(found.map(|(_, v)| v.clone()))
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
    match raw::find_entry(&ops(&beq, &hash), m.as_obj(), &a) {
        Some((_, v)) => v.clone(),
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
    raw::size_field(m.as_obj()).clone()
}

/// `Std.HashMap.isEmpty m`.
#[lean_obj::lean_export("Std.HashMap.isEmpty", erased = [0, 1], boxed, red_arg(x4 borrowed), red_arg_boxed)]
pub fn hash_map_is_empty(_beq: &BEq<Obj>, _hash: &Hashable<Obj>, m: &HashMap<Obj, Obj>) -> bool {
    raw::size_field(m.as_obj()).is_zero()
}

/// `Std.HashMap.toList m`: the entries in `fold`'s order.
#[lean_obj::lean_export("Std.HashMap.toList", erased = [0, 1], boxed, red_arg(x4))]
pub fn hash_map_to_list(
    _beq: &BEq<Obj>,
    _hash: &Hashable<Obj>,
    m: HashMap<Obj, Obj>,
) -> List<Prod<Obj, Obj>> {
    List::from_vec(entries(m.as_obj(), pair))
}

/// `Std.HashMap.keys m`.
#[lean_obj::lean_export("Std.HashMap.keys", erased = [0, 1], boxed, red_arg(x4))]
pub fn hash_map_keys(_beq: &BEq<Obj>, _hash: &Hashable<Obj>, m: HashMap<Obj, Obj>) -> List<Obj> {
    List::from_vec(entries(m.as_obj(), |k, _| k.clone()))
}

/// `Std.HashMap.toArray m`.
#[lean_obj::lean_export("Std.HashMap.toArray", erased = [0, 1], boxed, red_arg(x4))]
pub fn hash_map_to_array(
    _beq: &BEq<Obj>,
    _hash: &Hashable<Obj>,
    m: HashMap<Obj, Obj>,
) -> LArray<Prod<Obj, Obj>> {
    LArray::from_vec(entries(m.as_obj(), pair))
}

/// `Std.HashMap.filter f m`: the entries `f k v` keeps.
#[lean_obj::lean_export("Std.HashMap.filter", erased = [0, 1], boxed, red_arg(x4, x5))]
pub fn hash_map_filter(
    _beq: &BEq<Obj>,
    _hash: &Hashable<Obj>,
    f: Obj,
    m: HashMap<Obj, Obj>,
) -> HashMap<Obj, Obj> {
    let f = Closure::from_obj(f);
    HashMap::from_obj(raw::filter(m.into_obj(), |k, v| {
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
    let ops = ops(&beq, &hash);
    HashMap::from_obj(l.iter().fold(raw::empty(DEFAULT_CAPACITY), |m, p| {
        raw::insert(&ops, m, p.fst().clone(), p.snd().clone(), true)
    }))
}

/// `Array.groupByKey key xs`: the elements of `xs` grouped by `key`, in order (`alter`).
#[lean_obj::lean_export("Array.groupByKey", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn array_group_by_key(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    key: Obj,
    xs: LArray<Obj>,
) -> HashMap<Obj, LArray<Obj>> {
    let ops = ops(&beq, &hash);
    let key = Closure::from_obj(key);
    let groups = xs.iter().fold(raw::empty(DEFAULT_CAPACITY), |m, x| {
        raw::alter(&ops, m, key.apply1(x.clone()), |g| {
            let g = g.map_or_else(LArray::<Obj>::new, LArray::<Obj>::from_obj);
            Some(g.push(x.clone()).into_obj())
        })
    });
    HashMap::from_obj(groups)
}

/// `Std.HashMap.foldM f init m`: `buckets.foldlM (AssocList.foldlM f)`, one `bind` for each bucket and one for each entry,
/// which a `Monad` that keeps no law sees.
pub fn hash_map_fold_m(inst: Monad<Obj>, f: Obj, init: Obj, m: &HashMap<Obj, Obj>) -> Obj {
    let bucket = Closure::from_fn_with(vec![inst.clone().into_obj(), f], 2, |c, mut a| {
        let (inst, f) = (Monad::from_obj(c[0].take()), c[1].take());
        let (acc, bucket) = (a[0].take(), a[1].take());
        assoc_list_foldl_m(inst, f, acc, AssocList::from_obj(bucket))
    });
    let buckets = raw::bucket_array(m.as_obj()).clone();
    let n = Nat::small(buckets.len());
    array_foldl_m(inst, bucket.into_obj(), init, buckets, &Nat::small(0), &n)
}

/// `Std.HashMap.forM f m`: `foldM (fun _ => f)`.
#[lean_obj::lean_export("Std.HashMap.forM", erased = [0, 1, 4], boxed, red_arg(x5, x6, x7))]
pub fn hash_map_for_m(
    _beq: &BEq<Obj>,
    _hash: &Hashable<Obj>,
    inst: Monad<Obj>,
    f: Obj,
    m: HashMap<Obj, Obj>,
) -> Obj {
    let entry = Closure::from_fn_with(vec![f], 3, |c, a| {
        Closure::from_obj(c[0].take()).into_apply2(a[1].clone(), a[2].clone())
    });
    hash_map_fold_m(inst, entry.into_obj(), Obj::boxed(0), &m)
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
    assoc_list_foldl_m(Monad::from_obj(inst), f, init, AssocList::from_obj(bucket))
}
