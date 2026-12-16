//! Lean/Data/SMap.lean: a `Std.HashMap` for the imported entries (stage 1) and a
//! `PersistentHashMap` for the local ones (stage 2). Constructor 0 with the object fields `map₁`,
//! `map₂` and the byte `stage₁`.

use crate::data::monad::Dict;
use lean_calls::init::prelude::panic_core;
use lean_containers::hash_map::raw as hmap;
use lean_containers::key::{Instances, KeyOps};
use lean_containers::phash_map::raw as pmap;
use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{BEq, Hashable, Inhabited, Monad};
use lean_types::lean::data::s_map::SMap;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::prelude::*;
use lean_types::{List, Prod};

type LOption<T> = lean_types::Option<T>;
type Map = SMap<Obj, Obj>;

fn ops<'a>(beq: &'a BEq<Obj>, hash: &'a Hashable<Obj>) -> Instances<'a> {
    Instances {
        beq: beq.as_obj(),
        hash: hash.as_obj(),
    }
}

/// The fields `map₁`, `map₂`, `stage₁`, borrowed.
fn fields(m: &Obj) -> (&Obj, &Obj, bool) {
    let c = m.ctor().expect("an SMap");
    (c.field(0), c.field(1), c.u8(0) != 0)
}

fn mk(m1: Obj, m2: Obj, stage1: bool) -> Map {
    Map::from_obj(Obj::new_ctor(0, [m1, m2], 1).u8(0, stage1 as u8).finish())
}

/// The fields, owned (in place when the map is exclusive).
fn take(m: Map) -> (Obj, Obj, bool) {
    let stage1 = fields(m.as_obj()).2;
    let mut o = m.into_obj();
    let mut c = o.make_mut().expect("an SMap");
    (c.take(0), c.take(1), stage1)
}

/// `{}`: stage 1, both maps empty (a closed term, as compiled Lean caches it).
static EMPTY: lean_obj::LeanLazy<Map> =
    lean_obj::LeanLazy::new(|| mk(hmap::empty(8), pmap::mk_empty_entries(), true));
/// `empty`: stage 1, both maps empty.
pub fn empty(_beq: &BEq<Obj>, _hash: &Hashable<Obj>) -> Map {
    EMPTY.get().clone()
}
/// `instInhabited`: `⟨{}⟩`.
pub fn inst_inhabited(_beq: &BEq<Obj>, _hash: &Hashable<Obj>) -> Map {
    EMPTY.get().clone()
}
/// `fromHashMap m stage₁`.
pub fn from_hash_map(
    _beq: &BEq<Obj>,
    _hash: &Hashable<Obj>,
    m: HashMap<Obj, Obj>,
    stage1: bool,
) -> Map {
    mk(m.into_obj(), pmap::mk_empty_entries(), stage1)
}

fn insert_obj(ops: &impl KeyOps, m: Map, k: Obj, v: Obj) -> Map {
    let (m1, m2, stage1) = take(m);
    if stage1 {
        mk(hmap::insert(ops, m1, k, v, true), m2, true)
    } else {
        let h = ops.hash(&k);
        mk(m1, pmap::insert_aux(ops, m2, h, 1, k, v), false)
    }
}
/// `insert m k v`: into `map₁` in stage 1, `map₂` in stage 2.
pub fn insert(beq: BEq<Obj>, hash: Hashable<Obj>, m: Map, k: Obj, v: Obj) -> Map {
    insert_obj(&ops(&beq, &hash), m, k, v)
}
/// `insert' m k v`.
pub fn insert_prime(beq: BEq<Obj>, hash: Hashable<Obj>, m: Map, k: Obj, v: Obj) -> Map {
    insert_obj(&ops(&beq, &hash), m, k, v)
}

/// `find? m k`: `map₂` first in stage 2, then `map₁`.
fn find_obj<'a>(ops: &impl KeyOps, m: &'a Obj, k: &Obj) -> Option<&'a Obj> {
    let (m1, m2, stage1) = fields(m);
    if !stage1 && let Some((_, v)) = pmap::find_entry_aux(ops, m2, ops.hash(k), k) {
        return Some(v);
    }
    hmap::find_entry(ops, m1, k).map(|(_, v)| v)
}
/// `find? m k`.
pub fn find_q(beq: BEq<Obj>, hash: Hashable<Obj>, m: &Map, k: Obj) -> LOption<Obj> {
    LOption::from_option(find_obj(&ops(&beq, &hash), m.as_obj(), &k).cloned())
}
/// `findD m a b₀`.
pub fn find_d(beq: BEq<Obj>, hash: Hashable<Obj>, m: &Map, a: Obj, b0: &Obj) -> Obj {
    find_obj(&ops(&beq, &hash), m.as_obj(), &a)
        .cloned()
        .unwrap_or_else(|| b0.clone())
}
/// `find! m a`.
pub fn find_bang(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    inst: &Inhabited<Obj>,
    m: &Map,
    a: Obj,
) -> Obj {
    match find_obj(&ops(&beq, &hash), m.as_obj(), &a) {
        Some(v) => v.clone(),
        None => panic_core(
            inst,
            LString::new("PANIC at Lean.SMap.find! Lean.Data.SMap:70:14: key is not in the map"),
        ),
    }
}
/// `contains m k`.
pub fn contains(beq: BEq<Obj>, hash: Hashable<Obj>, m: Map, k: Obj) -> bool {
    let ops = ops(&beq, &hash);
    let (m1, m2, stage1) = fields(m.as_obj());
    hmap::find_entry(&ops, m1, &k).is_some()
        || (!stage1 && pmap::find_entry_aux(&ops, m2, ops.hash(&k), &k).is_some())
}
/// `find?' m k`: `map₁` first.
pub fn find_q_prime(beq: BEq<Obj>, hash: Hashable<Obj>, m: &Map, k: Obj) -> LOption<Obj> {
    let ops = ops(&beq, &hash);
    let (m1, m2, stage1) = fields(m.as_obj());
    if let Some((_, v)) = hmap::find_entry(&ops, m1, &k) {
        return LOption::from_option(Some(v.clone()));
    }
    if stage1 {
        return LOption::from_option(None);
    }
    LOption::from_option(pmap::find_entry_aux(&ops, m2, ops.hash(&k), &k).map(|(_, v)| v.clone()))
}
/// `switch m`: stage 2.
pub fn switch(_beq: &BEq<Obj>, _hash: &Hashable<Obj>, m: Map) -> Map {
    if !fields(m.as_obj()).2 {
        return m;
    }
    let (m1, m2, _) = take(m);
    mk(m1, m2, false)
}
/// `foldStage2 f s m`: over `map₂`.
pub fn fold_stage2(_beq: &BEq<Obj>, _hash: &Hashable<Obj>, f: Obj, s: Obj, m: Map) -> Obj {
    let f = Closure::from_obj(f);
    pmap::foldl(fields(m.as_obj()).1, s, |acc, k, v| {
        f.apply3(acc, k.clone(), v.clone())
    })
}
/// `fold f init m`: `map₁`, then `map₂`.
pub fn fold(_beq: &BEq<Obj>, _hash: &Hashable<Obj>, f: Obj, init: Obj, m: Map) -> Obj {
    let f = Closure::from_obj(f);
    let (m1, m2, _) = fields(m.as_obj());
    let acc = hmap::fold(m1, init, |acc, k, v| f.apply3(acc, k.clone(), v.clone()));
    pmap::foldl(m2, acc, |acc, k, v| f.apply3(acc, k.clone(), v.clone()))
}
/// The pairs in `fold`'s order.
fn pairs(m: &Obj) -> Vec<(Obj, Obj)> {
    let (m1, m2, _) = fields(m);
    let mut v = hmap::fold(m1, Vec::new(), |mut v, k, x| {
        v.push((k.clone(), x.clone()));
        v
    });
    v = pmap::foldl(m2, v, |mut v, k, x| {
        v.push((k.clone(), x.clone()));
        v
    });
    v
}
/// `foldM f init map`: `map₁`, then `map₂`.
pub fn fold_m(
    _beq: &BEq<Obj>,
    _hash: &Hashable<Obj>,
    inst: Monad<Obj>,
    f: Obj,
    init: Obj,
    map: Map,
) -> Obj {
    let items = crate::data::monad::pair_items(pairs(map.as_obj()));
    Dict::new(&inst).fold_with(items, 0, init, vec![f], crate::data::monad::step_kv)
}
/// `forM s f`: `map₁`, then `map₂`.
pub fn for_m(_beq: &BEq<Obj>, _hash: &Hashable<Obj>, inst: Monad<Obj>, s: Map, f: Obj) -> Obj {
    let items = crate::data::monad::pair_items(pairs(s.as_obj()));
    Dict::new(&inst).fold_with(
        items,
        0,
        Obj::boxed(0),
        vec![f],
        crate::data::monad::step_kv_unit,
    )
}
/// `numBuckets m`: `map₁`'s.
pub fn num_buckets(_beq: &BEq<Obj>, _hash: &Hashable<Obj>, m: &Map) -> Nat {
    Nat::from_u64(hmap::num_buckets(fields(m.as_obj()).0) as u64)
}
/// `toList m`: the pairs consed in `fold`'s order.
pub fn to_list(_beq: &BEq<Obj>, _hash: &Hashable<Obj>, m: Map) -> List<Prod<Obj, Obj>> {
    pairs(m.as_obj())
        .into_iter()
        .fold(List::nil(), |l, (k, v)| List::cons(Prod::new(k, v), l))
}
/// `List.toSMap es`.
pub fn list_to_s_map(beq: BEq<Obj>, hash: Hashable<Obj>, es: List<Prod<Obj, Obj>>) -> Map {
    let ops = ops(&beq, &hash);
    es.iter().fold(
        mk(hmap::empty(8), pmap::mk_empty_entries(), true),
        |m, p| insert_obj(&ops, m, p.fst().clone(), p.snd().clone()),
    )
}
