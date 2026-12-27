//! Lean/Data/SMap.lean: a `Std.HashMap` for the imported entries (stage 1) and a
//! `PersistentHashMap` for the local ones (stage 2). Constructor 0 with the object fields `map₁`,
//! `map₂` and the byte `stage₁`.

use super::persistent_hash_map;
use crate::data::monad::Dict;
use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{BEq, Hashable, Inhabited, Monad};
use lean_types::lean::data::s_map::SMap;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::prelude::*;
use lean_types::{List, Prod};
use slean_init::core_data::lean_std::data::hash_map::basic::hash_map_fold_m;
use slean_rt::containers::asked;
use slean_rt::containers::hash_map::raw as hmap;
use slean_rt::containers::key::{Instances, KeyOps};
use slean_rt::containers::phash_map::raw as pmap;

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
#[lean_obj::lean_export("Lean.SMap.empty", erased = [0, 1], boxed, red_arg(void), red_arg_boxed)]
pub fn empty(_beq: &BEq<Obj>, _hash: &Hashable<Obj>) -> Map {
    EMPTY.get().clone()
}
/// `instInhabited`: `⟨{}⟩`.
#[lean_obj::lean_export("Lean.SMap.instInhabited", erased = [0, 1], boxed, red_arg(void), red_arg_boxed)]
pub fn inst_inhabited(_beq: &BEq<Obj>, _hash: &Hashable<Obj>) -> Map {
    EMPTY.get().clone()
}
/// `fromHashMap m stage₁`.
#[lean_obj::lean_export("Lean.SMap.fromHashMap", erased = [0, 1], boxed, red_arg(x4, x5), red_arg_boxed)]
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
#[lean_obj::lean_export("Lean.SMap.insert", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
pub fn insert(beq: BEq<Obj>, hash: Hashable<Obj>, m: Map, k: Obj, v: Obj) -> Map {
    insert_obj(&ops(&beq, &hash), m, k, v)
}
/// `insert' m k v`.
#[lean_obj::lean_export("Lean.SMap.insert'", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
pub fn insert_prime(beq: BEq<Obj>, hash: Hashable<Obj>, m: Map, k: Obj, v: Obj) -> Map {
    insert_obj(&ops(&beq, &hash), m, k, v)
}

/// `find? m k`: `map₂` first in stage 2, then `map₁`.
fn find_obj<'a>(ops: &impl KeyOps, m: &'a Obj, k: &Obj) -> Option<&'a Obj> {
    let (m1, m2, stage1) = fields(m);
    if !stage1 && let Some((_, v)) = pmap::find_entry_aux(ops, m2, ops.hash(k), k) {
        return Some(v);
    }
    imported(ops, m1, k)
}
/// What the map's first part has of `k`, which holds the imports' constants where the map is an environment's.
fn imported<'a>(ops: &impl KeyOps, m1: &'a Obj, k: &Obj) -> Option<&'a Obj> {
    let found = hmap::find_entry(ops, m1, k).map(|(_, v)| v);
    if found.is_none() {
        asked::not_in(m1, k);
    }
    found
}
/// `find? m k`.
#[lean_obj::lean_export("Lean.SMap.find?", erased = [0, 1], boxed, red_arg(x2, x3, x4 borrowed, x5), red_arg_boxed)]
pub fn find_q(beq: BEq<Obj>, hash: Hashable<Obj>, m: &Map, k: Obj) -> LOption<Obj> {
    LOption::from_option(find_obj(&ops(&beq, &hash), m.as_obj(), &k).cloned())
}
/// `findD m a b₀`.
#[lean_obj::lean_export("Lean.SMap.findD", erased = [0, 1], boxed, red_arg(x2, x3, x4 borrowed, x5, x6 borrowed), red_arg_boxed)]
pub fn find_d(beq: BEq<Obj>, hash: Hashable<Obj>, m: &Map, a: Obj, b0: &Obj) -> Obj {
    find_obj(&ops(&beq, &hash), m.as_obj(), &a)
        .cloned()
        .unwrap_or_else(|| b0.clone())
}
/// `find! m a`.
#[lean_obj::lean_export("Lean.SMap.find!", erased = [0, 1], boxed, red_arg(x2, x3, x4 borrowed, x5 borrowed, x6), red_arg_boxed)]
pub fn find_bang(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    inst: &Inhabited<Obj>,
    m: &Map,
    a: Obj,
) -> Obj {
    match find_obj(&ops(&beq, &hash), m.as_obj(), &a) {
        Some(v) => v.clone(),
        None => lean_types::externs::init::prelude::panic_core(
            inst,
            LString::new("PANIC at Lean.SMap.find! Lean.Data.SMap:70:14: key is not in the map"),
        ),
    }
}
/// `contains m k`.
#[lean_obj::lean_export("Lean.SMap.contains", erased = [0, 1], boxed, red_arg(x2, x3, x4, x5), red_arg_boxed)]
pub fn contains(beq: BEq<Obj>, hash: Hashable<Obj>, m: Map, k: Obj) -> bool {
    let ops = ops(&beq, &hash);
    let (m1, m2, stage1) = fields(m.as_obj());
    imported(&ops, m1, &k).is_some()
        || (!stage1 && pmap::find_entry_aux(&ops, m2, ops.hash(&k), &k).is_some())
}
/// `find?' m k`: `map₁` first.
#[lean_obj::lean_export("Lean.SMap.find?'", erased = [0, 1], boxed, red_arg(x2, x3, x4 borrowed, x5), red_arg_boxed)]
pub fn find_q_prime(beq: BEq<Obj>, hash: Hashable<Obj>, m: &Map, k: Obj) -> LOption<Obj> {
    let ops = ops(&beq, &hash);
    let (m1, m2, stage1) = fields(m.as_obj());
    if let Some(v) = imported(&ops, m1, &k) {
        return LOption::from_option(Some(v.clone()));
    }
    if stage1 {
        return LOption::from_option(None);
    }
    LOption::from_option(pmap::find_entry_aux(&ops, m2, ops.hash(&k), &k).map(|(_, v)| v.clone()))
}
/// `switch m`: stage 2.
#[lean_obj::lean_export("Lean.SMap.switch", erased = [0, 1], boxed, red_arg(x4))]
pub fn switch(_beq: &BEq<Obj>, _hash: &Hashable<Obj>, m: Map) -> Map {
    if !fields(m.as_obj()).2 {
        return m;
    }
    let (m1, m2, _) = take(m);
    mk(m1, m2, false)
}
/// `foldStage2 f s m`: over `map₂`.
#[lean_obj::lean_export("Lean.SMap.foldStage2", erased = [0, 1, 4], boxed, red_arg(x5, x6, x7))]
pub fn fold_stage2(_beq: &BEq<Obj>, _hash: &Hashable<Obj>, f: Obj, s: Obj, m: Map) -> Obj {
    let f = Closure::from_obj(f);
    pmap::foldl(fields(m.as_obj()).1, s, |acc, k, v| {
        f.clone().into_apply3(acc, k.clone(), v.clone())
    })
}
/// `fold f init m`: `map₁`, then `map₂`.
#[lean_obj::lean_export("Lean.SMap.fold", erased = [0, 1, 4], boxed, red_arg(x5, x6, x7))]
pub fn fold(_beq: &BEq<Obj>, _hash: &Hashable<Obj>, f: Obj, init: Obj, m: Map) -> Obj {
    let f = Closure::from_obj(f);
    let (m1, m2, _) = fields(m.as_obj());
    asked::through(m1);
    let acc = hmap::fold(m1, init, |acc, k, v| {
        f.clone().into_apply3(acc, k.clone(), v.clone())
    });
    pmap::foldl(m2, acc, |acc, k, v| {
        f.clone().into_apply3(acc, k.clone(), v.clone())
    })
}
/// The pairs in `fold`'s order.
fn pairs(m: &Obj) -> Vec<(Obj, Obj)> {
    let (m1, m2, _) = fields(m);
    asked::through(m1);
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
#[lean_obj::lean_export("Lean.SMap.foldM", erased = [0, 1, 4, 5], boxed, red_arg(x6, x7, x8, x9))]
pub fn fold_m(
    _beq: &BEq<Obj>,
    _hash: &Hashable<Obj>,
    inst: Monad<Obj>,
    f: Obj,
    init: Obj,
    map: Map,
) -> Obj {
    let (m1, m2, _) = fields(map.as_obj());
    asked::through(m1);
    let x = hash_map_fold_m(inst.clone(), f.clone(), init, HashMap::cast_ref(m1));
    let caps = vec![inst.as_obj().clone(), f, m2.clone()];
    Dict::new(&inst).bind_with(x, caps, |c, acc| {
        let (inst, f, m2) = (c[0].take(), c[1].take(), c[2].take());
        persistent_hash_map::foldl_m_aux(Monad::from_obj(inst), f, Value::from_obj(m2), acc)
    })
}
/// `forM s f`: `map₁`, then `map₂`.
#[lean_obj::lean_export("Lean.SMap.forM", erased = [0, 1, 4], boxed, red_arg(x5, x6, x7))]
pub fn for_m(beq: &BEq<Obj>, hash: &Hashable<Obj>, inst: Monad<Obj>, s: Map, f: Obj) -> Obj {
    let f = Closure::from_fn_with([f], 3, |c, mut a| {
        Closure::from_obj(c[0].take()).into_apply2(a[1].take(), a[2].take())
    });
    fold_m(beq, hash, inst, f.into_obj(), Obj::boxed(0), s)
}
/// `numBuckets m`: `map₁`'s.
#[lean_obj::lean_export("Lean.SMap.numBuckets", erased = [0, 1], boxed, red_arg(x4 borrowed), red_arg_boxed)]
pub fn num_buckets(_beq: &BEq<Obj>, _hash: &Hashable<Obj>, m: &Map) -> Nat {
    let (m1, _, _) = fields(m.as_obj());
    asked::through(m1);
    Nat::from_u64(hmap::num_buckets(m1) as u64)
}
/// `toList m`: the pairs consed in `fold`'s order.
#[lean_obj::lean_export("Lean.SMap.toList", erased = [0, 1], boxed, red_arg(x4))]
pub fn to_list(_beq: &BEq<Obj>, _hash: &Hashable<Obj>, m: Map) -> List<Prod<Obj, Obj>> {
    pairs(m.as_obj())
        .into_iter()
        .fold(List::nil(), |l, (k, v)| List::cons(Prod::new(k, v), l))
}
/// `List.toSMap es`.
#[lean_obj::lean_export("Lean.List.toSMap", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn list_to_s_map(beq: BEq<Obj>, hash: Hashable<Obj>, es: List<Prod<Obj, Obj>>) -> Map {
    let ops = ops(&beq, &hash);
    es.iter().fold(
        mk(hmap::empty(8), pmap::mk_empty_entries(), true),
        |m, p| insert_obj(&ops, m, p.fst().clone(), p.snd().clone()),
    )
}
