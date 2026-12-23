//! Lean/Data/PersistentHashSet.lean: a set is its map to `Unit` (one field), so its root node.

use super::persistent_hash_map as map;
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::List;
use lean_types::init::prelude::{BEq, Hashable, Monad};
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
use lean_types::prelude::*;
use slean_rt::containers::key::{Instances, KeyOps};
use slean_rt::containers::phash_map::raw;

type LOption<T> = lean_types::Option<T>;
type PSet = PersistentHashSet<Obj>;

fn ops<'a>(beq: &'a BEq<Obj>, hash: &'a Hashable<Obj>) -> Instances<'a> {
    Instances {
        beq: beq.as_obj(),
        hash: hash.as_obj(),
    }
}

/// `empty`.
#[lean_obj::lean_export("Lean.PersistentHashSet.empty", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn empty(_beq: &BEq<Obj>, _hash: &Hashable<Obj>) -> PSet {
    PSet::from_obj(raw::mk_empty_entries())
}
/// `isEmpty s`.
#[lean_obj::lean_export("Lean.PersistentHashSet.isEmpty", erased = [0], boxed, red_arg(x3 borrowed), red_arg_boxed)]
pub fn is_empty(_beq: &BEq<Obj>, _hash: &Hashable<Obj>, s: &PSet) -> bool {
    raw::node_is_empty(s.as_obj())
}
/// `insert s a`: `s.set.insert a ()`.
#[lean_obj::lean_export("Lean.PersistentHashSet.insert", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn insert(beq: BEq<Obj>, hash: Hashable<Obj>, s: PSet, a: Obj) -> PSet {
    let ops = ops(&beq, &hash);
    let h = ops.hash(&a);
    PSet::from_obj(raw::insert_aux(&ops, s.into_obj(), h, 1, a, Obj::boxed(0)))
}
/// `erase s a`.
#[lean_obj::lean_export("Lean.PersistentHashSet.erase", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn erase(beq: BEq<Obj>, hash: Hashable<Obj>, s: PSet, a: Obj) -> PSet {
    let ops = ops(&beq, &hash);
    let h = ops.hash(&a);
    PSet::from_obj(raw::erase_aux(&ops, s.into_obj(), h, &a))
}
/// `find? s a`: the stored element equal to `a`.
#[lean_obj::lean_export("Lean.PersistentHashSet.find?", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4), red_arg_boxed)]
pub fn find_q(beq: BEq<Obj>, hash: Hashable<Obj>, s: &PSet, a: Obj) -> LOption<Obj> {
    let ops = ops(&beq, &hash);
    LOption::from_option(
        raw::find_entry_aux(&ops, s.as_obj(), ops.hash(&a), &a).map(|(k, _)| k.clone()),
    )
}
/// `findD s a a₀`.
#[lean_obj::lean_export("Lean.PersistentHashSet.findD", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed), red_arg_boxed)]
pub fn find_d(beq: BEq<Obj>, hash: Hashable<Obj>, s: PSet, a: Obj, a0: &Obj) -> Obj {
    let ops = ops(&beq, &hash);
    match raw::find_entry_aux(&ops, s.as_obj(), ops.hash(&a), &a) {
        Some((k, _)) => k.clone(),
        None => a0.clone(),
    }
}
/// `contains s a`.
#[lean_obj::lean_export("Lean.PersistentHashSet.contains", erased = [0], boxed, red_arg(x1, x2, x3, x4), red_arg_boxed)]
pub fn contains(beq: BEq<Obj>, hash: Hashable<Obj>, s: PSet, a: Obj) -> bool {
    let ops = ops(&beq, &hash);
    raw::find_entry_aux(&ops, s.as_obj(), ops.hash(&a), &a).is_some()
}
/// `PersistentHashSet.forIn s init f`: `PersistentHashMap.forIn s.set init fun p s => f p.1 s`
/// (the set is its map: a one-field structure).
#[lean_obj::lean_export("Lean.PersistentHashSet.forIn", erased = [0, 1, 2], boxed, red_arg(x5, x6 borrowed, x7, x8), red_arg_boxed)]
pub fn for_in(
    beq: &BEq<Obj>,
    hash: &Hashable<Obj>,
    inst: Monad<Obj>,
    s: &PSet,
    init: Obj,
    f: Obj,
) -> Obj {
    let g = Closure::from_fn_with(vec![f], 2, |c, mut args| {
        let st = args.pop().expect("the state");
        let p = args.pop().expect("the entry");
        let a = match p.ctor() {
            Some(pc) => pc.field(0).clone(),
            None => unreachable!("a pair"),
        };
        Closure::from_obj(c[0].take()).into_apply2(a, st)
    });
    map::for_in(
        beq,
        hash,
        inst,
        map::PMap::cast_ref(s.as_obj()),
        init,
        g.into_obj(),
    )
}
/// `foldM f init s`: `s.set.foldlM (fun d a _ => f d a) init`.
#[lean_obj::lean_export("Lean.PersistentHashSet.foldM", erased = [0, 3, 4], boxed, red_arg(x5, x6, x7, x8))]
pub fn fold_m(
    _beq: &BEq<Obj>,
    _hash: &Hashable<Obj>,
    inst: Monad<Obj>,
    f: Obj,
    init: Obj,
    s: PSet,
) -> Obj {
    let g = Closure::from_fn_with(vec![f], 3, |c, mut args| {
        args.pop();
        let a = args.pop().unwrap();
        let d = args.pop().unwrap();
        Closure::from_obj(c[0].take()).into_apply2(d, a)
    });
    map::foldl_m(
        inst,
        _beq,
        _hash,
        map::PMap::from_obj(s.into_obj()),
        g.into_obj(),
        init,
    )
}
/// `fold f init s`.
#[lean_obj::lean_export("Lean.PersistentHashSet.fold", erased = [0, 3], boxed, red_arg(x4, x5, x6))]
pub fn fold(_beq: &BEq<Obj>, _hash: &Hashable<Obj>, f: Obj, init: Obj, s: PSet) -> Obj {
    let f = Closure::from_obj(f);
    raw::foldl(s.as_obj(), init, |acc, a, _| {
        f.clone().into_apply2(acc, a.clone())
    })
}
/// `toList s`: `s.set.toList.map (·.1)`.
#[lean_obj::lean_export("Lean.PersistentHashSet.toList", erased = [0], boxed, red_arg(x3))]
pub fn to_list(_beq: &BEq<Obj>, _hash: &Hashable<Obj>, s: PSet) -> List<Obj> {
    // `toList` conses in `foldl`'s order; mapping keeps that order.
    let keys: Vec<Obj> = raw::foldl(s.as_obj(), Vec::new(), |mut acc, a, _| {
        acc.push(a.clone());
        acc
    });
    keys.into_iter().fold(List::nil(), |l, a| List::cons(a, l))
}
