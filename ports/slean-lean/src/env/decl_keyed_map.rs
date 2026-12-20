//! Port of Lean v4.37.0's `src/Lean/DeclKeyedMap.lean` (Copyright Lean FRO, LLC, Apache 2.0):
//! maps keyed by declarations, whose imported part is assembled from per-module data without
//! inserting every entry. An entry about a constant declared in the module that added it is looked
//! up in that module's sorted array, found through the imported constants; only the remaining
//! entries are kept in a hash map.
//!
//! The algorithms work on objects through a key type's operations ([`DeclKeyOps`]): a Rust key
//! type's ([`Typed`], for the typed API below) or the instances a generic Lean function receives
//! (the exports).

use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::{BEq, Hashable, Name};
use lean_types::lean::decl_keyed_map::{
    DeclKeyedMap, DeclKeyedMapApi as _, ImportedDeclKeyedMap, ImportedDeclKeyedMapApi as _,
};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use slean_rt::containers::key::{Instances, Key, KeyOps, Static};
use slean_rt::containers::phash_map::raw;
use std::marker::PhantomData;

/// `ImportedDeclKeyedMap.Key κ` of a Rust key type: the key's declaration name, and a strict total
/// order compatible with `==`, for binary search.
pub trait DeclKey: Key {
    /// `Key.declName k`.
    fn decl_name(&self) -> Name;
    /// `Key.lt k₁ k₂`.
    fn lt(&self, other: &Self) -> bool;
}

/// `instance : ImportedDeclKeyedMap.Key Name`: `declName := id`, `lt := Name.quickLt`.
impl DeclKey for Name {
    fn decl_name(&self) -> Name {
        self.clone()
    }
    fn lt(&self, other: &Name) -> bool {
        crate::data::data::name::quick_lt(self, other)
    }
}

/// A key type's `BEq`, `Hashable` and `ImportedDeclKeyedMap.Key` operations, on objects.
pub trait DeclKeyOps: KeyOps {
    /// `Key.declName k`.
    fn decl_name(&self, k: &Obj) -> Name;
    /// `Key.lt a b`.
    fn lt(&self, a: &Obj, b: &Obj) -> bool;
}

/// The operations of the [`DeclKey`] type `K`.
pub struct Typed<K>(PhantomData<fn() -> K>);

impl<K> Typed<K> {
    pub const OPS: Typed<K> = Typed(PhantomData);
}

impl<K: DeclKey> KeyOps for Typed<K> {
    fn hash(&self, k: &Obj) -> u64 {
        Static::<K>::OPS.hash(k)
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        Static::<K>::OPS.eq(a, b)
    }
}

impl<K: DeclKey> DeclKeyOps for Typed<K> {
    fn decl_name(&self, k: &Obj) -> Name {
        K::cast_ref(k).decl_name()
    }
    fn lt(&self, a: &Obj, b: &Obj) -> bool {
        K::cast_ref(a).lt(K::cast_ref(b))
    }
}

/// The `BEq`, `Hashable` and `ImportedDeclKeyedMap.Key` instances a generic function receives, the
/// last a structure of the functions `declName` and `lt`.
struct Dicts<'a> {
    inst: Instances<'a>,
    key: &'a Obj,
}

impl<'a> Dicts<'a> {
    fn new(beq: &'a BEq<Obj>, hash: &'a Hashable<Obj>, key: &'a Obj) -> Dicts<'a> {
        Dicts {
            inst: Instances {
                beq: beq.as_obj(),
                hash: hash.as_obj(),
            },
            key,
        }
    }

    fn method(&self, i: usize) -> &Closure {
        Closure::cast_ref(self.key.ctor().expect("a `Key` instance").field(i))
    }
}

impl KeyOps for Dicts<'_> {
    fn hash(&self, k: &Obj) -> u64 {
        self.inst.hash(k)
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        self.inst.eq(a, b)
    }
}

impl DeclKeyOps for Dicts<'_> {
    fn decl_name(&self, k: &Obj) -> Name {
        Name::from_obj(self.method(0).apply1(k.clone()))
    }
    fn lt(&self, a: &Obj, b: &Obj) -> bool {
        self.method(1).apply2(a.clone(), b.clone()).unbox() == Some(1)
    }
}

// The persistent maps and sets, on objects: a `PHashMap` is its root node, and a `PHashSet` its
// map to `()` (one-field structures).

fn map_find<'a>(ops: &impl KeyOps, m: &'a Obj, k: &Obj) -> Option<&'a Obj> {
    raw::find_entry_aux(ops, m, ops.hash(k), k).map(|(_, v)| v)
}

fn map_insert(ops: &impl KeyOps, m: Obj, k: Obj, v: Obj) -> Obj {
    let h = ops.hash(&k);
    raw::insert_aux(ops, m, h, 1, k, v)
}

fn map_erase(ops: &impl KeyOps, m: Obj, k: &Obj) -> Obj {
    raw::erase_aux(ops, m, ops.hash(k), k)
}

type Map = DeclKeyedMap<Obj, Obj>;
type Imported = ImportedDeclKeyedMap<Obj, Obj>;

// ## `ImportedDeclKeyedMap`

/// `ImportedDeclKeyedMap.isOwned env n`: whether the current module owns an entry about the
/// constant `n`, declaring it with a name that is not reserved. Constants with reserved names, such
/// as equational theorems, may be realized by several modules.
#[lean_obj::lean_export("Lean.ImportedDeclKeyedMap.isOwned", boxed)]
pub fn is_owned(env: LeanEnvironment, n: &Name) -> bool {
    let n = n.clone();
    // the private view, which `ImportedDeclKeyedMap.ofModules` looks names up in
    let private = crate::env::environment::set_exporting(env.clone(), false);
    crate::env::environment::module_idx_for(&private, &n).is_none()
        && !crate::env::resolve_name::is_reserved_name(env, n)
}

/// `ImportedDeclKeyedMap.sortOwned es` on objects: the entries a module owns sorted by key, the
/// last entry of each key kept.
fn sort_owned_obj(ops: &impl DeclKeyOps, es: Vec<(Obj, Obj)>) -> (Vec<Obj>, Vec<Obj>) {
    let mut es: Vec<(usize, Obj, Obj)> = es
        .into_iter()
        .enumerate()
        .map(|(i, (k, v))| (i, k, v))
        .collect();
    // `Key.lt k₁ k₂ || (k₁ == k₂ && i₁ > i₂)`, a strict total order: any sort gives `qsort`'s result.
    let before = |a: &(usize, Obj, Obj), b: &(usize, Obj, Obj)| {
        ops.lt(&a.1, &b.1) || (ops.eq(&a.1, &b.1) && a.0 > b.0)
    };
    es.sort_by(|a, b| {
        if before(a, b) {
            std::cmp::Ordering::Less
        } else if before(b, a) {
            std::cmp::Ordering::Greater
        } else {
            std::cmp::Ordering::Equal
        }
    });
    let (mut ks, mut vs): (Vec<Obj>, Vec<Obj>) = (Vec::new(), Vec::new());
    for (_, k, v) in es {
        if ks.last().is_some_and(|last| ops.eq(last, &k)) {
            continue;
        }
        ks.push(k);
        vs.push(v);
    }
    (ks, vs)
}

/// `ImportedDeclKeyedMap.sortOwned es`: the entries a module owns, sorted by key with the last
/// entry of each key kept, as their keys and values.
pub fn sort_owned<K: DeclKey, V: Value>(es: Vec<(K, V)>) -> (LArray<K>, LArray<V>) {
    let es = es
        .into_iter()
        .map(|(k, v)| (k.into_obj(), v.into_obj()))
        .collect();
    let (ks, vs) = sort_owned_obj(&Typed::<K>::OPS, es);
    (
        LArray::from_vec(ks.into_iter().map(K::from_obj).collect()),
        LArray::from_vec(vs.into_iter().map(V::from_obj).collect()),
    )
}

/// `ImportedDeclKeyedMap.findIdx? ks k`: the index of `k` in the sorted `ks`.
fn find_idx(ops: &impl DeclKeyOps, ks: &LArray<Obj>, k: &Obj) -> Option<usize> {
    let (mut lo, mut hi) = (0, ks.len());
    while lo < hi {
        let mid = (lo + hi) / 2;
        let k2 = ks.get(mid)?;
        if ops.lt(k2, k) {
            lo = mid + 1;
        } else if ops.lt(k, k2) {
            hi = mid;
        } else {
            return Some(mid);
        }
    }
    None
}

/// `ImportedDeclKeyedMap.valAt vs j`: the value at index `j` of values given for some keys, or
/// `default` if `vs` is empty.
fn val_at(vs: Option<&LArray<Obj>>, j: usize, default: &Obj) -> Obj {
    match vs {
        Some(vs) if !vs.is_empty() => vs.get(j).cloned().unwrap_or_else(|| default.clone()),
        _ => default.clone(),
    }
}

/// `ImportedDeclKeyedMap.findOwned? m k`.
fn find_owned(ops: &impl DeclKeyOps, m: &Imported, k: &Obj, default: &Obj) -> Option<Obj> {
    if m.owned_keys().is_empty() {
        return None;
    }
    let i = match slean_rt::containers::const_trie::find_mod_idx(
        m.consts().as_obj(),
        &ops.decl_name(k),
    ) {
        0 => return None,
        i => i - 1,
    };
    let j = find_idx(ops, m.owned_keys().get(i)?, k)?;
    Some(val_at(m.owned_vals().get(i), j, default))
}

/// `ImportedDeclKeyedMap.ofModules consts owned foreign` on objects.
fn of_modules_obj(
    ops: &impl DeclKeyOps,
    consts: lean_types::lean::const_trie::ImportedConsts<
        lean_types::lean::declaration::ConstantInfo,
    >,
    owned: &[(LArray<Obj>, LArray<Obj>)],
    foreign: &[(LArray<Obj>, LArray<Obj>)],
    default: &Obj,
) -> Imported {
    let mut map = crate::data::data::persistent_hash_map::mk_empty_entries().into_obj();
    for (ks, vs) in foreign {
        for (j, k) in ks.iter().enumerate() {
            map = map_insert(ops, map, k.clone(), val_at(Some(vs), j, default));
        }
    }
    Imported::mk(
        consts,
        LArray::from_vec(owned.iter().map(|(ks, _)| ks.clone()).collect()),
        LArray::from_vec(owned.iter().map(|(_, vs)| vs.clone()).collect()),
        map,
    )
}

/// `ImportedDeclKeyedMap.ofModules consts owned foreign`: the imported entries of all modules,
/// given in module order as keys and values (or no values if they are all `default`): those owned
/// by a module, as [`sort_owned`] returns them, at the module's index, and the remaining ones, of
/// which later ones override earlier ones.
pub fn of_modules<K: DeclKey, V: Value>(
    consts: lean_types::lean::const_trie::ImportedConsts<
        lean_types::lean::declaration::ConstantInfo,
    >,
    owned: &[(LArray<K>, LArray<V>)],
    foreign: &[(LArray<K>, LArray<V>)],
    default: &V,
) -> ImportedDeclKeyedMap<K, V> {
    let objs = |xs: &[(LArray<K>, LArray<V>)]| -> Vec<(LArray<Obj>, LArray<Obj>)> {
        xs.iter()
            .map(|(ks, vs)| (lean_obj::retype(ks.clone()), lean_obj::retype(vs.clone())))
            .collect()
    };
    lean_obj::retype(of_modules_obj(
        &Typed::<K>::OPS,
        consts,
        &objs(owned),
        &objs(foreign),
        default.as_obj(),
    ))
}

/// `ImportedDeclKeyedMap.find? m k`.
fn imported_find(ops: &impl DeclKeyOps, m: &Imported, k: &Obj, default: &Obj) -> Option<Obj> {
    match map_find(ops, m.foreign(), k) {
        Some(v) => Some(v.clone()),
        None => find_owned(ops, m, k, default),
    }
}

/// `ImportedDeclKeyedMap.foldM f init d` in `Id`: the owned entries by module, those of each in
/// key order, unless a foreign entry overrides them, then the foreign entries.
fn imported_fold<A>(
    ops: &impl DeclKeyOps,
    d: &Imported,
    default: &Obj,
    init: A,
    f: &mut impl FnMut(A, &Obj, Obj) -> A,
) -> A {
    let mut b = init;
    for (i, ks) in d.owned_keys().iter().enumerate() {
        let vs = d.owned_vals().get(i);
        for (j, k) in ks.iter().enumerate() {
            if map_find(ops, d.foreign(), k).is_none() {
                b = f(b, k, val_at(vs, j, default));
            }
        }
    }
    raw::foldl(d.foreign(), b, |b, k, v| f(b, k, v.clone()))
}

// ## `DeclKeyedMap`

/// `DeclKeyedMap.find? m k`.
fn find_obj(ops: &impl DeclKeyOps, m: &Map, k: &Obj, default: &Obj) -> Option<Obj> {
    if let Some(v) = map_find(ops, m.added(), k) {
        return Some(v.clone());
    }
    if map_find(ops, m.removed(), k).is_some() {
        return None;
    }
    imported_find(ops, m.imported(), k, default)
}

/// `{ m with added := m.added.insert k v, removed := m.removed.erase k }`.
fn insert_obj(ops: &impl KeyOps, m: Map, k: Obj, v: Obj) -> Map {
    // Moving the fields out leaves them exclusive, so the updates happen in place.
    let (added, removed) = (m.added().clone(), m.removed().clone());
    let m = m.with_added(Obj::boxed(0)).with_removed(Obj::boxed(0));
    let removed = map_erase(ops, removed, &k);
    let added = map_insert(ops, added, k, v);
    m.with_added(added).with_removed(removed)
}

/// `DeclKeyedMap.erase m k`: `k` erased from the added entries, and recorded as removed when it is
/// imported.
fn erase_obj(ops: &impl DeclKeyOps, m: Map, k: &Obj, default: &Obj) -> Map {
    let imported = find_obj_imported_contains(ops, &m, k, default);
    let (added, removed) = (m.added().clone(), m.removed().clone());
    let m = m.with_added(Obj::boxed(0)).with_removed(Obj::boxed(0));
    let added = map_erase(ops, added, k);
    let removed = if imported {
        map_insert(ops, removed, k.clone(), Obj::boxed(0))
    } else {
        removed
    };
    m.with_added(added).with_removed(removed)
}

/// `m.imported.contains k`.
fn find_obj_imported_contains(ops: &impl DeclKeyOps, m: &Map, k: &Obj, default: &Obj) -> bool {
    imported_find(ops, m.imported(), k, default).is_some()
}

/// `DeclKeyedMap.foldM f init d` in `Id`: the imported entries not removed or overridden, then the
/// added ones.
fn fold_obj<A>(
    ops: &impl DeclKeyOps,
    d: &Map,
    default: &Obj,
    init: A,
    mut f: impl FnMut(A, &Obj, Obj) -> A,
) -> A {
    let b = imported_fold(ops, d.imported(), default, init, &mut |b, k, v| {
        if map_find(ops, d.removed(), k).is_some() || map_find(ops, d.added(), k).is_some() {
            b
        } else {
            f(b, k, v)
        }
    });
    raw::foldl(d.added(), b, |b, k, v| f(b, k, v.clone()))
}

/// `DeclKeyedMap.isEmpty d`: whether `foldM` visits no entry.
fn is_empty_obj(ops: &impl DeclKeyOps, d: &Map, default: &Obj) -> bool {
    fold_obj(ops, d, default, true, |_, _, _| false)
}

/// `DeclKeyedMap.toList d`: the entries consed in `fold`'s order.
fn to_list_obj(ops: &impl DeclKeyOps, d: &Map, default: &Obj) -> List<Prod<Obj, Obj>> {
    fold_obj(ops, d, default, List::nil(), |l, k, v| {
        List::cons(Prod::new(k.clone(), v), l)
    })
}

// ## The typed API

/// `ImportedDeclKeyedMap.contains m k`.
pub fn imported_contains<K: DeclKey, V: Value>(m: &ImportedDeclKeyedMap<K, V>, k: &K) -> bool {
    imported_find(
        &Typed::<K>::OPS,
        Imported::cast_ref(m.as_obj()),
        k.as_obj(),
        &Obj::boxed(0),
    )
    .is_some()
}

/// `DeclKeyedMap.find? m k`; `default` is `α`'s `Inhabited` value, which values an imported module
/// left out stand for.
pub fn find<K: DeclKey, V: Value>(m: &DeclKeyedMap<K, V>, k: &K, default: &V) -> Option<V> {
    find_obj(
        &Typed::<K>::OPS,
        Map::cast_ref(m.as_obj()),
        k.as_obj(),
        default.as_obj(),
    )
    .map(V::from_obj)
}

/// `DeclKeyedMap.contains m k`.
pub fn contains<K: DeclKey, V: Value>(m: &DeclKeyedMap<K, V>, k: &K) -> bool {
    find_obj(
        &Typed::<K>::OPS,
        Map::cast_ref(m.as_obj()),
        k.as_obj(),
        &Obj::boxed(0),
    )
    .is_some()
}

/// `DeclKeyedMap.insert m k v`.
pub fn insert<K: DeclKey, V: Value>(m: DeclKeyedMap<K, V>, k: K, v: V) -> DeclKeyedMap<K, V> {
    lean_obj::retype(insert_obj(
        &Typed::<K>::OPS,
        lean_obj::retype(m),
        k.into_obj(),
        v.into_obj(),
    ))
}

/// `DeclKeyedMap.erase m k`.
pub fn erase<K: DeclKey, V: Value>(m: DeclKeyedMap<K, V>, k: &K) -> DeclKeyedMap<K, V> {
    lean_obj::retype(erase_obj(
        &Typed::<K>::OPS,
        lean_obj::retype(m),
        k.as_obj(),
        &Obj::boxed(0),
    ))
}

/// `DeclKeyedMap.fold f init d`; `default` as for [`find`].
pub fn fold<K: DeclKey, V: Value, A>(
    d: &DeclKeyedMap<K, V>,
    default: &V,
    init: A,
    mut f: impl FnMut(A, &K, &V) -> A,
) -> A {
    fold_obj(
        &Typed::<K>::OPS,
        Map::cast_ref(d.as_obj()),
        default.as_obj(),
        init,
        |b, k, v| f(b, K::cast_ref(k), V::cast_ref(&v)),
    )
}

/// `DeclKeyedMap.isEmpty d`.
pub fn is_empty<K: DeclKey, V: Value>(d: &DeclKeyedMap<K, V>) -> bool {
    is_empty_obj(&Typed::<K>::OPS, Map::cast_ref(d.as_obj()), &Obj::boxed(0))
}

// ## The exports: the generic declarations, over the instances they receive

/// `ImportedDeclKeyedMap.sortOwned es`.
#[lean_obj::lean_export(
    "Lean.ImportedDeclKeyedMap.sortOwned",
    erased = [0, 1],
    red_arg(x2, x3, x4)
)]
pub fn sort_owned_entry(
    beq: BEq<Obj>,
    key: Obj,
    es: LArray<Prod<Obj, Obj>>,
) -> Prod<LArray<Obj>, LArray<Obj>> {
    // `sortOwned` compares with `==` and `Key.lt` only.
    let hash = Hashable::<Obj>::from_obj(Obj::boxed(0));
    let ops = Dicts::new(&beq, &hash, &key);
    let es = es
        .iter()
        .map(|p| {
            let (k, v) = p.view();
            (k.clone(), v.clone())
        })
        .collect();
    let (ks, vs) = sort_owned_obj(&ops, es);
    Prod::new(LArray::from_vec(ks), LArray::from_vec(vs))
}

/// `ImportedDeclKeyedMap.ofModules consts owned foreign`.
#[lean_obj::lean_export(
    "Lean.ImportedDeclKeyedMap.ofModules",
    erased = [0, 1],
    red_arg(x2, x3, x4, x5, x6, x7)
)]
pub fn of_modules_entry(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    default: Obj,
    consts: lean_types::lean::const_trie::ImportedConsts<
        lean_types::lean::declaration::ConstantInfo,
    >,
    owned: LArray<Prod<LArray<Obj>, LArray<Obj>>>,
    foreign: LArray<Prod<LArray<Obj>, LArray<Obj>>>,
) -> Imported {
    // `ofModules` hashes, compares and takes defaults only.
    let key = Obj::boxed(0);
    let ops = Dicts::new(&beq, &hash, &key);
    let pairs = |xs: &LArray<Prod<LArray<Obj>, LArray<Obj>>>| -> Vec<(LArray<Obj>, LArray<Obj>)> {
        xs.iter()
            .map(|p| {
                let (ks, vs) = p.view();
                (ks.clone(), vs.clone())
            })
            .collect()
    };
    of_modules_obj(&ops, consts, &pairs(&owned), &pairs(&foreign), &default)
}

/// `ImportedDeclKeyedMap.find? m k`.
#[lean_obj::lean_export(
    "Lean.ImportedDeclKeyedMap.find?",
    erased = [0, 1],
    boxed,
    red_arg(x2, x3, x4, x5, x6 borrowed, x7), red_arg_boxed
)]
pub fn imported_find_entry(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    key: Obj,
    default: Obj,
    m: &Imported,
    k: Obj,
) -> LOption<Obj> {
    let ops = Dicts::new(&beq, &hash, &key);
    LOption::from_option(imported_find(&ops, m, &k, &default))
}

/// `ImportedDeclKeyedMap.contains m k`.
#[lean_obj::lean_export(
    "Lean.ImportedDeclKeyedMap.contains",
    erased = [0, 1],
    boxed,
    red_arg(x2, x3, x4, x5, x6 borrowed, x7), red_arg_boxed
)]
pub fn imported_contains_entry(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    key: Obj,
    default: Obj,
    m: &Imported,
    k: Obj,
) -> bool {
    let ops = Dicts::new(&beq, &hash, &key);
    imported_find(&ops, m, &k, &default).is_some()
}

/// `DeclKeyedMap.find? m k`.
#[lean_obj::lean_export(
    "Lean.DeclKeyedMap.find?",
    erased = [0, 1],
    red_arg(x2, x3, x4, x5, x6, x7)
)]
pub fn find_entry(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    key: Obj,
    default: Obj,
    m: Map,
    k: Obj,
) -> LOption<Obj> {
    let ops = Dicts::new(&beq, &hash, &key);
    LOption::from_option(find_obj(&ops, &m, &k, &default))
}

/// `DeclKeyedMap.contains m k`.
#[lean_obj::lean_export(
    "Lean.DeclKeyedMap.contains",
    erased = [0, 1],
    boxed,
    red_arg(x2, x3, x4, x5, x6, x7), red_arg_boxed
)]
pub fn contains_entry(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    key: Obj,
    default: Obj,
    m: Map,
    k: Obj,
) -> bool {
    let ops = Dicts::new(&beq, &hash, &key);
    find_obj(&ops, &m, &k, &default).is_some()
}

/// `DeclKeyedMap.insert m k v`.
#[lean_obj::lean_export(
    "Lean.DeclKeyedMap.insert",
    erased = [0, 1],
    red_arg(x2, x3, x4, x5, x6)
)]
pub fn insert_entry(beq: BEq<Obj>, hash: Hashable<Obj>, m: Map, k: Obj, v: Obj) -> Map {
    let ops = Instances {
        beq: beq.as_obj(),
        hash: hash.as_obj(),
    };
    insert_obj(&ops, m, k, v)
}

/// `DeclKeyedMap.erase m k`.
#[lean_obj::lean_export(
    "Lean.DeclKeyedMap.erase",
    erased = [0, 1],
    red_arg(x2, x3, x4, x5, x6, x7)
)]
pub fn erase_entry(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    key: Obj,
    default: Obj,
    m: Map,
    k: Obj,
) -> Map {
    let ops = Dicts::new(&beq, &hash, &key);
    erase_obj(&ops, m, &k, &default)
}

/// `DeclKeyedMap.isEmpty d`.
#[lean_obj::lean_export(
    "Lean.DeclKeyedMap.isEmpty",
    erased = [0, 1],
    boxed,
    red_arg(x2, x3, x4, x5), red_arg_boxed
)]
pub fn is_empty_entry(beq: BEq<Obj>, hash: Hashable<Obj>, default: Obj, d: Map) -> bool {
    // `foldM` hashes and compares only.
    let key = Obj::boxed(0);
    let ops = Dicts::new(&beq, &hash, &key);
    is_empty_obj(&ops, &d, &default)
}

/// `DeclKeyedMap.toList d`.
#[lean_obj::lean_export(
    "Lean.DeclKeyedMap.toList",
    erased = [0, 1],
    red_arg(x2, x3, x4, x5)
)]
pub fn to_list_entry(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    default: Obj,
    d: Map,
) -> List<Prod<Obj, Obj>> {
    let key = Obj::boxed(0);
    let ops = Dicts::new(&beq, &hash, &key);
    to_list_obj(&ops, &d, &default)
}

/// `Lean.instKeyName`: `declName := id`, `lt := Name.quickLt`.
#[lean_obj::lean_export("Lean.instKeyName", module = "Lean.DeclKeyedMap")]
pub fn inst_key_name() -> Obj {
    let decl_name = crate::server::support::closure_fn(1, |a| a[0].clone());
    let lt = crate::server::support::closure_fn(2, |a| {
        Obj::boxed(
            crate::data::data::name::quick_lt(Name::cast_ref(&a[0]), Name::cast_ref(&a[1]))
                as usize,
        )
    });
    Obj::new_ctor(0, [decl_name.into_obj(), lt.into_obj()], 0).finish()
}

/// The empty `ImportedDeclKeyedMap` (`{}`: no constants, owned entries or foreign entries).
pub fn empty_imported<K: Value, V: Value>() -> ImportedDeclKeyedMap<K, V> {
    lean_obj::retype(Imported::mk(
        lean_types::lean::const_trie::ImportedConsts::from_obj(
            crate::env::const_trie::imported_consts_empty(),
        ),
        LArray::new(),
        LArray::new(),
        crate::data::data::persistent_hash_map::mk_empty_entries().into_obj(),
    ))
}

/// The empty `DeclKeyedMap` (`{}`).
pub fn empty<K: Value, V: Value>() -> DeclKeyedMap<K, V> {
    let empty_map = || crate::data::data::persistent_hash_map::mk_empty_entries().into_obj();
    lean_obj::retype(Map::mk(empty_imported(), empty_map(), empty_map()))
}

/// `Lean.instInhabitedImportedDeclKeyedMap.default`: the empty map.
#[lean_obj::lean_export(
    "Lean.instInhabitedImportedDeclKeyedMap.default",
    erased = [0, 1],
    boxed,
    red_arg(void), red_arg_boxed
)]
pub fn inst_inhabited_imported_default(_beq: &Obj, _hash: &Obj) -> Imported {
    empty_imported()
}

/// `Lean.instInhabitedImportedDeclKeyedMap`: the empty map.
#[lean_obj::lean_export("Lean.instInhabitedImportedDeclKeyedMap", erased = [0, 1], boxed, red_arg(void), red_arg_boxed)]
pub fn inst_inhabited_imported(_beq: &Obj, _hash: &Obj) -> Imported {
    empty_imported()
}

/// `Lean.instInhabitedDeclKeyedMap.default`: the empty map.
#[lean_obj::lean_export("Lean.instInhabitedDeclKeyedMap.default", erased = [0, 1], boxed, red_arg(void), red_arg_boxed)]
pub fn inst_inhabited_default(_beq: &Obj, _hash: &Obj) -> Map {
    empty()
}

/// `Lean.instInhabitedDeclKeyedMap`: the empty map.
#[lean_obj::lean_export("Lean.instInhabitedDeclKeyedMap", erased = [0, 1], boxed, red_arg(void), red_arg_boxed)]
pub fn inst_inhabited(_beq: &Obj, _hash: &Obj) -> Map {
    empty()
}
