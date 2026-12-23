//! The constant prefix trees of Lean v4.37.0's `src/Lean/ConstTrie.lean` (Copyright (c) 2026 Lean
//! FRO, LLC; Apache 2.0): each module's tree over its constant names (`ConstTrie.ofArrays`,
//! `ConstTrie.ofNames`, which `ModuleData.setupTries` stores in every olean part), the names
//! several modules declare (`ImportedConsts.collectDuplicates`) and the import-time merge of the
//! modules' trees (`ImportedConsts.mergeModuleTreesLazy`), on the objects as compiled code lays
//! them out (slean-rt's `containers::const_trie` holds the lookups, folds and lookup caches):
//!
//! ```text
//! ConstTrie α     leaf key val (0) | inner key children (1) | node key val children (2)
//! ImportedTree α  mod modIdx tree (0) | merged key entry? children (1)
//!                 | lazy key entry? (Thunk children) (2)
//! ImportedConsts  { cache? : Option LookupCache, tree : ImportedTree α }
//! Duplicate α     { name : Name, entries : Array (α × Nat) }
//! ```
//!
//! A node's children are sorted by their keys' name hashes with Lean's `Array.qsort`, whose order
//! of equal hashes the stored trees keep (an `.olean` part holds its module's trees).

use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use slean_rt::containers::const_trie::{self as rt, LookupCache};
use std::collections::{HashMap, HashSet};

lean_obj::import! {
    /// `Thunk.mk fn` (lean.h's `lean_mk_thunk`): a thunk whose value `fn ()` computes on first
    /// access.
    fn mk_thunk(f: Obj) -> Obj = "lean_mk_thunk";
}

/// A name as a hash map key: Lean's structural equality, its stored hash.
struct Key(Obj);

impl PartialEq for Key {
    fn eq(&self, other: &Key) -> bool {
        use slean_rt::containers::key::Key as _;
        Name::cast_ref(&self.0).key_eq(Name::cast_ref(&other.0))
    }
}

impl Eq for Key {}

impl std::hash::Hash for Key {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        h.write_u64(rt::name_hash(&self.0));
    }
}

/// `Option α`: `none` (the boxed 0) or `some a` (constructor 1).
fn option(o: Option<Obj>) -> Obj {
    match o {
        Some(a) => Obj::new_ctor(1, [a], 0).finish(),
        None => Obj::boxed(0),
    }
}

/// `(a, b)`.
fn pair(a: Obj, b: Obj) -> Obj {
    Obj::new_ctor(0, [a, b], 0).finish()
}

/// The two objects of the pair `p`.
fn unpair(p: &Obj) -> (Obj, Obj) {
    let c = p.ctor().expect("a pair");
    (c.field(0).clone(), c.field(1).clone())
}

/// `ConstTrie.mk key val? children`: the node of the shape its value and children make
/// (`children` sorted by key hash).
pub fn trie_mk(key: Obj, val: Option<Obj>, children: Vec<Obj>) -> Obj {
    match (val, children.is_empty()) {
        (Some(v), true) => Obj::new_ctor(0, [key, v], 0).finish(),
        (Some(v), false) => {
            Obj::new_ctor(2, [key, v, LArray::from_vec(children).into_obj()], 0).finish()
        }
        (None, _) => Obj::new_ctor(1, [key, LArray::from_vec(children).into_obj()], 0).finish(),
    }
}

/// `ConstTrie.val?`.
fn trie_val(t: &Obj) -> Option<&Obj> {
    let c = t.ctor().expect("a ConstTrie");
    matches!(c.tag(), 0 | 2).then(|| c.field(1))
}

/// `ConstTrie.children`.
fn trie_children(t: &Obj) -> &[Obj] {
    let c = t.ctor().expect("a ConstTrie");
    match c.tag() {
        0 => &[],
        1 => LArray::<Obj>::cast_ref(c.field(1)).as_slice(),
        _ => LArray::<Obj>::cast_ref(c.field(2)).as_slice(),
    }
}

/// `parentOf n`: its prefix (`anonymous`'s is itself).
fn parent_of(n: &Obj) -> Obj {
    n.ctor().map_or_else(|| n.clone(), |c| c.field(0).clone())
}

/// `Name.getNumParts`.
fn num_parts(mut n: &Obj) -> usize {
    let mut k = 0;
    while let Some(c) = n.ctor() {
        k += 1;
        n = c.field(0);
    }
    k
}

/// `ConstTrie.Builder`: each prefix's value, the prefixes whose edge from their parent is
/// recorded, and each prefix's children in the order they were first seen.
#[derive(Default)]
struct Builder {
    values: HashMap<Key, Obj>,
    seen: HashSet<Key>,
    children: HashMap<Key, Vec<Obj>>,
}

impl Builder {
    /// `Builder.addName b cur`: the edges from `cur` and its prefixes to their parents, up to the
    /// first one seen.
    fn add_name(&mut self, cur: &Obj) {
        let mut cur = cur.clone();
        while cur.ctor().is_some() && !self.seen.contains(&Key(cur.clone())) {
            self.seen.insert(Key(cur.clone()));
            let p = parent_of(&cur);
            self.children.entry(Key(p.clone())).or_default().push(cur);
            cur = p;
        }
    }

    /// `Builder.toTrie b key fuel`: the subtree for `key`, its children sorted by key hash (Lean's
    /// `qsort`), no deeper than `fuel`.
    fn to_trie(&self, key: &Obj, fuel: usize) -> Obj {
        let val = self.values.get(&Key(key.clone())).cloned();
        if fuel == 0 {
            return trie_mk(key.clone(), val, Vec::new());
        }
        let mut cs: Vec<Obj> = self
            .children
            .get(&Key(key.clone()))
            .map_or_else(Vec::new, |cs| {
                cs.iter().map(|c| self.to_trie(c, fuel - 1)).collect()
            });
        crate::compiler_ir::qsort(&mut cs, &|a: &Obj, b: &Obj| {
            rt::name_hash(rt::trie_key(a)) < rt::name_hash(rt::trie_key(b))
        });
        trie_mk(key.clone(), val, cs)
    }

    /// The tree from the anonymous root, deep enough for every name (`depthBound`).
    fn finish(&self, names: &[Obj]) -> Obj {
        let fuel = names.iter().map(num_parts).max().unwrap_or(0);
        self.to_trie(&Obj::boxed(0), fuel)
    }
}

/// `ConstTrie.ofArrays names vals`: the tree mapping `names[i]` to `vals[i]`; of duplicate names,
/// the last occurrence wins.
pub fn of_arrays(names: &[Obj], vals: &[Obj]) -> Obj {
    let mut b = Builder::default();
    for (n, v) in names.iter().zip(vals) {
        b.values.insert(Key(n.clone()), v.clone());
        b.add_name(n);
    }
    b.finish(names)
}

/// `ConstTrie.ofNames names`: the tree holding `names` as keys (each value `()`).
pub fn of_names(names: &[Obj]) -> Obj {
    let mut b = Builder::default();
    for n in names {
        b.values.insert(Key(n.clone()), Obj::boxed(0));
        b.add_name(n);
    }
    b.finish(names)
}

/// A candidate of a merge: a module's index (a `Nat`) and its node for one name prefix.
type Cand = (Obj, Obj);

/// The candidates of an `Array (Nat × ConstTrie α)`.
fn cands_of(trees: &[Obj]) -> Vec<Cand> {
    trees.iter().map(unpair).collect()
}

/// One visit of `foldChildGroups`: a child key one candidate has (its module's index and node), or
/// the children several share (in module order).
enum Group {
    Single(Obj, Obj),
    Multi(Vec<Cand>),
}

/// `foldChildGroups cands`'s visits, in order: the children of `cands`' nodes sorted by (key hash,
/// module index) with Lean's `qsort`, each run of equal hashes split by key (`lastPartEq`, in case
/// of hash collisions) into its groups, in the order of their first child.
fn child_groups(cands: &[Cand]) -> Vec<Group> {
    let total = cands.iter().map(|(_, t)| trie_children(t).len()).sum();
    let mut all: Vec<(u64, &Obj, &Obj)> = Vec::with_capacity(total);
    for (i, t) in cands {
        for c in trie_children(t) {
            all.push((rt::name_hash(rt::trie_key(c)), i, c));
        }
    }
    crate::compiler_ir::qsort(&mut all, &|a: &(u64, &Obj, &Obj), b: &(u64, &Obj, &Obj)| {
        a.0 < b.0 || (a.0 == b.0 && Nat::cast_ref(a.1) < Nat::cast_ref(b.1))
    });
    let mut out = Vec::new();
    let mut idx = 0;
    while idx < all.len() {
        let (h0, i, c) = all[idx];
        idx += 1;
        if idx < all.len() && all[idx].0 == h0 {
            let mut groups: Vec<Vec<Cand>> = vec![vec![(i.clone(), c.clone())]];
            while idx < all.len() && all[idx].0 == h0 {
                let (_, i, c) = all[idx];
                let key = rt::trie_key(c);
                match groups
                    .iter()
                    .position(|g| rt::last_part_eq(rt::trie_key(&g[0].1), key))
                {
                    Some(gi) => groups[gi].push((i.clone(), c.clone())),
                    None => groups.push(vec![(i.clone(), c.clone())]),
                }
                idx += 1;
            }
            for mut g in groups {
                out.push(if g.len() == 1 {
                    let (i, c) = g.pop().expect("one child");
                    Group::Single(i, c)
                } else {
                    Group::Multi(g)
                });
            }
        } else {
            out.push(Group::Single(i.clone(), c.clone()));
        }
    }
    out
}

/// The `(value, module index)` entries of `cands` that hold a value for their prefix, in module
/// order.
fn entries_of(cands: &[Cand]) -> Vec<Obj> {
    cands
        .iter()
        .filter_map(|(i, t)| trie_val(t).map(|v| pair(v.clone(), i.clone())))
        .collect()
}

/// `ImportedConsts.collectDuplicates trees covered`: the names declared by more than one of the
/// modules' trees (`(index, tree)` pairs, in module order), each with its declarations in module
/// order (`Duplicate α`), walking only the prefixes several modules share. A prefix whose modules
/// share a bit of their `covered` masks (direct imports that checked them already) is skipped.
pub fn collect_duplicates(trees: &[Obj], covered: &[u64]) -> Vec<Obj> {
    let mut acc = Vec::new();
    if trees.len() >= 2 {
        collect_dups_aux(covered, Obj::boxed(0), &cands_of(trees), &mut acc);
    }
    acc
}

/// `collectDupsAux covered key cands acc`.
fn collect_dups_aux(covered: &[u64], key: Obj, cands: &[Cand], acc: &mut Vec<Obj>) {
    if !covered.is_empty() {
        let common = cands.iter().fold(u64::MAX, |m, (i, _)| {
            m & i.unbox().and_then(|i| covered.get(i)).copied().unwrap_or(0)
        });
        if common != 0 {
            return;
        }
    }
    let entries = entries_of(cands);
    if entries.len() > 1 {
        acc.push(Obj::new_ctor(0, [key, LArray::from_vec(entries).into_obj()], 0).finish());
    }
    // No duplicate hides below a single-module subtree.
    for g in child_groups(cands) {
        if let Group::Multi(g) = g {
            let k = rt::trie_key(&g[0].1).clone();
            collect_dups_aux(covered, k, &g, acc);
        }
    }
}

/// spec 015 FR73: whether the name `n`, where a module declares a constant and another one's code has a
/// function under it, is the latter: a name that looks like one the code generator makes
/// (`looksLikeCodegenName`), but for the boxed version of a function, `g._boxed`. Compiled code names that
/// in a closure alone, which the interpreter tells from a call (`Env::closed_over`): a call is of the
/// constant.
pub(crate) fn is_a_helper_s(n: &Name) -> bool {
    boxed_of(n).is_none() && slean_rt::containers::const_map::looks_like_codegen_name(n)
}

/// The `g` of a name `g._boxed`.
pub(crate) fn boxed_of(n: &Name) -> Option<&Name> {
    let c = n.as_obj().ctor().filter(|c| c.tag() == 1)?;
    let boxed = lean_obj::LString::cast_ref(c.field(1)).as_str() == "_boxed";
    boxed.then(|| Name::cast_ref(c.field(0)))
}

/// spec 015 FR73: a name of a module that the environment gives to another one
/// (`Environment.getModuleIdxFor?`), so that the environment finds that module's declaration under
/// it, or none, where the first one's code means its own: a helper the compiler named, which
/// nothing reserves (`P.word._closed_0`), when another module declares it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Taken {
    /// The module whose name it is, by its index.
    pub module: u32,
    /// Its place among the module's constants, or (`ir`) among its IR's `extraConstNames`.
    pub ir: bool,
    pub at: u32,
    /// The index of the module it is found in.
    pub by: u32,
}

/// A module's node for one name prefix in [`taken_names`]' walk: of its constants' tree, or (`ir`)
/// of its IR's extra names'.
#[derive(Clone, Copy)]
struct Side<'a> {
    module: u32,
    ir: bool,
    node: &'a Obj,
}

/// The names that several modules have and the environment gives to one ([`Taken`]): `consts` are
/// the modules' trees over their constants and `extra` those over their IR's extra names (`(index,
/// tree)` pairs, in module order), `at` a name's place in a module's constants or its IR's extra
/// names. A name is the first module's that has it as a constant, else the first one's that has it
/// among its extra names, for `g._boxed` the module of `g` before others; the other way round for a helper's
/// ([`is_a_helper_s`]). A constant two modules declare alike is not taken: a theorem or an axiom (`subsumesInfo`), which has no code. Only the prefixes
/// that several modules share are walked, where one of them has an extra name below.
pub fn taken_names(
    consts: &[Obj],
    extra: &[Obj],
    at: impl Fn(u32, bool, &Name) -> u32,
) -> Vec<Taken> {
    let root = |tree: &'_ Obj, ir: bool| {
        let (i, node) = unpair(tree);
        (i.unbox().expect("a module's index") as u32, ir, node)
    };
    let roots: Vec<(u32, bool, Obj)> = (consts.iter().map(|t| root(t, false)))
        .chain(extra.iter().map(|t| root(t, true)))
        .collect();
    let side = |r: &'_ (u32, bool, Obj)| (r.0, r.1);
    // (each with the module that the name above it is given to)
    let mut work: Vec<(Option<u32>, Vec<Side<'_>>)> = vec![(
        None,
        (roots.iter())
            .map(|r| {
                let (module, ir) = side(r);
                Side {
                    module,
                    ir,
                    node: &r.2,
                }
            })
            .collect(),
    )];
    let mut taken = Vec::new();
    while let Some((above, sides)) = work.pop() {
        let named = |s: &&Side<'_>| trie_val(s.node).is_some();
        // (none where nothing is imported)
        let Some(any) = sides.first() else {
            break;
        };
        let name = Name::cast_ref(rt::trie_key(any.node));
        let first = |ir: bool| {
            let of = sides.iter().filter(named).filter(|s| s.ir == ir);
            of.min_by_key(|s| s.module)
        };
        let its = || {
            let of = above.filter(|_| boxed_of(name).is_some())?;
            (sides.iter().filter(named)).find(|s| s.ir && s.module == of)
        };
        let by = if is_a_helper_s(name) {
            first(true).or(first(false))
        } else {
            first(false).or_else(its).or(first(true))
        };
        if let Some(by) = by {
            for s in sides.iter().filter(named) {
                if s.module != by.module && (s.ir || by.ir) {
                    taken.push(Taken {
                        module: s.module,
                        ir: s.ir,
                        at: at(s.module, s.ir, name),
                        by: by.module,
                    });
                }
            }
        }
        let mut below: Vec<(u64, Side<'_>)> = Vec::new();
        for s in &sides {
            let node = |node| (rt::name_hash(rt::trie_key(node)), Side { node, ..*s });
            below.extend(trie_children(s.node).iter().map(node));
        }
        below.sort_unstable_by_key(|(hash, s)| (*hash, s.module, s.ir));
        for run in below.chunk_by(|a, b| a.0 == b.0) {
            let mut run: Vec<Side<'_>> = run.iter().map(|(_, s)| *s).collect();
            while let Some(first) = run.first() {
                let key = rt::trie_key(first.node);
                let same = |s: &Side<'_>| rt::last_part_eq(rt::trie_key(s.node), key);
                let (group, others): (Vec<Side<'_>>, Vec<Side<'_>>) =
                    run.iter().partition(|s| same(s));
                let several = group.iter().any(|s| s.module != group[0].module);
                if several && group.iter().any(|s| s.ir) {
                    work.push((by.map(|by| by.module), group));
                }
                run = others;
            }
        }
    }
    taken.sort_unstable();
    taken
}

/// `mergeLazy resolve key cands`: a single candidate's own node (`mod`), else a `lazy` node whose
/// entry `resolve` picks among the candidates' (when there are several) and whose children merge
/// on first access.
fn merge_lazy(resolve: &Obj, key: Obj, cands: &[Cand]) -> Obj {
    if let [(i, t)] = cands {
        return Obj::new_ctor(0, [i.clone(), t.clone()], 0).finish();
    }
    let entries = entries_of(cands);
    let entry = if entries.len() < 2 {
        option(entries.into_iter().next())
    } else {
        Closure::cast_ref(resolve).apply1(LArray::from_vec(entries).into_obj())
    };
    let cands = LArray::from_vec(
        cands
            .iter()
            .map(|(i, t)| pair(i.clone(), t.clone()))
            .collect(),
    );
    let children = Closure::from_fn_with([resolve.clone(), cands.into_obj()], 1, |caps, _| {
        let cands = cands_of(LArray::<Obj>::cast_ref(&caps[1]).as_slice());
        LArray::from_vec(expand_lazy(&caps[0], &cands)).into_obj()
    });
    Obj::new_ctor(2, [key, entry, mk_thunk(children.into_obj())], 0).finish()
}

/// `mergeLazy.expandLazy resolve cands`: the merged children, single-module ones borrowed as they
/// are.
fn expand_lazy(resolve: &Obj, cands: &[Cand]) -> Vec<Obj> {
    child_groups(cands)
        .into_iter()
        .map(|g| match g {
            Group::Single(i, c) => Obj::new_ctor(0, [i, c], 0).finish(),
            Group::Multi(g) => {
                let k = rt::trie_key(&g[0].1).clone();
                merge_lazy(resolve, k, &g)
            }
        })
        .collect()
}

/// `ImportedConsts.mergeModuleTreesLazy trees resolve`: the modules' trees (`(index, tree)` pairs,
/// in module order) merged into one `ImportedConsts`, without a cache, each node's entry and
/// children merged on first access; `resolve` (a closure from `Array (α × Nat)` to `Option (α ×
/// Nat)`) picks the entry of a name several modules declare.
pub fn merge_module_trees_lazy(trees: &[Obj], resolve: &Obj) -> Obj {
    let tree = merge_lazy(resolve, Obj::boxed(0), &cands_of(trees));
    Obj::new_ctor(0, [Obj::boxed(0), tree], 0).finish()
}

/// The default `resolve` of `mergeModuleTreesLazy`, `(·[0]?)`: the first module's entry.
pub fn first_entry() -> Obj {
    Closure::from_fn(1, |args| {
        option(
            LArray::<Obj>::cast_ref(&args[0])
                .as_slice()
                .first()
                .cloned(),
        )
    })
    .into_obj()
}

/// `ImportedConsts.withCache t`: `t` with a fresh lookup cache of its own, freed with it.
pub fn with_cache(t: &Obj) -> Obj {
    let tree = t.ctor().expect("an ImportedConsts").field(1).clone();
    Obj::new_ctor(0, [option(Some(LookupCache::new_object())), tree], 0).finish()
}

lean_obj::lean_const! {
    /// `LookupCacheImpl` (private): the opaque `NonemptyType` behind `LookupCache`, whose compiled
    /// value is irrelevant (`ret ◾`).
    #[lean_obj::lean_export("_private.Lean.ConstTrie.0.Lean.LookupCacheImpl", module = "Lean.ConstTrie")]
    pub c_lookup_cache_impl "_private.Lean.ConstTrie.0.Lean.LookupCacheImpl" = { lean_obj::cst::boxed(0) }
}

#[lean_obj::lean_export("Lean.ConstTrie.ofArrays", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn const_trie_of_arrays(names: &LArray<Name>, vals: &LArray<Obj>) -> Obj {
    of_arrays(
        LArray::<Obj>::cast_ref(names.as_obj()).as_slice(),
        vals.as_slice(),
    )
}

#[lean_obj::lean_export("Lean.ConstTrie.ofNames", boxed)]
pub fn const_trie_of_names(names: &LArray<Name>) -> Obj {
    of_names(LArray::<Obj>::cast_ref(names.as_obj()).as_slice())
}

#[lean_obj::lean_export("Lean.ConstTrie.mk", erased = [0], boxed, red_arg(x1, x2 borrowed, x3), red_arg_boxed)]
pub fn const_trie_mk(key: Name, val: &Obj, children: LArray<Obj>) -> Obj {
    let val = val.ctor().map(|c| c.field(0).clone());
    trie_mk(key.into_obj(), val, children.as_slice().to_vec())
}

#[lean_obj::lean_export("Lean.ConstTrie.find?", erased = [0], boxed, red_arg(x1 borrowed, x2), red_arg_boxed)]
pub fn const_trie_find(t: &Obj, n: Name) -> Obj {
    option(rt::trie_find(t, &n).cloned())
}

#[lean_obj::lean_export("Lean.ImportedConsts.collectDuplicates", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn imported_consts_collect_duplicates(
    trees: &LArray<Obj>,
    covered: &LArray<Obj>,
) -> LArray<Obj> {
    // `Array UInt64`: each mask a boxed `UInt64` (its 8 scalar bytes).
    let covered: Vec<u64> = covered
        .iter()
        .map(|m| m.ctor().map_or(0, |c| c.u64(0)))
        .collect();
    LArray::from_vec(collect_duplicates(trees.as_slice(), &covered))
}

#[lean_obj::lean_export("Lean.ImportedConsts.mergeModuleTreesLazy", erased = [0], red_arg(x1, x2))]
pub fn imported_consts_merge_module_trees_lazy(trees: LArray<Obj>, resolve: Obj) -> Obj {
    merge_module_trees_lazy(trees.as_slice(), &resolve)
}

#[lean_obj::lean_export("Lean.ImportedConsts.withCache", erased = [0], world, boxed, red_arg(x1, void), red_arg_boxed)]
pub fn imported_consts_with_cache(t: Obj) -> Obj {
    with_cache(&t)
}

#[lean_obj::lean_export("Lean.ImportedConsts.empty", erased = [0], red_arg(void), red_arg_boxed)]
pub fn imported_consts_empty() -> Obj {
    slean_rt::containers::const_map::empty_imported_obj()
}

#[lean_obj::lean_export("Lean.ImportedConsts.find?", erased = [0], red_arg(x1, x2))]
pub fn imported_consts_find(t: Obj, n: Name) -> Obj {
    option(rt::find_val(&t, &n).cloned())
}

#[lean_obj::lean_export("Lean.ImportedConsts.findEntry?", erased = [0], red_arg(x1, x2))]
pub fn imported_consts_find_entry(t: Obj, n: Name) -> Obj {
    rt::find_entry(&t, &n)
}

/// `ImportedConsts.findEntryCore t n := t.findEntry? n` (private, Lean/ConstMap.lean, v4.37,
/// `@[export lean_imported_consts_find_entry_core]`: const_cache.cpp's lookup on a cache miss,
/// both arguments owned).
#[lean_obj::lean_export(
    "_private.Lean.ConstMap.0.Lean.ImportedConsts.findEntryCore",
    symbol = "lean_imported_consts_find_entry_core"
)]
pub fn imported_consts_find_entry_core(t: Obj, n: Name) -> Obj {
    rt::find_entry(&t, &n)
}

/// `ImportedConsts.findExtraEntryCore t n := t.findEntry? n` (private, Lean/ConstTrie.lean, v4.37,
/// `@[export lean_imported_extra_consts_find_entry_core]`, the extra constants' lookup).
#[lean_obj::lean_export(
    "_private.Lean.ConstTrie.0.Lean.ImportedConsts.findExtraEntryCore",
    symbol = "lean_imported_extra_consts_find_entry_core"
)]
pub fn imported_consts_find_extra_entry_core(t: Obj, n: Name) -> Obj {
    rt::find_entry(&t, &n)
}
