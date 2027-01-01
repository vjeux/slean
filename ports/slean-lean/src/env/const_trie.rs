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
use slean_base::hash::table::FxHashSet;
use slean_base::names;
use slean_rt::containers::const_trie::{self as rt, LookupCache};
use slean_rt::containers::name::hash_of as name_hash;

lean_obj::import! {
    /// `Thunk.mk fn` (lean.h's `lean_mk_thunk`): a thunk whose value `fn ()` computes on first
    /// access.
    fn mk_thunk(f: Obj) -> Obj = "lean_mk_thunk";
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

/// A name of which the module's tree `t` doesn't say what its lists do: one that a search doesn't find, or finds with another value than
/// its object of `vals` (none given: of any), or one that the tree has and `names` hasn't, or that it has twice.
pub fn another_s(t: &Obj, names: &[Obj], vals: Option<&[Obj]>) -> Option<Obj> {
    let not_found = names.iter().enumerate().find(|(i, n)| {
        let found = rt::trie_find(t, Name::cast_ref(n));
        let is = |v: &Obj| vals.is_none_or(|vals| vals.get(*i).is_some_and(|c| c.ptr_eq(v)));
        !found.is_some_and(is)
    });
    if let Some((_, n)) = not_found {
        return Some(n.clone());
    }
    let listed: FxHashSet<rt::Key> = names.iter().map(|n| rt::Key(n.clone())).collect();
    // (each name once: a file that no Lean wrote can have a node below several)
    let mut seen = FxHashSet::default();
    let mut left = vec![t];
    while let Some(t) = left.pop() {
        let key = rt::Key(rt::trie_key(t).clone());
        let is = trie_val(t).is_none() || listed.contains(&key);
        if !seen.insert(key) || !is {
            return Some(rt::trie_key(t).clone());
        }
        left.extend(trie_children(t));
    }
    None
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
            all.push((name_hash(rt::trie_key(c)), i, c));
        }
    }
    slean_base::sort::qsort(&mut all, |a: &(u64, &Obj, &Obj), b: &(u64, &Obj, &Obj)| {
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

/// spec 015 FR73: a name of a module that the environment gives to another one
/// (`Environment.getModuleIdxFor?`), so that the environment finds that module's declaration under
/// it, or none: a helper the compiler named, which nothing reserves (`P.word._closed_0`), when another
/// module declares it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Taken {
    /// The module whose name it is, by its index.
    pub module: u32,
    /// The index of the module it is found in.
    pub by: u32,
    /// The name. (A copy: the modules' objects go with their regions.)
    pub name: names::Name,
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
/// tree)` pairs, in module order). A name is the first module's that has it as a constant, else the
/// first one's that has it among its extra names; the other way round for one that looks like the
/// compiler's (`looksLikeCodegenName`). A constant two modules declare alike is not taken: a theorem or
/// an axiom (`subsumesInfo`), which has no code. Only the prefixes that several modules share are
/// walked, where one of them has an extra name below.
pub fn taken_names(consts: &[Obj], extra: &[Obj]) -> Vec<Taken> {
    let root = |tree: &'_ Obj, ir: bool| {
        let (i, node) = unpair(tree);
        (i.unbox().expect("a module's index") as u32, ir, node)
    };
    let roots: Vec<(u32, bool, Obj)> = (consts.iter().map(|t| root(t, false)))
        .chain(extra.iter().map(|t| root(t, true)))
        .collect();
    let mut sides = Vec::with_capacity(roots.len());
    for (module, ir, node) in &roots {
        let (module, ir) = (*module, *ir);
        sides.push(Side { module, ir, node });
    }
    let mut work: Vec<Vec<Side<'_>>> = vec![sides];
    let mut taken = Vec::new();
    while let Some(sides) = work.pop() {
        let named = |s: &&Side<'_>| trie_val(s.node).is_some();
        // (none where nothing is imported)
        let Some(any) = sides.first() else {
            break;
        };
        let name = Name::cast_ref(rt::trie_key(any.node));
        let first = |ir: bool| {
            let of = sides.iter().filter(named).filter(|s| s.ir == ir);
            // order: a module has one node for a name on each side
            of.min_by_key(|s| s.module)
        };
        let made = slean_rt::containers::const_map::looks_like_codegen_name(name);
        let by = first(made).or(first(!made));
        if let Some(by) = by {
            for s in sides.iter().filter(named) {
                if s.module != by.module && (s.ir || by.ir) {
                    taken.push(Taken {
                        module: s.module,
                        by: by.module,
                        name: lean_types::names::kept(name),
                    });
                }
            }
        }
        let mut below: Vec<(u64, Side<'_>)> = Vec::new();
        for s in &sides {
            let node = |node| (name_hash(rt::trie_key(node)), Side { node, ..*s });
            below.extend(trie_children(s.node).iter().map(node));
        }
        // order: names of one hash in one module come one after the other, each with its own (`last_part_eq`)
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
                    work.push(group);
                }
                run = others;
            }
        }
    }
    // order: a module's own stay in the order in which they were found
    taken.sort_by_key(|t| t.module);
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
#[lean_obj::lean_export("Lean.ImportedConsts.withCache", erased = [0], world, lends = [1], boxed, red_arg(x1, void), red_arg_boxed)]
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
    rt::of_arrays(
        LArray::<Obj>::cast_ref(names.as_obj()).as_slice(),
        vals.as_slice(),
    )
}

#[lean_obj::lean_export("Lean.ConstTrie.ofNames", boxed)]
pub fn const_trie_of_names(names: &LArray<Name>) -> Obj {
    rt::of_names(LArray::<Obj>::cast_ref(names.as_obj()).as_slice())
}

#[lean_obj::lean_export("Lean.ConstTrie.mk", erased = [0], boxed, red_arg(x1, x2 borrowed, x3), red_arg_boxed)]
pub fn const_trie_mk(key: Name, val: &Obj, children: LArray<Obj>) -> Obj {
    let val = val.ctor().map(|c| c.field(0).clone());
    rt::trie_mk(key.into_obj(), val, children)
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

#[lean_obj::lean_export("Lean.ImportedConsts.empty", erased = [0], red_arg(void), red_arg_boxed)]
pub fn imported_consts_empty() -> Obj {
    slean_rt::containers::const_map::empty_imported_obj()
}

#[lean_obj::lean_export("Lean.ImportedConsts.find?", erased = [0], red_arg(x1, x2))]
pub fn imported_consts_find(t: Obj, n: Name) -> Obj {
    slean_rt::containers::asked::name(&n);
    option(rt::find_val(&t, &n).cloned())
}

#[lean_obj::lean_export("Lean.ImportedConsts.findEntry?", erased = [0], red_arg(x1, x2))]
pub fn imported_consts_find_entry(t: Obj, n: Name) -> Obj {
    slean_rt::containers::asked::name(&n);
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
    slean_rt::containers::asked::name(&n);
    rt::find_entry(&t, &n)
}

/// `ImportedConsts.findExtraEntryCore t n := t.findEntry? n` (private, Lean/ConstTrie.lean, v4.37,
/// `@[export lean_imported_extra_consts_find_entry_core]`, the extra constants' lookup).
#[lean_obj::lean_export(
    "_private.Lean.ConstTrie.0.Lean.ImportedConsts.findExtraEntryCore",
    symbol = "lean_imported_extra_consts_find_entry_core"
)]
pub fn imported_consts_find_extra_entry_core(t: Obj, n: Name) -> Obj {
    slean_rt::containers::asked::name(&n);
    rt::find_entry(&t, &n)
}
