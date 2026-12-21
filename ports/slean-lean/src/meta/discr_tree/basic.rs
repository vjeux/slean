//! Port of Lean v4.37.0's `src/Lean/Meta/DiscrTree/Basic.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0) on SAFETY.md's safe API: the order of keys (`Key.lt`), the `noindex`
//! annotation, and insertion (`empty`, `insertKeyValue` and its `createNodes`/`insertAux`/
//! `insertVal`), which the unspecialized callers (every start-up registration) reach. Insertion
//! updates exclusive nodes, child arrays and pairs in place, as Lean's compiled code reuses them.
//! The formatting functions and `keysAsPattern` stay Lean's.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use lean_types::lean::meta::discr_tree::types::{Key, KeyView};

crate::static_name! {
    N_NOINDEX = "noindex";
}

/// `mkNoindexAnnotation e`.
pub fn mk_noindex_annotation(e: Expr) -> Expr {
    crate::data::vocab::expr3::mk_annotation(N_NOINDEX.get().clone(), e)
}

/// `hasNoindexAnnotation e`.
pub fn has_noindex_annotation(e: &Expr) -> bool {
    crate::data::vocab::expr3::annotation_q(N_NOINDEX.get(), e)
        .get()
        .is_some()
}

/// The constructor index of a key (`Key.ctorIdx`).
fn key_ctor_idx(k: &Key) -> u8 {
    match k.view() {
        KeyView::Star => 0,
        KeyView::Other => 1,
        KeyView::Lit { .. } => 2,
        KeyView::Fvar { .. } => 3,
        KeyView::Const { .. } => 4,
        KeyView::Arrow => 5,
        KeyView::Proj { .. } => 6,
        _ => unreachable!("Key: a constructor"),
    }
}

/// `Key.lt`: the order of a node's children.
pub fn key_lt(a: &Key, b: &Key) -> bool {
    match (a.view(), b.view()) {
        (KeyView::Lit { a0: v1 }, KeyView::Lit { a0: v2 }) => lit_lt(v1, v2),
        (KeyView::Fvar { a0: n1, a1: x1 }, KeyView::Fvar { a0: n2, a1: x2 }) => {
            name_quick_lt(n1.name(), n2.name()) || (n1 == n2 && x1 < x2)
        }
        (KeyView::Const { a0: n1, a1: x1 }, KeyView::Const { a0: n2, a1: x2 }) => {
            name_quick_lt(n1, n2) || (n1 == n2 && x1 < x2)
        }
        (
            KeyView::Proj {
                a0: s1,
                a1: i1,
                a2: x1,
            },
            KeyView::Proj {
                a0: s2,
                a1: i2,
                a2: x2,
            },
        ) => name_quick_lt(s1, s2) || (s1 == s2 && i1 < i2) || (s1 == s2 && i1 == i2 && x1 < x2),
        _ => key_ctor_idx(a) < key_ctor_idx(b),
    }
}

/// `v₁ < v₂` on literals (`Literal.lt`).
fn lit_lt(a: &Literal, b: &Literal) -> bool {
    crate::data::vocab::expr_odb::entries::literal_lt(a, b)
}

// -------------------------------------------------------------------------------------------------
// Insertion

use lean_obj::{LArray, Obj, Value};
use lean_types::lean::meta::discr_tree::types::{DiscrTree, Trie};

type Child = lean_types::Prod<Key, Trie<Obj>>;

/// `k₁ == k₂` for keys (the derived `BEq Key`).
fn key_beq(a: &Key, b: &Key) -> bool {
    use slean_rt::containers::Key as _;
    a.key_eq(b)
}

/// `createNodes keys v i`: the chain of `keys[i:]` ending in the node holding `v`.
fn create_nodes(keys: &LArray<Key>, v: &Obj, i: usize) -> Trie<Obj> {
    // v4.37: `.suffix keys i v`, one node for the whole tail. `getMatch` takes the subterm at a
    // star key of a suffix without computing the subterm's key (`matchesSuffix`), so the trie's
    // shape decides which keys a lookup computes, as well as what it finds.
    {
        use lean_types::lean::meta::discr_tree::types::TrieApi as _;
        Trie::suffix(keys.clone(), lean_obj::Nat::small(i), v.clone())
    }
}

/// `Name.quickLt a b`: lean-containers' `quickCmp` directly (the same function slean-data's
/// export wraps), without an export crossing per key comparison.
fn name_quick_lt(a: &lean_types::init::prelude::Name, b: &lean_types::init::prelude::Name) -> bool {
    slean_rt::containers::name::quick_cmp(a, b) == std::cmp::Ordering::Less
}

/// The values' `BEq`: Lean's instance (the closure `BEq.beq`, a trivial structure) or a Rust
/// equality with the same meaning.
type Beq<'a> = &'a dyn Fn(&Obj, &Obj) -> bool;

/// `insertVal vs v`: `v` replaces the first element `v == vs[i]`, or is pushed.
fn insert_val(beq: Beq<'_>, vs: LArray<Obj>, v: Obj) -> LArray<Obj> {
    for i in 0..vs.len() {
        let e = vs.get(i).unwrap_or_else(|| unreachable!());
        if beq(&v, e) {
            return vs.set(i, v);
        }
    }
    vs.push(v)
}

/// `as.insertIdx i v` (push, then swap down to `i`).
fn insert_idx(arr: LArray<Child>, i: usize, v: Child) -> LArray<Child> {
    let mut arr = arr;
    arr.make_mut().insert(i, v);
    arr
}

/// `as.modifyM i f`: the element taken out (exclusive while `f` runs), then put back.
fn modify(arr: LArray<Child>, i: usize, f: impl FnOnce(Child) -> Child) -> LArray<Child> {
    let mut arr = arr;
    {
        let mut m = arr.make_mut();
        let e = m.take(i);
        m.set(i, f(e));
    }
    arr
}

/// `Array.binInsertM (fun a b => a.1 < b.1) merge add as (k, _)`, at `Id`. The search compares
/// borrowed keys (no reference-count traffic on the children it reads), then updates the array.
fn bin_insert_m(
    arr: LArray<Child>,
    k: &Key,
    merge: impl FnOnce(Child) -> Child,
    add: impl FnOnce() -> Child,
) -> LArray<Child> {
    enum Act {
        Push,
        Insert(usize),
        Modify(usize),
    }
    let act = {
        use lean_types::ProdApi as _;
        let key_at = |i: usize| -> &Key {
            arr.get(i)
                .map(|p| p.fst())
                .unwrap_or_else(|| unreachable!())
        };
        let n = arr.len();
        if n == 0 {
            Act::Push
        } else if key_lt(k, key_at(0)) {
            Act::Insert(0)
        } else if !key_lt(key_at(0), k) {
            Act::Modify(0)
        } else if key_lt(key_at(n - 1), k) {
            Act::Push
        } else if !key_lt(k, key_at(n - 1)) {
            Act::Modify(n - 1)
        } else {
            // `binInsertAux`: `as[lo] < k < as[hi]`.
            let (mut lo, mut hi) = (0usize, n - 1);
            loop {
                let mid = (lo + hi) / 2;
                let mid_key = key_at(mid);
                if key_lt(mid_key, k) {
                    if mid == lo {
                        break Act::Insert(lo + 1);
                    }
                    lo = mid;
                } else if key_lt(k, mid_key) {
                    hi = mid;
                } else {
                    break Act::Modify(mid);
                }
            }
        }
    };
    match act {
        Act::Push => arr.push(add()),
        Act::Insert(i) => insert_idx(arr, i, add()),
        Act::Modify(i) => modify(arr, i, merge),
    }
}

/// The two object fields of an exclusive (or freshly copied) constructor, moved out.
fn take2(o: Obj) -> (Obj, Obj) {
    let mut o = o;
    let mut c = o.make_mut().unwrap_or_else(|| unreachable!());
    (c.take(0), c.take(1))
}

/// `insertAux keys v i t`. An exclusive node is updated in place (its fields moved out and
/// back), as compiled code reuses the matched constructor's memory (`reset`/`reuse`); a shared one
/// is copied first (`make_mut`).
fn insert_aux(beq: Beq<'_>, keys: &LArray<Key>, v: &Obj, i: usize, t: Trie<Obj>) -> Trie<Obj> {
    use crate::meta::discr_tree::types::{
        TrieCase as TrieView, discr_trie_force, discr_trie_node, discr_trie_view,
    };
    // v4.37's lazily merged module roots (`Trie.lazy`) are forced first; an expanded trie is
    // already a chain or a node and stays as it is.
    let forced = match discr_trie_force(&t) {
        std::borrow::Cow::Borrowed(_) => None,
        std::borrow::Cow::Owned(forced) => Some(forced),
    };
    let t = forced.unwrap_or(t);
    let chain_key_matches = match discr_trie_view(&t) {
        TrieView::Chain { key: k, .. } => Some(
            i < keys.len() && {
                let ki = keys.get(i).unwrap_or_else(|| unreachable!());
                key_beq(ki, k)
            },
        ),
        _ => None,
    };
    match chain_key_matches {
        Some(true) => {
            // `.chain k c` with `keys[i] == k`: `.chain k (insertAux keys v (i+1) c)`.
            let mut o = t.into_obj();
            {
                let mut c = o.make_mut().unwrap_or_else(|| unreachable!());
                let child = Trie::<Obj>::from_obj(c.take(1));
                c.set(1, insert_aux(beq, keys, v, i + 1, child).into_obj());
            }
            Trie::from_obj(o)
        }
        Some(false) => {
            let (k, c) = take2(t.into_obj());
            let (k, c) = (Key::from_obj(k), Trie::<Obj>::from_obj(c));
            if i < keys.len() {
                let ki = keys.get(i).cloned().unwrap_or_else(|| unreachable!());
                let x = || Child::new(ki.clone(), create_nodes(keys, v, i + 1));
                let arr = bin_insert_m(LArray::from_vec(vec![Child::new(k, c)]), &ki, |_| x(), x);
                discr_trie_node(LArray::new(), arr)
            } else {
                discr_trie_node(
                    LArray::from_vec(vec![v.clone()]),
                    LArray::from_vec(vec![Child::new(k, c)]),
                )
            }
        }
        None => {
            // `.node vs cs`: the child for `keys[i]` merged or added, or `v` inserted at the end.
            let mut o = t.into_obj();
            {
                let mut c = o.make_mut().unwrap_or_else(|| unreachable!());
                if i < keys.len() {
                    let k = keys.get(i).cloned().unwrap_or_else(|| unreachable!());
                    let k2 = k.clone();
                    let cs = LArray::<Child>::from_obj(c.take(1));
                    let cs = bin_insert_m(
                        cs,
                        &k,
                        |p| {
                            // `(k, insertAux keys v (i+1) s)`, the pair updated in place. It gets
                            // `k`, the inserted path's own key object, as in Lean (equal to the
                            // old key, but another object).
                            let mut p = p.into_obj();
                            {
                                let mut pc = p.make_mut().unwrap_or_else(|| unreachable!());
                                let s = Trie::<Obj>::from_obj(pc.take(1));
                                pc.set(0, k2.into_obj());
                                pc.set(1, insert_aux(beq, keys, v, i + 1, s).into_obj());
                            }
                            Child::from_obj(p)
                        },
                        || Child::new(k.clone(), create_nodes(keys, v, i + 1)),
                    );
                    c.set(1, cs.into_obj());
                } else {
                    let vs = LArray::<Obj>::from_obj(c.take(0));
                    c.set(0, insert_val(beq, vs, v.clone()).into_obj());
                }
            }
            Trie::from_obj(o)
        }
    }
}

/// `DiscrTree.empty`: `{ root := {} }`.
pub fn empty() -> DiscrTree<Obj> {
    use slean_rt::containers::PersistentHashMapExt as _;
    DiscrTree::mk(lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty())
}

/// `d.insertKeyValue keys v` with `[BEq α]` given as `beq`: the root's entry for `keys[0]`
/// created, or the rest of the keys inserted below it. An empty key sequence panics with Lean's
/// message and gives the empty tree (`default`).
pub fn insert_key_value(beq: Obj, d: DiscrTree<Obj>, keys: &LArray<Key>, v: Obj) -> DiscrTree<Obj> {
    let beq = lean_obj::closure::Closure::from_obj(beq);
    let eq = |a: &Obj, b: &Obj| beq.apply2(a.clone(), b.clone()).unbox() == Some(1);
    insert_key_value_with(&eq, d, keys, v)
}

/// `d.insertKeyValue keys v` with a Rust equality for the values (`BEq.beq` of the caller's
/// instance, which compiled callers specialize).
pub fn insert_key_value_with(
    beq: Beq<'_>,
    d: DiscrTree<Obj>,
    keys: &LArray<Key>,
    v: Obj,
) -> DiscrTree<Obj> {
    use slean_rt::containers::PersistentHashMapExt as _;
    if keys.is_empty() {
        let _: lean_obj::Nat = lean_types::externs::init::prelude::panic_core(
            &lean_types::init::prelude::Inhabited::mk(lean_obj::Nat::small(0)),
            lean_obj::LString::new(
                "PANIC at Lean.Meta.DiscrTree.insertKeyValue Lean.Meta.DiscrTree.Basic:209:23: invalid key sequence",
            ),
        );
        return empty();
    }
    let k = keys.get(0).cloned().unwrap_or_else(|| unreachable!());
    let root =
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Key, Trie<Obj>>::from_obj(
            d.into_obj(),
        );
    let root = root.alter(k, |o| match o {
        None => Some(create_nodes(keys, &v, 1)),
        Some(c) => Some(insert_aux(beq, keys, &v, 1, c)),
    });
    DiscrTree::mk(root)
}

// ## Module roots: per-module trees, merged lazily on import

/// A values' `BEq` that a lazily merged node keeps until it is forced: Lean's instance (the closure
/// `BEq.beq`) or a Rust equality with the same meaning.
#[derive(Clone)]
pub enum ValueBeq {
    Lean(lean_obj::Shared<Obj>),
    Rust(fn(&Obj, &Obj) -> bool),
}

impl ValueBeq {
    /// Lean's `BEq α` instance, as a generic function receives it.
    pub fn lean(beq: Obj) -> ValueBeq {
        ValueBeq::Lean(lean_obj::Shared::new(beq))
    }

    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        match self {
            ValueBeq::Lean(beq) => {
                lean_obj::closure::Closure::cast_ref(beq.get())
                    .apply2(a.clone(), b.clone())
                    .unbox()
                    == Some(1)
            }
            ValueBeq::Rust(eq) => eq(a, b),
        }
    }
}

lean_obj::import! {
    fn mk_thunk(f: Obj) -> Obj = "lean_mk_thunk";
}

/// `moduleRootsOf entries`: the entries inserted in order, and the root's children, listed in the
/// order of their keys' last insertion, in the form `ofModuleRoots` takes (e.g. for storing the
/// tree of a single module in its olean).
pub fn module_roots_of(beq: &ValueBeq, entries: &[(LArray<Key>, Obj)]) -> LArray<Child> {
    use slean_rt::containers::PersistentHashMapExt as _;
    let eq = |a: &Obj, b: &Obj| beq.eq(a, b);
    let mut d = empty();
    // `last`: each root key and the index of its last insertion.
    let mut last: Vec<(Key, usize)> = Vec::new();
    for (i, (ks, v)) in entries.iter().enumerate() {
        if let Some(k) = ks.get(0) {
            match last.iter_mut().find(|(k2, _)| key_beq(k2, k)) {
                Some(e) => e.1 = i,
                None => last.push((k.clone(), i)),
            }
        }
        d = insert_key_value_with(&eq, d, ks, v.clone());
    }
    last.sort_by_key(|(_, i)| *i);
    let root =
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Key, Trie<Obj>>::from_obj(
            d.into_obj(),
        );
    LArray::from_vec(
        last.into_iter()
            .map(|(k, _)| {
                let t = root.find(&k).cloned().unwrap_or_else(|| {
                    crate::meta::discr_tree::types::discr_trie_node(LArray::new(), LArray::new())
                });
                Child::new(k, t)
            })
            .collect(),
    )
}

/// `groupByKey ts`: the tries grouped by key, each group in the given order, the groups in the
/// order in which their keys are last encountered.
fn group_by_key(ts: &[LArray<Child>]) -> Vec<(Key, Vec<Trie<Obj>>)> {
    use lean_types::ProdApi as _;
    // Each group with the position of its last trie.
    let mut groups: Vec<(Key, Vec<Trie<Obj>>, usize)> = Vec::new();
    let mut pos = 0;
    for cs in ts {
        for p in cs.iter() {
            let (k, c) = (p.fst(), p.snd());
            match groups.iter_mut().find(|(k2, _, _)| key_beq(k, k2)) {
                Some(g) => {
                    g.1.push(c.clone());
                    g.2 = pos;
                }
                None => groups.push((k.clone(), vec![c.clone()], pos)),
            }
            pos += 1;
        }
    }
    groups.sort_by_key(|g| g.2);
    groups.into_iter().map(|(k, g, _)| (k, g)).collect()
}

/// `Trie.unfold t`: the values and children of `t`, the first key of a `suffix` unfolded. A `lazy`
/// node is unreachable: the merged tries come from module roots.
fn unfold(t: &Trie<Obj>) -> (LArray<Obj>, LArray<Child>) {
    use crate::meta::discr_tree::types::{TrieCase, discr_trie_force, discr_trie_view};
    if matches!(discr_trie_view(t), TrieCase::Lazy { .. }) {
        unreachable!("Lean.Meta.DiscrTree.Trie.unfold: a lazy node");
    }
    match discr_trie_view(discr_trie_force(t).as_ref()) {
        TrieCase::Chain { key, child } => (
            LArray::new(),
            LArray::from_vec(vec![Child::new(key.clone(), child.clone())]),
        ),
        TrieCase::Node { vs, children } => (vs.clone(), children.clone()),
        _ => unreachable!("a forced trie is a chain or a node"),
    }
}

/// `mergeTries ts`: the tries of several modules, given in module order, merged as if their
/// entries had been inserted in this order. Only the root node is merged eagerly (`mergeGroup`).
fn merge_tries(beq: &ValueBeq, ts: &[Trie<Obj>]) -> Trie<Obj> {
    let eq = |a: &Obj, b: &Obj| beq.eq(a, b);
    let nodes: Vec<(LArray<Obj>, LArray<Child>)> = ts.iter().map(unfold).collect();
    // `insertVal` replaces equal values in place, so the values of a single trie need no
    // re-insertion.
    let mut vs: LArray<Obj> = LArray::new();
    for (tvs, _) in &nodes {
        vs = if vs.is_empty() {
            tvs.clone()
        } else {
            tvs.iter().fold(vs, |vs, v| insert_val(&eq, vs, v.clone()))
        };
    }
    let children: Vec<LArray<Child>> = nodes.into_iter().map(|(_, cs)| cs).collect();
    let mut groups = group_by_key(&children);
    // `qsort (·.1 < ·.1)`: the grouped keys are distinct, so any sort gives its order.
    groups.sort_by(|a, b| {
        if key_lt(&a.0, &b.0) {
            std::cmp::Ordering::Less
        } else if key_lt(&b.0, &a.0) {
            std::cmp::Ordering::Greater
        } else {
            std::cmp::Ordering::Equal
        }
    });
    let cs: Vec<Child> = groups
        .into_iter()
        .map(|(k, g)| Child::new(k, merge_group(beq, g)))
        .collect();
    if vs.is_empty() && cs.len() == 1 {
        use lean_types::ProdApi as _;
        let c = &cs[0];
        crate::meta::discr_tree::types::discr_trie_chain(c.fst().clone(), c.snd().clone())
    } else {
        crate::meta::discr_tree::types::discr_trie_node(vs, LArray::from_vec(cs))
    }
}

/// `mergeGroup g`: the tries of a group merged on first access, a trie alone in its group shared.
fn merge_group(beq: &ValueBeq, g: Vec<Trie<Obj>>) -> Trie<Obj> {
    use lean_types::lean::meta::discr_tree::types::TrieApi as _;
    if g.len() == 1 {
        return g.into_iter().next().unwrap_or_else(|| unreachable!());
    }
    let (beq, g) = (beq.clone(), lean_obj::Shared::new(LArray::from_vec(g)));
    let f = crate::server::support::closure_fn(1, move |_| {
        let g: Vec<Trie<Obj>> = g.get().iter().cloned().collect();
        merge_tries(&beq, &g).into_obj()
    });
    Trie::lazy(lean_types::Thunk::from_obj(mk_thunk(f.into_obj())))
}

/// `ofModuleRoots mods`: per-module trees, given as `moduleRootsOf` in module order, merged into a
/// tree equal to the one obtained by inserting the entries of all modules in this order, down to
/// the iteration order of its root. Only the root is built eagerly: subtrees occurring in a single
/// module are shared with the given tries, and nodes occurring in several modules are merged on
/// first access.
pub fn of_module_roots(beq: &ValueBeq, mods: &[LArray<Child>]) -> DiscrTree<Obj> {
    use slean_rt::containers::PersistentHashMapExt as _;
    // `PersistentHashMap.alter` moves updated keys to the end of their collision node, so inserting
    // the root keys in the order of their last insertion reproduces the iteration order of `root`.
    let root = group_by_key(mods).into_iter().fold(
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Key, Trie<Obj>>::empty(),
        |root, (k, g)| root.insert(k, merge_group(beq, g)),
    );
    DiscrTree::mk(root)
}

/// `getEntriesWithKeysAux keys i t`.
fn get_entries_with_keys_aux(keys: &LArray<Key>, i: usize, t: &Trie<Obj>) -> LArray<Obj> {
    use crate::meta::discr_tree::types::{TrieCase, discr_trie_force, discr_trie_view};
    use lean_types::ProdApi as _;
    let forced = discr_trie_force(t);
    match discr_trie_view(forced.as_ref()) {
        TrieCase::Chain { key, child } => match keys.get(i) {
            Some(k) if key_beq(k, key) => get_entries_with_keys_aux(keys, i + 1, child),
            _ => LArray::new(),
        },
        TrieCase::Node { vs, children } => match keys.get(i) {
            Some(k) => {
                // `cs.binSearch (k, default) (fun a b => a.1 < b.1)`
                let (mut lo, mut hi) = (0usize, children.len());
                while lo < hi {
                    let mid = (lo + hi) / 2;
                    let p = children.get(mid).unwrap_or_else(|| unreachable!());
                    if key_lt(p.fst(), k) {
                        lo = mid + 1;
                    } else if key_lt(k, p.fst()) {
                        hi = mid;
                    } else {
                        return get_entries_with_keys_aux(keys, i + 1, p.snd());
                    }
                }
                LArray::new()
            }
            None => vs.clone(),
        },
        _ => unreachable!("a forced trie is a chain or a node"),
    }
}

/// `getEntriesWithKeys d keys`: the entries that have exactly the key sequence `keys`.
pub fn get_entries_with_keys(d: &DiscrTree<Obj>, keys: &LArray<Key>) -> LArray<Obj> {
    use slean_rt::containers::PersistentHashMapExt as _;
    let Some(k) = keys.get(0) else {
        let _: lean_obj::Nat = lean_types::externs::init::prelude::panic_core(
            &lean_types::init::prelude::Inhabited::mk(lean_obj::Nat::small(0)),
            lean_obj::LString::new(
                "PANIC at Lean.Meta.DiscrTree.getEntriesWithKeys Lean.Meta.DiscrTree.Basic:385:23: invalid key sequence",
            ),
        );
        return LArray::new();
    };
    let root =
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Key, Trie<Obj>>::cast_ref(
            d.as_obj(),
        );
    match root.find(k) {
        None => LArray::new(),
        Some(t) => get_entries_with_keys_aux(keys, 1, t),
    }
}

/// `keysAsPattern.go parenIfNonAtomic` over the remaining keys (`next?` pops the front).
fn keys_as_pattern_go(
    m: &mut crate::core::rt::core_m::CoreM<'_>,
    keys: &mut std::slice::Iter<'_, Key>,
    paren_if_non_atomic: bool,
) -> crate::core::rt::core_m::CoreResult<crate::core::rt::message::MessageData> {
    use crate::core::rt::core_m::CoreOps as _;
    use crate::core::rt::message::{MessageData, of_expr, of_format};
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    let Some(key) = keys.next() else {
        return Ok(of_format(Format::nil()));
    };
    let text = |s: &str| of_format(Format::text(lean_obj::LString::new(s)));
    let go_n = |m: &mut crate::core::rt::core_m::CoreM<'_>,
                keys: &mut std::slice::Iter<'_, Key>,
                n: &lean_obj::Nat|
     -> crate::core::rt::core_m::CoreResult<Vec<MessageData>> {
        let mut r = Vec::new();
        let n = n.to_small().unwrap_or(usize::MAX);
        for _ in 0..n {
            r.push(keys_as_pattern_go(m, keys, true)?);
        }
        Ok(r)
    };
    match key.view() {
        KeyView::Const { a0, a1 } => {
            // `mkConstWithLevelParams declName`.
            let Some(info) = crate::meta::imports::environment_find_q(&m.env(), a0) else {
                // `getConstInfo`'s unknown-constant error.
                return crate::core::rt::monad_env::throw_unknown_constant(m, a0.clone());
            };
            let ps = crate::data::vocab::declaration::level_params(&info);
            let us =
                lean_types::List::from_vec(ps.iter().map(|p| Level::param(p.clone())).collect());
            let f = of_expr(&Expr::r#const(a0.clone(), us));
            let args = go_n(m, keys, a1)?;
            Ok(keys_as_pattern_mk_app(f, args, paren_if_non_atomic))
        }
        KeyView::Fvar { a0, a1 } => {
            let f = of_expr(&Expr::fvar(a0.clone()));
            let args = go_n(m, keys, a1)?;
            Ok(keys_as_pattern_mk_app(f, args, paren_if_non_atomic))
        }
        KeyView::Proj { a1, a2, .. } => {
            // Lean v4.38 (`DiscrTree/Basic.lean`): `args` precede `struct` in the key stream.
            let args = go_n(m, keys, a2)?;
            let s = keys_as_pattern_go(m, keys, true)?;
            let i = slean_init::core_data::init::data::repr::nat_repr_fast(
                a1.add(&lean_obj::Nat::small(1)),
            );
            let f = crate::m!(s, ".", of_format(Format::text(i)));
            Ok(keys_as_pattern_mk_app(f, args, paren_if_non_atomic))
        }
        KeyView::Arrow => {
            let args = go_n(m, keys, &lean_obj::Nat::small(1))?;
            Ok(keys_as_pattern_mk_app(text("∀"), args, paren_if_non_atomic))
        }
        KeyView::Star => Ok(text("_")),
        KeyView::Other => Ok(text("<other>")),
        KeyView::Lit { a0 } => match a0.view() {
            lean_types::lean::expr::LiteralView::NatVal { val } => Ok(of_format(Format::text(
                slean_init::core_data::init::data::repr::nat_repr_fast(val.clone()),
            ))),
            lean_types::lean::expr::LiteralView::StrVal { val } => Ok(
                crate::data::vocab::message_format::string_to_message_data_port(
                    slean_init::core_data::init::data::repr::string_quote(val.clone()),
                ),
            ),
            lean_types::lean::expr::LiteralView::ByteArrayVal { val } => {
                let ba = lean_obj::LByteArray::from_obj(val.obj().clone());
                let q = crate::compiler_ir::compiler::ir::format::byte_array_quote(ba.as_slice());
                Ok(text(&q))
            }
        },
        _ => unreachable!("Key: not a key"),
    }
}

/// `keysAsPattern.mkApp f args parenIfNonAtomic`: `f` alone, or `f` with the arguments each
/// after a line break, nested by 2, in parentheses or a group.
fn keys_as_pattern_mk_app(
    f: crate::core::rt::message::MessageData,
    args: Vec<crate::core::rt::message::MessageData>,
    paren_if_non_atomic: bool,
) -> crate::core::rt::message::MessageData {
    use crate::core::rt::message::of_format;
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    if args.is_empty() {
        return f;
    }
    let mut r = of_format(Format::text(lean_obj::LString::new("")));
    for arg in args {
        r = MessageData::compose(MessageData::compose(r, of_format(Format::line())), arg);
    }
    let r = MessageData::compose(f, MessageData::nest(lean_obj::Nat::small(2), r));
    if paren_if_non_atomic {
        crate::data::vocab::message::message_paren(r)
    } else {
        MessageData::group(r)
    }
}

/// `keysAsPattern keys`: the keys read back as a pattern (`go` on the whole list, unparenthesized).
pub fn keys_as_pattern(
    m: &mut crate::core::rt::core_m::CoreM<'_>,
    keys: &[Key],
) -> crate::core::rt::core_m::CoreResult<crate::core::rt::message::MessageData> {
    keys_as_pattern_go(m, &mut keys.iter(), false)
}

/// `Key.format k`: `*`, `◾`, the literal (a string quoted), the constant or free variable name,
/// `S.i` for a projection, `∀` for an arrow.
pub fn key_format(k: &Key) -> lean_types::init::data::format::basic::Format {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    use lean_types::lean::meta::discr_tree::types::KeyView;
    let text = |s: &str| Format::text(lean_obj::LString::new(s));
    let name = |n: &Name| {
        Format::text(
            slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true),
        )
    };
    match k.view() {
        KeyView::Star => text("*"),
        KeyView::Other => text("◾"),
        KeyView::Lit { a0 } => match a0.view() {
            lean_types::lean::expr::LiteralView::NatVal { val } => text(&val.to_string()),
            lean_types::lean::expr::LiteralView::StrVal { val } => Format::text(
                slean_init::core_data::init::data::repr::string_quote(val.clone()),
            ),
            lean_types::lean::expr::LiteralView::ByteArrayVal { val } => {
                let ba = lean_obj::LByteArray::from_obj(val.obj().clone());
                Format::text(lean_obj::LString::new(
                    &crate::compiler_ir::compiler::ir::format::byte_array_quote(ba.as_slice()),
                ))
            }
        },
        KeyView::Const { a0, .. } => name(a0),
        KeyView::Proj { a0, a1, .. } => {
            Format::append(Format::append(name(a0), text(".")), text(&a1.to_string()))
        }
        KeyView::Fvar { a0, .. } => name(a0.name()),
        KeyView::Arrow => text("∀"),
        _ => unreachable!("Key: not a key"),
    }
}

/// The ported declarations with the signatures of their compiled code (type parameters erased
/// to `Obj`), for the generated exports (by its `#[lean_export]` attributes).
pub mod exports {

    /// `instInhabitedTrie`: `⟨.node #[] #[]⟩` (a one-field class, so the object is the value).
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.instInhabitedTrie", erased = [0], red_arg(void), red_arg_boxed)]
    pub fn inst_inhabited_trie() -> lean_types::init::prelude::Inhabited<Trie<Obj>> {
        Value::from_obj(
            crate::meta::discr_tree::types::discr_trie_node::<Obj>(LArray::new(), LArray::new())
                .into_obj(),
        )
    }
    /// `Trie.format t` with the values' `ToFormat` dictionary (a one-field class: the
    /// function itself).
    fn trie_format(tofmt: &Obj, t: &Trie<Obj>) -> lean_types::init::data::format::basic::Format {
        use crate::meta::discr_tree::types::{
            TrieCase as TrieView, discr_trie_force, discr_trie_view,
        };
        use lean_types::init::data::format::basic::{FlattenBehavior, Format, FormatApi as _};
        let text = |s: &str| Format::text(lean_obj::LString::new(s));
        let group = |f: Format| Format::group(f, FlattenBehavior::AllOrNone);
        let paren = slean_init::core_data::init::data::format::basic::paren;
        match discr_trie_view(&discr_trie_force(t)) {
            TrieView::Chain { key, child } => group(paren(Format::append(
                Format::append(
                    Format::append(text("chain "), super::key_format(key)),
                    text(" => "),
                ),
                trie_format(tofmt, child),
            ))),
            TrieView::Node { vs, children } => {
                let vs_fmt = if vs.is_empty() {
                    Format::nil()
                } else {
                    let arr =
                        slean_init::core_data::init::data::format::instances::inst_to_format_array(
                            Value::from_obj(tofmt.clone()),
                        );
                    let f = lean_obj::closure::Closure::from_obj(arr.into_obj())
                        .apply1(vs.clone().into_obj());
                    Format::append(text(" "), Format::from_obj(f))
                };
                let parts: Vec<Format> = children
                    .iter()
                    .map(|p| {
                        Format::append(
                            Format::line(),
                            paren(Format::append(
                                Format::append(super::key_format(p.fst()), text(" => ")),
                                trie_format(tofmt, p.snd()),
                            )),
                        )
                    })
                    .collect();
                group(paren(Format::append(
                    Format::append(text("node"), vs_fmt),
                    slean_init::core_data::init::data::format::basic::join(
                        lean_types::List::from_vec(parts),
                    ),
                )))
            }
            _ => unreachable!("Trie: a constructor"),
        }
    }
    /// `DiscrTree.format d`: each root entry `(k => t)`, in the root map's order, on its own
    /// line, the whole grouped.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.format", erased = [0], red_arg(x1, x2))]
    pub fn format_e(
        tofmt: lean_types::init::data::format::basic::ToFormat<Obj>,
        d: DiscrTree<Obj>,
    ) -> lean_types::init::data::format::basic::Format {
        use lean_types::init::data::format::basic::{FlattenBehavior, Format, FormatApi as _};
        use lean_types::lean::meta::discr_tree::types::DiscrTreeApi as _;
        use slean_rt::containers::PersistentHashMapExt as _;
        let tofmt = tofmt.into_obj();
        let text = |s: &str| Format::text(lean_obj::LString::new(s));
        let (_, r) = d.root().foldl((true, Format::nil()), |(first, acc), k, c| {
            let sep = if first { Format::nil() } else { Format::line() };
            let entry = slean_init::core_data::init::data::format::basic::paren(Format::append(
                Format::append(super::key_format(k), text(" => ")),
                trie_format(&tofmt, c),
            ));
            (false, Format::append(Format::append(acc, sep), entry))
        });
        Format::group(r, FlattenBehavior::AllOrNone)
    }

    /// `keysAsPattern keys`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.keysAsPattern", boxed)]
    pub fn keys_as_pattern(
        m: &mut crate::core::rt::core_m::CoreM<'_>,
        keys: LArray<Key>,
    ) -> crate::core::rt::core_m::CoreResult<crate::core::rt::message::MessageData> {
        let keys: Vec<Key> = keys.iter().cloned().collect();
        super::keys_as_pattern(m, &keys)
    }

    /// `DiscrTree.instInhabited`: `⟨{}⟩` (the empty tree).
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.instInhabited", erased = [0], red_arg(void), red_arg_boxed)]
    pub fn inst_inhabited() -> lean_types::init::prelude::Inhabited<DiscrTree<Obj>> {
        use lean_types::init::prelude::InhabitedApi as _;
        lean_types::init::prelude::Inhabited::mk(super::empty())
    }

    /// `Key.format k`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.Key.format")]
    pub fn key_format(k: Key) -> lean_types::init::data::format::basic::Format {
        super::key_format(&k)
    }

    /// `mkNoindexAnnotation e`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.mkNoindexAnnotation")]
    pub fn mk_noindex_annotation(e: Expr) -> Expr {
        super::mk_noindex_annotation(e)
    }

    /// `DiscrTree.empty` (its type argument erased).
    /// `DiscrTree.moduleRootsOf entries` with `[BEq α]`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.moduleRootsOf", erased = [0], red_arg(x1, x2))]
    pub fn module_roots_of(
        beq: Obj,
        entries: LArray<lean_types::Prod<LArray<Key>, Obj>>,
    ) -> LArray<super::Child> {
        use lean_types::ProdApi as _;
        let entries: Vec<(LArray<Key>, Obj)> = entries
            .iter()
            .map(|p| (p.fst().clone(), p.snd().clone()))
            .collect();
        super::module_roots_of(&super::ValueBeq::lean(beq), &entries)
    }
    /// `DiscrTree.ofModuleRoots mods` with `[BEq α]`.
    #[lean_obj::lean_export(
        "Lean.Meta.DiscrTree.ofModuleRoots",
        erased = [0],
        boxed,
        red_arg(x1, x2 borrowed),
        red_arg_boxed
    )]
    pub fn of_module_roots(beq: Obj, mods: &LArray<LArray<super::Child>>) -> DiscrTree<Obj> {
        let mods: Vec<LArray<super::Child>> = mods.iter().cloned().collect();
        super::of_module_roots(&super::ValueBeq::lean(beq), &mods)
    }
    /// `DiscrTree.getEntriesWithKeys d keys`.
    #[lean_obj::lean_export(
        "Lean.Meta.DiscrTree.getEntriesWithKeys",
        erased = [0],
        boxed,
        red_arg(x1 borrowed, x2 borrowed),
        red_arg_boxed
    )]
    pub fn get_entries_with_keys(d: &DiscrTree<Obj>, keys: &LArray<Key>) -> LArray<Obj> {
        super::get_entries_with_keys(d, keys)
    }
    /// `Trie.force t`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.Trie.force", erased = [0], red_arg(x1))]
    pub fn trie_force(t: Trie<Obj>) -> Trie<Obj> {
        match crate::meta::discr_tree::types::discr_trie_force(&t) {
            std::borrow::Cow::Borrowed(_) => t,
            std::borrow::Cow::Owned(forced) => forced,
        }
    }
    /// `Trie.isForced t`: whether `t` is a `chain` or a `node`.
    #[lean_obj::lean_export(
        "Lean.Meta.DiscrTree.Trie.isForced",
        erased = [0],
        boxed,
        red_arg(x1 borrowed),
        red_arg_boxed
    )]
    pub fn trie_is_forced(t: &Trie<Obj>) -> bool {
        use crate::meta::discr_tree::types::{TrieCase, discr_trie_view};
        matches!(
            discr_trie_view(t),
            TrieCase::Chain { .. } | TrieCase::Node { .. }
        )
    }
    /// `instInhabitedForced`: `⟨.node #[] #[], rfl⟩` (a subtype, so the trie itself).
    #[lean_obj::lean_export(
        "Lean.Meta.DiscrTree.instInhabitedForced",
        erased = [0],
        red_arg(void),
        red_arg_boxed
    )]
    pub fn inst_inhabited_forced() -> Trie<Obj> {
        crate::meta::discr_tree::types::discr_trie_node::<Obj>(LArray::new(), LArray::new())
    }
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.empty", erased = [0], red_arg(void), red_arg_boxed)]
    pub fn empty() -> DiscrTree<Obj> {
        super::empty()
    }
    /// `DiscrTree.insertKeyValue d keys v` with `[BEq α]`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.insertKeyValue", erased = [0], red_arg(x1, x2, x3, x4))]
    pub fn insert_key_value(
        beq: lean_types::init::prelude::BEq<Obj>,
        d: DiscrTree<Obj>,
        keys: LArray<Key>,
        v: Obj,
    ) -> DiscrTree<Obj> {
        super::insert_key_value(beq.into_obj(), d, &keys, v)
    }
    /// `createNodes keys v i`.
    #[lean_obj::lean_export("_private.Lean.Meta.DiscrTree.Basic.0.Lean.Meta.DiscrTree.createNodes", erased = [0], red_arg(x1, x2, x3))]
    pub fn create_nodes(keys: LArray<Key>, v: Obj, i: lean_obj::Nat) -> Trie<Obj> {
        super::create_nodes(&keys, &v, i.to_u64().map_or(usize::MAX, |n| n as usize))
    }
    /// `insertAux keys v i t` with `[BEq α]`.
    #[lean_obj::lean_export("_private.Lean.Meta.DiscrTree.Basic.0.Lean.Meta.DiscrTree.insertAux", erased = [0], red_arg(x1, x2, x3, x4, x5))]
    pub fn insert_aux(
        beq: lean_types::init::prelude::BEq<Obj>,
        keys: LArray<Key>,
        v: Obj,
        i: lean_obj::Nat,
        t: Trie<Obj>,
    ) -> Trie<Obj> {
        let beq = lean_obj::closure::Closure::from_obj(beq.into_obj());
        let eq = |a: &Obj, b: &Obj| beq.apply2(a.clone(), b.clone()).unbox() == Some(1);
        super::insert_aux(
            &eq,
            &keys,
            &v,
            i.to_u64().map_or(usize::MAX, |n| n as usize),
            t,
        )
    }
    /// `insertVal vs v` with `[BEq α]`.
    #[lean_obj::lean_export("_private.Lean.Meta.DiscrTree.Basic.0.Lean.Meta.DiscrTree.insertVal", erased = [0], red_arg(x1, x2, x3))]
    pub fn insert_val(
        beq: lean_types::init::prelude::BEq<Obj>,
        vs: LArray<Obj>,
        v: Obj,
    ) -> LArray<Obj> {
        let beq = lean_obj::closure::Closure::from_obj(beq.into_obj());
        let eq = |a: &Obj, b: &Obj| beq.apply2(a.clone(), b.clone()).unbox() == Some(1);
        super::insert_val(&eq, vs, v)
    }
    use super::*;

    /// `Key.lt a b`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.Key.lt", boxed)]
    pub fn lt(a: &Key, b: &Key) -> bool {
        key_lt(a, b)
    }

    /// `hasNoindexAnnotation e`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.hasNoindexAnnotation", boxed)]
    pub fn has_noindex_annotation(e: &Expr) -> bool {
        super::has_noindex_annotation(e)
    }
}
