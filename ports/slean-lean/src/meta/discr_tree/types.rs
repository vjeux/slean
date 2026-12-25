//! `src/Lean/Meta/DiscrTree/Types.lean` (Lean v4.37.0, Copyright Microsoft Corporation, Apache 2.0): `Key.hash`, by its Lean
//! name. (It's lean-types' `Hashable` of a key, which every lookup in a tree runs.)

#![forbid(unsafe_code)]

use lean_obj::{Nat, Value};
use lean_types::lean::meta::discr_tree::types::Key;

/// The ported declarations with the signatures of their compiled code, for the generated exports
/// (by its `#[lean_export]` attributes).
pub mod exports {

    use lean_types::lean::meta::discr_tree::types::Key;

    /// `Key.hash k`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.Key.hash", boxed)]
    pub fn hash(k: &Key) -> u64 {
        slean_rt::containers::Key::key_hash(k)
    }
}

/// A `DiscrTree.Trie`'s case: `chain` and `node`, `lazy` (a node shared by several imported
/// modules' tries, merged on first access) and `suffix` (the path of `v` through `keys[i:]`),
/// lean-types' `TrieView` without its phantom arm.
pub enum TrieCase<'a, T0> {
    Chain {
        key: &'a Key,
        child: &'a lean_types::lean::meta::discr_tree::types::Trie<T0>,
    },
    Node {
        vs: &'a lean_obj::LArray<T0>,
        children: &'a lean_obj::LArray<
            lean_types::Prod<Key, lean_types::lean::meta::discr_tree::types::Trie<T0>>,
        >,
    },
    Lazy {
        t: &'a lean_types::Thunk<lean_types::lean::meta::discr_tree::types::Trie<T0>>,
    },
    Suffix {
        keys: &'a lean_obj::LArray<Key>,
        i: &'a Nat,
        v: &'a T0,
    },
}

/// The case of the trie `t`.
#[inline]
pub fn discr_trie_view<T0: Value>(
    t: &lean_types::lean::meta::discr_tree::types::Trie<T0>,
) -> TrieCase<'_, T0> {
    use lean_types::lean::meta::discr_tree::types::TrieView;
    match t.view() {
        TrieView::Chain { key, child } => TrieCase::Chain { key, child },
        TrieView::Node { vs, children } => TrieCase::Node { vs, children },
        TrieView::Lazy { t } => TrieCase::Lazy { t },
        TrieView::Suffix { keys, i, v } => TrieCase::Suffix { keys, i, v },
        TrieView::_Phantom(..) => unreachable!(),
    }
}

/// `Trie.node vs children`.
#[inline]
pub fn discr_trie_node<T0: Value>(
    vs: lean_obj::LArray<T0>,
    children: lean_obj::LArray<
        lean_types::Prod<Key, lean_types::lean::meta::discr_tree::types::Trie<T0>>,
    >,
) -> lean_types::lean::meta::discr_tree::types::Trie<T0> {
    use lean_types::lean::meta::discr_tree::types::{Trie, TrieApi as _};
    Trie::node(vs, children)
}

/// `Trie.chain key child`.
#[inline]
pub fn discr_trie_chain<T0: Value>(
    key: Key,
    child: lean_types::lean::meta::discr_tree::types::Trie<T0>,
) -> lean_types::lean::meta::discr_tree::types::Trie<T0> {
    use lean_types::lean::meta::discr_tree::types::{Trie, TrieApi as _};
    Trie::chain(key, child)
}

/// `t.force` (Lean/Meta/DiscrTree/Basic.lean): the `chain` or `node` `t` stands for, a `lazy`
/// node's merged trie or a `suffix` with its first key unfolded, so a traversal written for
/// `chain` and `node` reads every trie as Lean's accessors (`asNode`, `nodeValues`, …) do.
#[inline]
pub fn discr_trie_force<T0: Value>(
    t: &lean_types::lean::meta::discr_tree::types::Trie<T0>,
) -> std::borrow::Cow<'_, lean_types::lean::meta::discr_tree::types::Trie<T0>> {
    match discr_trie_view(t) {
        TrieCase::Chain { .. } | TrieCase::Node { .. } => std::borrow::Cow::Borrowed(t),
        _ => std::borrow::Cow::Owned(discr_trie_force_slow(t)),
    }
}

/// `Trie.unfoldSuffix ks i v` (private, Lean/Meta/DiscrTree/Basic.lean): `chain ks[i]
/// (suffix ks (i + 1) v)`, or `node #[v] #[]` past the last key.
fn discr_trie_unfold_suffix<T0: Value>(
    ks: &lean_obj::LArray<Key>,
    i: &Nat,
    v: &T0,
) -> lean_types::lean::meta::discr_tree::types::Trie<T0> {
    use lean_types::lean::meta::discr_tree::types::{Trie, TrieApi as _};
    let v = || -> T0 { Value::from_obj(Value::as_obj(v).clone()) };
    match i.to_small().and_then(|i| Some((i, ks.get(i)?))) {
        Some((i, k)) => Trie::chain(k.clone(), Trie::suffix(ks.clone(), Nat::small(i + 1), v())),
        None => Trie::node(
            lean_obj::LArray::from_vec(vec![v()]),
            lean_obj::LArray::new(),
        ),
    }
}

/// `Trie.forceSlow t` (private, `@[noinline]`, Lean/Meta/DiscrTree/Basic.lean) on a `lazy` or
/// `suffix` node.
#[inline(never)]
fn discr_trie_force_slow<T0: Value>(
    t: &lean_types::lean::meta::discr_tree::types::Trie<T0>,
) -> lean_types::lean::meta::discr_tree::types::Trie<T0> {
    use lean_types::lean::meta::discr_tree::types::Trie;
    match discr_trie_view(t) {
        TrieCase::Lazy { t: thunk } => {
            let thunk: lean_obj::LThunk<Trie<T0>> = Value::from_obj(Value::as_obj(thunk).clone());
            let t = thunk.get();
            match discr_trie_view(t) {
                TrieCase::Suffix { keys, i, v } => discr_trie_unfold_suffix(keys, i, v),
                // `ofModuleRoots` makes no such node; Lean reports it and goes on with the default one.
                TrieCase::Lazy { .. } => crate::data::panic::panic_with_pos(
                    discr_trie_node(lean_obj::LArray::new(), lean_obj::LArray::new()),
                    "Lean.Meta.DiscrTree.Basic",
                    "_private.Lean.Meta.DiscrTree.Basic.0.Lean.Meta.DiscrTree.Trie.forceSlow",
                    51,
                    11,
                    "merged discrimination tree node is lazy",
                ),
                _ => t.clone(),
            }
        }
        TrieCase::Suffix { keys, i, v } => discr_trie_unfold_suffix(keys, i, v),
        _ => t.clone(),
    }
}
