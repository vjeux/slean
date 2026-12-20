//! Discrimination-tree indexes (instances, simp sets): one global trie per index over every
//! module of the closure, from which any environment's view is derived exactly as Lean builds
//! it with `DiscrTree.insertKeyValue` in `addImportedFn` (lean4 `src/Lean/Meta/DiscrTree/
//! Basic.lean`, `src/Lean/Data/PersistentHashMap.lean`, v4.37.0):
//! - a node exists in an environment iff a value of one of its modules lies in its subtree
//!   (each node keeps the sorted list of those modules);
//! - children are in Lean's array order, sorted by `Key.lt` (`Name.quickLt` for constants);
//! - the roots follow `PersistentHashMap.foldl`, whose order depends on the keys' hashes and on
//!   the order in which they were first inserted, both reproduced per environment;
//! - values are in insertion order (module order of the environment, then entry order), and an
//!   equal value replaces the earlier one in place (`insertVal`).

use crate::Env;
use rustc_hash::FxHashMap;
use slean_term::hash::{lean_mix_hash, lean_string_hash};
use slean_term::{Frozen, NameId, NameView, NatId, StrId, Terms};
use std::cmp::Ordering;

slean_olean::plain_record! {
/// A `DiscrTree.Key` (16 bytes). `kind` is the constructor index (0 star, 1 other, 2 lit,
/// 3 fvar, 4 const, 5 arrow, 6 proj). Literals: `lit` 0 natural number below 2^64 in `a`
/// (low) and `b` (high), 1 larger natural number (`NatId` in `a`), 2 string (`StrId` in `a`).
/// fvar/const: name in `a`, arity in `b`; proj: structure in `a`, index in `b`, arity in `c`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct KeyRec {
    pub kind: u8,
    pub lit: u8,
    pub _pad: u16,
    pub a: u32,
    pub b: u32,
    pub c: u32,
}
}

pub const K_STAR: u8 = 0;
pub const K_OTHER: u8 = 1;
pub const K_LIT: u8 = 2;
pub const K_FVAR: u8 = 3;
pub const K_CONST: u8 = 4;
pub const K_ARROW: u8 = 5;
pub const K_PROJ: u8 = 6;

slean_olean::plain_record! {
/// A trie node (40 bytes): its key, and ranges into the children, values and modules arrays.
#[derive(Clone, Copy, Debug, Default)]
pub struct NodeRec {
    pub key: KeyRec,
    pub children: u32,
    pub nchildren: u32,
    pub values: u32,
    pub nvalues: u32,
    pub mods: u32,
    pub nmods: u32,
}
}

const _: () = assert!(std::mem::size_of::<KeyRec>() == 16);
const _: () = assert!(std::mem::size_of::<NodeRec>() == 40);

/// `Name.quickCmp`: by hash, then component by component from the last one.
pub fn name_quick_cmp(t: &impl Terms, a: NameId, b: NameId) -> Ordering {
    if a == b {
        return Ordering::Equal;
    }
    let (ha, hb) = (t.name(a).hash(), t.name(b).hash());
    if ha != hb {
        return ha.cmp(&hb);
    }
    quick_cmp_aux(t, a, b)
}

/// `Name.quickCmpAux`.
fn quick_cmp_aux(t: &impl Terms, mut a: NameId, mut b: NameId) -> Ordering {
    loop {
        match (t.name_view(a), t.name_view(b)) {
            (NameView::Anonymous, NameView::Anonymous) => return Ordering::Equal,
            (NameView::Anonymous, _) => return Ordering::Less,
            (_, NameView::Anonymous) => return Ordering::Greater,
            (NameView::Num(p, v), NameView::Num(q, w)) => match v.cmp(&w) {
                Ordering::Equal => (a, b) = (p, q),
                o => return o,
            },
            (NameView::Num(..), NameView::Str(..)) => return Ordering::Less,
            (NameView::Str(..), NameView::Num(..)) => return Ordering::Greater,
            (NameView::Str(p, s), NameView::Str(q, r)) => {
                match t.str(s).as_bytes().cmp(t.str(r).as_bytes()) {
                    Ordering::Equal => (a, b) = (p, q),
                    o => return o,
                }
            }
        }
    }
}

fn lit_nat_value(t: &impl Terms, k: &KeyRec) -> num_bigint_compat::Nat {
    match k.lit {
        0 => num_bigint_compat::Nat::Small(u64::from(k.a) | u64::from(k.b) << 32),
        _ => num_bigint_compat::Nat::Big(t.nat(NatId(k.a)).clone()),
    }
}

/// Natural numbers of literal keys, compared by value.
mod num_bigint_compat {
    use std::cmp::Ordering;
    #[derive(Debug)]
    pub enum Nat {
        Small(u64),
        Big(num_bigint::BigUint),
    }
    impl Nat {
        pub fn cmp(&self, o: &Nat) -> Ordering {
            match (self, o) {
                (Nat::Small(a), Nat::Small(b)) => a.cmp(b),
                (Nat::Small(_), Nat::Big(_)) => Ordering::Less,
                (Nat::Big(_), Nat::Small(_)) => Ordering::Greater,
                (Nat::Big(a), Nat::Big(b)) => a.cmp(b),
            }
        }
        /// `hash n = UInt64.ofNat n`.
        pub fn hash(&self) -> u64 {
            match self {
                Nat::Small(a) => *a,
                Nat::Big(b) => b.iter_u64_digits().next().unwrap_or(0),
            }
        }
    }
}

/// `Key.lt`.
pub fn key_lt(t: &impl Terms, x: &KeyRec, y: &KeyRec) -> bool {
    match (x.kind, y.kind) {
        (K_LIT, K_LIT) => {
            // `Literal.lt`: natural numbers before strings before byte arrays.
            let rank = |lit: u8| match lit {
                0 | 1 => 0u8,
                2 => 1,
                _ => 2,
            };
            match rank(x.lit).cmp(&rank(y.lit)) {
                Ordering::Less => true,
                Ordering::Greater => false,
                Ordering::Equal => match rank(x.lit) {
                    0 => lit_nat_value(t, x).cmp(&lit_nat_value(t, y)) == Ordering::Less,
                    1 => t.str(StrId(x.a)).as_bytes() < t.str(StrId(y.a)).as_bytes(),
                    _ => t.bytes(slean_term::BytesId(x.a)) < t.bytes(slean_term::BytesId(y.a)),
                },
            }
        }
        (K_FVAR, K_FVAR) | (K_CONST, K_CONST) => {
            match name_quick_cmp(t, NameId(x.a), NameId(y.a)) {
                Ordering::Less => true,
                Ordering::Equal => x.b < y.b,
                Ordering::Greater => false,
            }
        }
        (K_PROJ, K_PROJ) => match name_quick_cmp(t, NameId(x.a), NameId(y.a)) {
            Ordering::Less => true,
            Ordering::Equal => x.b < y.b || (x.b == y.b && x.c < y.c),
            Ordering::Greater => false,
        },
        (a, b) => a < b,
    }
}

/// `Key.hash` (`hash` of a name is Lean's `Name.hash`, of a `Nat` its low 64 bits, of a string
/// `String.hash`; `FVarId` derives `Hashable` from its name).
pub fn key_hash(t: &impl Terms, k: &KeyRec) -> u64 {
    let name = |n: u32| t.name(NameId(n)).hash();
    match k.kind {
        K_CONST => lean_mix_hash(5237, lean_mix_hash(name(k.a), u64::from(k.b))),
        K_FVAR => lean_mix_hash(
            3541,
            lean_mix_hash(lean_mix_hash(0, name(k.a)), u64::from(k.b)),
        ),
        K_LIT => {
            let h = match k.lit {
                2 => lean_string_hash(t.str(StrId(k.a))),
                3 => slean_term::hash::lean_byte_array_hash(t.bytes(slean_term::BytesId(k.a))),
                _ => lit_nat_value(t, k).hash(),
            };
            lean_mix_hash(1879, h)
        }
        K_STAR => 7883,
        K_OTHER => 2411,
        K_ARROW => 17,
        _ => lean_mix_hash(u64::from(k.c), lean_mix_hash(name(k.a), u64::from(k.b))),
    }
}

/// `PersistentHashMap` key order after `alter`ing (inserting or updating) `keys` (key, hash), in
/// this order: a port of `alterAux` and `insertAux` (entries nodes of 32 slots indexed by 5 hash
/// bits; a second key in a slot makes a collision node, which splits by the next 5 bits when it
/// reaches 4 keys below depth 7; updating a key of a collision node moves it to the end) and of
/// `foldlMAux` (slots in order, collision nodes in array order). `DiscrTree.insertKeyValue`
/// alters the root map once per inserted value.
pub fn phashmap_order(keys: &[(u32, u64)]) -> Vec<u32> {
    enum Node {
        Entries(Vec<Slot>),
        Collision(Vec<(u32, u64)>),
    }
    enum Slot {
        Null,
        Entry(u32, u64),
        Ref(Box<Node>),
    }
    fn empty() -> Node {
        Node::Entries((0..32).map(|_| Slot::Null).collect())
    }
    /// `alterAux` with a function that always returns a value.
    fn alter(node: &mut Node, h: u64, depth: u32, k: u32, kh: u64) {
        match node {
            Node::Collision(ks) => match ks.iter().position(|x| x.0 == k) {
                // An existing key is erased, then pushed.
                Some(i) => {
                    let x = ks.remove(i);
                    ks.push(x);
                }
                None => insert(node, h, depth, k, kh),
            },
            Node::Entries(slots) => {
                let j = (h & 31) as usize;
                let slot = &mut slots[j];
                match slot {
                    Slot::Null => *slot = Slot::Entry(k, kh),
                    Slot::Ref(n) => alter(n, h >> 5, depth + 1, k, kh),
                    Slot::Entry(k2, h2) => {
                        if *k2 != k {
                            *slot = Slot::Ref(Box::new(Node::Collision(vec![(*k2, *h2), (k, kh)])));
                        }
                    }
                }
            }
        }
    }
    fn insert(node: &mut Node, h: u64, depth: u32, k: u32, kh: u64) {
        match node {
            Node::Collision(ks) => {
                if !ks.iter().any(|x| x.0 == k) {
                    ks.push((k, kh));
                }
                if depth >= 7 || ks.len() < 4 {
                    return;
                }
                let old = std::mem::take(ks);
                let mut fresh = empty();
                for (k, kh) in old {
                    let h = kh >> (5 * (depth - 1));
                    insert(&mut fresh, h, depth, k, kh);
                }
                *node = fresh;
            }
            Node::Entries(slots) => {
                let j = (h & 31) as usize;
                let slot = &mut slots[j];
                match slot {
                    Slot::Null => *slot = Slot::Entry(k, kh),
                    Slot::Ref(n) => insert(n, h >> 5, depth + 1, k, kh),
                    Slot::Entry(k2, h2) => {
                        if *k2 != k {
                            *slot = Slot::Ref(Box::new(Node::Collision(vec![(*k2, *h2), (k, kh)])));
                        }
                    }
                }
            }
        }
    }
    fn fold(node: &Node, out: &mut Vec<u32>) {
        match node {
            Node::Collision(ks) => out.extend(ks.iter().map(|x| x.0)),
            Node::Entries(slots) => {
                for s in slots {
                    match s {
                        Slot::Null => {}
                        Slot::Entry(k, _) => out.push(*k),
                        Slot::Ref(n) => fold(n, out),
                    }
                }
            }
        }
    }
    let mut root = empty();
    for &(k, h) in keys {
        alter(&mut root, h, 1, k, h);
    }
    let mut out = Vec::with_capacity(keys.len());
    fold(&root, &mut out);
    out
}

/// Builds the global trie of an index.
#[derive(Default)]
pub struct TrieBuilder {
    nodes: Vec<(KeyRec, Vec<u32>, Vec<u32>)>,
    roots: FxHashMap<KeyRec, u32>,
    child: FxHashMap<(u32, KeyRec), u32>,
    root_order: Vec<u32>,
}

/// The arrays of a finished trie (see [`NodeRec`]).
pub struct TrieArrays {
    pub nodes: Vec<NodeRec>,
    pub children: Vec<u32>,
    pub values: Vec<u32>,
    pub mods: Vec<u32>,
    /// Root nodes, in order of first insertion.
    pub roots: Vec<u32>,
}

impl TrieBuilder {
    fn node(&mut self, key: KeyRec) -> u32 {
        self.nodes.push((key, Vec::new(), Vec::new()));
        self.nodes.len() as u32 - 1
    }

    /// Insert `value` at the path `keys` (non-empty).
    pub fn insert(&mut self, keys: &[KeyRec], value: u32) {
        let mut n = match self.roots.get(&keys[0]) {
            Some(&n) => n,
            None => {
                let n = self.node(keys[0]);
                self.roots.insert(keys[0], n);
                self.root_order.push(n);
                n
            }
        };
        for k in &keys[1..] {
            n = match self.child.get(&(n, *k)) {
                Some(&c) => c,
                None => {
                    let c = self.node(*k);
                    self.child.insert((n, *k), c);
                    self.nodes[n as usize].1.push(c);
                    c
                }
            };
        }
        self.nodes[n as usize].2.push(value);
    }

    /// Sort children by `Key.lt` and record each node's modules (of its subtree's values).
    pub fn finish(mut self, t: &Frozen, module_of: impl Fn(u32) -> u32) -> TrieArrays {
        for i in 0..self.nodes.len() {
            let mut cs = std::mem::take(&mut self.nodes[i].1);
            cs.sort_by(|&a, &b| {
                let (ka, kb) = (&self.nodes[a as usize].0, &self.nodes[b as usize].0);
                if key_lt(t, ka, kb) {
                    Ordering::Less
                } else if key_lt(t, kb, ka) {
                    Ordering::Greater
                } else {
                    Ordering::Equal
                }
            });
            self.nodes[i].1 = cs;
        }
        // Modules per subtree, children before parents (children have larger ids).
        let mut mods: Vec<Vec<u32>> = vec![Vec::new(); self.nodes.len()];
        for i in (0..self.nodes.len()).rev() {
            let mut m: Vec<u32> = self.nodes[i].2.iter().map(|&v| module_of(v)).collect();
            for &c in &self.nodes[i].1 {
                m.extend_from_slice(&mods[c as usize]);
            }
            m.sort_unstable();
            m.dedup();
            mods[i] = m;
        }
        let mut out = TrieArrays {
            nodes: Vec::with_capacity(self.nodes.len()),
            children: Vec::new(),
            values: Vec::new(),
            mods: Vec::new(),
            roots: self.root_order,
        };
        for (i, (key, cs, vs)) in self.nodes.into_iter().enumerate() {
            out.nodes.push(NodeRec {
                key,
                children: out.children.len() as u32,
                nchildren: cs.len() as u32,
                values: out.values.len() as u32,
                nvalues: vs.len() as u32,
                mods: out.mods.len() as u32,
                nmods: mods[i].len() as u32,
            });
            out.children.extend(cs);
            out.values.extend(vs);
            out.mods.extend_from_slice(&mods[i]);
        }
        out
    }
}

/// A trie read from a database.
pub struct Trie<'a> {
    pub nodes: &'a [NodeRec],
    pub children: &'a [u32],
    pub values: &'a [u32],
    pub mods: &'a [u32],
    pub roots: &'a [u32],
}

impl Trie<'_> {
    /// Whether node `n` exists in the environment.
    pub fn visible(&self, n: u32, env: &Env) -> bool {
        let r = &self.nodes[n as usize];
        self.mods[r.mods as usize..][..r.nmods as usize]
            .iter()
            .any(|&m| env.contains(m))
    }

    /// The children of `n` that exist in the environment, in Lean's array order.
    pub fn children(&self, n: u32, env: &Env) -> Vec<u32> {
        let r = &self.nodes[n as usize];
        self.children[r.children as usize..][..r.nchildren as usize]
            .iter()
            .copied()
            .filter(|&c| self.visible(c, env))
            .collect()
    }

    /// The raw values of `n` (every module), in global order.
    pub fn raw_values(&self, n: u32) -> &[u32] {
        let r = &self.nodes[n as usize];
        &self.values[r.values as usize..][..r.nvalues as usize]
    }

    /// The values of `n` in the environment: insertion order, `same` values replaced in place.
    pub fn values(
        &self,
        n: u32,
        env: &Env,
        order: impl Fn(u32) -> Option<(u32, u32)>,
        same: impl Fn(u32, u32) -> bool,
    ) -> Vec<u32> {
        let mut vs: Vec<(u32, u32, u32)> = self
            .raw_values(n)
            .iter()
            .filter_map(|&v| order(v).map(|(p, i)| (p, i, v)))
            .collect();
        vs.sort_unstable();
        let _ = env;
        let mut out: Vec<u32> = Vec::with_capacity(vs.len());
        for (_, _, v) in vs {
            match out.iter().position(|&w| same(w, v)) {
                Some(i) => out[i] = v,
                None => out.push(v),
            }
        }
        out
    }

    /// The roots in the environment, in `PersistentHashMap.foldl` order. `inserted` gives the root
    /// node of each of the environment's values, in insertion order.
    pub fn roots(&self, t: &Frozen, inserted: impl Iterator<Item = u32>) -> Vec<u32> {
        let mut hashes: FxHashMap<u32, u64> = FxHashMap::default();
        let order: Vec<(u32, u64)> = inserted
            .map(|root| {
                let h = *hashes
                    .entry(root)
                    .or_insert_with(|| key_hash(t, &self.nodes[root as usize].key));
                (root, h)
            })
            .collect();
        phashmap_order(&order)
    }
}

impl TrieArrays {
    /// No tries.
    pub fn empty() -> TrieArrays {
        TrieArrays {
            nodes: Vec::new(),
            children: Vec::new(),
            values: Vec::new(),
            mods: Vec::new(),
            roots: Vec::new(),
        }
    }

    /// Append the arrays of another trie, renumbering its nodes; returns the range of its roots
    /// in `self.roots`.
    pub fn append(&mut self, other: TrieArrays) -> (u32, u32) {
        let base = self.nodes.len() as u32;
        let (c0, v0, m0) = (
            self.children.len() as u32,
            self.values.len() as u32,
            self.mods.len() as u32,
        );
        self.nodes.extend(other.nodes.into_iter().map(|mut n| {
            n.children += c0;
            n.values += v0;
            n.mods += m0;
            n
        }));
        self.children
            .extend(other.children.into_iter().map(|c| c + base));
        self.values.extend(other.values);
        self.mods.extend(other.mods);
        let r0 = self.roots.len() as u32;
        self.roots.extend(other.roots.iter().map(|r| r + base));
        (r0, other.roots.len() as u32)
    }
}

/// Merkle fingerprints of a trie in one environment: per visible node, over
/// its key, its values' fingerprints in the environment's order and its children's in array
/// order; and the whole tree's over its roots in fold order.
pub struct Merkle {
    pub nodes: FxHashMap<u32, crate::fp::Fp>,
    pub root: crate::fp::Fp,
}

impl Trie<'_> {
    /// `roots`: the environment's roots in fold order; `values(n)`: node `n`'s values in the
    /// environment, in order.
    pub fn merkle(
        &self,
        env: &Env,
        roots: &[u32],
        key_fp: impl Fn(&KeyRec) -> crate::fp::Fp,
        values: impl Fn(u32) -> Vec<u32>,
        value_fp: impl Fn(u32) -> crate::fp::Fp,
    ) -> Merkle {
        let mut nodes: FxHashMap<u32, crate::fp::Fp> = FxHashMap::default();
        for &r in roots {
            // Post-order: (node, children pushed yet).
            let mut stack = vec![(r, false)];
            while let Some((n, expanded)) = stack.pop() {
                if nodes.contains_key(&n) {
                    continue;
                }
                let kids = self.children(n, env);
                if !expanded {
                    stack.push((n, true));
                    stack.extend(kids.iter().rev().map(|&c| (c, false)));
                    continue;
                }
                let vals: Vec<crate::fp::Fp> = values(n).into_iter().map(&value_fp).collect();
                let kid_fps: Vec<crate::fp::Fp> = kids.iter().map(|c| nodes[c]).collect();
                let f =
                    crate::fp::trie_node_fp(key_fp(&self.nodes[n as usize].key), &vals, &kid_fps);
                nodes.insert(n, f);
            }
        }
        let root_fps: Vec<crate::fp::Fp> = roots.iter().map(|r| nodes[r]).collect();
        Merkle {
            nodes,
            root: crate::fp::trie_roots_fp(&root_fps),
        }
    }
}
