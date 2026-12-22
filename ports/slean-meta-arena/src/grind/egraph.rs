//! Flat-arena E-graph, congruence closure, and proof forest for `grind` (spec 027 FR26).
//!
//! Pure Rust (`#![forbid(unsafe_code)]`), zero `lean_obj::Obj`:
//! - Every internalized term gets a dense [`NodeId`] (`u32`, equal to Lean's `ENode.idx`) indexing
//!   into contiguous flat `Vec`s (`nodes`, `parents`) instead of 32-way `PersistentHashMap` tries.
//! - Congruence classification ([`CongrKind`]) and argument spines (`congr_args: Vec<CongrArg>`)
//!   are recorded ONCE at [`EGraphCore::mk_node`], turning `congrHash` and `isCongruent` from
//!   repeated `match_app` + `Vec` allocations + `PersistentHashMap` traversals into tight flat
//!   array loads.
//! - Equivalence-class root updates (`update_roots`), proof-forest inversion (`invert_trans`),
//!   modification-time propagation (`update_mt`), and parent-set maintenance run purely on `u32`
//!   [`NodeId`] indices.

use crate::grind::NodeId;
use rustc_hash::FxHashMap;
use slean_base::hash::mix_hash;
use smallvec::SmallVec;

/// Bit flags packed into [`ENodeData::flags`].
pub mod node_flag {
    /// Proof edge points from `target` to `self` (`ENode.flipped`).
    pub const FLIPPED: u16 = 1 << 0;
    /// Interpreted literal / value (`ENode.interpreted`).
    pub const INTERPRETED: u16 = 1 << 1;
    /// Constructor application (`ENode.ctor`).
    pub const CTOR: u16 = 1 << 2;
    /// Equivalence class contains at least one lambda (`ENode.hasLambdas`).
    pub const HAS_LAMBDAS: u16 = 1 << 3;
    /// Proof tree contains heterogeneous equality edges (`ENode.heqProofs`).
    pub const HEQ_PROOFS: u16 = 1 << 4;
    /// Application uses higher-order function congruence (`ENode.funCC`).
    pub const FUN_CC: u16 = 1 << 5;
    /// Term is a 3-argument `Eq α lhs rhs` application.
    pub const IS_EQ3: u16 = 1 << 6;
    /// Term is congruence-relevant (`Core.isCongrRelevant`: non-match-cond `App`, or non-dependent
    /// arrow `ForallE`).
    pub const IS_CONGR_RELEVANT: u16 = 1 << 7;
    /// Node carries a proof edge (`ENode.proof?.isSome`).
    pub const HAS_PROOF: u16 = 1 << 8;
}

/// Pre-classified congruence shape of an expression, computed once at internalization so
/// [`EGraphCore::congr_hash_node`] and [`EGraphCore::is_congruent_nodes`] never re-match heads or
/// allocate argument vectors.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum CongrKind {
    /// Atomic term or `matchCond` (hashes as `hashRoot self`; never congruent via table to another
    /// `App`).
    Other = 0,
    /// Non-dependent arrow `A → B` (`ForallE`): `congr_args = [domain, body]`.
    Arrow = 1,
    /// `Lean.Grind.nestedProof p h`: `congr_args = [p]`.
    NestedProof = 2,
    /// `Lean.Grind.nestedDecidable p h`: `congr_args = [p]`.
    NestedDecidable = 3,
    /// `Eq α lhs rhs` (symmetric): `congr_args = [lhs, rhs]`.
    Eq = 4,
    /// Higher-order `App f a` with `funCC == true`: `congr_args = [f, a]`.
    FunCC = 5,
    /// Standard `App` spine with `funCC == false`: `congr_args = [arg_k, ..., arg_1, head]`
    /// (right-to-left argument order matching Lean's `congrHash.go` and `isCongruent.go`).
    App = 6,
}

/// One argument reference in a node's congruence spine.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CongrArg {
    /// Subterm already internalized as [`NodeId`]: root lookup is a single array load.
    Node(NodeId),
    /// Subterm not yet internalized when the parent was created (e.g. a constant head `f`, or a
    /// term internalized later): resolved through `by_addr` on demand, falling back to `addr`.
    Addr(usize),
}

/// Compact per-node E-graph state (`Copy`, indexed by [`NodeId`]).
#[derive(Clone, Copy, Debug)]
pub struct ENodeData {
    /// Stable address of the canonicalized `Expr` object (used for `hashPtrExpr` and `ptr_eq`).
    pub addr: usize,
    /// Low 32-bit `Expr.hash` cached on the `Expr` (used for fast `ParentSet` dedup).
    pub expr_hash: u32,
    /// Next element in this equivalence class's circular linked list.
    pub next: NodeId,
    /// Representative root of this equivalence class.
    pub root: NodeId,
    /// Congruence root representative (`self` iff this node is its congruence class's root).
    pub congr: NodeId,
    /// Proof-forest parent (`NodeId::NONE` iff root of the proof tree).
    pub target: NodeId,
    /// Number of nodes in this equivalence class (meaningful at `root`).
    pub size: u32,
    /// E-matching generation (`ENode.generation`).
    pub generation: u32,
    /// Global modification time (`ENode.mt`).
    pub mt: u32,
    /// Bitfield from [`node_flag`].
    pub flags: u16,
    /// Pre-classified congruence kind.
    pub congr_kind: CongrKind,
    /// Number of entries in `EGraphCore::congr_args` for this node.
    pub congr_len: u16,
    /// Start offset into `EGraphCore::congr_args`.
    pub congr_off: u32,
}

impl ENodeData {
    /// Returns whether `flag` bit is set.
    #[inline(always)]
    pub fn has_flag(self, flag: u16) -> bool {
        self.flags & flag != 0
    }

    /// Sets or clears `flag` bit.
    #[inline(always)]
    pub fn set_flag(&mut self, flag: u16, on: bool) {
        if on {
            self.flags |= flag;
        } else {
            self.flags &= !flag;
        }
    }
}

/// Flat-arena E-graph core (zero `Obj`, `#![forbid(unsafe_code)]`, spec 027 FR26).
#[derive(Clone, Debug, Default)]
pub struct EGraphCore {
    /// Dense node table indexed by `NodeId.0`.
    pub nodes: Vec<ENodeData>,
    /// Lookup from `Expr` address to [`NodeId`].
    pub by_addr: FxHashMap<usize, NodeId>,
    /// Flat append-only slab of congruence spine arguments.
    pub congr_args: Vec<CongrArg>,
    /// Parents per root [`NodeId`], indexed directly by `NodeId.0`.
    pub parents: Vec<SmallVec<[NodeId; 4]>>,
    /// Parents registered for a child address before that child received a [`NodeId`].
    pub unint_parents: FxHashMap<usize, SmallVec<[NodeId; 4]>>,
    /// Congruence hash table: `congr_hash(id) ->` congruent-root [`NodeId`]s with that hash.
    pub congr_table: FxHashMap<u64, SmallVec<[NodeId; 2]>>,
}

impl EGraphCore {
    /// Creates an empty E-graph arena.
    pub fn new() -> Self {
        Self::default()
    }

    /// Number of internalized E-nodes (`nextIdx`).
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Whether no E-nodes have been internalized yet.
    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    /// Looks up the [`NodeId`] for `addr`.
    #[inline(always)]
    pub fn find(&self, addr: usize) -> Option<NodeId> {
        self.by_addr.get(&addr).copied()
    }

    /// Borrows node `id`.
    #[inline(always)]
    pub fn node(&self, id: NodeId) -> &ENodeData {
        &self.nodes[id.0 as usize]
    }

    /// Mutably borrows node `id`.
    #[inline(always)]
    pub fn node_mut(&mut self, id: NodeId) -> &mut ENodeData {
        &mut self.nodes[id.0 as usize]
    }

    /// Returns the root [`NodeId`] of `id`.
    #[inline(always)]
    pub fn root_of(&self, id: NodeId) -> NodeId {
        self.nodes[id.0 as usize].root
    }

    /// Returns `true` iff `a` and `b` are the same address or belong to the same equivalence class.
    #[inline(always)]
    pub fn is_eqv_addrs(&self, a: usize, b: usize) -> bool {
        if a == b {
            return true;
        }
        let Some(&na) = self.by_addr.get(&a) else {
            return false;
        };
        let Some(&nb) = self.by_addr.get(&b) else {
            return false;
        };
        self.nodes[na.0 as usize].root == self.nodes[nb.0 as usize].root
    }

    /// Returns `true` iff `a` and `b` have the same root address (treating uninternalized addresses
    /// as their own root, matching Lean's `Grind.hasSameRoot`).
    #[inline(always)]
    pub fn has_same_root_addrs(&self, a: usize, b: usize) -> bool {
        if a == b {
            return true;
        }
        let Some(&na) = self.by_addr.get(&a) else {
            return false;
        };
        let Some(&nb) = self.by_addr.get(&b) else {
            return false;
        };
        self.nodes[na.0 as usize].root == self.nodes[nb.0 as usize].root
    }

    /// Returns `true` iff `id` is its equivalence class's root.
    #[inline(always)]
    pub fn is_root(&self, id: NodeId) -> bool {
        self.nodes[id.0 as usize].root == id
    }

    /// Returns `true` iff `id` is its congruence class's root (`self == congr`).
    #[inline(always)]
    pub fn is_congr_root(&self, id: NodeId) -> bool {
        self.nodes[id.0 as usize].congr == id
    }

    /// Walks `congr` links to the congruence root of `id`.
    #[inline(always)]
    pub fn get_congr_root(&self, mut id: NodeId) -> NodeId {
        loop {
            let c = self.nodes[id.0 as usize].congr;
            if c == id {
                return id;
            }
            id = c;
        }
    }

    /// Interns a fresh singleton E-node for `addr` and returns its [`NodeId`].
    ///
    /// If `addr` already had parents registered before internalization (via
    /// [`EGraphCore::register_parent`]), those parents are transferred onto the new node.
    #[allow(clippy::too_many_arguments)]
    pub fn mk_node(
        &mut self,
        addr: usize,
        expr_hash: u32,
        generation: u32,
        gmt: u32,
        flags: u16,
        congr_kind: CongrKind,
        congr_args: &[CongrArg],
    ) -> NodeId {
        debug_assert!(
            !self.by_addr.contains_key(&addr),
            "mk_node called twice for the same Expr address"
        );
        let id = NodeId(self.nodes.len() as u32);
        let congr_off = self.congr_args.len() as u32;
        let congr_len = congr_args.len() as u16;
        self.congr_args.extend_from_slice(congr_args);
        self.nodes.push(ENodeData {
            addr,
            expr_hash,
            next: id,
            root: id,
            congr: id,
            target: NodeId::NONE,
            size: 1,
            generation,
            mt: gmt,
            flags,
            congr_kind,
            congr_len,
            congr_off,
        });
        let pre_parents = self.unint_parents.remove(&addr).unwrap_or_default();
        self.parents.push(pre_parents);
        self.by_addr.insert(addr, id);
        id
    }

    /// Returns the congruence argument slice for `id`.
    #[inline(always)]
    pub fn congr_slice(&self, id: NodeId) -> &[CongrArg] {
        let n = &self.nodes[id.0 as usize];
        let start = n.congr_off as usize;
        &self.congr_args[start..start + n.congr_len as usize]
    }

    /// Resolves `arg` to its current equivalence-class root address.
    #[inline(always)]
    pub fn root_addr_of_arg(&self, arg: CongrArg) -> usize {
        match arg {
            CongrArg::Node(nid) => {
                let r = self.nodes[nid.0 as usize].root;
                self.nodes[r.0 as usize].addr
            }
            CongrArg::Addr(addr) => match self.by_addr.get(&addr) {
                Some(&nid) => {
                    let r = self.nodes[nid.0 as usize].root;
                    self.nodes[r.0 as usize].addr
                }
                None => addr,
            },
        }
    }

    /// `hashPtrExpr (root arg)` (`addr >> 3`).
    #[inline(always)]
    pub fn hash_root_arg(&self, arg: CongrArg) -> u64 {
        (self.root_addr_of_arg(arg) >> 3) as u64
    }

    /// Computes Lean's exact `congrHash` from `(kind, args, self_addr)`.
    #[inline]
    pub fn congr_hash_parts(&self, kind: CongrKind, args: &[CongrArg], self_addr: usize) -> u64 {
        match kind {
            CongrKind::Arrow => mix_hash(self.hash_root_arg(args[0]), self.hash_root_arg(args[1])),
            CongrKind::NestedProof => self.hash_root_arg(args[0]),
            CongrKind::NestedDecidable => mix_hash(13, self.hash_root_arg(args[0])),
            CongrKind::Eq => {
                let h1 = self.hash_root_arg(args[0]);
                let h2 = self.hash_root_arg(args[1]);
                if h1 > h2 {
                    mix_hash(h2, h1)
                } else {
                    mix_hash(h1, h2)
                }
            }
            CongrKind::FunCC => mix_hash(self.hash_root_arg(args[0]), self.hash_root_arg(args[1])),
            CongrKind::App => {
                // `args` is stored right-to-left: `[arg_k, ..., arg_1, head]`, matching
                // `congrHash.go`: fold `mix_hash(acc, hash_root(x))` starting from `hash_root(args[0])`.
                let mut r = self.hash_root_arg(args[0]);
                for &a in &args[1..] {
                    r = mix_hash(r, self.hash_root_arg(a));
                }
                r
            }
            CongrKind::Other => match self.by_addr.get(&self_addr) {
                Some(&nid) => {
                    let r = self.nodes[nid.0 as usize].root;
                    (self.nodes[r.0 as usize].addr >> 3) as u64
                }
                None => (self_addr >> 3) as u64,
            },
        }
    }

    /// Computes Lean's exact `congrHash` for internalized node `id`.
    #[inline]
    pub fn congr_hash_node(&self, id: NodeId) -> u64 {
        let n = &self.nodes[id.0 as usize];
        let args =
            &self.congr_args[n.congr_off as usize..n.congr_off as usize + n.congr_len as usize];
        self.congr_hash_parts(n.congr_kind, args, n.addr)
    }

    /// Tests Lean's exact `isCongruent` between `(kind, args)` and internalized node `b`.
    #[inline]
    pub fn is_congruent_query(&self, kind: CongrKind, args: &[CongrArg], b: NodeId) -> bool {
        let nb = &self.nodes[b.0 as usize];
        if kind != nb.congr_kind {
            return false;
        }
        let b_args =
            &self.congr_args[nb.congr_off as usize..nb.congr_off as usize + nb.congr_len as usize];
        match kind {
            CongrKind::Other => false,
            CongrKind::Arrow => {
                self.root_addr_of_arg(args[0]) == self.root_addr_of_arg(b_args[0])
                    && self.root_addr_of_arg(args[1]) == self.root_addr_of_arg(b_args[1])
            }
            CongrKind::NestedProof | CongrKind::NestedDecidable => {
                self.root_addr_of_arg(args[0]) == self.root_addr_of_arg(b_args[0])
            }
            CongrKind::Eq => {
                let l1 = self.root_addr_of_arg(args[0]);
                let r1 = self.root_addr_of_arg(args[1]);
                let l2 = self.root_addr_of_arg(b_args[0]);
                let r2 = self.root_addr_of_arg(b_args[1]);
                (l1 == l2 && r1 == r2) || (l1 == r2 && r1 == l2)
            }
            CongrKind::FunCC => {
                self.root_addr_of_arg(args[1]) == self.root_addr_of_arg(b_args[1])
                    && self.root_addr_of_arg(args[0]) == self.root_addr_of_arg(b_args[0])
            }
            CongrKind::App => {
                if args.len() != b_args.len() {
                    return false;
                }
                for (&x, &y) in args.iter().zip(b_args.iter()) {
                    if self.root_addr_of_arg(x) != self.root_addr_of_arg(y) {
                        return false;
                    }
                }
                true
            }
        }
    }

    /// Tests Lean's exact `isCongruent` between two internalized nodes.
    #[inline]
    pub fn is_congruent_nodes(&self, a: NodeId, b: NodeId) -> bool {
        let na = &self.nodes[a.0 as usize];
        let a_args =
            &self.congr_args[na.congr_off as usize..na.congr_off as usize + na.congr_len as usize];
        self.is_congruent_query(na.congr_kind, a_args, b)
    }

    /// Looks up a congruent entry in `congr_table` for an internalized node `id`.
    #[inline]
    pub fn congr_find_node(&self, id: NodeId) -> Option<NodeId> {
        let h = self.congr_hash_node(id);
        let bucket = self.congr_table.get(&h)?;
        for &entry in bucket {
            if self.is_congruent_nodes(id, entry) {
                return Some(entry);
            }
        }
        None
    }

    /// Looks up a congruent entry in `congr_table` for a possibly non-internalized query
    /// `(kind, args, self_addr)` (used by `Diseq.getDiseqFor?`).
    #[inline]
    pub fn congr_find_query(
        &self,
        kind: CongrKind,
        args: &[CongrArg],
        self_addr: usize,
    ) -> Option<NodeId> {
        let h = self.congr_hash_parts(kind, args, self_addr);
        let bucket = self.congr_table.get(&h)?;
        for &entry in bucket {
            if self.is_congruent_query(kind, args, entry) {
                return Some(entry);
            }
        }
        None
    }

    /// Inserts `id` into `congr_table`, replacing any existing congruent entry (matching
    /// `PersistentHashMap.insert`).
    pub fn congr_insert(&mut self, id: NodeId) {
        let h = self.congr_hash_node(id);
        // Check for existing congruent slot without holding a mutable borrow during
        // `is_congruent_nodes`.
        let replace_idx = self.congr_table.get(&h).and_then(|bucket| {
            bucket
                .iter()
                .position(|&entry| self.is_congruent_nodes(id, entry))
        });
        let bucket = self.congr_table.entry(h).or_default();
        match replace_idx {
            Some(i) => bucket[i] = id,
            None => bucket.push(id),
        }
    }

    /// Erases any entry congruent to `id` from `congr_table` (matching `PersistentHashMap.erase`).
    pub fn congr_erase(&mut self, id: NodeId) {
        let h = self.congr_hash_node(id);
        let remove_idx = self.congr_table.get(&h).and_then(|bucket| {
            bucket
                .iter()
                .position(|&entry| self.is_congruent_nodes(id, entry))
        });
        if let Some(i) = remove_idx
            && let Some(bucket) = self.congr_table.get_mut(&h)
        {
            bucket.swap_remove(i);
            if bucket.is_empty() {
                self.congr_table.remove(&h);
            }
        }
    }

    /// Appends all nodes currently stored in `congr_table` to `out` (used by debug `Inv.lean`).
    pub fn congr_table_entries(&self, out: &mut Vec<NodeId>) {
        for bucket in self.congr_table.values() {
            out.extend_from_slice(bucket);
        }
    }

    /// `invertTrans start`: reverses the proof-forest path from `start` to its tree root so that
    /// `start` becomes the new root (`target = NONE`, `flipped = false`, `HAS_PROOF = false`).
    ///
    /// Returns the old chain `[start, t_1, ..., t_k]` so the caller can shift any side-table
    /// proof payloads (`proofs[chain[i]] = proofs[chain[i - 1]]`, `proofs[chain[0]] = None`) in
    /// exact lockstep.
    pub fn invert_trans(&mut self, start: NodeId) -> SmallVec<[NodeId; 8]> {
        let mut chain: SmallVec<[NodeId; 8]> = SmallVec::new();
        let mut cur = start;
        loop {
            chain.push(cur);
            let next = self.nodes[cur.0 as usize].target;
            if next == NodeId::NONE {
                break;
            }
            cur = next;
        }
        // Reverse edges back-to-front so each node reads the original flags of `chain[i - 1]`.
        for i in (1..chain.len()).rev() {
            let prev = chain[i - 1];
            let dst = chain[i];
            let prev_flipped = self.nodes[prev.0 as usize].has_flag(node_flag::FLIPPED);
            let prev_has_proof = self.nodes[prev.0 as usize].has_flag(node_flag::HAS_PROOF);
            let n = &mut self.nodes[dst.0 as usize];
            n.target = prev;
            n.set_flag(node_flag::FLIPPED, !prev_flipped);
            n.set_flag(node_flag::HAS_PROOF, prev_has_proof);
        }
        let first = &mut self.nodes[chain[0].0 as usize];
        first.target = NodeId::NONE;
        first.set_flag(node_flag::FLIPPED, false);
        first.set_flag(node_flag::HAS_PROOF, false);
        chain
    }

    /// `removeParents root`: removes every congruence-relevant congruence-root parent of `root`
    /// from `congr_table`, writing the full parent list of `root` into `out_parents`.
    pub fn remove_parents(&mut self, root: NodeId, out_parents: &mut Vec<NodeId>) {
        out_parents.clear();
        out_parents.extend_from_slice(&self.parents[root.0 as usize]);
        for i in 0..out_parents.len() {
            let p = out_parents[i];
            let pn = &self.nodes[p.0 as usize];
            if pn.has_flag(node_flag::IS_CONGR_RELEVANT) && pn.congr == p {
                self.congr_erase(p);
            }
        }
    }

    /// `updateRoots lhs rootNew`: sets `root = root_new` on every node in `lhs`'s circular `next`
    /// ring. When `is_false_root` is true, collects every `IS_EQ3` non-congr-root node in the class
    /// into `false_eq_candidates` so the caller can perform Lean's false-equality congr-table swap.
    pub fn update_roots(
        &mut self,
        lhs: NodeId,
        root_new: NodeId,
        is_false_root: bool,
        false_eq_candidates: &mut SmallVec<[NodeId; 4]>,
    ) {
        let mut curr = lhs;
        loop {
            let n = &mut self.nodes[curr.0 as usize];
            n.root = root_new;
            let next = n.next;
            if is_false_root && n.has_flag(node_flag::IS_EQ3) && n.congr != curr {
                false_eq_candidates.push(curr);
            }
            if next == lhs {
                break;
            }
            curr = next;
        }
    }

    /// Splices `lhs_root`'s circular `next` ring into `rhs_root`'s and updates `rhs_root`'s
    /// `size`, `has_lambdas`, and `heq_proofs`.
    pub fn merge_classes(&mut self, lhs_root: NodeId, rhs_root: NodeId, is_heq: bool) {
        let lhs_next = self.nodes[lhs_root.0 as usize].next;
        let rhs_next = self.nodes[rhs_root.0 as usize].next;
        let lhs_size = self.nodes[lhs_root.0 as usize].size;
        let lhs_has_lam = self.nodes[lhs_root.0 as usize].has_flag(node_flag::HAS_LAMBDAS);
        let lhs_heq = self.nodes[lhs_root.0 as usize].has_flag(node_flag::HEQ_PROOFS);

        self.nodes[lhs_root.0 as usize].next = rhs_next;
        let r = &mut self.nodes[rhs_root.0 as usize];
        r.next = lhs_next;
        r.size = r.size.saturating_add(lhs_size);
        if lhs_has_lam {
            r.set_flag(node_flag::HAS_LAMBDAS, true);
        }
        if is_heq || lhs_heq {
            r.set_flag(node_flag::HEQ_PROOFS, true);
        }
    }

    /// `updateMT root gmt`: propagates `gmt` upwards through all parent nodes with `mt < gmt`.
    pub fn update_mt(&mut self, root: NodeId, gmt: u32) {
        let mut stack: SmallVec<[NodeId; 16]> = SmallVec::new();
        stack.push(root);
        while let Some(cur) = stack.pop() {
            let ps_len = self.parents[cur.0 as usize].len();
            for i in 0..ps_len {
                let p = self.parents[cur.0 as usize][i];
                let pn = &mut self.nodes[p.0 as usize];
                if pn.mt < gmt {
                    pn.mt = gmt;
                    stack.push(p);
                }
            }
        }
    }

    /// Collects all members of `start`'s equivalence class into `out`.
    pub fn eqc_members(&self, start: NodeId, out: &mut Vec<NodeId>) {
        let mut cur = start;
        loop {
            out.push(cur);
            let next = self.nodes[cur.0 as usize].next;
            if next == start {
                break;
            }
            cur = next;
        }
    }

    /// Registers `parent` in the parent set of `child_addr`'s current root (or `unint_parents` if
    /// `child_addr` is not yet internalized), deduplicating by [`NodeId`] and then by `expr_hash` +
    /// `eqv` (exact `ParentSet.insert` semantics).
    pub fn register_parent(
        &mut self,
        parent: NodeId,
        child_addr: usize,
        mut eqv: impl FnMut(NodeId, NodeId) -> bool,
    ) {
        let ph = self.nodes[parent.0 as usize].expr_hash;
        if let Some(&child_id) = self.by_addr.get(&child_addr) {
            let root = self.nodes[child_id.0 as usize].root;
            let ps = &mut self.parents[root.0 as usize];
            for &existing in ps.iter() {
                if existing == parent
                    || (self.nodes[existing.0 as usize].expr_hash == ph && eqv(existing, parent))
                {
                    return;
                }
            }
            ps.push(parent);
        } else {
            let ps = self.unint_parents.entry(child_addr).or_default();
            for &existing in ps.iter() {
                if existing == parent
                    || (self.nodes[existing.0 as usize].expr_hash == ph && eqv(existing, parent))
                {
                    return;
                }
            }
            ps.push(parent);
        }
    }

    /// Clears the parent list of `root` (`resetParentsOf`).
    #[inline]
    pub fn reset_parents_of(&mut self, root: NodeId) {
        self.parents[root.0 as usize].clear();
    }

    /// Copies all `parents` into `dst_root`'s parent list (`copyParentsTo`), deduplicating via
    /// `NodeId` and `expr_hash` + `eqv`.
    pub fn copy_parents_to(
        &mut self,
        parents: &[NodeId],
        dst_root: NodeId,
        mut eqv: impl FnMut(NodeId, NodeId) -> bool,
    ) {
        for &p in parents {
            let ph = self.nodes[p.0 as usize].expr_hash;
            let ps = &mut self.parents[dst_root.0 as usize];
            let mut dup = false;
            for &existing in ps.iter() {
                if existing == p
                    || (self.nodes[existing.0 as usize].expr_hash == ph && eqv(existing, p))
                {
                    dup = true;
                    break;
                }
            }
            if !dup {
                ps.push(p);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 027 FR26: singleton creation, class merge, circular `next` ring, and `is_eqv`.
    #[test]
    fn egraph_merge_and_eqc_ring() {
        let mut eg = EGraphCore::new();
        let a = eg.mk_node(0x1000, 1, 0, 0, 0, CongrKind::Other, &[]);
        let b = eg.mk_node(0x2000, 2, 0, 0, 0, CongrKind::Other, &[]);
        let c = eg.mk_node(0x3000, 3, 0, 0, 0, CongrKind::Other, &[]);
        assert!(!eg.is_eqv_addrs(0x1000, 0x2000));

        let mut cand = SmallVec::new();
        eg.update_roots(a, b, false, &mut cand);
        eg.merge_classes(a, b, false);
        assert!(eg.is_eqv_addrs(0x1000, 0x2000));
        assert_eq!(eg.node(b).size, 2);

        eg.update_roots(c, b, false, &mut cand);
        eg.merge_classes(c, b, true);
        assert_eq!(eg.node(b).size, 3);
        assert!(eg.node(b).has_flag(node_flag::HEQ_PROOFS));

        let mut members = Vec::new();
        eg.eqc_members(b, &mut members);
        assert_eq!(members.len(), 3);
        assert!(members.contains(&a));
        assert!(members.contains(&b));
        assert!(members.contains(&c));
    }

    /// spec 027 FR26: `invert_trans` reverses proof-forest edges and toggles `FLIPPED`.
    #[test]
    fn egraph_invert_trans_reverses_proof_chain() {
        let mut eg = EGraphCore::new();
        let a = eg.mk_node(0x100, 1, 0, 0, 0, CongrKind::Other, &[]);
        let b = eg.mk_node(0x200, 2, 0, 0, 0, CongrKind::Other, &[]);
        let c = eg.mk_node(0x300, 3, 0, 0, 0, CongrKind::Other, &[]);
        // Chain: a -> b (flipped=false) -> c (flipped=true) -> NONE
        eg.node_mut(a).target = b;
        eg.node_mut(a).set_flag(node_flag::HAS_PROOF, true);
        eg.node_mut(b).target = c;
        eg.node_mut(b).set_flag(node_flag::FLIPPED, true);
        eg.node_mut(b).set_flag(node_flag::HAS_PROOF, true);

        let chain = eg.invert_trans(a);
        assert_eq!(chain.as_slice(), &[a, b, c]);
        assert_eq!(eg.node(a).target, NodeId::NONE);
        assert!(!eg.node(a).has_flag(node_flag::FLIPPED));
        assert!(!eg.node(a).has_flag(node_flag::HAS_PROOF));
        assert_eq!(eg.node(b).target, a);
        assert!(eg.node(b).has_flag(node_flag::FLIPPED));
        assert!(eg.node(b).has_flag(node_flag::HAS_PROOF));
        assert_eq!(eg.node(c).target, b);
        assert!(!eg.node(c).has_flag(node_flag::FLIPPED));
        assert!(eg.node(c).has_flag(node_flag::HAS_PROOF));
    }

    /// spec 027 FR26: congruence table handles `App`, symmetric `Eq`, and parent remove/reinsert.
    #[test]
    fn egraph_congr_table_app_and_symmetric_eq() {
        let mut eg = EGraphCore::new();
        let a = eg.mk_node(0x1000, 1, 0, 0, 0, CongrKind::Other, &[]);
        let b = eg.mk_node(0x2000, 2, 0, 0, 0, CongrKind::Other, &[]);
        let fa = eg.mk_node(
            0x3000,
            3,
            0,
            0,
            node_flag::IS_CONGR_RELEVANT,
            CongrKind::App,
            &[CongrArg::Node(a), CongrArg::Addr(0xF000)],
        );
        let fb = eg.mk_node(
            0x4000,
            4,
            0,
            0,
            node_flag::IS_CONGR_RELEVANT,
            CongrKind::App,
            &[CongrArg::Node(b), CongrArg::Addr(0xF000)],
        );
        eg.register_parent(fa, 0x1000, |x, y| x == y);
        eg.register_parent(fb, 0x2000, |x, y| x == y);
        eg.congr_insert(fa);
        eg.congr_insert(fb);
        assert_eq!(eg.congr_find_node(fa), Some(fa));
        assert_eq!(eg.congr_find_node(fb), Some(fb));

        // Merge `a` into `b`: remove `a`'s parents, update roots, reinsert -> `fa` finds `fb`.
        let mut ps = Vec::new();
        eg.remove_parents(a, &mut ps);
        assert_eq!(ps, vec![fa]);
        let mut cand = SmallVec::new();
        eg.update_roots(a, b, false, &mut cand);
        eg.merge_classes(a, b, false);
        assert_eq!(eg.congr_find_node(fa), Some(fb));

        // Symmetric `Eq a b` vs `Eq b a` query (non-internalized).
        let eq_ab = eg.mk_node(
            0x5000,
            5,
            0,
            0,
            node_flag::IS_EQ3 | node_flag::IS_CONGR_RELEVANT,
            CongrKind::Eq,
            &[CongrArg::Node(a), CongrArg::Node(b)],
        );
        eg.congr_insert(eq_ab);
        assert_eq!(
            eg.congr_find_query(
                CongrKind::Eq,
                &[CongrArg::Node(b), CongrArg::Node(a)],
                0x9999
            ),
            Some(eq_ab)
        );
    }

    /// spec 027 FR26: `update_mt` propagates `gmt` upwards and `register_parent` before `mk_node`
    /// transfers pre-registered parents onto the new node.
    #[test]
    fn egraph_update_mt_and_pre_registered_parents() {
        let mut eg = EGraphCore::new();
        let p = eg.mk_node(0x5000, 5, 0, 1, 0, CongrKind::Other, &[]);
        let gp = eg.mk_node(0x6000, 6, 0, 1, 0, CongrKind::Other, &[]);
        // Register `p` as parent of `0x4000` BEFORE `0x4000` is internalized.
        eg.register_parent(p, 0x4000, |x, y| x == y);
        eg.register_parent(gp, 0x5000, |x, y| x == y);
        let c = eg.mk_node(0x4000, 4, 0, 1, 0, CongrKind::Other, &[]);
        assert_eq!(eg.parents[c.0 as usize].as_slice(), &[p]);

        eg.update_mt(c, 7);
        assert_eq!(eg.node(p).mt, 7);
        assert_eq!(eg.node(gp).mt, 7);
        assert_eq!(eg.node(c).mt, 1);
    }
}
