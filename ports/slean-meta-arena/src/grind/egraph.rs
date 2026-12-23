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
//! - Every change goes through a method of [`EGraphCore`], which notes it in the [`ChangeLog`] once the
//!   goal's Lean fields were filled: filling them again costs what changed since.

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
    /// `GoalState.parents` has an entry for the term, an empty one perhaps.
    pub const HAS_PARENTS: u16 = 1 << 9;
    /// The homomorphism solver visited the term (`Homo.State.internalized`).
    pub const HOM: u16 = 1 << 10;
    /// Stands for a term that has no `ENode` and that something of the goal's names (a parent a program
    /// registered, `ENode.root` in a goal it changed): [`super::EGraphCore::find`] doesn't find it.
    pub const ABSENT: u16 = 1 << 11;
    /// Has an `ENode`, but isn't in `GoalState.exprs`: a program gave it one (`setENode`).
    pub const UNLISTED: u16 = 1 << 14;
    /// The node is in [`super::ChangeLog::nodes`].
    pub(super) const LOGGED: u16 = 1 << 12;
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
    /// `ENode.idx`: the goal's `nextIdx` when the node was made.
    pub idx: u64,
    /// E-matching generation (`ENode.generation`).
    pub generation: u64,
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

/// What changed in an [`EGraphCore`] since the Lean fields that show it were filled, and what of them
/// a later fill needs to know.
#[derive(Clone, Debug, Default)]
struct ChangeLog {
    /// How many nodes the fields know. The later ones are new.
    known: usize,
    /// The known nodes whose `ENode` changed, each once.
    nodes: Vec<NodeId>,
    /// The nodes whose parents changed: how many of the first ones each had then and still has.
    parents: FxHashMap<NodeId, usize>,
    /// The same for the terms without a node, by address.
    unint_parents: FxHashMap<usize, usize>,
    /// The nodes that entered or left the congruence table: the hash each is in it with now.
    congr: FxHashMap<NodeId, Option<u64>>,
    /// The nodes in the Lean field's table, with the hash each entered it with.
    congr_known: FxHashMap<NodeId, u64>,
}

/// What a fill of the Lean fields has to write ([`EGraphCore::take_changes`]).
pub struct Changes {
    /// How many nodes the fields know. The later ones are new.
    pub known: usize,
    /// The known nodes whose `ENode` changed.
    pub nodes: Vec<NodeId>,
    /// The nodes whose parents changed, each with how many of the first ones its field has already.
    pub parents: Vec<(NodeId, usize)>,
    /// The same for the terms without a node, by address.
    pub unint_parents: Vec<(usize, usize)>,
    /// The nodes that entered, left or moved in the congruence table: the hash each is in the field's
    /// with, and the one it has now.
    pub congr: Vec<(NodeId, Option<u64>, Option<u64>)>,
}

/// Flat-arena E-graph core (zero `Obj`, `#![forbid(unsafe_code)]`, spec 027 FR26).
#[derive(Clone, Debug, Default)]
pub struct EGraphCore {
    /// Dense node table indexed by `NodeId.0`.
    nodes: Vec<ENodeData>,
    /// Lookup from `Expr` address to [`NodeId`].
    by_addr: FxHashMap<usize, NodeId>,
    /// The same for the terms without an `ENode` ([`node_flag::ABSENT`]).
    absent: FxHashMap<usize, NodeId>,
    /// Flat append-only slab of congruence spine arguments.
    congr_args: Vec<CongrArg>,
    /// Parents per root [`NodeId`], indexed directly by `NodeId.0`.
    parents: Vec<SmallVec<[NodeId; 4]>>,
    /// Parents registered for a child address before that child received a [`NodeId`].
    unint_parents: FxHashMap<usize, SmallVec<[NodeId; 4]>>,
    /// Congruence hash table: `congr_hash(id) ->` congruent-root [`NodeId`]s with that hash.
    congr_table: FxHashMap<u64, SmallVec<[NodeId; 2]>>,
    /// `GoalState.nextIdx`.
    next_idx: u64,
    /// What changed since the Lean fields were filled; `None` until they first are.
    log: Option<Box<ChangeLog>>,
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

    /// The nodes of `GoalState.exprs`, in its order.
    pub fn listed(&self) -> impl Iterator<Item = NodeId> {
        const NOT: u16 = node_flag::ABSENT | node_flag::UNLISTED;
        let nodes = (0..).map(NodeId).zip(self.nodes.iter());
        nodes.filter(|(_, n)| n.flags & NOT == 0).map(|(id, _)| id)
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

    /// Mutably borrows node `id`, noted as changed.
    #[inline(always)]
    pub fn node_mut(&mut self, id: NodeId) -> &mut ENodeData {
        if self.log.is_some() {
            self.log_node(id);
        }
        &mut self.nodes[id.0 as usize]
    }

    /// Notes that the `ENode` of `id` changed.
    #[cold]
    #[inline(never)]
    fn log_node(&mut self, id: NodeId) {
        let n = &mut self.nodes[id.0 as usize];
        if let Some(log) = &mut self.log
            && (id.0 as usize) < log.known
            && !n.has_flag(node_flag::LOGGED)
        {
            n.set_flag(node_flag::LOGGED, true);
            log.nodes.push(id);
        }
    }

    /// Notes that the parents of `id` changed after the first `kept` ones, and whether
    /// `GoalState.parents` has an entry for it.
    #[inline(always)]
    fn note_parents(&mut self, id: NodeId, kept: usize, entry: bool) {
        let n = &mut self.nodes[id.0 as usize];
        n.set_flag(node_flag::HAS_PARENTS, entry);
        if let Some(log) = &mut self.log {
            let k = log.parents.entry(id).or_insert(kept);
            *k = kept.min(*k);
        }
    }

    /// Notes that the parents of the term at `addr`, which has no node, changed after the first `kept`.
    #[inline(always)]
    fn note_unint_parents(&mut self, addr: usize, kept: usize) {
        if let Some(log) = &mut self.log {
            let k = log.unint_parents.entry(addr).or_insert(kept);
            *k = kept.min(*k);
        }
    }

    /// Notes that `id` is in the congruence table under `hash`, or no longer in it.
    #[inline(always)]
    fn note_congr(&mut self, id: NodeId, hash: Option<u64>) {
        if let Some(log) = &mut self.log {
            log.congr.insert(id, hash);
        }
    }

    /// Whether anything changed since the Lean fields were filled.
    pub fn is_changed(&self) -> bool {
        match &self.log {
            None => true,
            Some(l) => {
                l.known != self.nodes.len()
                    || !l.nodes.is_empty()
                    || !l.parents.is_empty()
                    || !l.unint_parents.is_empty()
                    || !l.congr.is_empty()
            }
        }
    }

    /// Takes what changed since the Lean fields were filled, everything if they never were: the caller
    /// fills them.
    pub fn take_changes(&mut self) -> Changes {
        let mut log = match self.log.take() {
            Some(log) => log,
            None => {
                let ids = (0..self.nodes.len() as u32).map(NodeId);
                let has = |id: &NodeId| self.node(*id).has_flag(node_flag::HAS_PARENTS);
                let table = self.congr_entries();
                Box::new(ChangeLog {
                    parents: ids.filter(has).map(|id| (id, 0)).collect(),
                    unint_parents: self.unint_parents.keys().map(|&a| (a, 0)).collect(),
                    congr: table.map(|(h, id)| (id, Some(h))).collect(),
                    ..ChangeLog::default()
                })
            }
        };
        let nodes = std::mem::take(&mut log.nodes);
        for id in &nodes {
            self.nodes[id.0 as usize].set_flag(node_flag::LOGGED, false);
        }
        let mut congr: Vec<(NodeId, Option<u64>, Option<u64>)> = Vec::new();
        for (id, now) in log.congr.drain() {
            let known = match now {
                Some(h) => log.congr_known.insert(id, h),
                None => log.congr_known.remove(&id),
            };
            if known != now {
                congr.push((id, known, now));
            }
        }
        congr.sort_unstable_by_key(|&(id, ..)| id.0);
        let mut parents: Vec<_> = log.parents.drain().collect();
        parents.sort_unstable_by_key(|&(id, _)| id.0);
        let changes = Changes {
            known: std::mem::replace(&mut log.known, self.nodes.len()),
            nodes,
            parents,
            unint_parents: log.unint_parents.drain().collect(),
            congr,
        };
        self.log = Some(log);
        changes
    }

    /// The parents recorded for `id`, the first one first.
    #[inline(always)]
    pub fn parents_of(&self, id: NodeId) -> &[NodeId] {
        &self.parents[id.0 as usize]
    }

    /// The parents recorded for the term at `addr`, which has no node; `None` without an entry.
    pub fn unint_parents_of(&self, addr: usize) -> Option<&[NodeId]> {
        self.unint_parents.get(&addr).map(|v| v.as_slice())
    }

    /// `GoalState.nextIdx`.
    pub fn next_idx(&self) -> u64 {
        self.next_idx
    }

    /// Sets `GoalState.nextIdx`.
    pub fn set_next_idx(&mut self, idx: u64) {
        self.next_idx = idx;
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
        generation: u64,
        gmt: u32,
        flags: u16,
        congr_kind: CongrKind,
        congr_args: &[CongrArg],
    ) -> NodeId {
        debug_assert!(
            !self.by_addr.contains_key(&addr),
            "mk_node called twice for the same Expr address"
        );
        let id = self.push_node(addr, expr_hash, flags, congr_kind, congr_args);
        let n = &mut self.nodes[id.0 as usize];
        (n.idx, n.generation, n.mt) = (self.next_idx, generation, gmt);
        self.next_idx += 1;
        self.by_addr.insert(addr, id);
        if let Some(absent) = self.absent.remove(&addr) {
            self.rename(absent, id);
        }
        // An entry the term has in the parents is the node's now.
        let noted = self
            .log
            .as_mut()
            .and_then(|l| l.unint_parents.remove(&addr));
        match self.unint_parents.remove(&addr) {
            Some(ps) => {
                let kept = noted.unwrap_or(ps.len());
                self.parents.push(ps);
                self.note_parents(id, kept, true);
            }
            None => {
                self.parents.push(SmallVec::new());
                if noted.is_some() {
                    self.note_parents(id, 0, false);
                }
            }
        }
        id
    }

    /// A new node, a class of its own, for the term at `addr`, whose shape the other arguments are.
    fn push_node(
        &mut self,
        addr: usize,
        expr_hash: u32,
        flags: u16,
        congr_kind: CongrKind,
        congr_args: &[CongrArg],
    ) -> NodeId {
        let id = NodeId(self.nodes.len() as u32);
        let congr_off = self.congr_args.len() as u32;
        self.congr_args.extend_from_slice(congr_args);
        self.nodes.push(ENodeData {
            addr,
            idx: 0,
            generation: 0,
            expr_hash,
            next: id,
            root: id,
            congr: id,
            target: NodeId::NONE,
            size: 1,
            mt: 0,
            flags,
            congr_kind,
            congr_len: congr_args.len() as u16,
            congr_off,
        });
        id
    }

    /// The node that stands for the term at `addr`: its own, or an [`node_flag::ABSENT`] one.
    pub fn named(&self, addr: usize) -> Option<NodeId> {
        self.find(addr).or_else(|| self.absent.get(&addr).copied())
    }

    /// A node that stands for the term at `addr`, which has none ([`node_flag::ABSENT`]).
    pub fn absent_node(
        &mut self,
        addr: usize,
        expr_hash: u32,
        flags: u16,
        congr_kind: CongrKind,
        congr_args: &[CongrArg],
    ) -> NodeId {
        let flags = flags | node_flag::ABSENT;
        let id = self.push_node(addr, expr_hash, flags, congr_kind, congr_args);
        self.parents.push(SmallVec::new());
        self.absent.insert(addr, id);
        id
    }

    /// Puts `id`, the node a term got, wherever `absent` stood for it. The Lean fields name the term, so
    /// nothing changed for them.
    fn rename(&mut self, absent: NodeId, id: NodeId) {
        for n in &mut self.nodes {
            for field in [&mut n.next, &mut n.root, &mut n.congr, &mut n.target] {
                if *field == absent {
                    *field = id;
                }
            }
        }
        let parents = self
            .parents
            .iter_mut()
            .chain(self.unint_parents.values_mut());
        let table = self.congr_table.values_mut().flatten();
        for named in parents.flatten().chain(table) {
            if *named == absent {
                *named = id;
            }
        }
        if let Some(log) = &mut self.log {
            if let Some(hash) = log.congr.remove(&absent) {
                log.congr.insert(id, hash);
            }
            if let Some(hash) = log.congr_known.remove(&absent) {
                log.congr_known.insert(id, hash);
            }
        }
    }

    /// Notes that the homomorphism solver visited `id`, which no `ENode` shows.
    pub fn set_hom(&mut self, id: NodeId) {
        self.nodes[id.0 as usize].set_flag(node_flag::HOM, true);
    }

    /// The hash under which the Lean field's congruence table has `id`.
    pub fn congr_hash_filled(&self, id: NodeId) -> Option<u64> {
        self.log.as_ref()?.congr_known.get(&id).copied()
    }

    /// The congruence table's entries, each under the hash it entered with.
    pub fn congr_entries(&self) -> impl Iterator<Item = (u64, NodeId)> {
        let buckets = self.congr_table.iter();
        buckets.flat_map(|(&h, ids)| ids.iter().map(move |&id| (h, id)))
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
        let old = match replace_idx {
            Some(i) => Some(std::mem::replace(&mut bucket[i], id)),
            None => {
                bucket.push(id);
                None
            }
        };
        if let Some(old) = old {
            self.note_congr(old, None);
        }
        self.note_congr(id, Some(h));
    }

    /// Whether the table has an entry congruent to `id`, and `id` itself is that entry.
    pub fn in_congr_table(&self, id: NodeId) -> bool {
        self.congr_find_node(id) == Some(id)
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
            let gone = bucket.swap_remove(i);
            if bucket.is_empty() {
                self.congr_table.remove(&h);
            }
            self.note_congr(gone, None);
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
            let n = self.node_mut(dst);
            n.target = prev;
            n.set_flag(node_flag::FLIPPED, !prev_flipped);
            n.set_flag(node_flag::HAS_PROOF, prev_has_proof);
        }
        let first = self.node_mut(chain[0]);
        first.target = NodeId::NONE;
        first.set_flag(node_flag::FLIPPED, false);
        first.set_flag(node_flag::HAS_PROOF, false);
        chain
    }

    /// `removeParents root`: removes every congruence-relevant congruence-root parent of `root`
    /// from `congr_table`, writing the full parent list of `root` into `out_parents`. Returns the parent
    /// it stops at, one without an `ENode` (`getENode` throws).
    pub fn remove_parents(
        &mut self,
        root: NodeId,
        out_parents: &mut Vec<NodeId>,
    ) -> Option<NodeId> {
        out_parents.clear();
        out_parents.extend_from_slice(&self.parents[root.0 as usize]);
        for &p in out_parents.iter().rev() {
            let pn = &self.nodes[p.0 as usize];
            if pn.has_flag(node_flag::IS_CONGR_RELEVANT) {
                if pn.has_flag(node_flag::ABSENT) {
                    return Some(p);
                }
                if pn.congr == p {
                    self.congr_erase(p);
                }
            }
        }
        None
    }

    /// `updateRoots lhs rootNew`: sets `root = root_new` on every node in `lhs`'s circular `next`
    /// ring. When `false_addr` is the new root's address, an equality that enters the class and is
    /// not the root of its congruence class takes its place there, unless that is `False`
    /// (Lean's swap, made on the way as Lean makes it).
    pub fn update_roots(&mut self, lhs: NodeId, root_new: NodeId, false_addr: usize) {
        let is_false_root = self.node(root_new).addr == false_addr;
        let mut curr = lhs;
        loop {
            let n = self.node_mut(curr);
            n.root = root_new;
            let next = n.next;
            if is_false_root
                && n.has_flag(node_flag::IS_EQ3)
                && n.congr != curr
                && let Some(e) = self.congr_find_node(curr)
                && self.node(e).addr != false_addr
            {
                self.congr_insert(curr);
                self.node_mut(curr).congr = curr;
                self.node_mut(e).congr = curr;
            }
            if next == lhs {
                break;
            }
            curr = next;
        }
    }

    /// Splices `lhs_root`'s circular `next` ring into `rhs_root`'s and updates `rhs_root`'s
    /// `size`, `has_lambdas`, and `heq_proofs`. Its `congr` becomes `rhs_congr`, what it was before the
    /// parents of `lhs_root` went into the congruence table again: `addEqStep.go` writes the root's
    /// node back as it read it then, and with it takes back a congruence found for the root itself
    /// (`¬x` in the class of `x`).
    pub fn merge_classes(
        &mut self,
        lhs_root: NodeId,
        rhs_root: NodeId,
        rhs_congr: NodeId,
        is_heq: bool,
    ) {
        let lhs_next = self.nodes[lhs_root.0 as usize].next;
        let rhs_next = self.nodes[rhs_root.0 as usize].next;
        let lhs_size = self.nodes[lhs_root.0 as usize].size;
        let lhs_has_lam = self.nodes[lhs_root.0 as usize].has_flag(node_flag::HAS_LAMBDAS);
        let lhs_heq = self.nodes[lhs_root.0 as usize].has_flag(node_flag::HEQ_PROOFS);

        self.node_mut(lhs_root).next = rhs_next;
        let r = self.node_mut(rhs_root);
        r.next = lhs_next;
        r.congr = rhs_congr;
        r.size = r.size.saturating_add(lhs_size);
        if lhs_has_lam {
            r.set_flag(node_flag::HAS_LAMBDAS, true);
        }
        if is_heq || lhs_heq {
            r.set_flag(node_flag::HEQ_PROOFS, true);
        }
    }

    /// `updateMT root gmt`: propagates `gmt` upwards through all parent nodes with `mt < gmt`. Returns
    /// the parent it stops at, one without an `ENode` (`getENode` throws).
    pub fn update_mt(&mut self, root: NodeId, gmt: u32) -> Option<NodeId> {
        // The nodes whose parents are visited, each with how many are left: the newest goes first.
        let mut stack: SmallVec<[(NodeId, usize); 16]> = SmallVec::new();
        stack.push((root, self.parents_of(root).len()));
        while let Some((cur, left)) = stack.last_mut() {
            if *left == 0 {
                stack.pop();
                continue;
            }
            *left -= 1;
            let p = self.parents[cur.0 as usize][*left];
            let n = self.node(p);
            if n.has_flag(node_flag::ABSENT) {
                return Some(p);
            }
            if n.mt < gmt {
                self.node_mut(p).mt = gmt;
                stack.push((p, self.parents_of(p).len()));
            }
        }
        None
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
            let kept = ps.len() - 1;
            self.note_parents(root, kept, true);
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
            let kept = ps.len() - 1;
            self.note_unint_parents(child_addr, kept);
        }
    }

    /// Removes the entry of `root` from the parents (`resetParentsOf`).
    #[inline]
    pub fn reset_parents_of(&mut self, root: NodeId) {
        self.parents[root.0 as usize].clear();
        self.note_parents(root, 0, false);
    }

    /// Removes the entry of the term at `addr`, which has no node, from the parents.
    pub fn reset_unint_parents_of(&mut self, addr: usize) {
        if self.unint_parents.remove(&addr).is_some() {
            self.note_unint_parents(addr, 0);
        }
    }

    /// Gives `id` the entry `parents` (the first one first) in the parents.
    pub fn set_parents(&mut self, id: NodeId, parents: &[NodeId]) {
        self.parents[id.0 as usize] = SmallVec::from_slice(parents);
        self.note_parents(id, 0, true);
    }

    /// Gives the term at `addr`, which has no node, the entry `parents` in the parents.
    pub fn set_unint_parents(&mut self, addr: usize, parents: &[NodeId]) {
        self.unint_parents
            .insert(addr, SmallVec::from_slice(parents));
        self.note_unint_parents(addr, 0);
    }

    /// Records how `id` is congruent to others, for a node a program gave another `ENode.funCC`.
    pub fn set_congr(&mut self, id: NodeId, kind: CongrKind, args: &[CongrArg]) {
        let off = self.congr_args.len() as u32;
        self.congr_args.extend_from_slice(args);
        let n = &mut self.nodes[id.0 as usize];
        n.congr_kind = kind;
        n.congr_off = off;
        n.congr_len = args.len() as u16;
    }

    /// Copies all `parents` into `dst_root`'s parent list (`copyParentsTo`), deduplicating via
    /// `NodeId` and `expr_hash` + `eqv`.
    pub fn copy_parents_to(
        &mut self,
        parents: &[NodeId],
        dst_root: NodeId,
        mut eqv: impl FnMut(NodeId, NodeId) -> bool,
    ) {
        let kept = self.parents[dst_root.0 as usize].len();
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
        self.note_parents(dst_root, kept, true);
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

        eg.update_roots(a, b, 0);
        eg.merge_classes(a, b, b, false);
        assert!(eg.is_eqv_addrs(0x1000, 0x2000));
        assert_eq!(eg.node(b).size, 2);

        eg.update_roots(c, b, 0);
        eg.merge_classes(c, b, b, true);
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
        eg.update_roots(a, b, 0);
        eg.merge_classes(a, b, b, false);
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
