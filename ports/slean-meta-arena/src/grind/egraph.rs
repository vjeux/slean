//! Flat-arena E-graph, congruence closure, and proof forest for `grind` (spec 027 FR26).
//!
//! Pure Rust (`#![forbid(unsafe_code)]`), zero `lean_obj::Obj`:
//! - Every internalized term gets a dense [`NodeId`] (`u32`; Lean's number of it is [`ENodeData::idx`]) indexing
//!   into flat lists (`nodes`, `parents`) instead of 32-way `PersistentHashMap` tries. A goal that's copied shares
//!   them, but for the parts that one of the two has changed since ([`crate::grind::shared`]).
//! - Congruence classification ([`CongrKind`]) and argument spines ([`CongrArg`])
//!   are recorded ONCE at [`EGraphCore::mk_node`], turning `congrHash` and `isCongruent` from
//!   repeated `match_app` + `Vec` allocations + `PersistentHashMap` traversals into tight flat
//!   array loads.
//! - Equivalence-class root updates (`update_roots`), proof-forest inversion (`invert_trans`),
//!   modification-time propagation (`update_mt`), and parent-set maintenance run purely on `u32`
//!   [`NodeId`] indices.
//! - Every change goes through a method of [`EGraphCore`], which notes it in the [`ChangeLog`] once the
//!   goal's Lean fields were filled: filling them again costs what changed since.

use crate::grind::NodeId;
use crate::grind::shared::{Pages, Runs, Table};
use slean_base::hash::mix_hash;
use slean_base::hash::table::FxHashMap;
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
    /// Stands for nothing but the place where `GoalState.exprs` has the term of [`super::ENodeData::target`] once more
    /// ([`super::EGraphCore::list_again`]). It's [`ABSENT`], too.
    pub(super) const AGAIN: u16 = 1 << 13;
    /// The node is in [`super::ChangeLog::nodes`].
    pub(super) const LOGGED: u16 = 1 << 12;
}

/// What `congrHash` and `isCongruent` make of a term, by its head: worked out once, when the term gets its node.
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
    pub congr_len: u32,
    /// Where they begin there.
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
    congr_known: Table<NodeId, u64>,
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
    nodes: Pages<ENodeData>,
    /// Lookup from `Expr` address to [`NodeId`].
    by_addr: Table<usize, NodeId>,
    /// The same for the terms without an `ENode` ([`node_flag::ABSENT`]).
    absent: Table<usize, NodeId>,
    /// The congruence spines' arguments.
    congr_args: Runs<CongrArg>,
    /// Parents per root [`NodeId`], indexed directly by `NodeId.0`.
    parents: Pages<SmallVec<[NodeId; 4]>>,
    /// Parents registered for a child address before that child received a [`NodeId`].
    unint_parents: Table<usize, SmallVec<[NodeId; 4]>>,
    /// Congruence hash table: `congr_hash(id) ->` congruent-root [`NodeId`]s with that hash.
    congr_table: Table<u64, SmallVec<[NodeId; 2]>>,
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

    /// The nodes of `GoalState.exprs`, in its order: of a term that's there twice, its node twice. Those from the `first` node on, which is
    /// where the first [`Changes::known`] end that the Lean field has.
    pub fn listed_from(&self, first: usize) -> impl Iterator<Item = NodeId> {
        const NOT: u16 = node_flag::ABSENT | node_flag::UNLISTED;
        let ids = (first as u32..).map(NodeId);
        let nodes = ids.zip(self.nodes.iter_from(first));
        nodes.filter_map(|(id, n)| match n.has_flag(node_flag::AGAIN) {
            true => Some(n.target),
            false => (n.flags & NOT == 0).then_some(id),
        })
    }

    /// Those of them that the Lean field doesn't have yet.
    pub fn listed_since_filled(&self) -> impl Iterator<Item = NodeId> {
        self.listed_from(self.log.as_ref().map_or(0, |log| log.known))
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
        // order: each node is there once
        congr.sort_unstable_by_key(|&(id, ..)| id.0);
        let mut parents: Vec<_> = log.parents.drain().collect();
        // order: a map's keys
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

    /// `id`, or `Err` with it where the term has no `ENode` ([`node_flag::ABSENT`]): Lean's `getENode` throws there.
    #[inline(always)]
    pub fn known(&self, id: NodeId) -> Result<NodeId, NodeId> {
        match self.node(id).has_flag(node_flag::ABSENT) {
            true => Err(id),
            false => Ok(id),
        }
    }

    /// Walks `congr` links to the congruence root of `id`.
    pub fn get_congr_root(&self, mut id: NodeId) -> Result<NodeId, NodeId> {
        while !self.is_congr_root(self.known(id)?) {
            id = self.node(id).congr;
        }
        Ok(id)
    }

    /// The nodes from `start` on, each the `next` of the one before. In a goal that a program made they can lead to a term without an
    /// `ENode` ([`Self::known`]): that's the last one given, as an `Err`.
    fn walk<'a>(
        &'a self,
        start: NodeId,
        next: impl Fn(&ENodeData) -> Option<NodeId> + 'a,
    ) -> impl Iterator<Item = Result<NodeId, NodeId>> + 'a {
        std::iter::successors(Some(self.known(start)), move |id| {
            next(self.node((*id).ok()?)).map(|id| self.known(id))
        })
    }

    /// The class of `start` from there on, around its `next` ring, until the ring is back at it.
    pub fn class(&self, start: NodeId) -> impl Iterator<Item = Result<NodeId, NodeId>> + '_ {
        self.walk(start, move |n| (n.next != start).then_some(n.next))
    }

    /// `start`, and the path from it to the root of its proof tree.
    fn path(&self, start: NodeId) -> impl Iterator<Item = Result<NodeId, NodeId>> + '_ {
        self.walk(start, |n| Some(n.target).filter(|t| t.is_some()))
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

    /// [`EGraphCore::mk_node`] of the term of `id`, which has that node: it becomes a class of its own again, with the next number, and
    /// `GoalState.exprs` has the term once more. What Lean keeps beside the node stays: its parents, its place in the congruence table,
    /// that the homomorphisms' rules went through it.
    pub fn mk_node_again(
        &mut self,
        id: NodeId,
        generation: u64,
        gmt: u32,
        flags: u16,
        congr_kind: CongrKind,
        congr_args: &[CongrArg],
    ) {
        const STAY: u16 =
            node_flag::HAS_PARENTS | node_flag::HOM | node_flag::UNLISTED | node_flag::LOGGED;
        let idx = self.next_idx;
        self.next_idx += 1;
        let n = self.node_mut(id);
        *n = ENodeData {
            idx,
            generation,
            next: id,
            root: id,
            congr: id,
            target: NodeId::NONE,
            size: 1,
            mt: gmt,
            flags: flags | n.flags & STAY,
            ..*n
        };
        self.set_congr(id, congr_kind, congr_args);
        self.list_again(id);
    }

    /// `GoalState.exprs` has the term of `id` once more, behind all that it has.
    pub fn list_again(&mut self, id: NodeId) {
        const FLAGS: u16 = node_flag::ABSENT | node_flag::AGAIN;
        let n = *self.node(id);
        let place = self.push_node(n.addr, n.expr_hash, FLAGS, CongrKind::Other, &[]);
        self.nodes[place.0 as usize].target = id;
        self.parents.push(SmallVec::new());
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
        let congr_off = self.congr_args.push(congr_args);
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
            congr_len: congr_args.len() as u32,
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
        let becomes = |x: &mut NodeId| {
            if *x == absent {
                *x = id;
            }
        };
        let names = |n: &ENodeData| [n.next, n.root, n.congr, n.target].contains(&absent);
        self.nodes.change(names, |n| {
            let named = [&mut n.next, &mut n.root, &mut n.congr, &mut n.target];
            named.into_iter().for_each(becomes);
        });
        let has = |ids: &SmallVec<[NodeId; 4]>| ids.contains(&absent);
        let all = |ids: &mut SmallVec<[NodeId; 4]>| ids.iter_mut().for_each(becomes);
        self.parents.change(has, all);
        self.unint_parents.change(has, all);
        let has = |ids: &SmallVec<[NodeId; 2]>| ids.contains(&absent);
        self.congr_table
            .change(has, |ids| ids.iter_mut().for_each(becomes));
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
        self.congr_args.get(n.congr_off, n.congr_len as usize)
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

    /// What `congrHash` and `isCongruent` look at of the node `id`: what kind of term it is, and its parts.
    #[inline(always)]
    pub fn congr_parts(&self, id: NodeId) -> (CongrKind, &[CongrArg]) {
        (self.nodes[id.0 as usize].congr_kind, self.congr_slice(id))
    }

    /// `congrHash` (`src/Lean/Meta/Tactic/Grind/Types.lean`) of the term at `self_addr`, by its kind and parts.
    #[inline]
    pub fn congr_hash(&self, (kind, args): (CongrKind, &[CongrArg]), self_addr: usize) -> u64 {
        match kind {
            CongrKind::NestedProof => self.hash_root_arg(args[0]),
            CongrKind::NestedDecidable => mix_hash(13, self.hash_root_arg(args[0])),
            CongrKind::Eq => {
                let (h1, h2) = (self.hash_root_arg(args[0]), self.hash_root_arg(args[1]));
                mix_hash(h1.min(h2), h1.max(h2))
            }
            // (an application's: its arguments from the last to the first, then its function)
            CongrKind::Arrow | CongrKind::FunCC | CongrKind::App => {
                let hashes = args.iter().map(|&a| self.hash_root_arg(a));
                hashes.reduce(mix_hash).expect("it has parts")
            }
            CongrKind::Other => self.hash_root_arg(CongrArg::Addr(self_addr)),
        }
    }

    /// `isCongruent` of two terms, by their kinds and parts.
    #[inline]
    pub fn is_congruent(&self, a: (CongrKind, &[CongrArg]), b: (CongrKind, &[CongrArg])) -> bool {
        let same =
            |x: &CongrArg, y: &CongrArg| self.root_addr_of_arg(*x) == self.root_addr_of_arg(*y);
        a.0 == b.0
            && match (a.0, a.1, b.1) {
                (CongrKind::Other, ..) => false,
                (CongrKind::Eq, [l1, r1], [l2, r2]) => {
                    (same(l1, l2) && same(r1, r2)) || (same(l1, r2) && same(r1, l2))
                }
                (_, xs, ys) => xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| same(x, y)),
            }
    }

    /// The hash of a term under which the congruence table has the terms congruent to it, and which of those
    /// it has now.
    fn congr_slot(
        &self,
        parts: (CongrKind, &[CongrArg]),
        self_addr: usize,
    ) -> (u64, Option<usize>) {
        let h = self.congr_hash(parts, self_addr);
        let congruent = |&e: &NodeId| self.is_congruent(parts, self.congr_parts(e));
        let bucket = self.congr_table.get(&h);
        (h, bucket.and_then(|b| b.iter().position(congruent)))
    }

    /// [`Self::congr_slot`] of the node `id`.
    fn congr_slot_of(&self, id: NodeId) -> (u64, Option<usize>) {
        self.congr_slot(self.congr_parts(id), self.nodes[id.0 as usize].addr)
    }

    /// The entry of the congruence table that is congruent to the node `id`.
    pub fn congr_find_node(&self, id: NodeId) -> Option<NodeId> {
        let (h, at) = self.congr_slot_of(id);
        at.and_then(|i| Some(self.congr_table.get(&h)?[i]))
    }

    /// The entry of the congruence table that is congruent to the term at `self_addr`, a node or not
    /// (`Diseq.getDiseqFor?`), by its kind and parts.
    pub fn congr_find_query(
        &self,
        parts: (CongrKind, &[CongrArg]),
        self_addr: usize,
    ) -> Option<NodeId> {
        let (h, at) = self.congr_slot(parts, self_addr);
        at.and_then(|i| Some(self.congr_table.get(&h)?[i]))
    }

    /// `id` into the congruence table, in the place of an entry congruent to it (`PersistentHashMap.insert`).
    pub fn congr_insert(&mut self, id: NodeId) {
        let (h, at) = self.congr_slot_of(id);
        let bucket = self.congr_table.or_insert_with(h, SmallVec::new);
        match at {
            Some(i) => {
                let old = std::mem::replace(&mut bucket[i], id);
                self.note_congr(old, None);
            }
            None => bucket.push(id),
        }
        self.note_congr(id, Some(h));
    }

    /// Erases any entry congruent to `id` from `congr_table` (matching `PersistentHashMap.erase`).
    pub fn congr_erase(&mut self, id: NodeId) {
        let (h, at) = self.congr_slot_of(id);
        if let Some(i) = at
            && let Some(bucket) = self.congr_table.get_mut(&h)
        {
            let gone = bucket.swap_remove(i);
            if bucket.is_empty() {
                self.congr_table.remove(&h);
            }
            self.note_congr(gone, None);
        }
    }

    /// The nodes in `congr_table`, the first made first (used by debug `Inv.lean`, which stops at the first that's wrong).
    pub fn congr_table_entries(&self) -> Vec<NodeId> {
        let mut all: Vec<NodeId> = self.congr_entries().map(|(_, id)| id).collect();
        // order: the numbers themselves
        all.sort_unstable_by_key(|id| id.0);
        all
    }

    /// `invertTrans start`: reverses the proof-forest path from `start` to its tree root so that
    /// `start` becomes the new root (`target = NONE`, `flipped = false`, `HAS_PROOF = false`).
    ///
    /// Returns the old chain `[start, t_1, ..., t_k]` so the caller can shift any side-table
    /// proof payloads (`proofs[chain[i]] = proofs[chain[i - 1]]`, `proofs[chain[0]] = None`) in
    /// exact lockstep. Nothing changes where the path comes to a term without an `ENode`, which it returns then.
    pub fn invert_trans(&mut self, start: NodeId) -> Result<SmallVec<[NodeId; 8]>, NodeId> {
        let chain: SmallVec<[NodeId; 8]> = self.path(start).collect::<Result<_, _>>()?;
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
        Ok(chain)
    }

    /// `findCommon`: the first node on `b`'s path to the root of the proof tree that is on `a`'s.
    pub fn common(&self, a: NodeId, b: NodeId) -> Result<Option<NodeId>, NodeId> {
        let visited: SmallVec<[NodeId; 16]> = self.path(a).collect::<Result<_, _>>()?;
        let mut path = self.path(b);
        path.find(|id| id.is_ok_and(|id| visited.contains(&id)) || id.is_err())
            .transpose()
    }

    /// `removeParents root`: removes every congruence-relevant congruence-root parent of `root`
    /// from `congr_table`, writing the full parent list of `root` into `out_parents`. Returns the parent
    /// it stops at, one without an `ENode` (`getENode` throws).
    pub fn remove_parents(
        &mut self,
        root: NodeId,
        out_parents: &mut Vec<NodeId>,
    ) -> Result<(), NodeId> {
        out_parents.clear();
        out_parents.extend_from_slice(&self.parents[root.0 as usize]);
        for &p in out_parents.iter().rev() {
            let relevant = self.node(p).has_flag(node_flag::IS_CONGR_RELEVANT);
            if relevant && self.is_congr_root(self.known(p)?) {
                self.congr_erase(p);
            }
        }
        Ok(())
    }

    /// `updateRoots lhs rootNew`: sets `root = root_new` on every node in `lhs`'s circular `next`
    /// ring. When `false_addr` is the new root's address, an equality that enters the class and is
    /// not the root of its congruence class takes its place there, unless that is `False`
    /// (Lean's swap, made on the way as Lean makes it).
    /// Returns the term it stops at, one without an `ENode` (`getENode` throws).
    pub fn update_roots(
        &mut self,
        lhs: NodeId,
        root_new: NodeId,
        false_addr: usize,
    ) -> Result<(), NodeId> {
        let is_false_root = self.node(root_new).addr == false_addr;
        let mut curr = lhs;
        loop {
            let n = self.node_mut(self.known(curr)?);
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
                self.node_mut(self.known(e)?).congr = curr;
            }
            if next == lhs {
                return Ok(());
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
    pub fn update_mt(&mut self, root: NodeId, gmt: u32) -> Result<(), NodeId> {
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
            if self.node(self.known(p)?).mt < gmt {
                self.node_mut(p).mt = gmt;
                stack.push((p, self.parents_of(p).len()));
            }
        }
        Ok(())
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
            let new = SmallVec::new;
            let ps = self.unint_parents.or_insert_with(child_addr, new);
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
        let off = self.congr_args.push(args);
        let n = &mut self.nodes[id.0 as usize];
        n.congr_kind = kind;
        n.congr_off = off;
        n.congr_len = args.len() as u32;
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
    /// Two applications with many arguments that differ in the last one aren't congruent, whatever their number is: with 65,535
    /// arguments and the head there are 65,536 parts.
    #[test]
    fn applications_with_many_arguments_have_all_of_them() {
        for n in [65_534, 65_535, 65_536] {
            let mut g = EGraphCore::new();
            let app = |last: usize| {
                let mut parts = vec![CongrArg::Addr(8); n + 1];
                parts[n] = CongrArg::Addr(last);
                parts
            };
            let ids = [16, 24].map(|last| {
                let id = g.mk_node(last * 100, 0, 0, 0, 0, CongrKind::App, &app(last));
                assert_eq!(g.congr_find_node(id), None, "{n}");
                g.congr_insert(id);
                id
            });
            assert_eq!(ids.map(|id| g.congr_slice(id).len()), [n + 1; 2]);
            let again = g.mk_node(3200, 0, 0, 0, 0, CongrKind::App, &app(24));
            assert_eq!(g.congr_find_node(again), Some(ids[1]), "{n}");
        }
    }

    use super::*;

    /// spec 027 FR26: singleton creation, class merge, circular `next` ring, and `is_eqv`.
    #[test]
    fn egraph_merge_and_eqc_ring() {
        let mut eg = EGraphCore::new();
        let a = eg.mk_node(0x1000, 1, 0, 0, 0, CongrKind::Other, &[]);
        let b = eg.mk_node(0x2000, 2, 0, 0, 0, CongrKind::Other, &[]);
        let c = eg.mk_node(0x3000, 3, 0, 0, 0, CongrKind::Other, &[]);
        assert!(!eg.is_eqv_addrs(0x1000, 0x2000));

        assert_eq!(eg.update_roots(a, b, 0), Ok(()));
        eg.merge_classes(a, b, b, false);
        assert!(eg.is_eqv_addrs(0x1000, 0x2000));
        assert_eq!(eg.node(b).size, 2);

        assert_eq!(eg.update_roots(c, b, 0), Ok(()));
        eg.merge_classes(c, b, b, true);
        assert_eq!(eg.node(b).size, 3);
        assert!(eg.node(b).has_flag(node_flag::HEQ_PROOFS));

        assert_eq!(eg.class(b).collect::<Vec<_>>(), [Ok(b), Ok(c), Ok(a)]);
    }

    /// spec 027 FR26: a term without an `ENode` ends each walk that comes to it, with that term, and what the walk did before it stays
    /// (in Lean `getENode` throws there). Before, a walk around a ring that leads to one never came back.
    #[test]
    fn a_walk_ends_at_a_term_without_a_node() {
        let mut eg = EGraphCore::new();
        let a = eg.mk_node(0x1000, 1, 0, 0, 0, CongrKind::Other, &[]);
        let b = eg.mk_node(0x2000, 2, 0, 0, 0, CongrKind::Other, &[]);
        let gone = eg.absent_node(0x3000, 3, 0, CongrKind::Other, &[]);
        eg.node_mut(a).next = b;
        eg.node_mut(b).next = gone;
        assert_eq!(eg.class(a).collect::<Vec<_>>(), [Ok(a), Ok(b), Err(gone)]);
        assert_eq!(eg.class(gone).collect::<Vec<_>>(), [Err(gone)]);
        assert_eq!(eg.update_roots(a, b, 0), Err(gone));
        assert_eq!([a, b, gone].map(|id| eg.root_of(id)), [b, b, gone]);
        eg.node_mut(a).congr = b;
        assert_eq!(eg.get_congr_root(a), Ok(b));
        eg.node_mut(b).congr = gone;
        assert_eq!(eg.get_congr_root(a), Err(gone));
        eg.node_mut(b).target = gone;
        assert_eq!(eg.common(a, b), Err(gone));
        assert_eq!(eg.common(b, a), Err(gone));
        assert_eq!(eg.invert_trans(b).unwrap_err(), gone);
        assert_eq!(eg.node(b).target, gone);
    }

    /// spec 027 FR26: a term that gets a node over its first one is listed twice, by one node, which is a class of its own again, with the
    /// next number, and keeps its parents; and a copy of the Lean fields that has the first gets the second.
    #[test]
    fn a_term_with_a_second_node_is_listed_twice() {
        let mut eg = EGraphCore::new();
        let f = eg.mk_node(0x1000, 1, 0, 0, 0, CongrKind::Other, &[]);
        let e = eg.mk_node(0x2000, 2, 0, 0, 0, CongrKind::Other, &[]);
        eg.register_parent(f, 0x2000, |a, b| a == b);
        assert_eq!(eg.update_roots(e, f, 0), Ok(()));
        eg.merge_classes(e, f, f, false);
        eg.take_changes();
        let lam = node_flag::HAS_LAMBDAS;
        eg.mk_node_again(e, 7, 3, lam, CongrKind::Other, &[]);
        let g = eg.mk_node(0x3000, 3, 0, 0, 0, CongrKind::Other, &[]);
        let listed = |eg: &EGraphCore, first| eg.listed_from(first).collect::<Vec<_>>();
        assert_eq!(listed(&eg, 0), [f, e, e, g]);
        assert_eq!(eg.listed_since_filled().collect::<Vec<_>>(), [e, g]);
        assert_eq!((eg.find(0x2000), eg.next_idx()), (Some(e), 4));
        let n = eg.node(e);
        assert_eq!((n.idx, n.generation, n.mt, n.size), (2, 7, 3, 1));
        assert_eq!((n.next, n.root, n.congr, n.target), (e, e, e, NodeId::NONE));
        assert!(n.has_flag(lam) && n.has_flag(node_flag::HAS_PARENTS));
        assert_eq!(eg.parents_of(e), [f]);
        assert_eq!(eg.node(g).idx, 3);
        let changes = eg.take_changes();
        assert_eq!((changes.known, changes.nodes), (2, vec![e]));
        assert_eq!(listed(&eg, changes.known), [e, g]);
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

        let (d, other) = (
            eg.mk_node(0x400, 4, 0, 0, 0, CongrKind::Other, &[]),
            eg.mk_node(0x500, 5, 0, 0, 0, CongrKind::Other, &[]),
        );
        eg.node_mut(d).target = b;
        // spec 027 FR26: `findCommon` of two in one tree, of one with itself or its own root, and of two trees.
        let common =
            [(a, d), (a, a), (a, c), (c, a), (b, a), (a, other)].map(|(x, y)| eg.common(x, y));
        let found = [Some(b), Some(a), Some(c), Some(c), Some(b), None];
        assert_eq!(common, found.map(Ok));

        let chain = eg.invert_trans(a).unwrap();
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
        eg.congr_insert(fb);
        eg.congr_insert(fa);
        assert_eq!(eg.congr_find_node(fa), Some(fa));
        assert_eq!(eg.congr_find_node(fb), Some(fb));
        // spec 010 FR81: in the order in which the nodes were made, whatever the table's is.
        assert_eq!(eg.congr_table_entries(), vec![fa, fb]);

        // Merge `a` into `b`: remove `a`'s parents, update roots, reinsert -> `fa` finds `fb`.
        let mut ps = Vec::new();
        assert_eq!(eg.remove_parents(a, &mut ps), Ok(()));
        assert_eq!(ps, vec![fa]);
        eg.update_roots(a, b, 0).unwrap();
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
                (CongrKind::Eq, &[CongrArg::Node(b), CongrArg::Node(a)]),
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

        assert_eq!(eg.update_mt(c, 7), Ok(()));
        assert_eq!(eg.node(p).mt, 7);
        assert_eq!(eg.node(gp).mt, 7);
        assert_eq!(eg.node(c).mt, 1);
    }
}
