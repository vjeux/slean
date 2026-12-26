//! `grind`'s E-graph in slean's own form (spec 027 FR26): what Lean keeps in persistent maps of the
//! goal's state (`GoalState.enodeMap`, `exprs`, `parents`, `congrTable`, `appMap`, `indicesFound`,
//! `nextIdx`, `EMatch.State.preInstances` and `Homo.State.internalized`) is one [`EGraphSlot`], flat
//! tables indexed by [`NodeId`].
//!
//! The store is an external object in a field past Lean's of `enodeMap`'s root (`Node.entries`): a goal
//! that is copied (`splitNext`, `cases`, `saveState`) shares it, and the first change on either side
//! copies it, but for the tables' parts that stay the same ([`slean_meta_arena::grind::shared`]), as with Lean's maps. The Lean fields themselves are filled only for Lean's code, and the
//! store is made again from them where Lean's code made or changed them ([`super::goal_fields`]).

use crate::grind::goal_types::{gs_field, modify_goal_state};
use crate::sym::expr_match::safe::app_args;
use lean_obj::external::{ManagedClass, ManagedValue};
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{Expr, ExprApi as _, ExprView};
use lean_types::lean::head_index::HeadIndex;
use lean_types::lean::meta::sym::expr_ptr::ExprPtr;
use lean_types::lean::meta::tactic::grind::types::{
    EMatchDiagSource, ENode, ENodeApi as _, Goal, GoalApi as _, GoalState, GoalStateApi, ParentSet,
    ParentSetApi as _, SolverTerms, SolverTermsApi as _,
};
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};
use slean_base::sync::OnceLock;
use slean_meta_arena::grind::NodeId;
use slean_meta_arena::grind::egraph::{CongrArg, CongrKind, EGraphCore, ENodeData, node_flag};
use slean_meta_arena::grind::shared::{Pages, Table};
use slean_rt::containers::{PersistentArrayExt as _, PersistentHashMapExt as _};
use smallvec::SmallVec;
use std::hash::{Hash, Hasher};

/// `HeadIndex` wrapper hashed with Lean's `HeadIndex.hash` and compared with `HeadIndex.beq`.
#[derive(Clone)]
pub(crate) struct HeadIndexKey {
    pub(crate) key: HeadIndex,
    pub(super) hash: u64,
}

impl HeadIndexKey {
    #[inline(always)]
    pub(crate) fn new(key: HeadIndex) -> Self {
        let hash = crate::core::head_index::hash(&key);
        Self { key, hash }
    }
}

impl PartialEq for HeadIndexKey {
    #[inline(always)]
    fn eq(&self, other: &Self) -> bool {
        self.key.as_obj().addr() == other.key.as_obj().addr()
            || (self.hash == other.hash && crate::core::head_index::beq(&self.key, &other.key))
    }
}

impl Eq for HeadIndexKey {}

impl Hash for HeadIndexKey {
    #[inline(always)]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.hash.hash(state);
    }
}

/// A `PreInstance` as `BEq` and `Hashable` see it: the proof by its structure (two objects of one
/// theorem's proof are the same instance's), the assignment by address.
#[derive(Clone)]
struct PreInstanceKey {
    proof: Expr,
    args: SmallVec<[usize; 4]>,
}

impl PartialEq for PreInstanceKey {
    fn eq(&self, other: &Self) -> bool {
        self.args == other.args && slean_leanobj::expr_eq::expr_eqv(&self.proof, &other.proof)
    }
}

impl Eq for PreInstanceKey {}

impl Hash for PreInstanceKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u32(self.proof.data() as u32);
        self.args.hash(state);
    }
}

/// A term in a list of the store's: by its node if it had one when it was added.
#[derive(Clone)]
pub(super) enum Term {
    Node(NodeId),
    Unint(Expr),
}

/// The applications `GoalState.appMap` has under one key, the first one first.
#[derive(Clone, Default)]
pub(super) struct Apps {
    pub(super) terms: Pages<Term>,
    /// Which key it was, in the order they were met.
    pub(super) nth: u32,
    /// How many of them the Lean field has.
    pub(super) filled: u32,
}

names! {
    NESTED_PROOF = "Lean.Grind.nestedProof";
    NESTED_DECIDABLE = "Lean.Grind.nestedDecidable";
    EQ = "Eq";
    OPT_PARAM = "optParam";
    OUT_PARAM = "outParam";
    AUTO_PARAM = "autoParam";
}

fn egraph_class() -> ManagedClass<EGraphSlot> {
    static CLASS: OnceLock<ManagedClass<EGraphSlot>> = OnceLock::new();
    *CLASS.get_or_init(ManagedClass::<EGraphSlot>::of)
}

/// The E-graph of one goal: [`EGraphCore`], and beside it what of a node is an object, indexed by
/// [`NodeId`].
#[derive(Clone, Default)]
pub(crate) struct EGraphSlot {
    pub(crate) core: EGraphCore,
    pub(crate) exprs: Pages<Expr>,
    pub(crate) proofs: Pages<Option<Expr>>,
    pub(crate) solver_terms: Pages<SolverTerms>,
    pub(crate) diags: Pages<EMatchDiagSource>,
    /// `GoalState.indicesFound`, and in the order found.
    indices_found: Table<HeadIndexKey, ()>,
    pub(super) indices: Pages<HeadIndex>,
    /// `GoalState.appMap`.
    pub(super) app_map: Table<HeadIndexKey, Apps>,
    /// `EMatch.State.preInstances`, and in the order found.
    pre_instances: Table<PreInstanceKey, ()>,
    pub(super) instances: Pages<(Expr, LArray<Expr>)>,
    /// `Homo.State.internalized` in the order visited, and the addresses of its terms that had no node.
    pub(super) hom: Pages<Term>,
    hom_unint: Table<usize, ()>,
    /// The terms without a node that have parents, by address.
    pub(super) unint: Table<usize, Expr>,
    /// What the goal's Lean fields hold; `None` while they were never filled.
    pub(super) filled: Option<Box<super::goal_fields::Filled>>,
}

impl EGraphSlot {
    /// The `ENode` of `id`.
    pub(crate) fn materialize_enode(&self, id: NodeId) -> ENode {
        let i = id.0 as usize;
        let d = self.core.node(id);
        let self_e = self.exprs[i].clone();
        let next_e = self.exprs[d.next.0 as usize].clone();
        let root_e = self.exprs[d.root.0 as usize].clone();
        let congr_e = self.exprs[d.congr.0 as usize].clone();
        let target_q = if d.target.is_some() {
            LOption::some(self.exprs[d.target.0 as usize].clone())
        } else {
            LOption::none()
        };
        let proof_q = LOption::from_option(self.proofs[i].clone());
        ENode::mk(
            self_e,
            next_e,
            root_e,
            congr_e,
            target_q,
            proof_q,
            d.has_flag(node_flag::FLIPPED),
            Nat::from_u64(d.size as u64),
            d.has_flag(node_flag::INTERPRETED),
            d.has_flag(node_flag::CTOR),
            d.has_flag(node_flag::HAS_LAMBDAS),
            d.has_flag(node_flag::HEQ_PROOFS),
            Nat::from_u64(d.idx),
            Nat::from_u64(d.generation),
            Nat::from_u64(d.mt as u64),
            self.solver_terms[i].clone(),
            d.has_flag(node_flag::FUN_CC),
            self.diags[i].clone(),
        )
    }

    /// The entry of the term at `addr` in `GoalState.parents`, or an empty one.
    pub(crate) fn materialize_parents(&self, addr: usize) -> ParentSet {
        let parents = match self.core.find(addr) {
            Some(id) => self.core.parents_of(id),
            None => self.core.unint_parents_of(addr).unwrap_or_default(),
        };
        self.parent_set(List::nil(), parents)
    }

    /// The `ParentSet` of the parents `old` and then `new` (`ParentSet.insert` puts the newest in
    /// front).
    pub(super) fn parent_set(&self, old: List<Expr>, new: &[NodeId]) -> ParentSet {
        ParentSet::mk(
            new.iter()
                .fold(old, |l, p| List::cons(self.exprs[p.0 as usize].clone(), l)),
        )
    }

    /// `mkENodeCore`: a node for `e`, a class of its own, over the one that it has if it has one: nothing stays of what the first one says. (Lean
    /// gives a lambda a second one: what it does first, the equations for function extensionality, takes the lambda in.)
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn mk_node(
        &mut self,
        e: Expr,
        interpreted: bool,
        ctor: bool,
        generation: u64,
        gmt: u32,
        fun_cc: bool,
        diag: EMatchDiagSource,
    ) -> NodeId {
        let addr = e.as_obj().addr();
        let expr_hash = e.data() as u32;
        let (congr_kind, congr_args, mut flags) = self.shape(&e, fun_cc);
        if interpreted {
            flags |= node_flag::INTERPRETED;
        }
        if ctor {
            flags |= node_flag::CTOR;
        }
        if matches!(e.view(), ExprView::Lam { .. }) {
            flags |= node_flag::HAS_LAMBDAS;
        }
        if fun_cc {
            flags |= node_flag::FUN_CC;
        }
        if let Some(id) = self.core.find(addr) {
            self.core
                .mk_node_again(id, generation, gmt, flags, congr_kind, &congr_args);
            let i = id.0 as usize;
            self.proofs[i] = None;
            self.solver_terms[i] = SolverTerms::nil();
            self.diags[i] = diag;
            self.push_objs(e, EMatchDiagSource::other());
            return id;
        }
        let id = self.core.mk_node(
            addr,
            expr_hash,
            generation,
            gmt,
            flags,
            congr_kind,
            &congr_args,
        );
        self.push_objs(e, diag);
        id
    }

    /// `exprs` has the term of `id` once more.
    pub(super) fn list_again(&mut self, id: NodeId) {
        self.core.list_again(id);
        let e = self.exprs[id.0 as usize].clone();
        self.push_objs(e, EMatchDiagSource::other());
    }

    /// How `e` is congruent to others, and the flags that say what kind of term it is.
    fn shape(&self, e: &Expr, fun_cc: bool) -> (CongrKind, SmallVec<[CongrArg; 8]>, u16) {
        let (kind, args, is_eq3) = classify_congr(&self.core, e, fun_cc);
        let mut flags = 0;
        if is_eq3 {
            flags |= node_flag::IS_EQ3;
        }
        if crate::grind::core::is_congr_relevant(e) {
            flags |= node_flag::IS_CONGR_RELEVANT;
        }
        (kind, args, flags)
    }

    /// A node for `e`, which a program gives an `ENode`: it isn't in `exprs`.
    pub(crate) fn mk_unlisted_node(&mut self, e: Expr, n: &ENode) -> NodeId {
        let diag = n.ematch_diag_source().clone();
        let id = self.mk_node(e, false, false, 0, 0, n.fun_cc(), diag);
        self.core.node_mut(id).set_flag(node_flag::UNLISTED, true);
        id
    }

    /// The node that stands for `e`, which may have no `ENode` ([`node_flag::ABSENT`]).
    pub(crate) fn node_of(&mut self, e: &Expr) -> NodeId {
        let addr = e.as_obj().addr();
        if let Some(id) = self.core.named(addr) {
            return id;
        }
        let (kind, args, flags) = self.shape(e, false);
        let hash = e.data() as u32;
        let id = self.core.absent_node(addr, hash, flags, kind, &args);
        self.push_objs(e.clone(), EMatchDiagSource::other());
        id
    }

    /// The objects of the newest node.
    fn push_objs(&mut self, e: Expr, diag: EMatchDiagSource) {
        self.exprs.push(e);
        self.proofs.push(None);
        self.solver_terms.push(SolverTerms::nil());
        self.diags.push(diag);
    }

    /// `setENode`: every field of `n` for the node `id`.
    pub(crate) fn overwrite_from_enode(&mut self, id: NodeId, n: &ENode) {
        let i = id.0 as usize;
        let (next, root, congr) = (
            self.node_of(n.next()),
            self.node_of(n.root()),
            self.node_of(n.congr()),
        );
        let target = match n.target_q().get() {
            Some(t) => self.node_of(t),
            None => NodeId::NONE,
        };
        if n.fun_cc() != self.core.node(id).has_flag(node_flag::FUN_CC) {
            let (kind, args, _) = classify_congr(&self.core, &self.exprs[i], n.fun_cc());
            self.core.set_congr(id, kind, &args);
        }
        let d = self.core.node_mut(id);
        d.next = next;
        d.root = root;
        d.congr = congr;
        d.target = target;
        d.idx = n.idx().to_u64().unwrap_or(u64::MAX);
        d.generation = n.generation().to_u64().unwrap_or(u64::MAX);
        d.size = small(n.size());
        d.mt = small(n.mt());
        d.set_flag(node_flag::FLIPPED, n.flipped());
        d.set_flag(node_flag::INTERPRETED, n.interpreted());
        d.set_flag(node_flag::CTOR, n.ctor());
        d.set_flag(node_flag::HAS_LAMBDAS, n.has_lambdas());
        d.set_flag(node_flag::HEQ_PROOFS, n.heq_proofs());
        d.set_flag(node_flag::FUN_CC, n.fun_cc());
        d.set_flag(node_flag::HAS_PROOF, n.proof_q().get().is_some());
        self.proofs[i] = n.proof_q().get().cloned();
        self.solver_terms[i] = n.s_terms().clone();
        self.diags[i] = n.ematch_diag_source().clone();
    }

    /// Reverses the proof-forest path from `start` to its tree root in both `core` and `proofs`.
    /// Returns any overwritten proof to drop outside the borrow.
    pub(crate) fn invert_trans(&mut self, start: NodeId) -> Option<Expr> {
        let chain = self.core.invert_trans(start);
        if chain.len() <= 1 {
            return self.proofs[start.0 as usize].take();
        }
        // Shift `proofs[chain[i]] = proofs[chain[i - 1]]` back-to-front, leaving `chain[0]` None.
        let mut dropped = self.proofs[chain[chain.len() - 1].0 as usize].take();
        for i in (1..chain.len()).rev() {
            let p = self.proofs[chain[i - 1].0 as usize].take();
            let prev = std::mem::replace(&mut self.proofs[chain[i].0 as usize], p);
            if dropped.is_none() {
                dropped = prev;
            }
        }
        dropped
    }

    /// `registerParent`: `parent` in the parents of `child`'s root.
    pub(crate) fn register_parent(&mut self, parent: NodeId, child: &Expr) {
        let addr = child.as_obj().addr();
        if self.core.find(addr).is_none() {
            self.unint.or_insert_with(addr, || child.clone());
        }
        let exprs = &self.exprs;
        self.core.register_parent(parent, addr, |a, b| {
            lean_glue::instances::lean_expr_eqv(
                exprs[a.0 as usize].obj(),
                exprs[b.0 as usize].obj(),
            )
        });
    }

    /// Copies `parents` into `dst_root`'s parent list.
    pub(crate) fn copy_parents_to(&mut self, parents: &[NodeId], dst_root: NodeId) {
        let exprs = &self.exprs;
        self.core.copy_parents_to(parents, dst_root, |a, b| {
            lean_glue::instances::lean_expr_eqv(
                exprs[a.0 as usize].obj(),
                exprs[b.0 as usize].obj(),
            )
        });
    }
}

impl PreInstanceKey {
    fn new(proof: &Expr, assignment: &LArray<Expr>) -> Self {
        PreInstanceKey {
            proof: proof.clone(),
            args: assignment.iter().map(|a| a.as_obj().addr()).collect(),
        }
    }
}

/// The parts Lean keeps in maps of their own: added to here, by `grind` and from the Lean fields.
impl EGraphSlot {
    /// The term `t`.
    pub(super) fn term<'a>(&'a self, t: &'a Term) -> &'a Expr {
        match t {
            Term::Node(id) => &self.exprs[id.0 as usize],
            Term::Unint(e) => e,
        }
    }

    /// The node of the term `t`, if it has one now.
    fn node_of_term(&self, t: &Term) -> Option<NodeId> {
        match t {
            Term::Node(id) => Some(*id),
            Term::Unint(e) => self.core.find(e.as_obj().addr()),
        }
    }

    /// `e` for a list of the store's.
    fn as_term(&self, e: Expr) -> Term {
        match self.core.find(e.as_obj().addr()) {
            Some(id) => Term::Node(id),
            None => Term::Unint(e),
        }
    }

    pub(super) fn add_index(&mut self, k: HeadIndex) {
        let new = self.indices_found.insert(HeadIndexKey::new(k.clone()), ());
        if new.is_none() {
            self.indices.push(k);
        }
    }

    pub(super) fn add_app(&mut self, key: HeadIndex, e: Expr) {
        let term = self.as_term(e);
        let nth = self.app_map.len() as u32;
        let new = || Apps {
            nth,
            ..Apps::default()
        };
        let apps = &mut self.app_map;
        let apps = apps.or_insert_with(HeadIndexKey::new(key.clone()), new);
        if apps.filled as usize == apps.terms.len()
            && let Some(f) = &mut self.filled
        {
            f.note_app(key);
        }
        apps.terms.push(term);
    }

    fn add_instance(&mut self, k: PreInstanceKey, proof: Expr, assignment: LArray<Expr>) -> bool {
        let new = self.pre_instances.insert(k, ()).is_none();
        if new {
            self.instances.push((proof, assignment));
        }
        new
    }

    /// Adds an instance the Lean field has.
    pub(super) fn add_known_instance(&mut self, proof: Expr, assignment: LArray<Expr>) {
        self.add_instance(PreInstanceKey::new(&proof, &assignment), proof, assignment);
    }

    pub(super) fn hom_visited(&self, e: &Expr) -> bool {
        let addr = e.as_obj().addr();
        let node = self.core.find(addr);
        node.is_some_and(|id| self.core.node(id).has_flag(node_flag::HOM))
            || self.hom_unint.contains_key(&addr)
    }

    pub(super) fn hom_visit(&mut self, e: &Expr) {
        let term = self.as_term(e.clone());
        match &term {
            Term::Node(id) => self.core.set_hom(*id),
            Term::Unint(e) => {
                self.hom_unint.insert(e.as_obj().addr(), ());
            }
        }
        self.hom.push(term);
    }
}

impl ManagedValue for EGraphSlot {
    /// In the root of `enodeMap` ([`root`]): a goal that Lean's code writes to a file has its fields filled, and what reads it makes
    /// the store from them.
    const IS_BEHIND: bool = true;

    fn visit_objs(&self, f: &mut dyn FnMut(&Obj)) {
        for e in self.exprs.iter() {
            f(e.as_obj());
        }
        for p in self.proofs.iter().flatten() {
            f(p.as_obj());
        }
        for st in self.solver_terms.iter() {
            f(st.as_obj());
        }
        for d in self.diags.iter() {
            f(d.as_obj());
        }
        for k in self.indices.iter() {
            f(k.as_obj());
        }
        for k in self.indices_found.keys() {
            f(k.key.as_obj());
        }
        let listed = self.app_map.values().flat_map(|a| a.terms.iter());
        for t in listed.chain(self.hom.iter()) {
            if let Term::Unint(e) = t {
                f(e.as_obj());
            }
        }
        for k in self.app_map.keys() {
            f(k.key.as_obj());
        }
        for k in self.pre_instances.keys() {
            f(k.proof.as_obj());
        }
        for (proof, assignment) in self.instances.iter() {
            f(proof.as_obj());
            f(assignment.as_obj());
        }
        for e in self.unint.values() {
            f(e.as_obj());
        }
        for o in self.filled.iter().flat_map(|f| f.objs()) {
            f(o);
        }
    }
}

/// A number of a node's in 32 bits: `grind` counts terms and rounds, one by one from 0.
pub(crate) fn small(n: &Nat) -> u32 {
    n.to_u64()
        .and_then(|n| u32::try_from(n).ok())
        .unwrap_or(u32::MAX)
}

/// Test probe verifying `EGraphSlot` owned directly by `ManagedClass` marks every held `Obj`
/// multi-threaded through `m_foreach`, survives `on_session_switch` / `run_idle_hooks`, COW-clones
/// cleanly on another thread without mutating the original, and drops safely across threads
/// (`spec 003 FR22`, `spec 027 FR26`, `spec 044 FR3`).
#[doc(hidden)]
pub fn assert_managed_egraph_marks_mt_and_cows_across_threads() {
    let mut ext = egraph_class().wrap(EGraphSlot::default());
    let e1 = Expr::lit(lean_types::lean::expr::Literal::str_val(
        lean_obj::LString::new("egraph-node-1"),
    ));
    let k1 = Expr::lit(lean_types::lean::expr::Literal::str_val(
        lean_obj::LString::new("a term without a node"),
    ));
    assert!(e1.as_obj().rc() > 0 && k1.as_obj().rc() > 0);
    {
        let eg = egraph_class().make_mut(&mut ext).expect("EGraphSlot");
        let _ = eg.mk_node(
            e1.clone(),
            false,
            false,
            0,
            0,
            true,
            EMatchDiagSource::other(),
        );
        eg.hom.push(Term::Unint(k1.clone()));
    }
    // Session switch / worker idle hooks have no pool to wipe: `ext` remains live and intact.
    slean_rt::task::run_idle_hooks();
    assert_eq!(egraph_class().get(&ext).unwrap().exprs.len(), 1);
    // Crossing threads via `Shared::new` runs `lean_mark_mt` -> `m_foreach` -> marks every held Obj.
    let shared = lean_obj::Shared::new(ext);
    assert!(shared.get().rc() < 0, "external is MT");
    assert!(e1.as_obj().rc() < 0, "EGraphSlot.exprs[0] marked MT");
    assert!(k1.as_obj().rc() < 0, "EGraphSlot.hom[0] marked MT");
    let remote = shared.clone();
    slean_base::thread::spawn(move || {
        let mut local = remote.into_inner();
        let orig = local.addr();
        assert_eq!(egraph_class().get(&local).unwrap().exprs.len(), 1);
        let e2 = Expr::lit(lean_types::lean::expr::Literal::str_val(
            lean_obj::LString::new("egraph-node-2"),
        ));
        egraph_class().make_mut(&mut local).unwrap().mk_node(
            e2,
            false,
            false,
            0,
            0,
            true,
            EMatchDiagSource::other(),
        );
        assert_ne!(local.addr(), orig, "MT EGraphSlot COW-clones on make_mut");
        assert_eq!(egraph_class().get(&local).unwrap().exprs.len(), 2);
        drop(local);
    })
    .join()
    .unwrap();
    assert_eq!(egraph_class().get(shared.get()).unwrap().exprs.len(), 1);
    drop(shared);
}

/// `enodeMap`'s root (`Node.entries`): Lean's field, the entries, and past it the store.
pub(super) fn root(entries: Obj, store: Obj) -> Obj {
    Obj::new_ctor(0, [entries, store], 0).finish()
}

/// `enodeMap`'s root for the store `s`.
pub(super) fn root_with(entries: Obj, s: EGraphSlot) -> Obj {
    root(entries, egraph_class().wrap(s))
}

/// An empty `enodeMap` with an empty store, a new goal's.
pub(crate) fn empty_enode_map() -> Obj {
    let map = PersistentHashMap::<ExprPtr, ENode>::empty().into_obj();
    let entries = map.ctor().expect("a node").field(0).clone();
    root_with(entries, EGraphSlot::default())
}

/// The store in `enodeMap`'s root, if slean's code has seen the goal.
pub(super) fn store_in(enode_map: &Obj) -> Option<&EGraphSlot> {
    match enode_map.ctor()?.fields() {
        [_, store] => egraph_class().get(store),
        _ => None,
    }
}

/// `enodeMap`'s root changed by `f`, with the store its own (copied if another goal has it too).
pub(super) fn with_store<R>(
    enode_map: Obj,
    f: impl FnOnce(&mut Obj, &mut EGraphSlot) -> R,
) -> (Obj, R) {
    let mut o = enode_map;
    let mut m = o.make_mut().expect("enodeMap's root");
    let (mut entries, mut store) = (m.take(0), m.take(1));
    let s = egraph_class()
        .make_mut(&mut store)
        .expect("the goal's store");
    let r = f(&mut entries, s);
    m.set(0, entries);
    m.set(1, store);
    (o, r)
}

/// `f` on the store of `goal`, a value that Lean's code may have made or changed: one made from its
/// fields where they are no longer slean's.
pub(crate) fn with_egraph_ref<R>(goal: &Goal, f: impl FnOnce(&EGraphSlot) -> R) -> R {
    let gs = goal.to_goal_state();
    match store_in(gs.enode_map()) {
        Some(s) if s.holds(gs) => f(s),
        _ => f(&EGraphSlot::of_fields(gs)),
    }
}

/// `f` on the store of `GoalM`'s goal, which its cell holds in slean's form (`slean_rt::states`).
#[inline]
pub(crate) fn with_goal_egraph_ref<R>(g: &mut GoalM<'_>, f: impl FnOnce(&EGraphSlot) -> R) -> R {
    g.with_state(|goal| f(store_in(goal.to_goal_state().enode_map()).expect("the goal's store")))
}

/// `f` on the store of `GoalM`'s goal, which it may change: in place unless a copy of the goal has the
/// store too.
pub(crate) fn with_egraph_mut<R>(g: &mut GoalM<'_>, f: impl FnOnce(&mut EGraphSlot) -> R) -> R {
    let mut out = None;
    modify_goal_state(g, |gs| {
        gs.modify_field(
            gs_field::ENODE_MAP,
            <GoalState as GoalStateApi>::enode_map,
            |map| {
                let (map, r) = with_store(map, |_, s| f(s));
                out = Some(r);
                map
            },
        );
    });
    out.expect("set by the update")
}

/// Resolves an expression reference into a [`CongrArg`] using `core.by_addr`.
#[inline(always)]
fn arg_of(core: &EGraphCore, e: &Expr) -> CongrArg {
    let addr = e.as_obj().addr();
    match core.find(addr) {
        Some(nid) => CongrArg::Node(nid),
        None => CongrArg::Addr(addr),
    }
}

/// What Lean's `congrHash` and `isCongruent` look at of `e` (`src/Lean/Meta/Tactic/Grind/Types.lean`): what kind of term
/// it is, its parts, and whether it's an equation as `isEq` sees one.
pub(crate) fn classify_congr(
    core: &EGraphCore,
    e: &Expr,
    fun_cc: bool,
) -> (CongrKind, SmallVec<[CongrArg; 8]>, bool) {
    let mut args = SmallVec::<[CongrArg; 8]>::new();
    match e.view() {
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            args.push(arg_of(core, binder_type));
            args.push(arg_of(core, body));
            (CongrKind::Arrow, args, false)
        }
        ExprView::App { r#fn, arg } => {
            // Walk the raw `App` spine without allocating; check if any annotation wrapper sits on
            // the spine so we only invoke `app_args` on the rare annotated case.
            let mut raw_args: SmallVec<[&Expr; 8]> = SmallVec::new();
            raw_args.push(arg);
            let mut head = r#fn;
            let mut saw_ann = false;
            loop {
                match head.view() {
                    ExprView::App { r#fn: hf, arg: ha } => {
                        raw_args.push(ha);
                        head = hf;
                    }
                    ExprView::Mdata { .. } => {
                        saw_ann = true;
                        break;
                    }
                    _ => break,
                }
            }
            let n = raw_args.len();
            let is_eq3 = !saw_ann
                && n == 3
                && matches!(head.view(), ExprView::Const { decl_name, .. } if decl_name == EQ.get());
            if !saw_ann {
                if let ExprView::Const { decl_name, .. } = head.view() {
                    if decl_name == OPT_PARAM.get()
                        || decl_name == OUT_PARAM.get()
                        || decl_name == AUTO_PARAM.get()
                    {
                        saw_ann = true;
                    } else if n == 2 && decl_name == NESTED_PROOF.get() {
                        args.push(arg_of(core, raw_args[1]));
                        return (CongrKind::NestedProof, args, false);
                    } else if n == 2 && decl_name == NESTED_DECIDABLE.get() {
                        args.push(arg_of(core, raw_args[1]));
                        return (CongrKind::NestedDecidable, args, false);
                    } else if n == 3 && decl_name == EQ.get() {
                        // `raw_args` is right-to-left: `[rhs, lhs, alpha]`.
                        args.push(arg_of(core, raw_args[1]));
                        args.push(arg_of(core, raw_args[0]));
                        return (CongrKind::Eq, args, true);
                    }
                }
            }
            if saw_ann {
                if let Some(a) = app_args(e, NESTED_PROOF.get(), 2) {
                    args.push(arg_of(core, &a[0]));
                    return (CongrKind::NestedProof, args, false);
                }
                if let Some(a) = app_args(e, NESTED_DECIDABLE.get(), 2) {
                    args.push(arg_of(core, &a[0]));
                    return (CongrKind::NestedDecidable, args, false);
                }
                if let Some(a) = app_args(e, EQ.get(), 3) {
                    args.push(arg_of(core, &a[1]));
                    args.push(arg_of(core, &a[2]));
                    return (CongrKind::Eq, args, is_eq3);
                }
            }
            if fun_cc {
                args.push(arg_of(core, r#fn));
                args.push(arg_of(core, arg));
                return (CongrKind::FunCC, args, is_eq3);
            }
            // Right-to-left arguments followed by head, matching `congrHash.go` / `isCongruent.go`.
            for &a in &raw_args {
                args.push(arg_of(core, a));
            }
            args.push(arg_of(core, head));
            (CongrKind::App, args, is_eq3)
        }
        ExprView::Mdata { .. } => {
            // (`match_expr` looks past metadata for the three heads that count)
            if let Some(a) = app_args(e, NESTED_PROOF.get(), 2) {
                args.push(arg_of(core, &a[0]));
                return (CongrKind::NestedProof, args, false);
            }
            if let Some(a) = app_args(e, NESTED_DECIDABLE.get(), 2) {
                args.push(arg_of(core, &a[0]));
                return (CongrKind::NestedDecidable, args, false);
            }
            if let Some(a) = app_args(e, EQ.get(), 3) {
                args.push(arg_of(core, &a[1]));
                args.push(arg_of(core, &a[2]));
                return (CongrKind::Eq, args, false);
            }
            (CongrKind::Other, args, false)
        }
        _ => (CongrKind::Other, args, false),
    }
}

/// Fast zero-ENode query for `congr_table_find` (handles both internalized nodes and ad-hoc
/// non-internalized queries such as `Diseq.getDiseqFor?`).
pub(crate) fn congr_find(g: &mut GoalM<'_>, e: &Expr) -> Option<Expr> {
    with_goal_egraph_ref(g, |eg| {
        let addr = e.as_obj().addr();
        let found = if let Some(id) = eg.core.find(addr) {
            eg.core.congr_find_node(id)
        } else {
            let (kind, args, _) = classify_congr(&eg.core, e, false);
            eg.core.congr_find_query((kind, &args), addr)
        };
        found.map(|id| eg.exprs[id.0 as usize].clone())
    })
}

impl EGraphSlot {
    /// `isCongruent`.
    pub(crate) fn is_congruent(&self, a: &Expr, b: &Expr) -> bool {
        // (a term without a node: its parts are worked out here)
        let made = [a, b].map(|e| match self.core.find(e.as_obj().addr()) {
            Some(id) => Err(id),
            None => Ok(classify_congr(&self.core, e, false)),
        });
        let [a, b] = [0, 1].map(|i| match &made[i] {
            // not a Lean exception: a term with a node
            Err(id) => self.core.congr_parts(*id),
            Ok((kind, args, _)) => (*kind, &args[..]),
        });
        self.core.is_congruent(a, b)
    }
}

/// Snapshot of a node's scalar flags needed by `add_eq_step` without allocating an `ENode` `Obj`.
#[derive(Clone, Copy)]
pub(crate) struct NodeMeta {
    pub(crate) id: NodeId,
    pub(crate) congr: NodeId,
    pub(crate) size: u32,
    pub(crate) interpreted: bool,
    pub(crate) ctor: bool,
    pub(crate) has_lambdas: bool,
    pub(crate) heq_proofs: bool,
}

impl NodeMeta {
    pub(crate) fn from_data(id: NodeId, d: &ENodeData) -> Self {
        Self {
            id,
            congr: d.congr,
            size: d.size,
            interpreted: d.has_flag(node_flag::INTERPRETED),
            ctor: d.has_flag(node_flag::CTOR),
            has_lambdas: d.has_flag(node_flag::HAS_LAMBDAS),
            heq_proofs: d.has_flag(node_flag::HEQ_PROOFS),
        }
    }
}

/// `goal.exprs`: the goal's terms in the order they were internalized. What its field holds, where Lean's code may have put a term without a
/// node, or one twice, and then the terms that `grind` added since the field was filled.
pub(crate) fn goal_exprs(goal: &Goal) -> Vec<Expr> {
    let field = PersistentArray::<Expr>::cast_ref(goal.to_goal_state().exprs());
    let mut all = field.elems();
    with_egraph_ref(goal, |eg| {
        let new = eg.core.listed_since_filled();
        all.extend(new.map(|id| eg.exprs[id.0 as usize].clone()));
    });
    all
}

/// `goal.exprs` as the array that Lean has, for what asks it by index: its field, and what [`goal_exprs`] has beyond it pushed on.
pub(crate) fn goal_exprs_array(goal: &Goal) -> PersistentArray<Expr> {
    let field = PersistentArray::<Expr>::cast_ref(goal.to_goal_state().exprs()).clone();
    with_egraph_ref(goal, |eg| {
        let new = eg.core.listed_since_filled();
        new.fold(field, |a, id| a.push(eg.exprs[id.0 as usize].clone()))
    })
}

/// Whether `e` has a node in `goal`.
pub(crate) fn goal_contains_expr(goal: &Goal, e: &Expr) -> bool {
    with_egraph_ref(goal, |eg| eg.core.find(e.as_obj().addr()).is_some())
}

/// The terms in the congruence table.
pub(crate) fn goal_congr_table_exprs(g: &mut GoalM<'_>) -> Vec<Expr> {
    with_goal_egraph_ref(g, |eg| {
        let ids = eg.core.congr_table_entries();
        ids.into_iter()
            .map(|id| eg.exprs[id.0 as usize].clone())
            .collect()
    })
}

/// Fast zero-ENode helper: returns `(root_expr, solver_terms)` for `e`'s equivalence class root.
pub(crate) fn root_solver_terms(g: &mut GoalM<'_>, e: &Expr) -> Option<(Expr, SolverTerms)> {
    with_goal_egraph_ref(g, |eg| {
        let id = eg.core.find(e.as_obj().addr())?;
        let r = eg.core.root_of(id);
        Some((
            eg.exprs[r.0 as usize].clone(),
            eg.solver_terms[r.0 as usize].clone(),
        ))
    })
}

/// Sets the solver terms of `e`, if it has a node.
pub(crate) fn set_solver_terms(g: &mut GoalM<'_>, e: &Expr, terms: SolverTerms) {
    let addr = e.as_obj().addr();
    with_egraph_mut(g, |eg| {
        if let Some(id) = eg.core.find(addr) {
            eg.core.node_mut(id);
            eg.solver_terms[id.0 as usize] = terms;
        }
    })
}

/// Fast zero-ENode helper: returns `(target?, proof?, flipped)` for `proof.rs` path walks.
pub(crate) fn proof_step(
    g: &mut GoalM<'_>,
    e: &Expr,
) -> Option<(Option<Expr>, Option<Expr>, bool)> {
    with_goal_egraph_ref(g, |eg| {
        let id = eg.core.find(e.as_obj().addr())?;
        let d = eg.core.node(id);
        let target = d
            .target
            .is_some()
            .then(|| eg.exprs[d.target.0 as usize].clone());
        let proof = eg.proofs[id.0 as usize].clone();
        Some((target, proof, d.has_flag(node_flag::FLIPPED)))
    })
}

// -----------------------------------------------------------------------------
// Flat-arena `indices_found`, `app_map`, `pre_instances`, and zero-ENode E-matching
// (Slice 4, spec 027 FR26)
// -----------------------------------------------------------------------------

#[inline(always)]
fn app_fn_ref(e: &Expr) -> &Expr {
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    f
}

#[inline(always)]
fn app_num_args_ref(e: &Expr) -> usize {
    let mut f = e;
    let mut k = 0;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
        k += 1;
    }
    k
}

/// Adds `k` to `indicesFound`.
pub(crate) fn update_indices_found(g: &mut GoalM<'_>, k: HeadIndex) {
    if !indices_found_contains(g, &k) {
        with_egraph_mut(g, |eg| eg.add_index(k));
    }
}

/// Whether `sym` is in `indicesFound`.
#[inline]
pub(crate) fn indices_found_contains(g: &mut GoalM<'_>, sym: &HeadIndex) -> bool {
    let hk = HeadIndexKey::new(sym.clone());
    with_goal_egraph_ref(g, |eg| eg.indices_found.contains_key(&hk))
}

/// `updateAppMap`: `e` under `key` in `appMap`.
#[inline]
pub(crate) fn update_app_map(g: &mut GoalM<'_>, key: HeadIndex, e: Expr) {
    with_egraph_mut(g, |eg| eg.add_app(key, e))
}

/// The applications `appMap` has under `key`, the newest first.
pub(crate) fn app_map_exprs(g: &mut GoalM<'_>, key: &HeadIndex) -> Vec<Expr> {
    let hk = HeadIndexKey::new(key.clone());
    with_goal_egraph_ref(g, |eg| {
        let apps = eg.app_map.get(&hk).map(|a| a.terms.iter().rev());
        apps.into_iter()
            .flatten()
            .map(|t| eg.term(t).clone())
            .collect()
    })
}

/// `markTheoremInstance`: whether the instance is new.
pub(crate) fn mark_theorem_instance(
    g: &mut GoalM<'_>,
    proof: Expr,
    assignment: LArray<Expr>,
) -> bool {
    let key = PreInstanceKey::new(&proof, &assignment);
    if with_goal_egraph_ref(g, |eg| eg.pre_instances.contains_key(&key)) {
        return false;
    }
    with_egraph_mut(g, |eg| eg.add_instance(key, proof, assignment))
}

/// Zero-`ENode`, zero-`List` candidate filter for `EMatch.main`: returns `(app, generation)` for
/// every app matching `p`'s head with `(heqProofs || self == congr) && (!useMT || mt == gmt)` in
/// newest-first order.
pub(crate) fn ematch_main_candidates(
    g: &mut GoalM<'_>,
    p: &Expr,
    use_mt: bool,
    gmt: u32,
) -> Vec<(Expr, u64)> {
    if matches!(p.view(), ExprView::Const { .. }) {
        let addr = p.as_obj().addr();
        return with_goal_egraph_ref(g, |eg| {
            let Some(id) = eg.core.find(addr) else {
                return Vec::new();
            };
            let d = eg.core.node(id);
            if (d.has_flag(node_flag::HEQ_PROOFS) || d.congr == id) && (!use_mt || d.mt == gmt) {
                vec![(eg.exprs[id.0 as usize].clone(), d.generation)]
            } else {
                Vec::new()
            }
        });
    }
    let hk = HeadIndexKey::new(crate::core::head_index::to_head_index(p.clone()));
    with_goal_egraph_ref(g, |eg| {
        let Some(apps) = eg.app_map.get(&hk) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        for t in apps.terms.iter().rev() {
            let Some(id) = eg.node_of_term(t) else {
                continue;
            };
            let d = eg.core.node(id);
            if (d.has_flag(node_flag::HEQ_PROOFS) || d.congr == id) && (!use_mt || d.mt == gmt) {
                out.push((eg.exprs[id.0 as usize].clone(), d.generation));
            }
        }
        out
    })
}

/// Zero-`ENode`, zero-`List` candidate filter for `EMatch.processContinue`: returns
/// `(app, generation)` for apps matching `p`'s head with `generation < max_gen` and
/// `(heqProofs || self == congr)` in newest-first order.
pub(crate) fn ematch_continue_candidates(
    g: &mut GoalM<'_>,
    p: &Expr,
    max_gen: u64,
) -> Vec<(Expr, u64)> {
    if matches!(p.view(), ExprView::Const { .. }) {
        let addr = p.as_obj().addr();
        return with_goal_egraph_ref(g, |eg| {
            let Some(id) = eg.core.find(addr) else {
                return Vec::new();
            };
            let d = eg.core.node(id);
            if d.generation < max_gen && (d.has_flag(node_flag::HEQ_PROOFS) || d.congr == id) {
                vec![(eg.exprs[id.0 as usize].clone(), d.generation)]
            } else {
                Vec::new()
            }
        });
    }
    let hk = HeadIndexKey::new(crate::core::head_index::to_head_index(p.clone()));
    with_goal_egraph_ref(g, |eg| {
        let Some(apps) = eg.app_map.get(&hk) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        for t in apps.terms.iter().rev() {
            let Some(id) = eg.node_of_term(t) else {
                continue;
            };
            let d = eg.core.node(id);
            if d.generation < max_gen && (d.has_flag(node_flag::HEQ_PROOFS) || d.congr == id) {
                out.push((eg.exprs[id.0 as usize].clone(), d.generation));
            }
        }
        out
    })
}

/// Zero-`ENode` equivalence-class candidate scan for `EMatch.processMatch`: walks `e`'s circular
/// `next` ring in pure `u32`s and returns only nodes matching `isCandidate(n, p_fn, num_args, max_gen)`.
pub(crate) fn ematch_eqc_candidates(
    g: &mut GoalM<'_>,
    e: &Expr,
    p_fn: &Expr,
    num_args: usize,
    max_gen: u64,
) -> SmallVec<[(Expr, u64); 4]> {
    let addr = e.as_obj().addr();
    with_goal_egraph_ref(g, |eg| {
        let mut out = SmallVec::new();
        let Some(start) = eg.core.find(addr) else {
            return out;
        };
        let mut cur = start;
        loop {
            let d = eg.core.node(cur);
            if d.generation < max_gen && (d.has_flag(node_flag::HEQ_PROOFS) || d.congr == cur) {
                let expr = &eg.exprs[cur.0 as usize];
                if app_num_args_ref(expr) == num_args
                    && crate::grind::e_match::eqv_functions(p_fn, app_fn_ref(expr))
                {
                    out.push((expr.clone(), d.generation));
                }
            }
            cur = d.next;
            if cur == start {
                break;
            }
        }
        out
    })
}

/// Zero-`ENode` equivalence-class scan for `EMatch.processOffset`: walks `e`'s circular `next` ring
/// and returns `(expr, generation)` for every node with `generation < max_gen`.
pub(crate) fn ematch_offset_candidates(
    g: &mut GoalM<'_>,
    e: &Expr,
    max_gen: u64,
) -> SmallVec<[(Expr, u64); 8]> {
    let addr = e.as_obj().addr();
    with_goal_egraph_ref(g, |eg| {
        let mut out = SmallVec::new();
        let Some(start) = eg.core.find(addr) else {
            return out;
        };
        let mut cur = start;
        loop {
            let d = eg.core.node(cur);
            if d.generation < max_gen {
                out.push((eg.exprs[cur.0 as usize].clone(), d.generation));
            }
            cur = d.next;
            if cur == start {
                break;
            }
        }
        out
    })
}

/// Zero-`ENode` scan of `false`'s equivalence class for `EMatch.matchEqBwdPat`: returns
/// `(expr, generation)` for every node with `(heqProofs || self == congr) && (!useMT || mt == gmt)`.
pub(crate) fn ematch_bwd_eq_candidates(
    g: &mut GoalM<'_>,
    false_e: &Expr,
    use_mt: bool,
    gmt: u32,
) -> Vec<(Expr, u64)> {
    let addr = false_e.as_obj().addr();
    with_goal_egraph_ref(g, |eg| {
        let mut out = Vec::new();
        let Some(start) = eg.core.find(addr) else {
            return out;
        };
        let mut cur = start;
        loop {
            let d = eg.core.node(cur);
            if (d.has_flag(node_flag::HEQ_PROOFS) || d.congr == cur) && (!use_mt || d.mt == gmt) {
                let expr = &eg.exprs[cur.0 as usize];
                if app_num_args_ref(expr) == 3 {
                    out.push((expr.clone(), d.generation));
                }
            }
            cur = d.next;
            if cur == start {
                break;
            }
        }
        out
    })
}

/// The homomorphism solver's mark on a term it visits (`Homo.State.internalized`): whether `e` had none.
pub(crate) fn hom_mark_internalized(g: &mut GoalM<'_>, e: &Expr) -> bool {
    if with_goal_egraph_ref(g, |eg| eg.hom_visited(e)) {
        return false;
    }
    with_egraph_mut(g, |eg| eg.hom_visit(e));
    true
}
