//! The Lean fields of a `grind` goal (spec 003 FR27, spec 027 FR26): filled from its store
//! ([`EGraphSlot`]) for Lean's code, and the store made from them where Lean's code made or changed
//! them.
//!
//! - [`fill`] writes what changed since the fields were last filled, as Lean's functions would have:
//!   the same entries in each map, the newest in front in each list.
//! - [`take_up`] compares the object in each field with the one the store left there. The store holds
//!   a reference to each, so that no other object can have its address. One that isn't the same was
//!   put there by Lean's code, which reuses the objects around it, the store's own field included, and
//!   the store is made again from the fields ([`EGraphSlot::of_fields`]).
//!
//! The states in `goalStack`, those of the case splits a goal is in, are Lean's all the time: slean's
//! code fills one before it pushes it, and takes it up where it goes back to it. The store holds no
//! reference to that array, which slean's code changes itself.
//!
//! What Lean's code puts in a field and a run of `grind` doesn't (a term in `exprs` that has no node)
//! stays there: [`fill`] only adds, changes and removes entries of its own.

use crate::grind::egraph_store::{Apps, EGraphSlot, HeadIndexKey, root_with, store_in, with_store};
use crate::grind::goal_types::{GoalStateMut, em_field, gs_field};
use crate::grind::internalize::HeadIndexOps;
use crate::grind::types_ematch::PreInstanceOps;
use crate::meta::arena::OffTheCount;
use lean_obj::{LArray, Nat, Obj, Value, states};
use lean_types::List;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::head_index::HeadIndex;
use lean_types::lean::meta::sym::expr_ptr::ExprPtr;
use lean_types::lean::meta::tactic::grind::homomorphism::{State as HomState, StateApi};
use lean_types::lean::meta::tactic::grind::order::types::State as OrderState;
use lean_types::lean::meta::tactic::grind::types::{
    EMatchDiagSource, ENode, Goal, GoalState, GoalStateApi, ParentSet, PreInstance,
    PreInstanceApi as _,
};
use lean_types::prelude::*;
use slean_meta_arena::grind::NodeId;
use slean_meta_arena::grind::egraph::{EGraphCore, node_flag};
use slean_rt::containers::key::{KeyOps, Static};
use slean_rt::containers::phash_map::{foldl_obj, raw};
use slean_rt::containers::{PersistentArrayExt as _, PersistentHashMapExt as _};

/// What the goal's Lean fields hold, as the store left them.
#[derive(Clone)]
pub(crate) struct Filled {
    /// The object in each field ([`fields_of`]).
    fields: [Obj; FIELDS],
    /// `Homo.State.internalized`, if the goal has that solver's state.
    hom_field: Option<Obj>,
    next_idx: u64,
    /// How many of the store's `indices`, `instances` and `hom` are in them.
    indices: usize,
    instances: usize,
    hom: usize,
    /// The keys of `appMap` with an application that isn't in it.
    apps: Vec<HeadIndex>,
}

const FIELDS: usize = 8;

impl Filled {
    /// Notes that `key` got its first application since the fields were filled.
    pub(super) fn note_app(&mut self, key: HeadIndex) {
        self.apps.push(key);
    }

    /// Every object it holds.
    pub(super) fn objs(&self) -> impl Iterator<Item = &Obj> {
        let keys = self.apps.iter().map(|k| k.as_obj());
        self.fields.iter().chain(&self.hom_field).chain(keys)
    }
}

/// The Lean fields the store stands for, but for the homomorphism solver's: `enodeMap`'s entries,
/// `exprs`, `parents`, `congrTable`, `appMap`, `indicesFound`, `nextIdx` and `ematch.preInstances`.
fn fields_of<'a>(gs: &'a GoalState, entries: &'a Obj) -> [&'a Obj; FIELDS] {
    [
        entries,
        gs.exprs(),
        gs.parents(),
        gs.congr_table(),
        gs.app_map(),
        gs.indices_found(),
        gs.next_idx().as_obj(),
        gs.ematch().pre_instances(),
    ]
}

/// The field `internalized` of `Homo.State`.
pub(super) const INTERNALIZED: usize = 1;

/// The structure `o` with its object field `i` changed by `f`.
fn change(mut o: Obj, i: usize, f: impl FnOnce(Obj) -> Obj) -> Obj {
    let v = f(o.make_mut().expect("a structure").take(i));
    o.make_mut().expect("a structure").set(i, v);
    o
}

/// `enodeMap`'s entries: Lean's field of its root.
fn entries_of(enode_map: &Obj) -> &Obj {
    enode_map.ctor().expect("enodeMap's root").field(0)
}

/// `Homo.State.internalized`.
fn hom_field(gs: &GoalState) -> Option<&Obj> {
    let s = gs.sstates().get(crate::grind::homomorphism::ext_id())?;
    Some(HomState::cast_ref(s).internalized())
}

/// The congruence table's keys as the store has them: each a term's object, under the hash it entered
/// with.
struct CongrOps<'a>(&'a EGraphCore);

impl KeyOps for CongrOps<'_> {
    fn hash(&self, k: &Obj) -> u64 {
        let id = self.0.named(k.addr());
        id.and_then(|id| self.0.congr_hash_filled(id)).unwrap_or(0)
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        a.ptr_eq(b)
    }
}

/// `goal`, its state changed by `f` (in place where nothing else holds it).
fn edit(goal: Goal, f: impl FnOnce(GoalState) -> GoalState) -> Goal {
    let state = |gs| f(GoalState::from_obj(gs)).into_obj();
    Goal::from_obj(change(goal.into_obj(), 0, state))
}

/// `goal` with every Lean field as Lean's `grind` would have it.
pub(crate) fn fill(goal: Goal) -> Goal {
    match is_filled(goal.to_goal_state()) {
        true => goal,
        false => edit(goal, fill_state),
    }
}

/// Whether the store of `gs`, if it has one, has nothing that its Lean fields haven't.
fn is_filled(gs: &GoalState) -> bool {
    store_in(gs.enode_map()).is_none_or(|s| !s.is_behind() && !s.solvers_are_behind())
}

/// [`fill`] for a goal's state.
fn fill_state(gs: GoalState) -> GoalState {
    if is_filled(&gs) {
        return gs;
    }
    let mut gs = GoalStateMut::of(gs.into_obj());
    let mut map = Obj::boxed(0);
    gs.modify_field(gs_field::ENODE_MAP, enode_map, |m| {
        std::mem::replace(&mut map, m)
    });
    let (map, ()) = with_store(map, |entries, s| {
        if s.is_behind() {
            s.fill_fields(&mut gs, entries);
        }
        s.fill_solvers(&mut gs);
    });
    gs.modify_field(gs_field::ENODE_MAP, enode_map, |_| map);
    GoalState::from_obj(gs.into_obj())
}

/// `goal` with a store that says what its Lean fields do.
pub(crate) fn take_up(goal: Goal) -> Goal {
    match is_taken_up(goal.to_goal_state()) {
        true => goal,
        false => edit(goal, take_up_state),
    }
}

/// Whether `gs` can stay as it is: its store says what its Lean fields do, and nobody asks for a check of that.
fn is_taken_up(gs: &GoalState) -> bool {
    !states::crosses_always()
        && store_in(gs.enode_map())
            .is_some_and(|s| s.holds(gs) && s.solvers_hold(gs.sstates().as_slice()))
}

/// [`take_up`] for a goal's state, such as one of the case splits the goal is in.
pub(crate) fn take_up_state(gs: GoalState) -> GoalState {
    if is_taken_up(&gs) {
        return gs;
    }
    let check = states::crosses_always();
    let gs = if check { fill_state(gs) } else { gs };
    let kept = store_in(gs.enode_map()).filter(|s| s.holds(&gs));
    if kept.is_some() && !check {
        // (the solvers' states alone: whoever holds the goal's state a second time has the store copied)
        let states = gs.sstates().clone();
        let mut gs = GoalStateMut::of(gs.into_obj());
        gs.modify_field(gs_field::ENODE_MAP, enode_map, |map| {
            with_store(map, |_, s| s.take_solvers_up(states.as_slice())).0
        });
        return GoalState::from_obj(gs.into_obj());
    }
    let mut made = EGraphSlot::of_fields(&gs);
    // (each solver's constraints are what they were, or are made of its fields when somebody asks)
    if let Some(of) = store_in(gs.enode_map()) {
        (made.order, made.linear) = (of.order.clone(), of.linear.clone());
        (made.cutsat, made.ring) = (of.cutsat.clone(), of.ring.clone());
        made.ac = of.ac.clone();
        made.take_solvers_up(gs.sstates().as_slice());
    }
    if let Some(kept) = kept {
        super::goal_check::assert_same(kept, &made);
        made.order.check(order_in(gs.sstates().as_slice()));
    }
    let map = root_with(entries_of(gs.enode_map()).clone(), made);
    let mut gs = GoalStateMut::of(gs.into_obj());
    gs.modify_field(gs_field::ENODE_MAP, enode_map, |_| map);
    GoalState::from_obj(gs.into_obj())
}

fn enode_map(gs: &GoalState) -> &Obj {
    gs.enode_map()
}

/// The order solver's state among `states`, if it's there.
fn order_in(states: &[Obj]) -> Option<&OrderState> {
    let state = super::order::order_m::ext_id().of(states);
    state.map(OrderState::cast_ref)
}

impl EGraphSlot {
    /// Whether the Lean fields of `gs` are as the store left them.
    pub(crate) fn holds(&self, gs: &GoalState) -> bool {
        let Some(f) = &self.filled else {
            return true;
        };
        let same = |a: Option<&Obj>, b: Option<&Obj>| match (a, b) {
            (Some(a), Some(b)) => a.ptr_eq(b),
            (a, b) => a.is_none() && b.is_none(),
        };
        let now = fields_of(gs, entries_of(gs.enode_map()));
        now.iter().zip(&f.fields).all(|(a, b)| a.ptr_eq(b))
            && same(hom_field(gs), f.hom_field.as_ref())
    }

    /// Whether the store has something that the Lean fields haven't.
    fn is_behind(&self) -> bool {
        self.filled.as_ref().is_none_or(|f| {
            self.core.is_changed()
                || f.next_idx != self.core.next_idx()
                || f.indices != self.indices.len()
                || f.instances != self.instances.len()
                || f.hom != self.hom.len()
                || !f.apps.is_empty()
        })
    }

    /// The Lean fields of `gs`, and `enodeMap`'s `entries`, brought up to the store.
    fn fill_fields(&mut self, gs: &mut GoalStateMut, entries: &mut Obj) {
        // The store's own references to the fields go first: the maps then change in place.
        let (indices, instances, hom, apps) = match self.filled.take() {
            Some(f) => (f.indices, f.instances, f.hom, f.apps),
            None => (0, 0, 0, self.apps_in_order()),
        };
        let changes = self.core.take_changes();
        let expr = |id: NodeId| &self.exprs[id.0 as usize];
        let has_node = |id: &NodeId| !self.core.node(*id).has_flag(node_flag::ABSENT);
        let new = (changes.known as u32..self.exprs.len() as u32).map(NodeId);
        let new: Vec<NodeId> = new.filter(has_node).collect();

        let known = changes.nodes.iter().copied().filter(has_node);
        let map = Obj::new_ctor(0, [std::mem::replace(entries, Obj::boxed(0))], 0).finish();
        let mut map = PersistentHashMap::<ExprPtr, ENode>::from_obj(map);
        for id in known.chain(new.iter().copied()) {
            map = map.insert(ExprPtr::mk(expr(id).clone()), self.materialize_enode(id));
        }
        *entries = entries_of(map.as_obj()).clone();

        gs.modify_field(gs_field::EXPRS, GoalStateApi::exprs, |v| {
            let exprs = PersistentArray::<Expr>::from_obj(v);
            let new = self.core.listed_from(changes.known);
            new.fold(exprs, |a, id| a.push(expr(id).clone())).into_obj()
        });
        gs.modify_field(gs_field::PARENTS, GoalStateApi::parents, |v| {
            let mut m = PersistentHashMap::<ExprPtr, ParentSet>::from_obj(v);
            for &(id, kept) in &changes.parents {
                let has = self.core.node(id).has_flag(node_flag::HAS_PARENTS);
                let now = has.then(|| self.core.parents_of(id));
                m = self.fill_parents(m, expr(id), kept, now);
            }
            for &(addr, kept) in &changes.unint_parents {
                let now = self.core.unint_parents_of(addr);
                let e = self.unint.get(&addr).expect("a term with parents");
                m = self.fill_parents(m, e, kept, now);
            }
            m.into_obj()
        });
        gs.modify_field(gs_field::CONGR_TABLE, GoalStateApi::congr_table, |mut t| {
            let ops = CongrOps(&self.core);
            for &(id, known, _) in &changes.congr {
                if let Some(h) = known {
                    t = raw::erase_aux(&ops, t, h, expr(id).as_obj());
                }
            }
            for &(id, _, now) in &changes.congr {
                if let Some(h) = now {
                    let k = expr(id).clone().into_obj();
                    t = raw::insert_aux(&ops, t, h, 1, k, Obj::boxed(0));
                }
            }
            t
        });
        let mut done = Vec::with_capacity(apps.len());
        gs.modify_field(gs_field::APP_MAP, GoalStateApi::app_map, |mut m| {
            let ops = HeadIndexOps;
            for k in apps {
                let key = HeadIndexKey::new(k.clone());
                let a = self.app_map.get(&key).expect("a key it noted");
                let h = ops.hash(k.as_obj());
                let old = raw::find_entry_aux(&ops, &m, h, k.as_obj());
                let old = old.map_or_else(List::nil, |(_, l)| List::cast_ref(l).clone());
                let new = a.terms.iter_from(a.filled as usize);
                let list = new.fold(old, |l, t| List::cons(self.term(t).clone(), l));
                m = raw::insert_aux(&ops, m, h, 1, k.into_obj(), list.into_obj());
                done.push((key, a.terms.len() as u32));
            }
            m
        });
        gs.modify_field(gs_field::INDICES_FOUND, GoalStateApi::indices_found, |s| {
            let new = self.indices.iter_from(indices);
            new.fold(s, |s, k| add_key(&HeadIndexOps, s, k.clone().into_obj()))
        });
        gs.modify_field(
            gs_field::NEXT_IDX,
            |s| s.next_idx().as_obj(),
            |_| Nat::from_u64(self.core.next_idx()).into_obj(),
        );
        gs.modify_field(
            gs_field::EMATCH,
            |s| s.ematch().as_obj(),
            |em| {
                change(em, em_field::PRE_INSTANCES, |s| {
                    let new = self.instances.iter_from(instances);
                    new.fold(s, |s, (proof, assignment)| {
                        let i = PreInstance::mk(proof.clone(), assignment.clone());
                        add_key(&PreInstanceOps, s, i.into_obj())
                    })
                })
            },
        );
        if hom < self.hom.len() {
            let id = crate::grind::homomorphism::ext_id();
            gs.modify_field(
                gs_field::SSTATES,
                |s| s.sstates().as_obj(),
                |a| {
                    let mut a = LArray::<Obj>::from_obj(a);
                    if id < a.len() {
                        let mut m = a.make_mut();
                        let solver = change(m.take(id), INTERNALIZED, |s| {
                            let ops = Static::<ExprPtr>::OPS;
                            let new = self.hom.iter_from(hom).map(|t| self.term(t).clone());
                            new.fold(s, |s, e| add_key(&ops, s, e.into_obj()))
                        });
                        m.set(id, solver);
                    }
                    a.into_obj()
                },
            );
        }
        for (key, filled) in done {
            if let Some(a) = self.app_map.get_mut(&key) {
                a.filled = filled;
            }
        }
        self.note_filled(gs.get(), entries);
    }

    /// Whether a solver has something that its fields haven't.
    fn solvers_are_behind(&self) -> bool {
        self.order.is_behind()
            || self.ac.is_behind()
            || self.linear.is_behind()
            || self.cutsat.is_behind()
            || self.ring.is_behind()
    }

    /// Whether the solvers' fields in `gs` are as the store left them.
    fn solvers_hold(&self, s: &[Obj]) -> bool {
        self.order.holds(order_in(s))
            && self.ac.holds(s)
            && self.linear.holds(s)
            && self.cutsat.holds(s)
            && self.ring.holds(s)
    }

    /// Forgets what Lean's code changed of the solvers' fields.
    fn take_solvers_up(&mut self, states: &[Obj]) {
        self.order.take_up(order_in(states));
        self.ac.take_up(states);
        self.linear.take_up(states);
        self.cutsat.take_up(states);
        self.ring.take_up(states);
    }

    /// The solvers' fields, brought up to the store.
    fn fill_solvers(&mut self, gs: &mut GoalStateMut) {
        self.fill_order(gs);
        self.ac.fill(gs);
        self.linear.fill(gs);
        self.cutsat.fill(gs);
        self.ring.fill(gs);
    }

    /// The order solver's fields, brought up to the store.
    fn fill_order(&mut self, gs: &mut GoalStateMut) {
        if !self.order.is_behind() {
            return;
        }
        let id = super::order::order_m::ext_id();
        gs.modify_field(
            gs_field::SSTATES,
            |s| s.sstates().as_obj(),
            |a| {
                let mut a = LArray::<Obj>::from_obj(a);
                let id = id.min(a.len());
                if id < a.len() {
                    let mut m = a.make_mut();
                    let state = self.order.fill(OrderState::from_obj(m.take(id)));
                    m.set(id, state.into_obj());
                }
                a.into_obj()
            },
        );
    }

    /// The entry of `e` in the parents `m`, brought up to `now`, whose first `kept` it has already.
    fn fill_parents(
        &self,
        m: PersistentHashMap<ExprPtr, ParentSet>,
        e: &Expr,
        kept: usize,
        now: Option<&[NodeId]>,
    ) -> PersistentHashMap<ExprPtr, ParentSet> {
        let k = ExprPtr::mk(e.clone());
        let Some(now) = now else {
            return m.erase(&k);
        };
        let (old, kept) = match m.find(&k) {
            Some(ps) if kept > 0 => (ps.parents().clone(), kept),
            _ => (List::nil(), 0),
        };
        if kept > 0 && kept == now.len() {
            return m;
        }
        m.insert(k, self.parent_set(old, &now[kept..]))
    }

    /// The keys of `appMap` in the order they were met.
    fn apps_in_order(&self) -> Vec<HeadIndex> {
        let mut apps: Vec<(&HeadIndexKey, &Apps)> = self.app_map.iter().collect();
        // order: each was met at a time of its own
        apps.sort_unstable_by_key(|(_, a)| a.nth);
        apps.into_iter().map(|(k, _)| k.key.clone()).collect()
    }

    /// Notes that the Lean fields of `gs`, with `entries` in `enodeMap`, hold what the store does.
    fn note_filled(&mut self, gs: &GoalState, entries: &Obj) {
        self.filled = Some(Box::new(Filled {
            fields: fields_of(gs, entries).map(Clone::clone),
            hom_field: hom_field(gs).cloned(),
            next_idx: self.core.next_idx(),
            indices: self.indices.len(),
            instances: self.instances.len(),
            hom: self.hom.len(),
            apps: Vec::new(),
        }));
    }

    /// The store that says what the Lean fields of `gs` do.
    pub(crate) fn of_fields(gs: &GoalState) -> EGraphSlot {
        let mut s = EGraphSlot::default();
        let map = PersistentHashMap::<ExprPtr, ENode>::cast_ref(gs.enode_map());
        // The nodes in the order of `exprs`, which can have a term twice, then those of terms that aren't there (a program's).
        let mut nodes: Vec<(NodeId, ENode)> = Vec::new();
        let exprs = PersistentArray::<Expr>::cast_ref(gs.exprs());
        exprs.foldl((), |(), e| {
            let Some(n) = map.find(&ExprPtr::mk(e.clone())) else {
                return;
            };
            match s.core.find(e.as_obj().addr()) {
                Some(id) => s.list_again(id),
                None => {
                    let diag = EMatchDiagSource::other();
                    let id = s.mk_node(e.clone(), false, false, 0, 0, n.fun_cc(), diag);
                    nodes.push((id, n.clone()));
                }
            }
        });
        let mut others: Vec<(Expr, ENode)> = Vec::new();
        map.foldl((), |(), k, n: &ENode| {
            if s.core.find(k.expr().as_obj().addr()).is_none() {
                others.push((k.expr().clone(), n.clone()));
            }
        });
        // order: a node's index is its own; two that a program gives one stand by address, in Lean's map too
        others.sort_by(|(_, a), (_, b)| a.idx().cmp(b.idx()));
        for (e, n) in others {
            nodes.push((s.mk_unlisted_node(e, &n), n));
        }
        for (id, n) in &nodes {
            s.overwrite_from_enode(*id, n);
        }
        foldl_obj(gs.parents(), (), |(), k: &ExprPtr, ps: &ParentSet| {
            let mut ids: Vec<NodeId> = ps.parents().iter().map(|p| s.node_of(p)).collect();
            ids.reverse();
            let addr = k.expr().as_obj().addr();
            match s.core.find(addr) {
                Some(id) => s.core.set_parents(id, &ids),
                None => {
                    s.unint.insert(addr, k.expr().clone());
                    s.core.set_unint_parents(addr, &ids);
                }
            }
        });
        foldl_obj(gs.congr_table(), (), |(), e: &Expr, _: &Obj| {
            let id = s.node_of(e);
            s.core.congr_insert(id);
        });
        foldl_obj(gs.app_map(), (), |(), k: &HeadIndex, l: &List<Expr>| {
            let mut terms: Vec<&Expr> = l.iter().collect();
            terms.reverse();
            for e in terms {
                s.add_app(k.clone(), e.clone());
            }
        });
        s.app_map
            .change(|_| true, |a| a.filled = a.terms.len() as u32);
        foldl_obj(gs.indices_found(), (), |(), k: &HeadIndex, _: &Obj| {
            s.add_index(k.clone())
        });
        let instances = gs.ematch().pre_instances();
        foldl_obj(instances, (), |(), i: &PreInstance, _: &Obj| {
            s.add_known_instance(i.proof().clone(), i.assignment().clone())
        });
        if let Some(visited) = hom_field(gs) {
            foldl_obj(visited, (), |(), e: &Expr, _: &Obj| s.hom_visit(e));
        }
        s.core
            .set_next_idx(gs.next_idx().to_u64().unwrap_or(u64::MAX));
        s.core.take_changes();
        s.note_filled(gs, entries_of(gs.enode_map()));
        s
    }
}

/// `s.insert k` for a `PHashSet` of keys compared by `ops`.
pub(crate) fn add_key(ops: &impl KeyOps, s: Obj, k: Obj) -> Obj {
    let h = ops.hash(&k);
    raw::insert_aux(ops, s, h, 1, k, Obj::boxed(0))
}

/// `grind`'s goals between slean's form and Lean's.
struct GoalForm;

impl states::StateForm for GoalForm {
    type State = Goal;
    fn fill(goal: Goal) -> Goal {
        fill(goal)
    }
    fn take_up(goal: Goal) -> Goal {
        // (what this makes is in Lean before, or never)
        let _off = OffTheCount::from_here();
        take_up(goal)
    }
}

/// Registers the goal, the states that hold goals, and how a goal is told in a closure's arguments, at
/// start-up (spec 003 FR27).
pub fn register_states() {
    if slean_base::debug("grind-goal-fields") {
        states::cross_always();
    }
    states::register_state::<GoalForm>();
    states::register_holder::<lean_types::lean::elab::tactic::grind::basic::kinds::State>();
    states::register_holder::<
        lean_types::lean::meta::tactic::bv_decide::normalize::basic::kinds::PreProcessState,
    >();
    states::register_holder::<lean_types::lean::elab::tactic::vc_gen::context::kinds::State>();
    states::set_kind_of(|o| if is_goal(o) { Goal::STATE } else { 0 });
}

/// Whether `o` is a goal: a pair of a goal's state, told by its number of fields and the store in its
/// second one, and a name. (The store tells it, which slean alone puts there. Its constructor's number and what's behind its
/// fields say nothing, spec 016 FR18; and in another object that begins with a goal's state, that state is filled as well.)
fn is_goal(o: &Obj) -> bool {
    let goal = o.ctor().filter(|c| c.has_shape(2, 0));
    let state = goal.and_then(|c| c.field(0).ctor()).map(|c| c.fields());
    state.is_some_and(|gs| {
        gs.len() == gs_field::COUNT && store_in(&gs[gs_field::ENODE_MAP]).is_some()
    })
}
