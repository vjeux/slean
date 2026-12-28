//! The paths and the constraints of `grind`'s order solver in the engine's form (spec 027 FR81): what Lean v4.35.0's `Order.Struct`
//! (`src/Lean/Meta/Tactic/Grind/Order/Types.lean`) has in `cnstrs`, `cnstrsOf`, `sources`, `targets`, `proofs` and `propagate`, in the goal's
//! own store ([`crate::grind::egraph_store`]). The nodes' terms and their numbers are in Lean's fields alone, as are the state's own maps.
//!
//! A field says what it did when Lean's code last had the goal, and the store holds it with what came since: [`fill`] adds that to it by
//! the steps that Lean's functions take. Where a program put something else there, [`Store::take_up`] forgets that order, and whoever asks
//! for its paths next makes them of the fields again.

use super::order_m::{get_struct, modify_struct_in, struct_in};
use crate::data::data::assoc_list::{insert_number, number_entries};
use crate::data::data::persistent_array::{elem_refs, elems_by_index, modify};
use crate::data::panic::{out_of_bounds, persistent_elem};
use crate::grind::egraph_store::{EGraphSlot, with_egraph_mut, with_goal_egraph_ref};
use crate::grind::handles::Res;
use crate::meta::arena::OffTheCount;
use lean_obj::{Int, Nat, Obj, Value};
use lean_types::lean::data::assoc_list::AssocList;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::expr_ptr::ExprPtr;
use lean_types::lean::meta::tactic::grind::order::order_m::ContextApi;
use lean_types::lean::meta::tactic::grind::order::types as lean;
use lean_types::lean::meta::tactic::grind::order::types::{
    CnstrApi, ProofInfoApi, StructApi, ToPropagateApi, WeightApi,
};
use lean_types::monad::OrderM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use slean_base::number::Integer;
use slean_base::sync::Arc;
use slean_meta_arena::grind::order::{Cnstr, Ends, Node, Step, Told, Weight};
use slean_meta_arena::grind::shared::{Pages, Table, shared};
use slean_rt::containers::{PersistentArrayExt as _, PersistentHashMapExt as _};
use std::cmp::Ordering;

pub(crate) type CnstrRef = Arc<Cnstr<Expr>>;

/// A constraint with the term that it's for.
type For = (CnstrRef, Expr);

/// The maps in the fields.
type CnstrMap = PersistentHashMap<ExprPtr, lean::Cnstr<Nat>>;
type CnstrsOfMap = PersistentHashMap<Prod<Nat, Nat>, List<Prod<lean::Cnstr<Nat>, Expr>>>;

/// From here on a node's number is the place of a larger one in [`Numbers`].
const FAR: Node = 1 << 31;

/// The nodes' numbers that are larger than any that the solver gives: a program can put them into a state.
#[derive(Clone, Default)]
struct Numbers(Vec<Nat>);

impl Numbers {
    fn node(&mut self, n: &Nat) -> Node {
        if let Some(n) = n.to_small().filter(|n| *n < FAR as usize) {
            return n as Node;
        }
        let known = self.0.iter().position(|m| m == n);
        let at = known.unwrap_or_else(|| {
            self.0.push(n.clone());
            self.0.len() - 1
        });
        FAR + at as Node
    }

    fn number(&self, u: Node) -> Nat {
        match u.checked_sub(FAR) {
            Some(at) => self.0[at as usize].clone(),
            None => Nat::small(u as usize),
        }
    }
}

/// What a list has for a node, here and in Lean.
trait Entry: Clone {
    type Lean: Value;
    fn of(x: &Self::Lean, numbers: &mut Numbers) -> Self;
    fn lean(&self, numbers: &Numbers) -> Self::Lean;
}

/// The weight `w` as Lean's.
pub(crate) fn lean_weight(w: &Weight) -> lean::Weight {
    lean::Weight::mk(Int::from(&w.k()), w.strict())
}

impl Entry for Weight {
    type Lean = lean::Weight;
    fn of(w: &lean::Weight, _: &mut Numbers) -> Weight {
        weight_of(w)
    }
    fn lean(&self, _: &Numbers) -> lean::Weight {
        lean_weight(self)
    }
}

/// Lean's weight `w`.
pub(crate) fn weight_of(w: &lean::Weight) -> Weight {
    Weight::new(Integer::from(w.k()), w.strict())
}

impl Entry for Arc<Step<Expr>> {
    type Lean = lean::ProofInfo;
    fn of(p: &lean::ProofInfo, numbers: &mut Numbers) -> Self {
        let (w, k) = (numbers.node(p.w()), weight_of(p.k()));
        let proof = p.proof().clone();
        shared(Step { w, k, proof })
    }
    fn lean(&self, numbers: &Numbers) -> lean::ProofInfo {
        let (w, k) = (numbers.number(self.w), self.k.lean(numbers));
        lean::ProofInfo::mk(w, k, self.proof.clone())
    }
}

fn cnstr_of(c: &lean::Cnstr<Nat>, numbers: &mut Numbers) -> CnstrRef {
    let strict = matches!(c.kind(), lean::CnstrKind::Lt);
    shared(Cnstr {
        u: numbers.node(c.u()),
        v: numbers.node(c.v()),
        weight: Weight::new(Integer::from(c.k()), strict),
        e: c.e().clone(),
        h: c.h_q().get().cloned(),
    })
}

fn lean_cnstr(c: &Cnstr<Expr>, numbers: &Numbers) -> lean::Cnstr<Nat> {
    let kind = match c.weight.strict() {
        true => lean::CnstrKind::Lt,
        false => lean::CnstrKind::Le,
    };
    let (u, v) = (numbers.number(c.u), numbers.number(c.v));
    let (k, h) = (Int::from(&c.weight.k()), LOption::from_option(c.h.clone()));
    lean::Cnstr::mk(kind, u, v, k, c.e.clone(), h)
}

fn told_of(p: &lean::ToPropagate, numbers: &mut Numbers) -> Told<Expr> {
    use lean::ToPropagateView as V;
    let (holds, c, e, u, v, k, k2) = match p.view() {
        V::EqTrue {
            c,
            e,
            u,
            v,
            k,
            k_prime,
        } => (true, c, e, u, v, k, k_prime),
        V::EqFalse {
            c,
            e,
            u,
            v,
            k,
            k_prime,
        } => (false, c, e, u, v, k, k_prime),
        V::Eq { u, v } => return Told::Eq(numbers.node(u), numbers.node(v)),
        V::_Phantom(..) => unreachable!("no such constructor"),
    };
    Told::Cnstr {
        holds,
        c: cnstr_of(c, numbers),
        e: e.clone(),
        u: numbers.node(u),
        v: numbers.node(v),
        k: weight_of(k),
        k2: weight_of(k2),
    }
}

fn lean_told(p: &Told<Expr>, numbers: &Numbers) -> lean::ToPropagate {
    let n = |u: &Node| numbers.number(*u);
    match p {
        Told::Eq(u, v) => lean::ToPropagate::eq(n(u), n(v)),
        Told::Cnstr {
            holds,
            c,
            e,
            u,
            v,
            k,
            k2,
        } => {
            let make = match holds {
                true => lean::ToPropagate::eq_true,
                false => lean::ToPropagate::eq_false,
            };
            let (c, k, k2) = (lean_cnstr(c, numbers), k.lean(numbers), k2.lean(numbers));
            make(c, e.clone(), n(u), n(v), k, k2)
        }
    }
}

/// A node's list, and whether the field has another one.
#[derive(Clone)]
struct Own<T> {
    ends: Arc<Ends<T>>,
    is_new: bool,
}

/// `PArray (AssocList NodeId α)`: a list for each node.
#[derive(Clone)]
enum Lists<T: Entry> {
    /// The lists, and how many of them the field has.
    Own(Pages<Own<T>>, usize),
    /// An array whose parts don't stand as Lean's functions put them, which only a program can make: it's worked on as it is.
    ByHand(PersistentArray<AssocList<Nat, T::Lean>>),
}

impl<T: Entry> Default for Lists<T> {
    fn default() -> Self {
        Lists::Own(Pages::default(), 0)
    }
}

fn ends_of<T: Entry>(l: &AssocList<Nat, T::Lean>, numbers: &mut Numbers) -> Arc<Ends<T>> {
    let mut ends = Ends::default();
    for (v, x) in number_entries(l).into_iter().rev() {
        ends.insert_new(numbers.node(&v), T::of(&x, numbers));
    }
    shared(ends)
}

impl<T: Entry> Lists<T> {
    fn of(field: &Obj, numbers: &mut Numbers) -> Lists<T> {
        let array = PersistentArray::<AssocList<Nat, T::Lean>>::cast_ref(field);
        let Some(all) = elems_by_index(lean_obj::retype_ref(array)) else {
            // (each number in it is known from here on)
            for l in elem_refs(lean_obj::retype_ref(array)) {
                ends_of::<T>(AssocList::cast_ref(l), numbers);
            }
            return Lists::ByHand(array.clone());
        };
        let mut lists = Pages::default();
        for l in all {
            let ends = ends_of(AssocList::cast_ref(l), numbers);
            let is_new = false;
            lists.push(Own { ends, is_new });
        }
        let filled = lists.len();
        Lists::Own(lists, filled)
    }

    /// `lists[u]!`
    fn get(&self, u: Node, numbers: &mut Numbers) -> Arc<Ends<T>> {
        match self {
            Lists::Own(lists, _) if (u as usize) < lists.len() => {
                Arc::clone(&lists[u as usize].ends)
            }
            Lists::Own(..) => {
                let _: AssocList<Nat, T::Lean> = out_of_bounds(AssocList::nil());
                shared(Ends::default())
            }
            Lists::ByHand(a) => {
                let l = persistent_elem(a, &numbers.number(u), AssocList::nil);
                ends_of(&l, numbers)
            }
        }
    }

    /// `lists.modify u fun es => es.insert v x`
    fn put(&mut self, u: Node, v: Node, x: T, numbers: &Numbers) {
        match self {
            Lists::Own(lists, _) if (u as usize) < lists.len() => {
                let l = &mut lists[u as usize];
                Arc::make_mut(&mut l.ends).insert(v, x);
                l.is_new = true;
            }
            Lists::Own(..) => {}
            Lists::ByHand(a) => {
                let insert = |es| insert_number(es, numbers.number(v), x.lean(numbers));
                *a = modify(a.clone(), &numbers.number(u), insert);
            }
        }
    }

    /// `lists.push {}`
    fn push(&mut self) {
        match self {
            Lists::Own(lists, _) => lists.push(Own {
                ends: shared(Ends::default()),
                is_new: true,
            }),
            Lists::ByHand(a) => *a = a.clone().push(AssocList::nil()),
        }
    }

    /// The field brought up to this.
    fn fill(&mut self, field: Obj, numbers: &Numbers) -> Obj {
        let (lists, filled) = match self {
            Lists::Own(lists, filled) => (lists, filled),
            Lists::ByHand(a) => return a.clone().into_obj(),
        };
        let mut a = PersistentArray::<AssocList<Nat, T::Lean>>::from_obj(field);
        for (u, l) in lists.iter().enumerate().filter(|(_, l)| l.is_new) {
            let list = l.ends.iter().rev().fold(AssocList::nil(), |l, (v, x)| {
                AssocList::cons(numbers.number(v), x.lean(numbers), l)
            });
            a = match u < *filled {
                true => modify(a, &Nat::small(u), |_| list),
                false => a.push(list),
            };
        }
        lists.change(|l| l.is_new, |l| l.is_new = false);
        *filled = lists.len();
        a.into_obj()
    }

    fn each(&self) -> impl Iterator<Item = &T> {
        let lists = match self {
            Lists::Own(lists, _) => Some(lists.iter()),
            Lists::ByHand(_) => None,
        };
        let lists = lists.into_iter().flatten();
        lists.flat_map(|l| l.ends.iter().map(|(_, x)| x))
    }

    /// The array that a program made, if it's one.
    fn by_hand(&self) -> Option<&Obj> {
        match self {
            Lists::Own(..) => None,
            Lists::ByHand(a) => Some(a.obj()),
        }
    }
}

/// How many fields of an order's `Struct` are here: `cnstrs`, `cnstrsOf`, `sources`, `targets`, `proofs` and `propagate`.
const FIELDS: usize = 6;

fn fields_of(st: &lean::Struct) -> [&Obj; FIELDS] {
    let (cnstrs, of) = (st.cnstrs(), st.cnstrs_of());
    let (sources, targets, proofs) = (st.sources(), st.targets(), st.proofs());
    [cnstrs, of, sources, targets, proofs, st.propagate().obj()]
}

/// One order's paths and constraints.
#[derive(Clone)]
pub(crate) struct Paths {
    sources: Lists<Weight>,
    targets: Lists<Weight>,
    proofs: Lists<Arc<Step<Expr>>>,
    /// `cnstrs`, by the address of the term that each is for.
    cnstrs: Table<usize, For>,
    /// `cnstrsOf`, the newest last.
    cnstrs_of: Table<(Node, Node), Arc<Vec<For>>>,
    /// Those that the fields haven't.
    new: Pages<For>,
    /// `propagate`, the newest last.
    told: Vec<Told<Expr>>,
    told_is_new: bool,
    numbers: Numbers,
    is_behind: bool,
    /// The fields as they were left: held, so that no other object can have the address of one.
    fields: [Obj; FIELDS],
}

impl Paths {
    /// What the fields of `st` say.
    fn of(st: &lean::Struct) -> Paths {
        let mut numbers = Numbers::default();
        let mut cnstrs = Table::default();
        let map = CnstrMap::cast_ref(st.cnstrs());
        map.foldl((), |(), e, c| {
            let c = cnstr_of(c, &mut numbers);
            // (Lean doesn't find one whose term has another address now, in a goal that was shared or read from a file)
            if map.find(e).is_some() {
                let e = e.expr().clone();
                cnstrs.insert(e.as_obj().addr(), (c, e));
            }
        });
        let mut cnstrs_of = Table::default();
        CnstrsOfMap::cast_ref(st.cnstrs_of()).foldl((), |(), uv, cs| {
            let of = |p: &Prod<lean::Cnstr<Nat>, Expr>| (p.fst().clone(), p.snd().clone());
            let cs: Vec<_> = cs.iter().map(of).collect();
            let cs = cs.into_iter().rev();
            let cs = cs.map(|(c, e)| (cnstr_of(&c, &mut numbers), e)).collect();
            let uv = (numbers.node(uv.fst()), numbers.node(uv.snd()));
            cnstrs_of.insert(uv, shared(cs));
        });
        let told: Vec<_> = st.propagate().iter().cloned().collect();
        let told = told
            .iter()
            .rev()
            .map(|p| told_of(p, &mut numbers))
            .collect();
        Paths {
            sources: Lists::of(st.sources(), &mut numbers),
            targets: Lists::of(st.targets(), &mut numbers),
            proofs: Lists::of(st.proofs(), &mut numbers),
            cnstrs,
            cnstrs_of,
            new: Pages::default(),
            told,
            told_is_new: false,
            numbers,
            is_behind: false,
            fields: fields_of(st).map(Clone::clone),
        }
    }

    /// The number of the node `u` in Lean.
    pub(crate) fn number(&self, u: Node) -> Nat {
        self.numbers.number(u)
    }

    /// `targets[u]!`
    pub(crate) fn targets(&self, u: Node) -> Arc<Ends<Weight>> {
        self.targets.get(u, &mut self.numbers.clone())
    }

    /// `sources[v]!`
    pub(crate) fn sources(&self, v: Node) -> Arc<Ends<Weight>> {
        self.sources.get(v, &mut self.numbers.clone())
    }

    /// `getDist? u v`
    pub(crate) fn dist(&self, u: Node, v: Node) -> Option<Weight> {
        self.targets(u).find(v).cloned()
    }

    /// `isShorter u v k`: no path from `u` to `v` is known, or a longer one.
    pub(crate) fn is_shorter(&self, u: Node, v: Node, k: &Weight) -> bool {
        let known = self.targets(u);
        let known = known.find(v);
        known.is_none_or(|k2| k.compare(k2) == Ordering::Less)
    }

    /// `getProof? u v`
    pub(crate) fn proof(&self, u: Node, v: Node) -> Option<Arc<Step<Expr>>> {
        let proofs = self.proofs.get(u, &mut self.numbers.clone());
        proofs.find(v).cloned()
    }

    /// The same as Lean's object.
    pub(crate) fn proof_info(&self, u: Node, v: Node) -> Option<lean::ProofInfo> {
        self.proof(u, v).map(|p| p.lean(&self.numbers))
    }

    /// `setDist u v k`
    pub(crate) fn set_dist(&mut self, u: Node, v: Node, k: Weight) {
        self.is_behind = true;
        self.targets.put(u, v, k.clone(), &self.numbers);
        self.sources.put(v, u, k, &self.numbers);
    }

    /// `setProof u v p`
    pub(crate) fn set_proof(&mut self, u: Node, v: Node, p: Arc<Step<Expr>>) {
        self.is_behind = true;
        self.proofs.put(u, v, p, &self.numbers);
    }

    /// What `mkNode` does for a new node: no paths yet.
    pub(crate) fn add_node(&mut self) {
        self.is_behind = true;
        self.sources.push();
        self.targets.push();
        self.proofs.push();
    }

    /// `getCnstr? e`
    pub(crate) fn cnstr(&self, e: &Expr) -> Option<&CnstrRef> {
        self.cnstrs.get(&e.as_obj().addr()).map(|(c, _)| c)
    }

    /// `cnstrsOf.find? (u, v)`, the newest last.
    pub(crate) fn cnstrs_of(&self, u: Node, v: Node) -> Option<Arc<Vec<For>>> {
        self.cnstrs_of.get(&(u, v)).cloned()
    }

    /// The constraint `c` of the term `e`, in both maps.
    pub(crate) fn add_cnstr(&mut self, c: CnstrRef, e: Expr) {
        self.is_behind = true;
        let new = (c, e);
        let of = self
            .cnstrs_of
            .or_insert_with((new.0.u, new.0.v), Arc::default);
        Arc::make_mut(of).push(new.clone());
        self.cnstrs.insert(new.1.as_obj().addr(), new.clone());
        self.new.push(new);
    }

    /// `p :: propagate`
    pub(crate) fn tell(&mut self, p: Told<Expr>) {
        (self.is_behind, self.told_is_new) = (true, true);
        self.told.push(p);
    }

    /// `propagate`, the newest last, which is empty then.
    pub(crate) fn take_told(&mut self) -> Vec<Told<Expr>> {
        self.told_is_new |= !self.told.is_empty();
        self.is_behind |= self.told_is_new;
        std::mem::take(&mut self.told)
    }

    /// The fields of `st` brought up to this.
    fn fill(&mut self, st: lean::Struct) -> lean::Struct {
        // (the store's own references go first: then the fields change in place)
        self.fields = std::array::from_fn(|_| Obj::boxed(0));
        let numbers = &self.numbers;
        let new = std::mem::take(&mut self.new);
        let new = || new.iter().map(|(c, e)| (lean_cnstr(c, numbers), e));
        let new: Vec<_> = new().collect();
        let mut st = st
            .update_cnstrs(|m| {
                let insert = |m: CnstrMap, (c, e): &(lean::Cnstr<Nat>, &Expr)| {
                    m.insert(ExprPtr::mk((*e).clone()), c.clone())
                };
                new.iter().fold(CnstrMap::from_obj(m), insert).into_obj()
            })
            .update_cnstrs_of(|m| {
                let insert = |m: CnstrsOfMap, (c, e): &(lean::Cnstr<Nat>, &Expr)| {
                    let uv = Prod::new(c.u().clone(), c.v().clone());
                    let old = m.find(&uv).cloned().unwrap_or_else(List::nil);
                    let cs = List::cons(Prod::new(c.clone(), (*e).clone()), old);
                    m.insert(uv, cs)
                };
                new.iter().fold(CnstrsOfMap::from_obj(m), insert).into_obj()
            })
            .update_sources(|a| self.sources.fill(a, numbers))
            .update_targets(|a| self.targets.fill(a, numbers))
            .update_proofs(|a| self.proofs.fill(a, numbers));
        if self.told_is_new {
            let told = self.told.iter().rev().map(|p| lean_told(p, numbers));
            st = st.with_propagate(List::from_vec(told.collect()));
        }
        self.fields = fields_of(&st).map(Clone::clone);
        (self.is_behind, self.told_is_new) = (false, false);
        st
    }

    fn visit_objs(&self, f: &mut dyn FnMut(&Obj)) {
        self.fields.iter().for_each(&mut *f);
        let lists = [
            self.sources.by_hand(),
            self.targets.by_hand(),
            self.proofs.by_hand(),
        ];
        lists.into_iter().flatten().for_each(&mut *f);
        self.numbers.0.iter().for_each(|n| f(n.as_obj()));
        let told = self.told.iter().filter_map(|p| match p {
            Told::Cnstr { c, e, .. } => Some((c, e)),
            Told::Eq(..) => None,
        });
        let listed = self.cnstrs_of.values().flat_map(|cs| cs.iter());
        let all = self.cnstrs.values().chain(listed).chain(self.new.iter());
        for (c, e) in all.map(|(c, e)| (c, e)).chain(told) {
            [Some(e), Some(&c.e), c.h.as_ref()]
                .into_iter()
                .flatten()
                .for_each(|e| f(e.as_obj()));
        }
        self.proofs.each().for_each(|p| f(p.proof.as_obj()));
    }
}

/// The paths of a goal's orders, each with the order's number, where somebody asked since a program changed them.
#[derive(Clone, Default)]
pub(crate) struct Store(Vec<(Nat, Arc<Paths>)>);

impl Store {
    /// Each object that it holds.
    pub(crate) fn visit_objs(&self, f: &mut dyn FnMut(&Obj)) {
        for (i, p) in &self.0 {
            f(i.as_obj());
            p.visit_objs(f);
        }
    }

    fn of(&self, i: &Nat) -> Option<&Paths> {
        let its = self.0.iter().find(|(n, _)| n == i);
        its.map(|(_, p)| &**p)
    }

    fn take(&mut self, i: &Nat) -> Option<Arc<Paths>> {
        let at = self.0.iter().position(|(n, _)| n == i)?;
        Some(self.0.swap_remove(at).1)
    }

    /// Whether it has something that the fields of the solver's state haven't.
    pub(crate) fn is_behind(&self) -> bool {
        self.0.iter().any(|(_, p)| p.is_behind)
    }

    /// Whether the fields of the solver's state `s` are as `p` left them.
    fn holds_one(s: Option<&lean::State>, i: &Nat, p: &Paths) -> bool {
        s.and_then(|s| struct_in(s, i)).is_some_and(|st| {
            let fields = p.fields.iter().zip(fields_of(st));
            fields.into_iter().all(|(a, b)| a.ptr_eq(b))
        })
    }

    /// Whether the fields of `s` are as it left them.
    pub(crate) fn holds(&self, s: Option<&lean::State>) -> bool {
        self.0.iter().all(|(i, p)| Store::holds_one(s, i, p))
    }

    /// The solver's state `s` was in the hands of Lean's code: what it changed is forgotten here, until somebody asks for it.
    pub(crate) fn take_up(&mut self, s: Option<&lean::State>) {
        self.0.retain(|(i, p)| Store::holds_one(s, i, p));
    }

    /// Every field of the solver's state `s` as Lean's solver would have it. (What that takes was counted as heartbeats when it was done.)
    pub(crate) fn fill(&mut self, mut s: lean::State) -> lean::State {
        let _off = OffTheCount::from_here();
        for (i, p) in self.0.iter_mut().filter(|(_, p)| p.is_behind) {
            s = modify_struct_in(s, i, |st| Arc::make_mut(p).fill(st));
        }
        s
    }

    /// `SLEAN_DEBUG=grind-goal-fields`: that it says what the fields of `s`, which are filled, do.
    pub(crate) fn check(&self, s: Option<&lean::State>) {
        for (i, p) in &self.0 {
            let st = s.and_then(|s| struct_in(s, i));
            let of_fields = st.map(|st| Paths::of(st).lines());
            let kept = p.lines();
            assert!(
                of_fields.as_ref() == Some(&kept),
                "grind's order solver: its Lean fields and its store differ (spec 027 FR81): {kept:?} {of_fields:?}"
            );
        }
    }
}

impl Paths {
    /// What it says, by numbers and addresses.
    fn lines(&self) -> Vec<String> {
        let n = |u: Node| self.number(u).to_string();
        let at = |e: &Expr| e.as_obj().addr();
        let cnstr = |c: &CnstrRef| {
            let (u, v, w) = (n(c.u), n(c.v), &c.weight);
            format!("{u} {v} {w} {} {:?}", at(&c.e), c.h.as_ref().map(at))
        };
        let weights = |l: &Lists<Weight>| l.said(&n, |k| k.to_string());
        let step = |p: &Arc<Step<Expr>>| format!("{} {} {}", n(p.w), p.k, at(&p.proof));
        let mut lines = vec![
            weights(&self.sources),
            weights(&self.targets),
            self.proofs.said(&n, step),
        ];
        let told = self.told.iter().map(|p| match p {
            Told::Eq(u, v) => format!("{} = {}", n(*u), n(*v)),
            Told::Cnstr {
                holds,
                c,
                e,
                u,
                v,
                k,
                k2,
            } => {
                let (c, u, v) = (cnstr(c), n(*u), n(*v));
                format!("{holds} {c} {} {u} {v} {k} {k2}", at(e))
            }
        });
        lines.extend(told);
        let mut maps: Vec<String> = Vec::new();
        for (key, (c, e)) in self.cnstrs.iter() {
            maps.push(format!("{key}: {} {}", cnstr(c), at(e)));
        }
        for ((u, v), cs) in self.cnstrs_of.iter() {
            let cs: Vec<_> = cs.iter().map(|(c, e)| (cnstr(c), at(e))).collect();
            maps.push(format!("{} {}: {cs:?}", n(*u), n(*v)));
        }
        // order: the tables have none
        maps.sort();
        lines.extend(maps);
        lines
    }
}

impl<T: Entry> Lists<T> {
    fn said(&self, n: &impl Fn(Node) -> String, x: impl Fn(&T) -> String) -> String {
        match self {
            Lists::Own(lists, _) => {
                let list = |l: &Own<T>| l.ends.iter().map(|(v, k)| (n(v), x(k))).collect();
                let lists: Vec<Vec<_>> = lists.iter().map(list).collect();
                format!("{lists:?}")
            }
            Lists::ByHand(a) => format!("{}", a.obj().addr()),
        }
    }
}

/// Makes the paths of `m`'s order of its fields, where nobody asked for them since a program changed them.
fn make(m: &mut OrderM<'_>, i: &Nat) -> Res<()> {
    if with_goal_egraph_ref(m.inner_mut(), |s| s.order.of(i).is_some()) {
        return Ok(());
    }
    let st = get_struct(m)?;
    let made = {
        let _off = OffTheCount::from_here();
        shared(Paths::of(&st))
    };
    with_egraph_mut(m.inner_mut(), |s| s.order.0.push((i.clone(), made)));
    Ok(())
}

/// The node that has the number `n` in Lean.
pub(super) fn node(m: &mut OrderM<'_>, n: &Nat) -> Res<Node> {
    match n.to_small().filter(|n| *n < FAR as usize) {
        Some(n) => Ok(n as Node),
        None => change(m, |_, p| Ok(p.numbers.node(n))),
    }
}

/// `f` on the paths of `m`'s order.
pub(super) fn read<R>(m: &mut OrderM<'_>, f: impl FnOnce(&Paths) -> R) -> Res<R> {
    let i = m.ctx().struct_id().clone();
    make(m, &i)?;
    let of = |s: &EGraphSlot| f(s.order.of(&i).expect("made before"));
    Ok(with_goal_egraph_ref(m.inner_mut(), of))
}

/// `f` on the paths of `m`'s order, which it may change. (They're out of the goal for so long: `f` doesn't ask the goal for them.)
pub(super) fn change<R>(
    m: &mut OrderM<'_>,
    f: impl FnOnce(&mut OrderM<'_>, &mut Paths) -> Res<R>,
) -> Res<R> {
    let i = m.ctx().struct_id().clone();
    make(m, &i)?;
    let mut its = with_egraph_mut(m.inner_mut(), |s| s.order.take(&i)).expect("made before");
    let r = f(m, Arc::make_mut(&mut its));
    with_egraph_mut(m.inner_mut(), |s| s.order.0.push((i, its)));
    r
}
