//! The constraints of `grind`'s AC solver in the engine's form (spec 027 FR81): the queue, the basis and the disequalities of each
//! operator, [`Constraints`], stand in a [`Store`] past the fields of the solver's state (Lean v4.36.0's `AC.State`,
//! `src/Lean/Meta/Tactic/Grind/AC/Types.lean`). All else that the state has, terms, variables and counts, is in Lean's fields alone.
//!
//! A field says what it did when Lean's code last had the goal, and the store holds it with what came since: [`fill`] adds that to it by
//! the steps that Lean's functions take. Where a program put something else there, [`take_up`] empties the store, and whoever asks for the
//! constraints next makes it of the fields again: a program that does the solver's steps itself, one after the other, asks for none.

use crate::data::panic::persistent_expr;
use crate::meta::arena::OffTheCount;
use lean_obj::external::{ManagedClass, ManagedValue};
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::List;
use lean_types::init::grind::ac::Expr as AcExpr;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::ac::types::{
    DiseqCnstr as LDiseq, DiseqCnstrApi, DiseqCnstrProof, DiseqCnstrProofApi, DiseqCnstrProofView,
    EqCnstr as LEq, EqCnstrApi, EqCnstrProof, EqCnstrProofApi, EqCnstrProofView, State, Struct,
};
use lean_types::prelude::*;
use slean_base::ac::Seq;
use slean_base::hash::table::FxHashSet;
use slean_base::number::{Cut, Natural};
use slean_base::sync::{Arc, OnceLock};
use slean_init::tactics::init::grind::ac::{block as seq_of, count, lean_seq};
use slean_meta_arena::grind::ac::cnstr::{At, DiseqCnstr, DiseqRef, EqCnstr, EqRef, EqWhy, Why};
use slean_meta_arena::grind::shared::{Pages, Table, shared};
use slean_rt::containers::PersistentArrayExt as _;
use slean_rt::containers::tree_map::raw as tree;
use std::cmp::Ordering;
use std::collections::BTreeMap;

/// `a b ea eb` of `core`: two terms, and what the operator is applied to in each.
pub(crate) struct Given {
    pub(crate) a: Expr,
    pub(crate) b: Expr,
    pub(crate) ea: AcExpr,
    pub(crate) eb: AcExpr,
}

pub(crate) type Eqn = EqRef<Given>;
pub(crate) type Diseqn = DiseqRef<Given>;

/// What the queue got since its field was filled.
#[derive(Clone)]
enum Queued {
    In(Eqn),
    Out(Eqn),
}

/// Where a constraint stands in the queue: `EqCnstr.compare` goes by how long the left side is, then by the number.
type Place = (usize, Natural);

/// One operator's constraints.
#[derive(Clone)]
pub(crate) struct Constraints {
    queue: Arc<BTreeMap<Place, Eqn>>,
    /// (what came since; `emptied`: beginning with an empty queue)
    queued: Vec<Queued>,
    emptied: bool,
    basis: Arc<Vec<Eqn>>,
    basis_is_new: bool,
    diseqs: Pages<Diseqn>,
    /// How many of `diseqs` its field has; `None`: the field has others.
    diseqs_filled: Option<usize>,
    /// The three fields as they were left: held, so that no other object can have the address of one.
    fields: [Obj; 3],
}

impl Constraints {
    pub(crate) fn basis(&self) -> &Arc<Vec<Eqn>> {
        &self.basis
    }

    pub(crate) fn set_basis(&mut self, basis: Vec<Eqn>) {
        self.basis = shared(basis);
        self.basis_is_new = true;
    }

    pub(crate) fn queue(&self) -> impl Iterator<Item = &Eqn> {
        self.queue.values()
    }

    pub(crate) fn queue_len(&self) -> usize {
        self.queue.len()
    }

    /// `queue.insert c`: one that's as high there stays.
    pub(crate) fn enqueue(&mut self, c: Eqn) {
        let place = (c.lhs.length(), c.id.clone());
        if !self.queue.contains_key(&place) {
            Arc::make_mut(&mut self.queue).insert(place, Arc::clone(&c));
            self.queued.push(Queued::In(c));
        }
    }

    /// `queue.min?`, taken out.
    pub(crate) fn next(&mut self) -> Option<Eqn> {
        if self.queue.is_empty() {
            return None;
        }
        let (_, c) = Arc::make_mut(&mut self.queue).pop_first()?;
        if self.queue.is_empty() {
            // (an empty tree is the same, whatever was in it)
            (self.emptied, self.queued) = (true, Vec::new());
        } else {
            self.queued.push(Queued::Out(Arc::clone(&c)));
        }
        Some(c)
    }

    pub(crate) fn diseqs(&self) -> &Pages<Diseqn> {
        &self.diseqs
    }

    pub(crate) fn add_diseq(&mut self, c: Diseqn) {
        self.diseqs.push(c);
    }

    pub(crate) fn take_diseqs(&mut self) -> Pages<Diseqn> {
        self.diseqs_filled = None;
        std::mem::take(&mut self.diseqs)
    }

    fn is_behind(&self) -> bool {
        self.emptied
            || !self.queued.is_empty()
            || self.basis_is_new
            || self.diseqs_filled != Some(self.diseqs.len())
    }
}

/// `f` with every constraint that `eqs` and `diseqs` are or name, once each.
fn each<'a>(
    eqs: impl Iterator<Item = &'a Eqn>,
    diseqs: impl Iterator<Item = &'a Diseqn>,
    mut f: impl FnMut(&'a Given),
) {
    let mut seen = FxHashSet::default();
    let mut eqs: Vec<&Eqn> = eqs.collect();
    let mut diseqs: Vec<&Diseqn> = diseqs.collect();
    while let Some(d) = diseqs.pop() {
        if seen.insert(Arc::as_ptr(d).addr()) {
            let (by, of) = d.why.named();
            eqs.extend(by);
            diseqs.extend(of);
            if let Why::Given(g) = &d.why {
                f(g);
            }
        }
    }
    while let Some(c) = eqs.pop() {
        if seen.insert(Arc::as_ptr(c).addr()) {
            eqs.extend(c.why.named().into_iter().flatten());
            if let EqWhy::Common(Why::Given(g)) = &c.why {
                f(g);
            }
        }
    }
}

/// Which object each constraint is that Lean's code has met. A proof is made once for each constraint, and Lean tells them by their
/// addresses, so one is never two on the other side.
#[derive(Clone, Default)]
struct Known {
    eqs: Table<usize, (Eqn, LEq)>,
    diseqs: Table<usize, (Diseqn, LDiseq)>,
    /// By the object's address.
    eq_at: Table<usize, Eqn>,
    diseq_at: Table<usize, Diseqn>,
}

impl Known {
    fn note_eq(&mut self, c: Eqn, o: LEq) {
        self.eq_at.insert(o.obj().addr(), Arc::clone(&c));
        self.eqs.insert(Arc::as_ptr(&c).addr(), (c, o));
    }

    fn note_diseq(&mut self, c: Diseqn, o: LDiseq) {
        self.diseq_at.insert(o.obj().addr(), Arc::clone(&c));
        self.diseqs.insert(Arc::as_ptr(&c).addr(), (c, o));
    }

    fn found_eq(&self, c: &Eqn) -> Option<&LEq> {
        self.eqs.get(&Arc::as_ptr(c).addr()).map(|(_, o)| o)
    }

    fn found_diseq(&self, c: &Diseqn) -> Option<&LDiseq> {
        self.diseqs.get(&Arc::as_ptr(c).addr()).map(|(_, o)| o)
    }

    /// The object of `c`: made, with those of all that it names first, where Lean's code hasn't met it.
    fn lean_eq(&mut self, c: &Eqn) -> LEq {
        let mut todo = vec![Arc::clone(c)];
        while let Some(c) = todo.last().cloned() {
            let new = c.why.named().into_iter().flatten();
            let new: Vec<Eqn> = new
                .filter(|c| self.found_eq(c).is_none())
                .cloned()
                .collect();
            if self.found_eq(&c).is_none() {
                if !new.is_empty() {
                    todo.extend(new);
                    continue;
                }
                let h = self.eq_proof(&c.why);
                let o = LEq::mk(lean_seq(&c.lhs), lean_seq(&c.rhs), h, Nat::from(&c.id));
                self.note_eq(c, o);
            }
            todo.pop();
        }
        self.eq(c)
    }

    fn lean_diseq(&mut self, c: &Diseqn) -> LDiseq {
        let mut chain = vec![Arc::clone(c)];
        while let Some(of) = chain.last().and_then(|c| c.why.named().1).cloned() {
            chain.push(of);
        }
        while let Some(c) = chain.pop() {
            if self.found_diseq(&c).is_none() {
                if let Some(by) = c.why.named().0 {
                    self.lean_eq(by);
                }
                let o = LDiseq::mk(lean_seq(&c.lhs), lean_seq(&c.rhs), self.diseq_proof(&c.why));
                self.note_diseq(c, o);
            }
        }
        self.found_diseq(c).expect("made").clone()
    }

    fn eq(&self, c: &Eqn) -> LEq {
        self.found_eq(c).expect("made before").clone()
    }

    fn eq_proof(&self, why: &EqWhy<Given>) -> EqCnstrProof {
        type P = EqCnstrProof;
        let c = |c: &Eqn| self.eq(c);
        let s = lean_seq;
        let x = |x: &Seq| Nat::from(&x.numbers()[0]);
        match why {
            EqWhy::Common(Why::Gone) => unreachable!("one that's in use"),
            EqWhy::Common(Why::Given(g)) => {
                P::core(g.a.clone(), g.b.clone(), g.ea.clone(), g.eb.clone())
            }
            EqWhy::Common(Why::EraseDup(c1)) => P::erase_dup(c(c1)),
            EqWhy::Common(Why::Erase0(c1)) => P::erase0(c(c1)),
            EqWhy::Common(Why::Simp { lhs, at, by, of }) => match at {
                At::Exact => P::simp_exact(*lhs, c(by), c(of)),
                At::Ac(r) => P::simp_ac(*lhs, s(r), c(by), c(of)),
                At::Suffix(r) => P::simp_suffix(*lhs, s(r), c(by), c(of)),
                At::Prefix(r) => P::simp_prefix(*lhs, s(r), c(by), c(of)),
                At::Middle(p, r) => P::simp_middle(*lhs, s(p), s(r), c(by), c(of)),
            },
            EqWhy::Swap(c1) => P::swap(c(c1)),
            EqWhy::SuperposeAc([r1, m, r2], c1, c2) => {
                P::superpose_ac(s(r1), s(m), s(r2), c(c1), c(c2))
            }
            EqWhy::Superpose([p, m, r], c1, c2) => P::superpose(s(p), s(m), s(r), c(c1), c(c2)),
            EqWhy::SuperposeAcIdempotent(v, c1) => P::superpose_ac_idempotent(x(v), c(c1)),
            EqWhy::SuperposeHeadIdempotent(v, c1) => P::superpose_head_idempotent(x(v), c(c1)),
            EqWhy::SuperposeTailIdempotent(v, c1) => P::superpose_tail_idempotent(x(v), c(c1)),
            EqWhy::Refl(r) => P::refl(s(r)),
            EqWhy::EraseDupRhs(c1) => P::erase_dup_rhs(c(c1)),
            EqWhy::Erase0Rhs(c1) => P::erase0_rhs(c(c1)),
        }
    }

    fn diseq_proof(&self, why: &Why<Given, DiseqCnstr<Given>>) -> DiseqCnstrProof {
        type P = DiseqCnstrProof;
        let c = |c: &Eqn| self.eq(c);
        let d = |c: &Diseqn| self.found_diseq(c).expect("made before").clone();
        let s = lean_seq;
        match why {
            Why::Gone => unreachable!("one that's in use"),
            Why::Given(g) => P::core(g.a.clone(), g.b.clone(), g.ea.clone(), g.eb.clone()),
            Why::EraseDup(c1) => P::erase_dup(d(c1)),
            Why::Erase0(c1) => P::erase0(d(c1)),
            Why::Simp { lhs, at, by, of } => match at {
                At::Exact => P::simp_exact(*lhs, c(by), d(of)),
                At::Ac(r) => P::simp_ac(*lhs, s(r), c(by), d(of)),
                At::Suffix(r) => P::simp_suffix(*lhs, s(r), c(by), d(of)),
                At::Prefix(r) => P::simp_prefix(*lhs, s(r), c(by), d(of)),
                At::Middle(p, r) => P::simp_middle(*lhs, s(p), s(r), c(by), d(of)),
            },
        }
    }

    /// The constraint that the object `o` is: made, with all that it names first, where it's a new one.
    fn eq_of(&mut self, o: &LEq) -> Eqn {
        let at = |known: &Known, o: &LEq| known.eq_at.get(&o.obj().addr()).cloned();
        let mut todo = vec![o.clone()];
        while let Some(o) = todo.last().cloned() {
            if at(self, &o).is_none() {
                let new = eqs_named(&o).into_iter().flatten();
                let new: Vec<LEq> = new.filter(|c| at(self, c).is_none()).collect();
                if !new.is_empty() {
                    todo.extend(new);
                    continue;
                }
                let why = self.eq_why(&o);
                let (lhs, rhs) = (seq_of(o.lhs()), seq_of(o.rhs()));
                let id = Natural::from(o.id());
                self.note_eq(shared(EqCnstr { lhs, rhs, why, id }), o);
            }
            todo.pop();
        }
        at(self, o).expect("made")
    }

    fn eq_why(&self, o: &LEq) -> EqWhy<Given> {
        use EqCnstrProofView as V;
        let c = |c: &LEq| Arc::clone(self.eq_at.get(&c.obj().addr()).expect("made before"));
        let s = seq_of;
        let x = |x: &Nat| Seq::var(&Natural::from(x));
        let simp = |lhs, at, by, of| {
            let (by, of) = (c(by), c(of));
            EqWhy::Common(Why::Simp { lhs, at, by, of })
        };
        match o.h().view() {
            V::Core { a, b, ea, eb } => {
                let (a, b, ea, eb) = (a.clone(), b.clone(), ea.clone(), eb.clone());
                EqWhy::Common(Why::Given(Given { a, b, ea, eb }))
            }
            V::EraseDup { c: c1 } => EqWhy::Common(Why::EraseDup(c(c1))),
            V::Erase0 { c: c1 } => EqWhy::Common(Why::Erase0(c(c1))),
            V::Swap { c: c1 } => EqWhy::Swap(c(c1)),
            V::SimpExact { lhs, c1, c2 } => simp(lhs, At::Exact, c1, c2),
            V::SimpAc { lhs, s: r, c1, c2 } => simp(lhs, At::Ac(s(r)), c1, c2),
            V::SimpSuffix { lhs, s: r, c1, c2 } => simp(lhs, At::Suffix(s(r)), c1, c2),
            V::SimpPrefix { lhs, s: r, c1, c2 } => simp(lhs, At::Prefix(s(r)), c1, c2),
            V::SimpMiddle {
                lhs,
                s1,
                s2,
                c1,
                c2,
            } => simp(lhs, At::Middle(s(s1), s(s2)), c1, c2),
            V::SuperposeAc {
                r1,
                c: m,
                r2,
                c1,
                c2,
            } => EqWhy::SuperposeAc([s(r1), s(m), s(r2)], c(c1), c(c2)),
            V::Superpose {
                p,
                s: m,
                c: r,
                c1,
                c2,
            } => EqWhy::Superpose([s(p), s(m), s(r)], c(c1), c(c2)),
            V::SuperposeAcIdempotent { x: v, c1 } => EqWhy::SuperposeAcIdempotent(x(v), c(c1)),
            V::SuperposeHeadIdempotent { x: v, c1 } => EqWhy::SuperposeHeadIdempotent(x(v), c(c1)),
            V::SuperposeTailIdempotent { x: v, c1 } => EqWhy::SuperposeTailIdempotent(x(v), c(c1)),
            V::Refl { s: r } => EqWhy::Refl(s(r)),
            V::EraseDupRhs { c: c1 } => EqWhy::EraseDupRhs(c(c1)),
            V::Erase0Rhs { c: c1 } => EqWhy::Erase0Rhs(c(c1)),
        }
    }

    fn diseq_of(&mut self, o: &LDiseq) -> Diseqn {
        let mut chain = vec![o.clone()];
        while let Some(of) = chain.last().and_then(|c| diseqs_named(c).1) {
            chain.push(of);
        }
        while let Some(o) = chain.pop() {
            if self.diseq_at.contains_key(&o.obj().addr()) {
                continue;
            }
            let by = diseqs_named(&o).0.map(|by| self.eq_of(&by));
            let why = self.diseq_why(&o, by);
            let (lhs, rhs) = (seq_of(o.lhs()), seq_of(o.rhs()));
            self.note_diseq(shared(DiseqCnstr { lhs, rhs, why }), o);
        }
        Arc::clone(self.diseq_at.get(&o.obj().addr()).expect("made"))
    }

    fn diseq_why(&self, o: &LDiseq, by: Option<Eqn>) -> Why<Given, DiseqCnstr<Given>> {
        use DiseqCnstrProofView as V;
        let d = |c: &LDiseq| Arc::clone(self.diseq_at.get(&c.obj().addr()).expect("made before"));
        let s = seq_of;
        let (lhs, at, of) = match o.h().view() {
            V::Core { a, b, ea, eb } => {
                let (a, b, ea, eb) = (a.clone(), b.clone(), ea.clone(), eb.clone());
                return Why::Given(Given { a, b, ea, eb });
            }
            V::EraseDup { c } => return Why::EraseDup(d(c)),
            V::Erase0 { c } => return Why::Erase0(d(c)),
            V::SimpExact { lhs, c2, .. } => (lhs, At::Exact, c2),
            V::SimpAc { lhs, s: r, c2, .. } => (lhs, At::Ac(s(r)), c2),
            V::SimpSuffix { lhs, s: r, c2, .. } => (lhs, At::Suffix(s(r)), c2),
            V::SimpPrefix { lhs, s: r, c2, .. } => (lhs, At::Prefix(s(r)), c2),
            V::SimpMiddle {
                lhs, s1, s2, c2, ..
            } => (lhs, At::Middle(s(s1), s(s2)), c2),
        };
        let (by, of) = (by.expect("an equation"), d(of));
        Why::Simp { lhs, at, by, of }
    }
}

/// The equations that the proof of `o` names.
fn eqs_named(o: &LEq) -> [Option<LEq>; 2] {
    use EqCnstrProofView as V;
    match o.h().view() {
        V::Core { .. } | V::Refl { .. } => [None, None],
        V::EraseDup { c }
        | V::Erase0 { c }
        | V::Swap { c }
        | V::EraseDupRhs { c }
        | V::Erase0Rhs { c } => [Some(c.clone()), None],
        V::SuperposeAcIdempotent { c1, .. }
        | V::SuperposeHeadIdempotent { c1, .. }
        | V::SuperposeTailIdempotent { c1, .. } => [Some(c1.clone()), None],
        V::SimpExact { c1, c2, .. }
        | V::SimpAc { c1, c2, .. }
        | V::SimpSuffix { c1, c2, .. }
        | V::SimpPrefix { c1, c2, .. }
        | V::SimpMiddle { c1, c2, .. }
        | V::SuperposeAc { c1, c2, .. }
        | V::Superpose { c1, c2, .. } => [Some(c1.clone()), Some(c2.clone())],
    }
}

/// The equation and the disequality that the proof of `o` names.
fn diseqs_named(o: &LDiseq) -> (Option<LEq>, Option<LDiseq>) {
    use DiseqCnstrProofView as V;
    match o.h().view() {
        V::Core { .. } => (None, None),
        V::EraseDup { c } | V::Erase0 { c } => (None, Some(c.clone())),
        V::SimpExact { c1, c2, .. }
        | V::SimpAc { c1, c2, .. }
        | V::SimpSuffix { c1, c2, .. }
        | V::SimpPrefix { c1, c2, .. }
        | V::SimpMiddle { c1, c2, .. } => (Some(c1.clone()), Some(c2.clone())),
    }
}

/// The constraints of all operators of a goal: of none where a program changed one since ([`is_made`]).
#[derive(Clone, Default)]
pub(crate) struct Store {
    ops: Vec<Constraints>,
    known: Known,
}

impl ManagedValue for Store {
    /// In the solver's state: [`fill`] writes what's in here to its fields.
    const IS_BEHIND: bool = true;

    fn visit_objs(&self, f: &mut dyn FnMut(&Obj)) {
        for (_, o) in self.known.eqs.values() {
            f(o.obj());
        }
        for (_, o) in self.known.diseqs.values() {
            f(o.obj());
        }
        let ops = || self.ops.iter();
        ops().flat_map(|c| &c.fields).for_each(&mut *f);
        // (those that were taken out of the queue since, too, and those that only Lean's code still names)
        let queued = ops().flat_map(|c| &c.queued).map(|q| match q {
            Queued::In(c) | Queued::Out(c) => c,
        });
        let eqs = ops().flat_map(|c| c.queue.values().chain(c.basis.iter()));
        let eqs = eqs.chain(queued).chain(self.known.eq_at.values());
        let diseqs = ops().flat_map(|c| c.diseqs.iter());
        let diseqs = diseqs.chain(self.known.diseq_at.values());
        each(eqs, diseqs, |Given { a, b, ea, eb }| {
            [a.as_obj(), b.as_obj(), ea.obj(), eb.obj()]
                .into_iter()
                .for_each(&mut *f);
        });
    }
}

fn store_class() -> ManagedClass<Store> {
    static CLASS: OnceLock<ManagedClass<Store>> = OnceLock::new();
    *CLASS.get_or_init(ManagedClass::<Store>::of)
}

/// The store of the solver's state `s`, if slean's code has put one there.
fn store_of(s: &Obj) -> Option<&Store> {
    match s.ctor()?.fields() {
        [_, _, _, _, store] => store_class().get(store),
        _ => None,
    }
}

fn fields_of(st: &Struct) -> [&Obj; 3] {
    [st.queue().obj(), st.basis().obj(), st.diseqs()]
}

/// Whether the fields of the state `s` are as `store` left them.
fn holds(store: &Store, s: &Obj) -> bool {
    let structs = State::cast_ref(s).structs();
    let same = |(c, st): (&Constraints, &Struct)| {
        let fields = c.fields.iter().zip(fields_of(st));
        fields.into_iter().all(|(a, b)| a.ptr_eq(b))
    };
    store.ops.len() == structs.len() && store.ops.iter().zip(structs.iter()).all(same)
}

/// Whether `store` has the constraints of the state `s`, which was taken up.
fn is_made(store: &Store, s: &Obj) -> bool {
    store.ops.len() == State::cast_ref(s).structs().len()
}

/// The store that says what the fields of `s` do; `known`: of the one before.
fn of_fields(s: &Obj, mut known: Known) -> Store {
    let ops = State::cast_ref(s).structs().iter();
    let ops = ops.map(|st| constraints_of(st, &mut known)).collect();
    Store { ops, known }
}

/// What the fields of `st` say.
fn constraints_of(st: &Struct, known: &mut Known) -> Constraints {
    let mut queue = BTreeMap::new();
    tree::foldl(st.queue().obj(), (), |(), c, _| {
        let c = known.eq_of(LEq::cast_ref(c));
        queue.insert((c.lhs.length(), c.id.clone()), c);
    });
    let basis = st.basis().iter().map(|c| known.eq_of(c)).collect();
    let mut diseqs = Pages::default();
    PersistentArray::<LDiseq>::cast_ref(st.diseqs())
        .foldl((), |(), c| diseqs.push(known.diseq_of(c)));
    Constraints {
        queue: shared(queue),
        queued: Vec::new(),
        emptied: false,
        basis: shared(basis),
        basis_is_new: false,
        diseqs_filled: Some(diseqs.len()),
        diseqs,
        fields: fields_of(st).map(Clone::clone),
    }
}

/// The state `s` with the store `store` past its fields.
fn with(s: Obj, store: Store) -> Obj {
    let fields = s.ctor().expect("a state").fields();
    let fields: [Obj; 4] = std::array::from_fn(|i| fields[i].clone());
    let [a, b, c, d] = fields;
    Obj::new_ctor(0, [a, b, c, d, store_class().wrap(store)], 0).finish()
}

/// Past the fields of the state.
const STORE: usize = 4;

/// The state `s`, its store changed by `f`: in place where no copy of the goal has it, too.
fn edit<R>(s: Obj, f: impl FnOnce(&mut Obj, &mut Store) -> R) -> (Obj, R) {
    let mut s = match store_of(&s) {
        // (every entry of slean's code takes the goal up first)
        Some(store) if is_made(store, &s) => {
            debug_assert!(
                holds(store, &s),
                "a field changed since the state was taken up"
            );
            s
        }
        store => {
            let _off = OffTheCount::from_here();
            let known = store.map(|store| store.known.clone()).unwrap_or_default();
            let store = of_fields(&s, known);
            with(s, store)
        }
    };
    let mut store = s.make_mut().expect("a state").take(STORE);
    let r = f(
        &mut s,
        store_class().make_mut(&mut store).expect("the store"),
    );
    s.make_mut().expect("a state").set(STORE, store);
    (s, r)
}

/// `f` on the constraints of the operator numbered `i`, if there is one, of a state as [`made`] leaves it.
pub(crate) fn read<R>(s: &Obj, i: Cut, f: impl FnOnce(&Constraints) -> R) -> Option<R> {
    i.of(&store_of(s)?.ops).map(f)
}

/// The state `s` with the constraints of the operator numbered `i`, if there is one, changed by `f`.
pub(crate) fn change<R>(s: Obj, i: Cut, f: impl FnOnce(&mut Constraints) -> R) -> (Obj, Option<R>) {
    edit(s, |_, store| i.nth(&mut store.ops).map(f))
}

/// The state `s` with one more operator.
pub(crate) fn add(s: Obj, st: Struct) -> Obj {
    let add = |s: &mut Obj, store: &mut Store| {
        store.ops.push(constraints_of(&st, &mut store.known));
        let state = State::from_obj(std::mem::replace(s, Obj::boxed(0)));
        let structs = state.structs().clone();
        let state = state.with_structs(LArray::new());
        *s = state.with_structs(structs.push(st)).into_obj();
    };
    edit(s, add).0
}

/// The state `s`, which Lean's code may have made or changed, with the constraints that its fields say; `None` where it has them.
pub(crate) fn made(s: &Obj) -> Option<Obj> {
    let taken = take_up(s, false);
    let now = taken.as_ref().unwrap_or(s);
    if store_of(now).is_some_and(|store| is_made(store, now)) {
        return taken;
    }
    Some(edit(now.clone(), |_, _| ()).0)
}

/// Whether the store of `s` has something that the fields haven't.
pub(crate) fn is_behind(s: &Obj) -> bool {
    store_of(s).is_some_and(|store| store.ops.iter().any(Constraints::is_behind))
}

/// `EqCnstr.compare`
fn compare(a: &Obj, b: &Obj) -> Ordering {
    let (a, b) = (LEq::cast_ref(a), LEq::cast_ref(b));
    let by_length = count(a.lhs()).cmp(&count(b.lhs()));
    by_length.then_with(|| a.id().cmp(b.id()))
}

/// The state `s` with every field as Lean's solver would have it. (What that takes was counted as heartbeats when it was done.)
pub(crate) fn fill(s: Obj) -> Obj {
    let _off = OffTheCount::from_here();
    edit(s, |s, store| {
        let state = State::from_obj(std::mem::replace(s, Obj::boxed(0)));
        let mut structs = state.structs().clone();
        let state = state.with_structs(LArray::new());
        let Store { ops, known } = store;
        for (i, c) in ops.iter_mut().enumerate().filter(|(_, c)| c.is_behind()) {
            // (the store's own references go first: then the fields change in place)
            c.fields = [0; 3].map(Obj::boxed);
            let st = structs.as_slice()[i].clone();
            let st = fill_struct(st, c, known);
            c.fields = fields_of(&st).map(Clone::clone);
            let mut m = structs.make_mut();
            m.set(i, st);
        }
        *s = state.with_structs(structs).into_obj();
    })
    .0
}

fn fill_struct(mut st: Struct, c: &mut Constraints, known: &mut Known) -> Struct {
    if c.emptied || !c.queued.is_empty() {
        let q = if c.emptied {
            tree::empty()
        } else {
            st.queue().obj().clone()
        };
        let q = std::mem::take(&mut c.queued)
            .iter()
            .fold(q, |q, c| match c {
                Queued::In(c) => {
                    tree::insert(&compare, q, known.lean_eq(c).into_obj(), Obj::boxed(0))
                }
                Queued::Out(c) => tree::erase(&compare, q, known.lean_eq(c).obj()),
            });
        st = st.with_queue(Value::from_obj(q));
        c.emptied = false;
    }
    if c.basis_is_new {
        let basis = c.basis.iter().map(|c| known.lean_eq(c)).collect();
        st = st.with_basis(List::from_vec(basis));
        c.basis_is_new = false;
    }
    if c.diseqs_filled != Some(c.diseqs.len()) {
        let old = match c.diseqs_filled {
            Some(_) => PersistentArray::<LDiseq>::cast_ref(st.diseqs()).clone(),
            None => PersistentArray::empty(),
        };
        let new = c.diseqs.iter_from(c.diseqs_filled.unwrap_or(0));
        let all = new.fold(old, |all, c| all.push(known.lean_diseq(c)));
        st = st.with_diseqs(all.into_obj());
        c.diseqs_filled = Some(c.diseqs.len());
    }
    st
}

/// The state `s` after Lean's code had it: with a store that says what its fields do, or says that it doesn't ([`is_made`]); `None` where
/// it's right as it is.
pub(crate) fn take_up(s: &Obj, check: bool) -> Option<Obj> {
    let _off = OffTheCount::from_here();
    let store = store_of(s);
    if !check {
        let changed = store.filter(|store| !store.ops.is_empty() && !holds(store, s))?;
        let (ops, known) = (Vec::new(), changed.known.clone());
        return Some(with(s.clone(), Store { ops, known }));
    }
    let kept = store.filter(|store| is_made(store, s) && holds(store, s));
    if let Some(kept) = kept {
        let (kept, made) = (lines(kept), lines(&of_fields(s, Known::default())));
        assert!(
            kept == made,
            "grind's AC solver: its Lean fields and its store differ (spec 027 FR81): {kept:?} {made:?}"
        );
    }
    let known = store.map(|store| store.known.clone()).unwrap_or_default();
    Some(with(s.clone(), of_fields(s, known)))
}

/// What a constraint is, by numbers: its kind of proof, its sequences, its terms, and which ones it names.
type Line = (String, Vec<usize>);

/// What `store` says: each constraint once, in the order in which it's met.
fn lines(store: &Store) -> Vec<Line> {
    let mut lines: Vec<Line> = Vec::new();
    let mut nth: std::collections::HashMap<usize, usize> = std::collections::HashMap::new();
    let mut eqs: Vec<Eqn> = Vec::new();
    let mut diseqs: Vec<Diseqn> = Vec::new();
    for c in &store.ops {
        eqs.extend(c.queue.values().chain(c.basis.iter()).cloned());
        diseqs.extend(c.diseqs.iter().cloned());
        let sizes = vec![c.queue.len(), c.basis.len(), c.diseqs.len()];
        lines.push(("an operator".into(), sizes));
    }
    let mut met = |at: usize| {
        let n = nth.len();
        *nth.entry(at).or_insert(n)
    };
    let given = |g: &Given| [g.a.as_obj(), g.b.as_obj(), g.ea.obj(), g.eb.obj()].map(Obj::addr);
    let common = |lhs: bool, at: &At| format!("{lhs} {at:?}");
    let mut i = 0;
    while let Some(d) = diseqs.get(i).cloned() {
        i += 1;
        let (by, of) = d.why.named();
        let mut l = vec![met(Arc::as_ptr(&d).addr())];
        l.extend(by.map(|c| met(Arc::as_ptr(c).addr())));
        l.extend(of.map(|c| met(Arc::as_ptr(c).addr())));
        let what = match &d.why {
            Why::Given(g) => {
                l.extend(given(g));
                "core".into()
            }
            Why::EraseDup(_) => "erase_dup".into(),
            Why::Erase0(_) => "erase0".into(),
            Why::Simp { lhs, at, .. } => common(*lhs, at),
            Why::Gone => "gone".into(),
        };
        lines.push((format!("{:?} ≠ {:?}: {what}", d.lhs, d.rhs), l));
        // (one that's named twice is another line of the same number)
        diseqs.extend(of.cloned());
        eqs.extend(by.cloned());
    }
    let mut seen = FxHashSet::default();
    let mut i = 0;
    while let Some(c) = eqs.get(i).cloned() {
        i += 1;
        let first = seen.insert(Arc::as_ptr(&c).addr());
        let mut l = vec![met(Arc::as_ptr(&c).addr())];
        l.extend(
            c.why
                .named()
                .into_iter()
                .flatten()
                .map(|c| met(Arc::as_ptr(c).addr())),
        );
        let what = match &c.why {
            EqWhy::Common(Why::Given(g)) => {
                l.extend(given(g));
                "core".into()
            }
            EqWhy::Common(Why::EraseDup(_)) => "erase_dup".into(),
            EqWhy::Common(Why::Erase0(_)) => "erase0".into(),
            EqWhy::Common(Why::Simp { lhs, at, .. }) => common(*lhs, at),
            EqWhy::Common(Why::Gone) => "gone".into(),
            EqWhy::Swap(_) => "swap".into(),
            EqWhy::SuperposeAc(s, ..) => format!("superpose_ac {s:?}"),
            EqWhy::Superpose(s, ..) => format!("superpose {s:?}"),
            EqWhy::SuperposeAcIdempotent(s, _) => format!("ac_idempotent {s:?}"),
            EqWhy::SuperposeHeadIdempotent(s, _) => format!("head_idempotent {s:?}"),
            EqWhy::SuperposeTailIdempotent(s, _) => format!("tail_idempotent {s:?}"),
            EqWhy::Refl(s) => format!("refl {s:?}"),
            EqWhy::EraseDupRhs(_) => "erase_dup_rhs".into(),
            EqWhy::Erase0Rhs(_) => "erase0_rhs".into(),
        };
        lines.push((format!("{} {:?} = {:?}: {what}", c.id, c.lhs, c.rhs), l));
        if first {
            eqs.extend(c.why.named().into_iter().flatten().cloned());
        }
    }
    lines
}

/// `vars[x]!` of the operator `s`.
pub(crate) fn denote_var(s: &Struct, x: &Natural) -> Expr {
    persistent_expr(PersistentArray::cast_ref(s.vars()), &Nat::from(x))
}

/// `s.denoteExpr`: the operator of `st` applied to the variables of `s`, to the right.
pub(crate) fn denote_seq(st: &Struct, s: &Seq) -> Expr {
    let mut vars: Vec<Expr> = s.numbers().iter().map(|x| denote_var(st, x)).collect();
    let last = vars.pop().expect("a variable");
    let op = |rest, x| Expr::app(Expr::app(st.op().clone(), x), rest);
    vars.into_iter().rev().fold(last, op)
}
