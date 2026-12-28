//! The constraints of `grind`'s solver for commutative rings in the engine's form (spec 027 FR82): the queue, the basis, the disequalities
//! and the constant equation of each ring, [`Constraints`], stand in the goal's own store ([`crate::grind::solver_store`]). All else that
//! the solver's state has (Lean v4.36.0's `CommRing.State`, `src/Lean/Meta/Tactic/Grind/Arith/CommRing/Types.lean`), terms, variables,
//! counts and what it's to look at again, is in Lean's fields alone.

use super::ring_m::{get_comm_ring, modify_with, ring_state_at};
use super::types::{eq_cnstr_compare, state_modify_ring};
use crate::grind::egraph_store::EGraphSlot;
use crate::grind::handles::Res;
use crate::grind::known::{self, Forms, kinds};
use crate::grind::solver_store::{self, Solver, Store};
use lean_obj::{Int, Nat, Obj, Value};
use lean_types::init::grind::ring::comm_solver::Expr as RingExpr;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{
    CommRingState, DiseqCnstr as LDiseq, EqCnstr as LEq, EqCnstrProof, EqCnstrProofApi,
    EqCnstrProofView, PolyDerivation, PolyDerivationApi, PolyDerivationView, State,
};
use lean_types::monad::{GoalM, RingM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use slean_base::number::{Cut, Integer, Natural};
use slean_base::ring::Term;
use slean_base::sync::Arc;
use slean_init::tactics::init::grind::ring::comm_solver::{
    lean_mon, lean_poly, powers_of, terms_of,
};
use slean_meta_arena::grind::comm_ring::cnstr::{
    self, Derivation, DerivationRef, DiseqCnstr, DiseqRef, EqCnstr, EqRef, EqWhy, Step,
};
use slean_meta_arena::grind::named::each;
use slean_meta_arena::grind::shared::{Pages, shared};
use slean_rt::containers::PersistentArrayExt as _;
use slean_rt::containers::tree_map::raw as tree;
use std::cmp::Ordering;
use std::collections::BTreeMap;

/// `a b ra rb` of `core`: two terms, and what the ring reads them as; of terms of a semiring (`coreS`) what that reads them as, too.
pub(crate) struct Given {
    pub(crate) a: Expr,
    pub(crate) b: Expr,
    pub(crate) ra: RingExpr,
    pub(crate) rb: RingExpr,
    pub(crate) semiring: Option<[RingExpr; 2]>,
}

pub(crate) type Eqn = EqRef<Given>;
pub(crate) type Derived = DerivationRef<Given>;
pub(crate) type Diseqn = DiseqRef<Given>;
type Cnstr = cnstr::Cnstr<Given>;

/// What the queue got since its field was filled.
#[derive(Clone)]
enum Queued {
    In(Eqn),
    Out(Eqn),
}

/// Where a constraint stands in the queue: `EqCnstr.compare` goes by the sugar, by the degree, then by the number.
type Place = (Natural, Natural, Natural);

/// One ring's constraints.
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
    /// `numEq0?`
    zero: Option<Eqn>,
    zero_is_new: bool,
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
        let place = (c.sugar.clone(), c.p.degree(), c.id.clone());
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

    pub(crate) fn zero(&self) -> Option<&Eqn> {
        self.zero.as_ref()
    }

    pub(crate) fn set_zero(&mut self, c: Eqn) {
        (self.zero, self.zero_is_new) = (Some(c), true);
    }
}

/// A constraint of any of the three kinds, as Lean has it.
#[derive(Clone)]
pub(crate) enum Lean {
    Eq(LEq),
    Derived(PolyDerivation),
    Diseq(LDiseq),
}

/// Which object each constraint is that Lean's code has met.
pub(crate) type Known = known::Known<Ring>;

impl Forms for Ring {
    type Cnstr = Cnstr;
    type Lean = Lean;

    fn obj(of: &Lean) -> &Obj {
        match of {
            Lean::Eq(c) => c.obj(),
            Lean::Derived(d) => d.obj(),
            Lean::Diseq(c) => c.obj(),
        }
    }

    fn named(of: &Lean) -> Vec<Lean> {
        use {EqCnstrProofView as E, PolyDerivationView as D};
        let eq = |c: &LEq| Lean::Eq(c.clone());
        match of {
            Lean::Eq(c) => match c.h().view() {
                E::Core { .. } | E::CoreS { .. } => vec![],
                E::Mul { e, .. } | E::Div { e, .. } => vec![eq(e)],
                E::Superpose { c1, c2, .. }
                | E::Simp { c1, c2, .. }
                | E::Gcd { c1, c2, .. }
                | E::NumEq0 { c1, c2, .. } => vec![eq(c1), eq(c2)],
            },
            Lean::Derived(d) => match d.view() {
                D::Input { .. } => vec![],
                D::Step { d, c, .. } | D::NormEq0 { d, c, .. } => {
                    vec![Lean::Derived(d.clone()), eq(c)]
                }
            },
            Lean::Diseq(c) => vec![Lean::Derived(c.d().clone())],
        }
    }

    fn made_of(known: &Known, of: &Lean) -> Cnstr {
        match of {
            Lean::Eq(o) => {
                let (p, why) = (terms_of(o.p()), known.eq_why(o));
                let (sugar, id) = (Natural::from(o.sugar()), Natural::from(o.id()));
                Cnstr::Eq(shared(EqCnstr { p, why, sugar, id }))
            }
            Lean::Derived(o) => {
                use PolyDerivationView as V;
                let (p, why) = match o.view() {
                    V::Input { p } => (p, Step::Input),
                    V::Step {
                        p,
                        k1,
                        d,
                        k2,
                        m2,
                        c,
                    } => {
                        let by = (Integer::from(k2), powers_of(m2));
                        let (d, c) = (known.derived_at(d), known.eq_at(c));
                        (p, Step::Simp(Integer::from(k1), d, by, c))
                    }
                    V::NormEq0 { p, d, c } => {
                        (p, Step::NormEq0(known.derived_at(d), known.eq_at(c)))
                    }
                };
                let p = terms_of(p);
                Cnstr::Derived(shared(Derivation { p, why }))
            }
            Lean::Diseq(o) => {
                let semiring = o.of_semiring_q().get();
                let given = shared(Given {
                    a: o.lhs().clone(),
                    b: o.rhs().clone(),
                    ra: o.rlhs().clone(),
                    rb: o.rrhs().clone(),
                    semiring: semiring.map(|s| [s.fst().clone(), s.snd().clone()]),
                });
                let d = known.derived_at(o.d());
                Cnstr::Diseq(shared(DiseqCnstr { given, d }))
            }
        }
    }

    fn object_of(known: &Known, of: &Cnstr) -> Obj {
        match of {
            Cnstr::Eq(c) => {
                let h = known.eq_proof(&c.why);
                let (sugar, id) = (Nat::from(&c.sugar), Nat::from(&c.id));
                LEq::mk(lean_poly(&c.p), h, sugar, id).into_obj()
            }
            Cnstr::Derived(d) => {
                let (p, of, c) = (
                    lean_poly(&d.p),
                    |d| known.derived_obj(d),
                    |c| known.eq_obj(c),
                );
                type P = PolyDerivation;
                let o = match &d.why {
                    Step::Gone => unreachable!("one that's in use"),
                    Step::Input => P::input(p),
                    Step::Simp(k1, d, (k2, m2), by) => {
                        P::step(p, Int::from(k1), of(d), Int::from(k2), lean_mon(m2), c(by))
                    }
                    Step::NormEq0(d, by) => P::norm_eq0(p, of(d), c(by)),
                };
                o.into_obj()
            }
            Cnstr::Diseq(c) => {
                let g = &*c.given;
                let (a, b, ra, rb) = (g.a.clone(), g.b.clone(), g.ra.clone(), g.rb.clone());
                let pair = |[sa, sb]: &[RingExpr; 2]| Prod::new(sa.clone(), sb.clone());
                let of = LOption::from_option(g.semiring.as_ref().map(pair));
                LDiseq::mk(a, b, ra, rb, known.derived_obj(&c.d), of).into_obj()
            }
        }
    }
}

kinds! {
    Eq: LEq, Eqn, eq_at eq_obj, eq_of lean_eq;
    Derived: PolyDerivation, Derived, derived_at derived_obj;
}

impl Known {
    /// The constraint that the object `o` is.
    fn diseq_of(&mut self, o: &LDiseq) -> Diseqn {
        match self.cnstr(Lean::Diseq(o.clone())) {
            Cnstr::Diseq(c) => Arc::clone(c),
            _ => unreachable!("an object of another type"),
        }
    }

    /// The object that the constraint `c` is.
    fn lean_diseq(&mut self, c: &Diseqn) -> LDiseq {
        LDiseq::cast_ref(self.object(Cnstr::Diseq(Arc::clone(c)))).clone()
    }

    fn eq_proof(&self, why: &EqWhy<Given>) -> EqCnstrProof {
        type P = EqCnstrProof;
        let c = |c: &Eqn| self.eq_obj(c);
        let i = |k: &Integer| Int::from(k);
        match why {
            EqWhy::Gone => unreachable!("one that's in use"),
            EqWhy::Given(g) => {
                let (a, b, ra, rb) = (g.a.clone(), g.b.clone(), g.ra.clone(), g.rb.clone());
                match &g.semiring {
                    None => P::core(a, b, ra, rb),
                    Some([sa, sb]) => P::core_s(a, b, sa.clone(), sb.clone(), ra, rb),
                }
            }
            EqWhy::Superpose((k1, m1), c1, (k2, m2), c2) => {
                P::superpose(i(k1), lean_mon(m1), c(c1), i(k2), lean_mon(m2), c(c2))
            }
            EqWhy::Simp(k1, c1, (k2, m2), c2) => P::simp(i(k1), c(c1), i(k2), lean_mon(m2), c(c2)),
            EqWhy::Mul(k, c1) => P::mul(i(k), c(c1)),
            EqWhy::Div(k, c1) => P::div(i(k), c(c1)),
            EqWhy::Gcd(a, b, c1, c2) => P::gcd(i(a), i(b), c(c1), c(c2)),
            EqWhy::NumEq0(k, c1, c2) => P::num_eq0(Nat::from(k), c(c1), c(c2)),
        }
    }

    fn eq_why(&self, o: &LEq) -> EqWhy<Given> {
        use EqCnstrProofView as V;
        let c = |c: &LEq| self.eq_at(c);
        let i = |k: &Int| Integer::from(k);
        let term = |k: &Int, m| -> Term { (i(k), powers_of(m)) };
        let given = |a: &Expr, b: &Expr, ra: &RingExpr, rb: &RingExpr, semiring| {
            let (a, b, ra, rb) = (a.clone(), b.clone(), ra.clone(), rb.clone());
            EqWhy::Given(Given {
                a,
                b,
                ra,
                rb,
                semiring,
            })
        };
        match o.h().view() {
            V::Core { a, b, ra, rb } => given(a, b, ra, rb, None),
            V::CoreS {
                a,
                b,
                sa,
                sb,
                ra,
                rb,
            } => given(a, b, ra, rb, Some([sa.clone(), sb.clone()])),
            V::Superpose {
                k1,
                m1,
                c1,
                k2,
                m2,
                c2,
            } => EqWhy::Superpose(term(k1, m1), c(c1), term(k2, m2), c(c2)),
            V::Simp { k1, c1, k2, m2, c2 } => EqWhy::Simp(i(k1), c(c1), term(k2, m2), c(c2)),
            V::Mul { k, e } => EqWhy::Mul(i(k), c(e)),
            V::Div { k, e } => EqWhy::Div(i(k), c(e)),
            V::Gcd { a, b, c1, c2 } => EqWhy::Gcd(i(a), i(b), c(c1), c(c2)),
            V::NumEq0 { k, c1, c2 } => EqWhy::NumEq0(Natural::from(k), c(c1), c(c2)),
        }
    }
}

/// The solver.
pub(crate) struct Ring;

impl Solver for Ring {
    type State = State;
    type Struct = CommRingState;
    type Part = Constraints;
    type Known = Known;

    fn ext_id() -> Cut {
        super::ring_m::ext_id()
    }

    fn store(s: &EGraphSlot) -> &Store<Self> {
        &s.ring
    }

    fn store_mut(s: &mut EGraphSlot) -> &mut Store<Self> {
        &mut s.ring
    }

    fn structs(s: &State) -> &[CommRingState] {
        s.rings().as_slice()
    }

    fn with_struct(s: State, i: usize, f: impl FnOnce(CommRingState) -> CommRingState) -> State {
        state_modify_ring(s, &Nat::small(i), f)
    }

    fn get(g: &mut GoalM<'_>, i: &Nat) -> Res<CommRingState> {
        ring_state_at(g, i)
    }

    fn fields(st: &CommRingState) -> Vec<&Obj> {
        vec![
            st.queue().obj(),
            st.basis().obj(),
            st.diseqs(),
            st.num_eq0_q().obj(),
        ]
    }

    fn read(st: &CommRingState, known: &mut Known) -> Constraints {
        let mut queue = BTreeMap::new();
        tree::foldl(st.queue().obj(), (), |(), c, _| {
            let c = known.eq_of(LEq::cast_ref(c));
            queue.insert((c.sugar.clone(), c.p.degree(), c.id.clone()), c);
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
            zero: st.num_eq0_q().get().map(|c| known.eq_of(c)),
            zero_is_new: false,
        }
    }

    fn is_behind(c: &Constraints) -> bool {
        c.emptied
            || !c.queued.is_empty()
            || c.basis_is_new
            || c.zero_is_new
            || c.diseqs_filled != Some(c.diseqs.len())
    }

    fn fill(mut st: CommRingState, c: &mut Constraints, known: &mut Known) -> CommRingState {
        if c.emptied || !c.queued.is_empty() {
            let q = match c.emptied {
                true => tree::empty(),
                false => st.queue().obj().clone(),
            };
            st = st.with_queue(Value::from_obj(Obj::boxed(0)));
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
            st = st.with_diseqs(Obj::boxed(0));
            let new = c.diseqs.iter_from(c.diseqs_filled.unwrap_or(0));
            let all = new.fold(old, |all, c| all.push(known.lean_diseq(c)));
            st = st.with_diseqs(all.into_obj());
            c.diseqs_filled = Some(c.diseqs.len());
        }
        if c.zero_is_new {
            let zero = c.zero.as_ref().map(|c| known.lean_eq(c));
            st = st.with_num_eq0_q(LOption::from_option(zero));
            c.zero_is_new = false;
        }
        st
    }

    fn visit_objs<'a>(
        parts: impl Iterator<Item = &'a Constraints>,
        known: &Known,
        f: &mut dyn FnMut(&Obj),
    ) {
        known.objs().for_each(&mut *f);
        // (the equations that were taken out of the queue since, too, and those that only Lean's code still names)
        let mut all: Vec<Cnstr> = known.cnstrs().cloned().collect();
        for c in parts {
            let queued = c.queued.iter().map(|q| match q {
                Queued::In(c) | Queued::Out(c) => c,
            });
            let eqs = c.queue.values().chain(c.basis.iter()).chain(&c.zero);
            all.extend(eqs.chain(queued).cloned().map(Cnstr::Eq));
            all.extend(c.diseqs.iter().cloned().map(Cnstr::Diseq));
        }
        each(all, |c| {
            let Some(g) = c.given() else { return };
            [g.a.as_obj(), g.b.as_obj(), g.ra.obj(), g.rb.obj()]
                .into_iter()
                .chain(g.semiring.iter().flatten().map(|e| e.obj()))
                .for_each(&mut *f);
        });
    }
}

/// `EqCnstr.compare`
fn compare(a: &Obj, b: &Obj) -> Ordering {
    eq_cnstr_compare(LEq::cast_ref(a), LEq::cast_ref(b))
}

/// `f` on the constraints of `m`'s ring.
pub(super) fn read<R>(m: &mut RingM<'_>, f: impl FnOnce(&Constraints) -> R) -> Res<R> {
    let i = m.ctx().ring_id().clone();
    if solver_store::is_there::<Ring>(m.inner_mut(), &i) {
        return solver_store::read::<Ring, R>(m.inner_mut(), &i, f);
    }
    // (`getRing`: a ring's state is empty before its first change)
    let empty = ring_state_at(m.inner_mut(), &i)?;
    Ok(f(&Ring::read(&empty, &mut Known::default())))
}

/// `f` on the constraints of `m`'s ring, which it may change.
pub(super) fn change<R>(m: &mut RingM<'_>, f: impl FnOnce(&mut Constraints) -> R) -> Res<R> {
    let i = m.ctx().ring_id().clone();
    if !solver_store::is_there::<Ring>(m.inner_mut(), &i) {
        // (`modifyRing`: the first change makes it)
        get_comm_ring(m)?;
        modify_with(m.inner_mut(), |s| state_modify_ring(s, &i, |st| st));
    }
    solver_store::change::<Ring, R>(m.inner_mut(), &i, f)
}

/// The constraint that a program's object `c` is.
pub(super) fn of_object(m: &mut RingM<'_>, c: &LEq) -> Eqn {
    solver_store::known::<Ring, _>(m.inner_mut(), |known| known.eq_of(c))
}
