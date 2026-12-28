//! The constraints of `grind`'s AC solver in the engine's form (spec 027 FR81): the queue, the basis and the disequalities of each operator
//! stand in the goal's own store ([`crate::grind::solver_store`]). All else that the solver's state has (Lean v4.36.0's `AC.State`,
//! `src/Lean/Meta/Tactic/Grind/AC/Types.lean`), terms, variables and counts, is in Lean's fields alone.

use crate::data::panic::persistent_expr;
use crate::grind::completion::{Completion, Waits};
use crate::grind::egraph_store::EGraphSlot;
use crate::grind::handles::Res;
use crate::grind::known::{self, Forms, kinds};
use crate::grind::solver_store::{self, Solver, Store};
use lean_obj::{Nat, Obj, Value};
use lean_types::init::grind::ac::Expr as AcExpr;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::ac::types::{
    DiseqCnstr as LDiseq, DiseqCnstrApi, DiseqCnstrProof, DiseqCnstrProofApi, DiseqCnstrProofView,
    EqCnstr as LEq, EqCnstrApi, EqCnstrProof, EqCnstrProofApi, EqCnstrProofView, State, Struct,
};
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use slean_base::ac::Seq;
use slean_base::number::{Cut, Natural};
use slean_base::sync::Arc;
use slean_init::tactics::init::grind::ac::{block as seq_of, count, lean_seq};
use slean_meta_arena::grind::ac::cnstr::{
    AnyCnstr, At, DiseqCnstr, DiseqRef, EqCnstr, EqRef, EqWhy, Why,
};
use slean_meta_arena::grind::named::each;
use slean_meta_arena::grind::shared::shared;
use std::cmp::Ordering;

/// `a b ea eb` of `core`: two terms, and what the operator is applied to in each.
pub(crate) struct Given {
    pub(crate) a: Expr,
    pub(crate) b: Expr,
    pub(crate) ea: AcExpr,
    pub(crate) eb: AcExpr,
}

pub(crate) type Eqn = EqRef<Given>;
pub(crate) type Diseqn = DiseqRef<Given>;
type Cnstr = AnyCnstr<Given>;

/// One operator's constraints.
pub(crate) type Constraints = Completion<Eqn, Diseqn>;

impl Waits for Eqn {
    /// By how long the left side is, then by the number.
    type Place = (usize, Natural);

    fn place(&self) -> Self::Place {
        (self.lhs.length(), self.id.clone())
    }
}

/// A constraint of either kind, as Lean has it.
#[derive(Clone)]
pub(crate) enum Lean {
    Eq(LEq),
    Diseq(LDiseq),
}

/// Which object each constraint is that Lean's code has met.
type Known = known::Known<Ac>;

impl Forms for Ac {
    type Cnstr = Cnstr;
    type Lean = Lean;

    fn obj(of: &Lean) -> &Obj {
        match of {
            Lean::Eq(c) => c.obj(),
            Lean::Diseq(c) => c.obj(),
        }
    }

    fn named(of: &Lean) -> Vec<Lean> {
        use {DiseqCnstrProofView as D, EqCnstrProofView as E};
        let eq = |c: &LEq| Lean::Eq(c.clone());
        let diseq = |c: &LDiseq| Lean::Diseq(c.clone());
        match of {
            Lean::Eq(o) => match o.h().view() {
                E::Core { .. } | E::Refl { .. } => vec![],
                E::EraseDup { c }
                | E::Erase0 { c }
                | E::Swap { c }
                | E::EraseDupRhs { c }
                | E::Erase0Rhs { c }
                | E::SuperposeAcIdempotent { c1: c, .. }
                | E::SuperposeHeadIdempotent { c1: c, .. }
                | E::SuperposeTailIdempotent { c1: c, .. } => vec![eq(c)],
                E::SimpExact { c1, c2, .. }
                | E::SimpAc { c1, c2, .. }
                | E::SimpSuffix { c1, c2, .. }
                | E::SimpPrefix { c1, c2, .. }
                | E::SimpMiddle { c1, c2, .. }
                | E::SuperposeAc { c1, c2, .. }
                | E::Superpose { c1, c2, .. } => vec![eq(c1), eq(c2)],
            },
            Lean::Diseq(o) => match o.h().view() {
                D::Core { .. } => vec![],
                D::EraseDup { c } | D::Erase0 { c } => vec![diseq(c)],
                D::SimpExact { c1, c2, .. }
                | D::SimpAc { c1, c2, .. }
                | D::SimpSuffix { c1, c2, .. }
                | D::SimpPrefix { c1, c2, .. }
                | D::SimpMiddle { c1, c2, .. } => vec![eq(c1), diseq(c2)],
            },
        }
    }

    fn made_of(known: &Known, of: &Lean) -> Cnstr {
        match of {
            Lean::Eq(o) => {
                let (lhs, rhs) = (seq_of(o.lhs()), seq_of(o.rhs()));
                let (why, id) = (known.eq_why(o), Natural::from(o.id()));
                Cnstr::Eq(shared(EqCnstr { lhs, rhs, why, id }))
            }
            Lean::Diseq(o) => {
                let (lhs, rhs) = (seq_of(o.lhs()), seq_of(o.rhs()));
                let why = known.diseq_why(o);
                Cnstr::Diseq(shared(DiseqCnstr { lhs, rhs, why }))
            }
        }
    }

    fn object_of(known: &Known, of: &Cnstr) -> Obj {
        match of {
            Cnstr::Eq(c) => {
                let (lhs, rhs) = (lean_seq(&c.lhs), lean_seq(&c.rhs));
                LEq::mk(lhs, rhs, known.eq_proof(&c.why), Nat::from(&c.id)).into_obj()
            }
            Cnstr::Diseq(c) => {
                let (lhs, rhs) = (lean_seq(&c.lhs), lean_seq(&c.rhs));
                LDiseq::mk(lhs, rhs, known.diseq_proof(&c.why)).into_obj()
            }
        }
    }
}

kinds! {
    Eq: LEq, Eqn, eq_at eq_obj, eq_of lean_eq;
    Diseq: LDiseq, Diseqn, diseq_at diseq_obj, diseq_of lean_diseq;
}

impl Known {
    fn eq_proof(&self, why: &EqWhy<Given>) -> EqCnstrProof {
        type P = EqCnstrProof;
        let c = |c: &Eqn| self.eq_obj(c);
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
        let c = |c: &Eqn| self.eq_obj(c);
        let d = |c: &Diseqn| self.diseq_obj(c);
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

    fn eq_why(&self, o: &LEq) -> EqWhy<Given> {
        use EqCnstrProofView as V;
        let c = |c: &LEq| self.eq_at(c);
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

    fn diseq_why(&self, o: &LDiseq) -> Why<Given, DiseqCnstr<Given>> {
        use DiseqCnstrProofView as V;
        let d = |c: &LDiseq| self.diseq_at(c);
        let s = seq_of;
        let (lhs, at, by, of) = match o.h().view() {
            V::Core { a, b, ea, eb } => {
                let (a, b, ea, eb) = (a.clone(), b.clone(), ea.clone(), eb.clone());
                return Why::Given(Given { a, b, ea, eb });
            }
            V::EraseDup { c } => return Why::EraseDup(d(c)),
            V::Erase0 { c } => return Why::Erase0(d(c)),
            V::SimpExact { lhs, c1, c2 } => (lhs, At::Exact, c1, c2),
            V::SimpAc { lhs, s: r, c1, c2 } => (lhs, At::Ac(s(r)), c1, c2),
            V::SimpSuffix { lhs, s: r, c1, c2 } => (lhs, At::Suffix(s(r)), c1, c2),
            V::SimpPrefix { lhs, s: r, c1, c2 } => (lhs, At::Prefix(s(r)), c1, c2),
            V::SimpMiddle {
                lhs,
                s1,
                s2,
                c1,
                c2,
            } => (lhs, At::Middle(s(s1), s(s2)), c1, c2),
        };
        let (by, of) = (self.eq_at(by), d(of));
        Why::Simp { lhs, at, by, of }
    }
}

/// The solver.
pub(crate) struct Ac;

impl Solver for Ac {
    type State = State;
    type Struct = Struct;
    type Part = Constraints;
    type Known = Known;

    fn ext_id() -> Cut {
        super::util::ext_id()
    }

    fn store(s: &EGraphSlot) -> &Store<Self> {
        &s.ac
    }

    fn store_mut(s: &mut EGraphSlot) -> &mut Store<Self> {
        &mut s.ac
    }

    fn structs(s: &State) -> &[Struct] {
        s.structs().as_slice()
    }

    fn with_struct(s: State, i: usize, f: impl FnOnce(Struct) -> Struct) -> State {
        super::util::state_modify_struct(s, i.into(), f)
    }

    fn get(g: &mut GoalM<'_>, i: &Nat) -> Res<Struct> {
        solver_store::struct_at::<Ac>(g, i)
    }

    fn fields(st: &Struct) -> Vec<&Obj> {
        vec![st.queue().obj(), st.basis().obj(), st.diseqs()]
    }

    fn read(st: &Struct, known: &mut Known) -> Constraints {
        let fields = (st.queue().obj(), st.basis(), st.diseqs());
        Completion::read(fields, known, Known::eq_of, Known::diseq_of)
    }

    fn is_behind(c: &Constraints) -> bool {
        c.is_behind()
    }

    fn fill(st: Struct, c: &mut Constraints, known: &mut Known) -> Struct {
        let fields = [st.queue().obj(), st.basis().obj(), st.diseqs()].map(Obj::clone);
        // (the structure's own references go first: then they change in place)
        let none = || Obj::boxed(0);
        let st = st.with_queue(Value::from_obj(none())).with_diseqs(none());
        let (eq, diseq) = (Known::lean_eq, Known::lean_diseq);
        let [queue, basis, diseqs] = c.fill(fields, known, &compare, eq, diseq);
        let st = st.with_queue(Value::from_obj(queue)).with_diseqs(diseqs);
        st.with_basis(Value::from_obj(basis))
    }

    fn visit_objs<'a>(
        parts: impl Iterator<Item = &'a Constraints>,
        known: &Known,
        f: &mut dyn FnMut(&Obj),
    ) {
        known.objs().for_each(&mut *f);
        // (those that only Lean's code still names, too)
        let mut all: Vec<Cnstr> = known.cnstrs().cloned().collect();
        for c in parts {
            all.extend(c.eqs().cloned().map(Cnstr::Eq));
            all.extend(c.diseqs().iter().cloned().map(Cnstr::Diseq));
        }
        each(all, |c| {
            let Some(g) = c.given() else { return };
            [g.a.as_obj(), g.b.as_obj(), g.ea.obj(), g.eb.obj()]
                .into_iter()
                .for_each(&mut *f);
        });
    }
}

/// `EqCnstr.compare`
fn compare(a: &Obj, b: &Obj) -> Ordering {
    let (a, b) = (LEq::cast_ref(a), LEq::cast_ref(b));
    let by_length = count(a.lhs()).cmp(&count(b.lhs()));
    by_length.then_with(|| a.id().cmp(b.id()))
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
