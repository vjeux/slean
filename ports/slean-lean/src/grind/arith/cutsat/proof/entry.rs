//! `EqCnstr.toExprProof` by its symbol, for a program with a `ProofM` of its own: the state is read, and what's new is written to it, in the
//! order that it was made in.

use super::*;
use lean_types::Boxed;
use lean_types::init::grind::ring::comm_solver::Poly as LRingPoly;
use lean_types::lean::meta::tactic::grind::arith::cutsat::proof::{
    CachedProof, CachedProofApi, ContextApi, CtxKey as LCtxKey, CtxKeyApi, EpochDecls,
    EpochDeclsApi, HoistedFact, HoistedFactApi, State, StateApi,
};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use slean_init::tactics::init::grind::ring::comm_solver::{lean_poly as lean_ring_poly, terms_of};
use slean_rt::containers::HashMapExt as _;
use slean_rt::containers::hash_map::raw;
use slean_rt::containers::key::KeyOps;
use std::marker::PhantomData;

/// What a declaration stands for, and the object that Lean's map has as its key.
trait Declared: Key {
    fn of(o: &Obj) -> Self;
    fn lean(&self) -> Obj;
}

impl Declared for Natural {
    fn of(o: &Obj) -> Self {
        Nat::cast_ref(o).into()
    }
    fn lean(&self) -> Obj {
        Nat::from(self).into_obj()
    }
}

impl Declared for RingPoly {
    fn of(o: &Obj) -> Self {
        terms_of(LRingPoly::cast_ref(o))
    }
    fn lean(&self) -> Obj {
        lean_ring_poly(self).into_obj()
    }
}

impl Declared for Poly {
    fn of(o: &Obj) -> Self {
        block(LPoly::cast_ref(o))
    }
    fn lean(&self) -> Obj {
        lean_poly(self).into_obj()
    }
}

macro_rules! declared_objects {
    ($($of:ident: $lean:ty;)*) => {$(
        impl Declared for $of {
            fn of(o: &Obj) -> Self {
                $of(<$lean>::cast_ref(o).clone())
            }
            fn lean(&self) -> Obj {
                self.0.as_obj().clone()
            }
        }
    )*};
}
declared_objects! {
    Term: LinExpr;
    RingTerm: RingExpr;
}

/// The keys of a map of Lean's by what they are here.
struct Keys<K>(PhantomData<K>);

impl<K: Declared> KeyOps for Keys<K> {
    fn hash(&self, k: &Obj) -> u64 {
        K::of(k).hash()
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        K::of(a) == K::of(b)
    }
}

impl Declared for CtxKey {
    fn of(o: &Obj) -> Self {
        let key = LCtxKey::cast_ref(o);
        let (depth, epoch) = (key.depth().into(), key.epoch().into());
        CtxKey { depth, epoch }
    }
    fn lean(&self) -> Obj {
        LCtxKey::mk((&self.depth).into(), (&self.epoch).into()).into_obj()
    }
}

/// What the map `m` of Lean's has. (A `CtxVar` is its one field.)
fn read<K: Declared>(m: &Obj) -> Map<K, Expr> {
    raw::fold(m, Map::default(), |mut all, k, x| {
        all.insert(K::of(k), Expr::cast_ref(x).clone());
        all
    })
}

/// `m` with what's new in `all`, which [`read`] made of it.
fn write<K: Declared>(m: &Obj, all: &Map<K, Expr>) -> Obj {
    let keys = Keys::<K>(PhantomData);
    let had = raw::fold(m, 0, |n, _, _| n + 1);
    all.since(had).fold(m.clone(), |m, (k, x)| {
        raw::insert(&keys, m, k.lean(), x.as_obj().clone(), true)
    })
}

/// `EqCnstr.toExprProof c'` (`lean_cutsat_eq_cnstr_to_proof`, private `toExprProofImpl`).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof.0.Lean.Meta.Grind.Arith.Cutsat.EqCnstr.toExprProofImpl", symbol = "lean_cutsat_eq_cnstr_to_proof", monad = CutsatProofM, owned_slots = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], boxed)]
pub fn eq_to_expr_proof(m: &mut CutsatProofM<'_>, c: EqCnstr) -> Res<Expr> {
    let ctx = m.ctx().clone();
    let st = m.inner().with_state(|s| s.clone());
    let g = m.inner_mut().inner_mut();
    let c = known(g, |known| known.eq_of(&c));
    let decls = |ds: &EpochDecls| Decls {
        vars: read(ds.var_decls().as_obj()),
        polys: read(ds.poly_decls().as_obj()),
        exprs: read(ds.expr_decls().as_obj()),
    };
    // (there a constraint goes by its object's address, which Lean's own code asks for, too)
    let cache = known(g, |known| {
        st.cache().fold(FxHashMap::default(), |mut all, at, h| {
            if let Some(c) = known.cnstr_by_address((at.get() << 2) as usize) {
                all.insert(c.at(), (h.depth().clone(), h.proof().clone()));
            }
            all
        })
    });
    let fact = |f: &HoistedFact| Fact {
        depth: f.depth().clone(),
        idx: f.idx().clone(),
        proof: f.proof().clone(),
    };
    let had = st.facts().len();
    let state = Made {
        cache,
        decls: st.decls().iter().map(decls).collect(),
        ring_polys: read(st.ring_poly_decls().as_obj()),
        ring_exprs: read(st.ring_expr_decls().as_obj()),
        ctxs: read(st.ctxs().as_obj()),
        ring_ctxs: read(st.ring_ctxs().as_obj()),
        facts: st.facts().iter().map(fact).collect(),
    };
    let here = At {
        epoch: ctx.epoch().clone(),
        depth: ctx.depth().clone(),
        under_decision: ctx.under_dec_var(),
    };
    let mut p = PM { g, here, state };
    let h = eq_proof(&mut p, &c);
    let made = p.state;
    // (in Lean the constraints have these polynomials)
    let _off = OffTheCount::from_here();
    let cache = known(g, |known| {
        let cache = st.cache().clone();
        made.cache.into_iter().fold(cache, |m, (at, (depth, h))| {
            let at = Boxed::new(known.object_at(at).addr() as u64 >> 2);
            m.insert(at, CachedProof::mk(depth, h))
        })
    });
    let decls = st.decls().iter().zip(&made.decls).map(|(ds, all)| {
        EpochDecls::mk(
            HashMap::from_obj(write(ds.var_decls().as_obj(), &all.vars)),
            HashMap::from_obj(write(ds.poly_decls().as_obj(), &all.polys)),
            HashMap::from_obj(write(ds.expr_decls().as_obj(), &all.exprs)),
        )
    });
    let decls = decls.collect();
    let ring_polys = HashMap::from_obj(write(st.ring_poly_decls().as_obj(), &made.ring_polys));
    let ring_exprs = HashMap::from_obj(write(st.ring_expr_decls().as_obj(), &made.ring_exprs));
    let ctxs = HashMap::from_obj(write(st.ctxs().as_obj(), &made.ctxs));
    let ring_ctxs = HashMap::from_obj(write(st.ring_ctxs().as_obj(), &made.ring_ctxs));
    let new = made.facts.into_iter().skip(had);
    let new = new.map(|f| HoistedFact::mk(f.depth, f.idx, f.proof));
    let facts = new.fold(st.facts().clone(), |all, f| all.push(f));
    let st = State::mk(cache, decls, ring_polys, ring_exprs, ctxs, ring_ctxs, facts);
    m.inner_mut().state().set(st);
    h
}

/// `instInhabitedEpochDecls` (private; its `.default` is the derived instantiation's): no
/// declaration at any epoch.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof.0.Lean.Meta.Grind.Arith.Cutsat.instInhabitedEpochDecls",
    module = "Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof"
)]
pub fn inst_inhabited_epoch_decls() -> EpochDecls {
    <EpochDecls as lean_types::derive::Inhabited>::default_value()
}
