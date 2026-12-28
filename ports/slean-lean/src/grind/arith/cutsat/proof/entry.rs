//! `EqCnstr.toExprProof` by its symbol, for a program with a `ProofM` of its own: the state is read, and what's new is written to it, in the
//! order that it was made in.

use super::*;
use lean_types::Boxed;
use lean_types::init::grind::ring::comm_solver::Poly as LRingPoly;
use lean_types::lean::meta::tactic::grind::arith::cutsat::proof::{ContextApi, State, StateApi};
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

/// What the map `m` of Lean's has.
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
    let decls = |[vars, polys, exprs]: [&Obj; 3]| Decls {
        vars: read(vars),
        polys: read(polys),
        exprs: read(exprs),
    };
    let had = [
        st.var_decls().as_obj(),
        st.poly_decls().as_obj(),
        st.expr_decls().as_obj(),
    ];
    let had_before = [
        st.var_decls_prime().as_obj(),
        st.poly_decls_prime().as_obj(),
        st.expr_decls_prime().as_obj(),
    ];
    // (there a constraint goes by its object's address, which Lean's own code asks for, too)
    let cache = known(g, |known| {
        st.cache().fold(FxHashMap::default(), |mut all, at, h| {
            if let Some(c) = known.cnstr_by_address((at.get() << 2) as usize) {
                all.insert(c.at(), h.clone());
            }
            all
        })
    });
    let mut p = PM {
        g,
        ctx: ctx.ctx().clone(),
        before: ctx.ctx_prime().clone(),
        unordered: ctx.unordered(),
        ring_ctx: ctx.ring_ctx().clone(),
        cache,
        decls: decls(had),
        decls_before: decls(had_before),
        ring_polys: read(st.ring_poly_decls().as_obj()),
        ring_exprs: read(st.ring_expr_decls().as_obj()),
    };
    let h = eq_proof(&mut p, &c);
    let (decls, before, cache) = (p.decls, p.decls_before, p.cache);
    let (ring_polys, ring_exprs) = (p.ring_polys, p.ring_exprs);
    // (in Lean the constraints have these polynomials)
    let _off = OffTheCount::from_here();
    let cache = known(g, |known| {
        cache.into_iter().fold(st.cache().clone(), |m, (at, h)| {
            m.insert_if_new(Boxed::new(known.object_at(at).addr() as u64 >> 2), h)
        })
    });
    let st = State::mk(
        cache,
        HashMap::from_obj(write(had[0], &decls.vars)),
        HashMap::from_obj(write(had[1], &decls.polys)),
        HashMap::from_obj(write(had[2], &decls.exprs)),
        HashMap::from_obj(write(had_before[0], &before.vars)),
        HashMap::from_obj(write(had_before[1], &before.polys)),
        HashMap::from_obj(write(had_before[2], &before.exprs)),
        HashMap::from_obj(write(st.ring_poly_decls().as_obj(), &ring_polys)),
        HashMap::from_obj(write(st.ring_expr_decls().as_obj(), &ring_exprs)),
    );
    m.inner_mut().state().set(st);
    h
}
