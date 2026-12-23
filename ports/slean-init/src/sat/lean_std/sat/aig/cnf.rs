//! Std/Sat/AIG/CNF.lean (Copyright (c) 2024 Lean FRO, LLC, Apache 2.0; spec 002 FR29, spec 028):
//! an AIG turned into a Tseitin CNF from an entry node, by slean-sat's [`Nodes`], as Lean's objects:
//! the cache's marks and the new clauses are kept in Rust and written back at the end.

use super::cached::{Decls, of_ref};
use lean_obj::{LArray, LByteArray, Nat, Obj, Value};
use lean_types::init::prelude::Hashable;
use lean_types::lean_std::sat::aig::basic::{AIG, AIGApi, Entrypoint, EntrypointApi};
use lean_types::lean_std::sat::aig::cnf::{Cache, CacheApi, State, StateApi};
use lean_types::lean_std::sat::cnf::basic::{CNF, CNFApi, Clause, ClauseApi};
use lean_types::{Boxed, BoxedApi, ByteArray};
use slean_sat::aig::Nodes;

/// A clause of slean-sat's as `CNF.Clause Nat`: `Clause.empty`, then `add` of each literal.
fn clause(lits: &[(u64, bool)]) -> Clause<Nat> {
    let atoms: Vec<Nat> = lits.iter().map(|&(v, _)| Nat::from_u64(v)).collect();
    let pols: Vec<u8> = lits.iter().map(|&(_, p)| u8::from(p)).collect();
    Clause::mk(
        LArray::from_vec(atoms),
        ByteArray::from_obj(LByteArray::from_slice(&pols).into_obj()),
    )
}

fn marks_of(aig: &AIG<Obj>, marks: &[bool]) -> Cache<Obj> {
    debug_assert_eq!(aig.decls().len(), marks.len());
    Cache::mk(LArray::from_vec(
        marks.iter().map(|&b| Boxed::new(b)).collect(),
    ))
}

/// `toCNF.State.empty aig`: no clauses, no node marked.
#[lean_obj::lean_export("Std.Sat.AIG.toCNF.State.empty", erased = [0], boxed, red_arg(x3 borrowed), red_arg_boxed)]
pub fn empty(_inst1: &Hashable<Obj>, _inst2: &Obj, aig: &AIG<Obj>) -> State<Obj> {
    let marks = vec![false; aig.decls().len()];
    State::mk(CNF::mk(LArray::new()), marks_of(aig, &marks))
}

/// `toCNF' entry state`: `state` extended with the CNF of the nodes below `entry`'s.
#[lean_obj::lean_export("Std.Sat.AIG.toCNF'", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed, x3, x4), red_arg_boxed)]
pub fn to_cnf_prime(
    _inst1: &Hashable<Obj>,
    _inst2: &Obj,
    entry: Entrypoint<Obj>,
    state: State<Obj>,
) -> State<Obj> {
    let aig = entry.aig();
    let mut marks: Vec<bool> = state.cache().marks().iter().map(|b| b.get()).collect();
    let mut new = Vec::new();
    let root = of_ref(entry.r#ref()).gate();
    Decls(aig.decls()).cnf_below(root, &mut marks, &mut |c| new.push(clause(c)));
    // `cnf ++ newCnf` for each node, in order
    let clauses = state.cnf().clauses().clone();
    let clauses = new.into_iter().fold(clauses, |cs, c| cs.push(c));
    State::mk(CNF::mk(clauses), marks_of(aig, &marks))
}

/// `toCNF entry`: the CNF of the nodes below `entry`'s, and the unit clause asserting it.
#[lean_obj::lean_export("Std.Sat.AIG.toCNF", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed, x3), red_arg_boxed)]
pub fn to_cnf(_inst1: &Hashable<Obj>, _inst2: &Obj, entry: Entrypoint<Obj>) -> CNF<Nat> {
    let mut clauses = Vec::new();
    Decls(entry.aig().decls()).to_cnf(of_ref(entry.r#ref()), |c| clauses.push(clause(c)));
    CNF::mk(LArray::from_vec(clauses))
}

/// `toCNF.Cache.cast cache hprefix` (Std/Sat/AIG/CNF.lean): the marks of the smaller AIG's nodes,
/// then `false` for each node of `aig2` beyond them (a cache is its marks; an AIG's first field is
/// its declarations).
pub fn cache_cast(aig2: &Obj, cache: Obj) -> Obj {
    let n = LArray::<Obj>::cast_ref(aig2.ctor().expect("an AIG").field(0)).len();
    let mut marks = LArray::<Obj>::from_obj(cache);
    while marks.len() < n {
        marks = marks.push(Obj::boxed(0));
    }
    marks.into_obj()
}

/// `toCNF.State.cast state hprefix`: the clauses so far, the cache cast to `aig2`.
pub fn state_cast(aig2: &Obj, state: Obj) -> Obj {
    let c = state.ctor().expect("a toCNF.State");
    let (cnf, cache) = (c.field(0).clone(), c.field(1).clone());
    Obj::new_ctor(0, [cnf, cache_cast(aig2, cache)], 0).finish()
}
