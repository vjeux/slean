//! Std/Sat/AIG/CNF.lean (v4.35.0; Copyright (c) 2024 Lean FRO, LLC, Apache 2.0; spec 002 FR29, spec
//! 028): an AIG over `Nat` atoms turned into a Tseitin CNF from an entry node, by slean-sat's
//! [`Nodes`], as Lean's objects. Node `i` is the CNF's variable `i`, and atom `a` is linked to
//! `a + aig.decls.size` (`State.addAtom`).

use super::cached::{Decls, of_ref};
use lean_obj::{LArray, LByteArray, Nat, Value};
use lean_types::ByteArray;
use lean_types::lean_std::sat::aig::basic::{AIGApi, DeclView, Entrypoint, EntrypointApi};
use lean_types::lean_std::sat::cnf::basic::{CNF, CNFApi, Clause, ClauseApi};
use slean_sat::aig::Nodes;

/// `toCNF entry`: the CNF of the nodes below `entry`'s, and the unit clause asserting it.
#[lean_obj::lean_export("Std.Sat.AIG.toCNF")]
pub fn to_cnf(entry: Entrypoint<Nat>) -> CNF<Nat> {
    let decls = entry.aig().decls();
    let size = decls.len() as u64;
    let variable = |v: u64| match v.checked_sub(size).and_then(|i| decls.get(i as usize)) {
        None => Nat::from_u64(v),
        // (an atom's number is its node's)
        Some(decl) => match decl.view() {
            DeclView::Atom { idx } => idx.add(&Nat::from_u64(size)),
            _ => unreachable!("an atom's node"),
        },
    };
    let mut clauses = Vec::new();
    Decls(lean_obj::retype_ref(decls)).to_cnf(of_ref(entry.r#ref()), |lits| {
        // `Clause.empty`, then `add` of each literal
        let variables = lits.iter().map(|&(v, _)| variable(v)).collect();
        let polarities: Vec<u8> = lits.iter().map(|&(_, p)| u8::from(p)).collect();
        clauses.push(Clause::mk(
            LArray::from_vec(variables),
            ByteArray::from_obj(LByteArray::from_slice(&polarities).into_obj()),
        ));
    });
    CNF::mk(LArray::from_vec(clauses))
}
