//! Port of `Std/Sat/AIG/CNF.lean` (v4.34.1; Copyright (c) 2024 Lean FRO, LLC, Apache 2.0; spec 002
//! FR29): an AIG over `Nat` atoms turned into a Tseitin CNF from an entry node, node `i` the CNF's
//! variable `i` and atom `a` linked to `a + aig.decls.size` (`State.addAtom`). The nodes are
//! walked in `toCNF.go`'s order on a stack of their own (an AIG is as deep as the heap holds), the
//! cache's marks and the new clauses kept in Rust and written back as Lean's objects at the end: a
//! `CNF.Clause Nat` is the list of its `(variable, polarity)` literals.

use lean_obj::{LArray, Nat, Obj};
use lean_types::lean_std::sat::aig::basic::{AIGApi, DeclView, Entrypoint, EntrypointApi, RefApi};
use lean_types::lean_std::sat::cnf::basic::{CNF, CNFApi};
use lean_types::{Boxed, BoxedApi, List, ListApi, Prod, ProdApi};

/// A `Fanin`'s packed value: the node's index twice, plus one when inverted.
fn fanin(f: &lean_types::lean_std::sat::aig::basic::Fanin) -> u64 {
    // A reference into an AIG (Lean's proof `hgate`) indexes an array: its value fits.
    f.view().to_u64().expect("an AIG fanin is an array index")
}

/// `Fanin.gate`.
fn gate(f: u64) -> usize {
    (f >> 1) as usize
}

/// `Fanin.invert`.
fn invert(f: u64) -> bool {
    f & 1 != 0
}

/// The clauses `toCNF` adds, as (variable, polarity) lists.
type Clauses = Vec<Vec<(Nat, bool)>>;

fn nat(u: usize) -> Nat {
    Nat::from_u64(u as u64)
}

/// `Decl.falseToCNF output`.
fn false_to_cnf(out: &mut Clauses, output: usize) {
    out.push(vec![(nat(output), false)]);
}

/// `Decl.atomToCNF output (atom + aig.decls.size)`:
/// `(output ∨ ¬var) ∧ (¬output ∨ var)`.
fn atom_to_cnf(out: &mut Clauses, output: usize, atom: &Nat, num_decls: usize) {
    let var = atom.add(&nat(num_decls));
    out.push(vec![(nat(output), true), (var.clone(), false)]);
    out.push(vec![(nat(output), false), (var, true)]);
}

/// `Decl.gateToCNF output lhs rhs linv rinv`: `output ↔ (lhs ⊕ linv) ∧ (rhs ⊕ rinv)`.
fn gate_to_cnf(out: &mut Clauses, output: usize, lhs: usize, rhs: usize, linv: bool, rinv: bool) {
    out.push(vec![(nat(output), false), (nat(lhs), !linv)]);
    out.push(vec![(nat(output), false), (nat(rhs), !rinv)]);
    out.push(vec![
        (nat(output), true),
        (nat(lhs), linv),
        (nat(rhs), rinv),
    ]);
}

/// A step of [`go`]'s walk.
enum Step {
    /// `go upper`: nothing if marked, else its CNF (after its inputs').
    Visit(usize),
    /// A gate's inputs done: `State.addGate`.
    Gate(usize, u64, u64),
}

/// `toCNF.go aig upper state`: the CNF of node `upper` and of the unmarked nodes below it, each
/// gate's inputs first (left, then right).
fn go(
    decls: &LArray<lean_types::lean_std::sat::aig::basic::Decl<Nat>>,
    upper: usize,
    marks: &mut [bool],
    out: &mut Clauses,
) {
    let num_decls = decls.len();
    let mut stack = vec![Step::Visit(upper)];
    while let Some(step) = stack.pop() {
        match step {
            Step::Visit(u) => {
                if marks[u] {
                    continue;
                }
                let decl = decls.get(u).expect("an AIG node index is in the AIG");
                match decl.view() {
                    DeclView::False => {
                        false_to_cnf(out, u);
                        marks[u] = true;
                    }
                    DeclView::Atom { idx: a } => {
                        atom_to_cnf(out, u, a, num_decls);
                        marks[u] = true;
                    }
                    DeclView::Gate { l, r } => {
                        let (l, r) = (fanin(l), fanin(r));
                        stack.push(Step::Gate(u, l, r));
                        stack.push(Step::Visit(gate(r)));
                        stack.push(Step::Visit(gate(l)));
                    }
                    DeclView::_Phantom(never, _) => match never {},
                }
            }
            Step::Gate(u, l, r) => {
                gate_to_cnf(out, u, gate(l), gate(r), invert(l), invert(r));
                marks[u] = true;
            }
        }
    }
}

/// A clause of [`Clauses`] as `CNF.Clause Nat`, the list of its literals.
fn clause(lits: &[(Nat, bool)]) -> Obj {
    List::from_vec(
        lits.iter()
            .map(|(v, p)| Prod::new(v.clone(), Boxed::new(*p)))
            .collect(),
    )
    .into_obj()
}

/// `toCNF entry`: the CNF of the nodes below `entry`'s, and the unit clause asserting it.
#[lean_obj::lean_export("Std.Sat.AIG.toCNF")]
pub fn to_cnf(entry: Entrypoint<Nat>) -> CNF<Nat> {
    let aig = entry.aig();
    let decls = aig.decls();
    let mut marks = vec![false; decls.len()];
    let mut new = Clauses::new();
    let r = entry.r#ref();
    let root = r
        .gate()
        .to_u64()
        .expect("an AIG reference is an array index") as usize;
    go(decls, root, &mut marks, &mut new);
    new.push(vec![(nat(root), !r.invert())]);
    CNF::mk(LArray::from_vec(new.iter().map(|c| clause(c)).collect()))
}
