//! Port of `Std/Sat/AIG/CNF.lean` (Copyright (c) 2024 Lean FRO, LLC, Apache 2.0; spec 002 FR29):
//! an AIG over `Nat` atoms turned into a Tseitin CNF from an entry node, node `i` the CNF's
//! variable `i`, atom `a` linked to `a + aig.decls.size` (`Decl.atomToCNF`, Lean v4.35.0), and an
//! if-then-else (or XOR) shape of three gates encoded as one `ite`. The nodes are walked in
//! `toCNF.go`'s order on a stack of their own (an AIG is as deep as the heap holds), the cache's
//! marks and the new clauses kept in Rust and written back as Lean's objects at the end.

use lean_obj::{LArray, LByteArray, Nat, Value};
use lean_types::ByteArray;
use lean_types::lean_std::sat::aig::basic::{AIGApi, DeclView, Entrypoint, EntrypointApi, RefApi};
use lean_types::lean_std::sat::cnf::basic::{CNF, CNFApi, Clause, ClauseApi};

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

/// `Fanin.flip true`.
fn flip(f: u64) -> u64 {
    f ^ 1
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

/// `Decl.atomToCNF output (atom + aig.decls.size)` (Lean v4.35.0):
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

/// `Decl.iteToCNF output cond ifTrue ifFalse cinv tinv finv`.
#[allow(clippy::too_many_arguments)]
fn ite_to_cnf(
    out: &mut Clauses,
    output: usize,
    cond: usize,
    if_true: usize,
    if_false: usize,
    cinv: bool,
    tinv: bool,
    finv: bool,
) {
    out.push(vec![
        (nat(cond), cinv),
        (nat(if_true), tinv),
        (nat(output), true),
    ]);
    out.push(vec![
        (nat(cond), cinv),
        (nat(if_true), !tinv),
        (nat(output), false),
    ]);
    out.push(vec![
        (nat(cond), !cinv),
        (nat(if_false), finv),
        (nat(output), true),
    ]);
    out.push(vec![
        (nat(cond), !cinv),
        (nat(if_false), !finv),
        (nat(output), false),
    ]);
}

/// The two fanins of node `i` if it is a gate.
fn gate_inputs(
    decls: &LArray<lean_types::lean_std::sat::aig::basic::Decl<Nat>>,
    i: usize,
) -> Option<(u64, u64)> {
    match decls.get(i)?.view() {
        DeclView::Gate { l, r } => Some((fanin(l), fanin(r))),
        _ => None,
    }
}

/// `toCNF.detectIte root`: `root = ¬(l0 ∧ l1) ∧ ¬(r0 ∧ r1)` with one of `l0`, `l1` the negation of
/// one of `r0`, `r1`: an if-then-else, as (condition, then, else).
fn detect_ite(
    decls: &LArray<lean_types::lean_std::sat::aig::basic::Decl<Nat>>,
    root: usize,
) -> Option<(u64, u64, u64)> {
    let (l, r) = gate_inputs(decls, root)?;
    if !invert(l) || !invert(r) {
        return None;
    }
    let ((l0, l1), (r0, r1)) = (gate_inputs(decls, gate(l))?, gate_inputs(decls, gate(r))?);
    // `detectIte.go`.
    if l0 == flip(r0) {
        Some((l0, flip(l1), flip(r1)))
    } else if l0 == flip(r1) {
        Some((l0, flip(l1), flip(r0)))
    } else if l1 == flip(r0) {
        Some((l1, flip(l0), flip(r1)))
    } else if l1 == flip(r1) {
        Some((l1, flip(l0), flip(r0)))
    } else {
        None
    }
}

/// A step of [`go`]'s walk.
enum Step {
    /// `go upper`: nothing if marked, else its CNF (after its inputs').
    Visit(usize),
    /// A gate's inputs done: `State.addGate`.
    Gate(usize, u64, u64),
    /// An if-then-else's inputs done: `State.addIte`.
    Ite(usize, u64, u64, u64),
}

/// `toCNF.go aig upper state`: the CNF of node `upper` and of the unmarked nodes below it, each
/// node's inputs first (an if-then-else's condition, then, else; a gate's left, right).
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
                    DeclView::Gate { l, r } => match detect_ite(decls, u) {
                        Some((c, t, f)) => {
                            stack.push(Step::Ite(u, c, t, f));
                            stack.push(Step::Visit(gate(f)));
                            stack.push(Step::Visit(gate(t)));
                            stack.push(Step::Visit(gate(c)));
                        }
                        None => {
                            let (l, r) = (fanin(l), fanin(r));
                            stack.push(Step::Gate(u, l, r));
                            stack.push(Step::Visit(gate(r)));
                            stack.push(Step::Visit(gate(l)));
                        }
                    },
                    DeclView::_Phantom(never, _) => match never {},
                }
            }
            Step::Gate(u, l, r) => {
                gate_to_cnf(out, u, gate(l), gate(r), invert(l), invert(r));
                marks[u] = true;
            }
            Step::Ite(u, c, t, f) => {
                ite_to_cnf(
                    out,
                    u,
                    gate(c),
                    gate(t),
                    gate(f),
                    invert(c),
                    invert(t),
                    invert(f),
                );
                marks[u] = true;
            }
        }
    }
}

/// A clause of [`Clauses`] as `CNF.Clause Nat`: `Clause.empty`, then `add` of each literal.
fn clause(lits: &[(Nat, bool)]) -> Clause<Nat> {
    let atoms: Vec<Nat> = lits.iter().map(|(v, _)| v.clone()).collect();
    let pols: Vec<u8> = lits.iter().map(|&(_, p)| u8::from(p)).collect();
    Clause::mk(
        LArray::from_vec(atoms),
        ByteArray::from_obj(LByteArray::from_slice(&pols).into_obj()),
    )
}

/// `clauses` with [`Clauses`] pushed (`cnf ++ newCnf` for each node, in order).
fn push_clauses(clauses: LArray<Clause<Nat>>, new: &Clauses) -> LArray<Clause<Nat>> {
    new.iter().fold(clauses, |acc, c| acc.push(clause(c)))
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
    CNF::mk(push_clauses(LArray::new(), &new))
}
