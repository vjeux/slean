//! Std/Sat/AIG/CNF.lean (Copyright (c) 2024 Lean FRO, LLC, Apache 2.0; spec 002 FR29, spec 028):
//! an AIG turned into a Tseitin CNF from an entry node, node `i` the CNF's variable `i`, an
//! if-then-else (or XOR) shape of three gates encoded as one `ite`. The nodes are walked in
//! `toCNF'.go`'s order on a stack of their own (an AIG is as deep as the heap holds), the cache's
//! marks and the new clauses kept in Rust and written back as Lean's objects at the end.

use lean_obj::{LArray, LByteArray, Nat, Obj, Value};
use lean_types::init::prelude::Hashable;
use lean_types::lean_std::sat::aig::basic::{
    AIG, AIGApi, DeclView, Entrypoint, EntrypointApi, RefApi,
};
use lean_types::lean_std::sat::aig::cnf::{Cache, CacheApi, State, StateApi};
use lean_types::lean_std::sat::cnf::basic::{CNF, CNFApi, Clause, ClauseApi};
use lean_types::{Boxed, BoxedApi, ByteArray};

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
type Clauses = Vec<Vec<(usize, bool)>>;

/// `Decl.falseToCNF output`.
fn false_to_cnf(out: &mut Clauses, output: usize) {
    out.push(vec![(output, false)]);
}

/// `Decl.gateToCNF output lhs rhs linv rinv`: `output ↔ (lhs ⊕ linv) ∧ (rhs ⊕ rinv)`.
fn gate_to_cnf(out: &mut Clauses, output: usize, lhs: usize, rhs: usize, linv: bool, rinv: bool) {
    out.push(vec![(output, false), (lhs, !linv)]);
    out.push(vec![(output, false), (rhs, !rinv)]);
    out.push(vec![(output, true), (lhs, linv), (rhs, rinv)]);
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
    out.push(vec![(cond, cinv), (if_true, tinv), (output, true)]);
    out.push(vec![(cond, cinv), (if_true, !tinv), (output, false)]);
    out.push(vec![(cond, !cinv), (if_false, finv), (output, true)]);
    out.push(vec![(cond, !cinv), (if_false, !finv), (output, false)]);
}

/// The two fanins of node `i` if it is a gate.
fn gate_inputs(
    decls: &LArray<lean_types::lean_std::sat::aig::basic::Decl<Obj>>,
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
    decls: &LArray<lean_types::lean_std::sat::aig::basic::Decl<Obj>>,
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

/// `toCNF'.go aig upper state`: the CNF of node `upper` and of the unmarked nodes below it, each
/// node's inputs first (an if-then-else's condition, then, else; a gate's left, right).
fn go(
    decls: &LArray<lean_types::lean_std::sat::aig::basic::Decl<Obj>>,
    upper: usize,
    marks: &mut [bool],
    out: &mut Clauses,
) {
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
                    // `State.addAtom`: marked, no clauses.
                    DeclView::Atom { .. } => marks[u] = true,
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
fn clause(lits: &[(usize, bool)]) -> Clause<Nat> {
    let atoms: Vec<Nat> = lits.iter().map(|&(v, _)| Nat::from_u64(v as u64)).collect();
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

slean_version::if_else_ge_4_36!({
    fn marks_of(aig: &AIG<Obj>, marks: &[bool]) -> Cache<Obj> {
        debug_assert_eq!(aig.decls().len(), marks.len());
        Cache::mk(LArray::from_vec(
            marks.iter().map(|&b| Boxed::new(b)).collect(),
        ))
    }

    /// `toCNF.State.empty aig`: no clauses, no node marked.
    pub fn empty(_inst1: &Hashable<Obj>, _inst2: &Obj, aig: &AIG<Obj>) -> State<Obj> {
        let marks = vec![false; aig.decls().len()];
        State::mk(CNF::mk(LArray::new()), marks_of(aig, &marks))
    }

    /// `toCNF' entry state`: `state` extended with the CNF of the nodes below `entry`'s.
    pub fn to_cnf_prime(
        _inst1: &Hashable<Obj>,
        _inst2: &Obj,
        entry: Entrypoint<Obj>,
        state: State<Obj>,
    ) -> State<Obj> {
        let aig = entry.aig();
        let decls = aig.decls();
        let mut marks: Vec<bool> = state.cache().marks().iter().map(|b| b.get()).collect();
        let mut new = Clauses::new();
        let root = entry
            .r#ref()
            .gate()
            .to_u64()
            .expect("an AIG reference is an array index") as usize;
        go(decls, root, &mut marks, &mut new);
        let clauses = push_clauses(state.cnf().clauses().clone(), &new);
        State::mk(CNF::mk(clauses), marks_of(aig, &marks))
    }

    /// `toCNF entry`: the CNF of the nodes below `entry`'s, and the unit clause asserting it.
    pub fn to_cnf(_inst1: &Hashable<Obj>, _inst2: &Obj, entry: Entrypoint<Obj>) -> CNF<Nat> {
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
        new.push(vec![(root, !r.invert())]);
        CNF::mk(push_clauses(LArray::new(), &new))
    }
} else {
    // spec 036 FR2, FR3: up to v4.35, `Std.Sat.AIG.toCNF`, `State`, and `Cache` are monomorphic
    // in `Nat` (no `Hashable`/`BEq` parameters, no `toCNF'`).
    fn marks_of(aig: &AIG<Nat>, marks: &[bool]) -> Cache {
        debug_assert_eq!(aig.decls().len(), marks.len());
        Cache::mk(LArray::from_vec(
            marks.iter().map(|&b| Boxed::new(b)).collect(),
        ))
    }

    /// `toCNF.State.empty aig`: no clauses, no node marked.
    pub fn empty(aig: &AIG<Nat>) -> State {
        let marks = vec![false; aig.decls().len()];
        State::mk(CNF::mk(LArray::new()), marks_of(aig, &marks))
    }

    /// `toCNF entry`: the CNF of the nodes below `entry`'s, and the unit clause asserting it.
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
        go(::lean_obj::retype_ref(decls), root, &mut marks, &mut new);
        new.push(vec![(root, !r.invert())]);
        CNF::mk(push_clauses(LArray::new(), &new))
    }
});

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
