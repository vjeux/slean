//! And-inverter graphs as Lean v4.34.1's `Std.Sat.AIG` builds them (src/Std/Sat/AIG/Basic.lean,
//! Cached.lean, CachedGates.lean, If.lean, RefVec.lean, RefVecOperator/*.lean and CNF.lean,
//! Copyright (c) 2024 Lean FRO, LLC, Apache 2.0): the gates' rules ([`AigOps`]) and the CNF ([`Nodes`]),
//! once for both stores there are, flat vectors ([`Aig`], spec 028 FR9) and Lean's own objects
//! (slean-init).
//!
//! Every constructor makes exactly the declarations, in exactly the order, of its Lean original:
//! the same gate cache hits, the same constant folding in `mkGateCached`, the same operand order.
//! So a circuit built here has the decl indices of the one `bv_decide` builds, and
//! [`Nodes::to_cnf`] emits `AIG.toCNF`'s clauses in its order: the DIMACS text, and with it the
//! solver's proof and the `.olean` certificate, stay Lean's.
//!
//! A declaration is `false` (always index 0), an atom, or a gate over two [`Fanin`]s (a node
//! index and an inverter bit, packed as `Fanin`'s `val`, `gate * 2 | invert`). A [`Fanin`] doubles
//! as Lean's `Ref`: a node with an inverter bit.

use slean_base::hash::table::FxHashMap;
use std::hash::Hash;
use std::ops::Not;

/// `Std.Sat.AIG.Fanin` (and `Ref`): a node index and an inverter bit, as `gate * 2 | invert`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Fanin(pub u64);

impl Fanin {
    /// `Fanin.mk gate invert`.
    #[inline]
    pub fn new(gate: u64, invert: bool) -> Fanin {
        Fanin((gate * 2) | invert as u64)
    }
    /// The node.
    #[inline]
    pub fn gate(self) -> u64 {
        self.0 / 2
    }
    /// The inverter bit.
    #[inline]
    pub fn invert(self) -> bool {
        self.0 & 1 != 0
    }
    /// `Fanin.flip f v` (`Ref.flip`): the inverter bit xor `v`.
    #[inline]
    pub fn flip(self, v: bool) -> Fanin {
        Fanin(self.0 ^ v as u64)
    }
    /// `mkConstCached val`: the `false` node, inverted for `true`.
    #[inline]
    pub fn constant(val: bool) -> Fanin {
        Fanin::new(0, val)
    }
}

/// `Ref.not`.
impl Not for Fanin {
    type Output = Fanin;
    #[inline]
    fn not(self) -> Fanin {
        self.flip(true)
    }
}

/// A clause sink: literals as `(variable, polarity)`.
type Emit<'a> = dyn FnMut(&[(u64, bool)]) + 'a;

/// `Std.Sat.AIG.Decl`, an atom by the number that the store has for it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Node {
    False,
    Atom(u64),
    Gate(Fanin, Fanin),
}

/// The declarations of an and-inverter graph, however they are held, and what Lean's functions read off them. There are two
/// stores, [`Aig`]'s flat vectors and slean-init's over Lean's own `Std.Sat.AIG`; neither decides anything.
pub trait Nodes {
    /// `aig.decls[i]`.
    fn node(&self, i: u64) -> Node;

    /// `aig.decls.size`.
    fn size(&self) -> usize;

    /// `getConstant aig ref`: the value of a reference to the `false` node.
    #[inline]
    fn get_constant(&self, r: Fanin) -> Option<bool> {
        match self.node(r.gate()) {
            Node::False => Some(r.invert()),
            _ => None,
        }
    }

    /// `isConstant aig ref b`.
    #[inline]
    fn is_constant(&self, r: Fanin, b: bool) -> bool {
        self.get_constant(r) == Some(b)
    }

    /// `RefVec.countKnown`: how many of `vec` refer to the `false` node.
    fn count_known(&self, vec: &[Fanin]) -> usize {
        vec.iter()
            .filter(|&&r| self.get_constant(r).is_some())
            .count()
    }

    /// `AIG.toCNF ⟨aig, root⟩` (CNF.lean): the Tseitin clauses of the root's node and of those below it, in `toCNF.go`'s order
    /// (a gate's inputs first), then the unit clause asserting the root. Variable `i` is node `i`'s, and `size + n` that of
    /// atom `n`. Each clause goes to `emit` as `(variable, polarity)` literals, in `CNF.Clause`'s order.
    fn to_cnf(&self, root: Fanin, mut emit: impl FnMut(&[(u64, bool)]))
    where
        Self: Sized,
    {
        // `go` without recursion (an AIG is as deep as memory holds): a frame is a gate, its inputs, and how many of them have
        // been visited.
        struct Frame {
            node: u64,
            inputs: [Fanin; 2],
            next: usize,
        }
        let enter = |i: u64, marks: &mut [bool], stack: &mut Vec<Frame>, emit: &mut Emit<'_>| {
            if marks[i as usize] {
                return;
            }
            match self.node(i) {
                Node::Gate(l, r) => {
                    let (inputs, next) = ([l, r], 0);
                    return stack.push(Frame {
                        node: i,
                        inputs,
                        next,
                    });
                }
                // `Decl.falseToCNF`
                Node::False => emit(&[(i, false)]),
                // `Decl.atomToCNF`
                Node::Atom(n) => {
                    let atom = self.size() as u64 + n;
                    emit(&[(i, true), (atom, false)]);
                    emit(&[(i, false), (atom, true)]);
                }
            }
            marks[i as usize] = true;
        };
        let mut marks = vec![false; self.size()];
        let mut stack = Vec::new();
        enter(root.gate(), &mut marks, &mut stack, &mut emit);
        while let Some(top) = stack.last_mut() {
            if let Some(input) = top.inputs.get(top.next) {
                top.next += 1;
                enter(input.gate(), &mut marks, &mut stack, &mut emit);
                continue;
            }
            let Frame {
                node: o,
                inputs: [l, r],
                ..
            } = stack.pop().expect("a frame");
            // `Decl.gateToCNF`
            emit(&[(o, false), (l.gate(), !l.invert())]);
            emit(&[(o, false), (r.gate(), !r.invert())]);
            emit(&[(o, true), (l.gate(), l.invert()), (r.gate(), r.invert())]);
            marks[o as usize] = true;
        }
        emit(&[(root.gate(), !root.invert())]);
    }
}

/// An and-inverter graph with its cache (`Std.Sat.AIG`), to which [`crate::bitblast`]'s circuits and slean-init's ports of
/// `AIG.mk*Cached` add: a store finds and adds a node, and the gates' rules and the composites that CachedGates.lean, If.lean and
/// RefVec's helpers make of them are here, gate by gate in Lean's order.
pub trait AigOps: Nodes + Sized {
    /// The atoms' type (`α`).
    type Atom;

    /// `mkAtomCached aig a`.
    fn mk_atom(&mut self, a: Self::Atom) -> Fanin;

    /// `aig.cache.get? (.gate lhs rhs)`.
    fn find_gate(&self, lhs: Fanin, rhs: Fanin) -> Option<u64>;

    /// `.gate lhs rhs` as the graph's last node, and in its cache: its index.
    fn add_gate(&mut self, lhs: Fanin, rhs: Fanin) -> u64;

    /// `mkGateCached aig ⟨lhs, rhs⟩`: the inputs ordered by node, then [`AigOps::mk_gate_go`].
    #[inline]
    fn mk_gate(&mut self, lhs: Fanin, rhs: Fanin) -> Fanin {
        if lhs.gate() < rhs.gate() {
            self.mk_gate_go(lhs, rhs)
        } else {
            self.mk_gate_go(rhs, lhs)
        }
    }

    /// `mkGateCached.go aig ⟨lhs, rhs⟩`: the cache, then the one-level rules of Brummayer and Biere as Lean applies them (a
    /// `false` input first, then a `true` one, then equal nodes).
    fn mk_gate_go(&mut self, lhs: Fanin, rhs: Fanin) -> Fanin {
        if let Some(hit) = self.find_gate(lhs, rhs) {
            return Fanin::new(hit, false);
        }
        match (self.get_constant(lhs), self.get_constant(rhs)) {
            (Some(false), _) | (_, Some(false)) => Fanin::constant(false),
            (Some(true), _) => rhs,
            (_, Some(true)) => lhs,
            _ if lhs.gate() == rhs.gate() => {
                if lhs.invert() == rhs.invert() {
                    lhs
                } else {
                    Fanin::constant(false)
                }
            }
            _ => Fanin::new(self.add_gate(lhs, rhs), false),
        }
    }

    /// `mkAndCached`.
    #[inline]
    fn mk_and(&mut self, lhs: Fanin, rhs: Fanin) -> Fanin {
        self.mk_gate(lhs, rhs)
    }

    /// `mkOrCached`: `¬(¬lhs ∧ ¬rhs)`.
    fn mk_or(&mut self, lhs: Fanin, rhs: Fanin) -> Fanin {
        self.mk_gate(lhs.not(), rhs.not()).not()
    }

    /// `mkXorCached`: `¬(lhs ∧ rhs) ∧ ¬(¬lhs ∧ ¬rhs)`.
    fn mk_xor(&mut self, lhs: Fanin, rhs: Fanin) -> Fanin {
        let aux1 = self.mk_gate(lhs, rhs);
        let aux2 = self.mk_gate(lhs.not(), rhs.not());
        self.mk_gate(aux1.not(), aux2.not())
    }

    /// `mkBEqCached`: `¬(lhs ∧ ¬rhs) ∧ ¬(¬lhs ∧ rhs)`.
    fn mk_beq(&mut self, lhs: Fanin, rhs: Fanin) -> Fanin {
        let aux1 = self.mk_gate(lhs, rhs.not());
        let aux2 = self.mk_gate(lhs.not(), rhs);
        self.mk_gate(aux1.not(), aux2.not())
    }

    /// `mkImpCached`: `¬(lhs ∧ ¬rhs)`.
    fn mk_imp(&mut self, lhs: Fanin, rhs: Fanin) -> Fanin {
        self.mk_gate(lhs, rhs.not()).not()
    }

    /// `mkIfCached aig ⟨discr, lhs, rhs⟩`: `(discr ∧ lhs) ∨ (¬discr ∧ rhs)`.
    fn mk_if(&mut self, discr: Fanin, lhs: Fanin, rhs: Fanin) -> Fanin {
        let l = self.mk_and(discr, lhs);
        let r = self.mk_and(discr.not(), rhs);
        self.mk_or(l, r)
    }

    /// `RefVec.zip aig ⟨lhs, rhs⟩ f`.
    fn zip(
        &mut self,
        lhs: &[Fanin],
        rhs: &[Fanin],
        f: impl Fn(&mut Self, Fanin, Fanin) -> Fanin,
    ) -> Vec<Fanin> {
        debug_assert_eq!(lhs.len(), rhs.len());
        let mut out = Vec::with_capacity(lhs.len());
        for i in 0..lhs.len() {
            out.push(f(self, lhs[i], rhs[i]));
        }
        out
    }

    /// `RefVec.fold aig vec f`: from `true`, each element folded in order.
    fn fold(&mut self, vec: &[Fanin], f: impl Fn(&mut Self, Fanin, Fanin) -> Fanin) -> Fanin {
        let mut acc = Fanin::constant(true);
        for &r in vec {
            acc = f(self, acc, r);
        }
        acc
    }

    /// `RefVec.ite aig ⟨discr, lhs, rhs⟩`: `mkIfCached` bit by bit.
    fn ite_vec(&mut self, discr: Fanin, lhs: &[Fanin], rhs: &[Fanin]) -> Vec<Fanin> {
        debug_assert_eq!(lhs.len(), rhs.len());
        let mut out = Vec::with_capacity(lhs.len());
        for i in 0..lhs.len() {
            out.push(self.mk_if(discr, lhs[i], rhs[i]));
        }
        out
    }
}

/// `Std.Sat.AIG α` with its `Cache`, held flat: the nodes, the atoms with theirs, in order, and what the cache (`HashMap (Decl α) Nat`)
/// has of atoms and of gates.
pub struct Aig<A: Eq + Hash + Clone> {
    nodes: Vec<Node>,
    atoms: Vec<(u64, A)>,
    atom_cache: FxHashMap<A, u64>,
    gate_cache: FxHashMap<(Fanin, Fanin), u64>,
}

impl<A: Eq + Hash + Clone> Default for Aig<A> {
    /// `AIG.empty`: the `false` node alone.
    fn default() -> Self {
        Aig {
            nodes: vec![Node::False],
            atoms: Vec::new(),
            atom_cache: FxHashMap::default(),
            gate_cache: FxHashMap::default(),
        }
    }
}

impl<A: Eq + Hash + Clone> Aig<A> {
    /// The atoms, each after its node: atom `n` is the `n`-th, as `relabelNat` numbers them.
    pub fn atoms(&self) -> &[(u64, A)] {
        &self.atoms
    }
}

impl<A: Eq + Hash + Clone> Nodes for Aig<A> {
    #[inline]
    fn node(&self, i: u64) -> Node {
        self.nodes[i as usize]
    }

    #[inline]
    fn size(&self) -> usize {
        self.nodes.len()
    }
}

impl<A: Eq + Hash + Clone> AigOps for Aig<A> {
    type Atom = A;

    fn mk_atom(&mut self, a: A) -> Fanin {
        if let Some(&i) = self.atom_cache.get(&a) {
            return Fanin::new(i, false);
        }
        let i = self.nodes.len() as u64;
        self.atom_cache.insert(a.clone(), i);
        self.nodes.push(Node::Atom(self.atoms.len() as u64));
        self.atoms.push((i, a));
        Fanin::new(i, false)
    }

    #[inline]
    fn find_gate(&self, lhs: Fanin, rhs: Fanin) -> Option<u64> {
        self.gate_cache.get(&(lhs, rhs)).copied()
    }

    #[inline]
    fn add_gate(&mut self, lhs: Fanin, rhs: Fanin) -> u64 {
        let i = self.nodes.len() as u64;
        self.gate_cache.insert((lhs, rhs), i);
        self.nodes.push(Node::Gate(lhs, rhs));
        i
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cnf(aig: &Aig<u32>, root: Fanin) -> Vec<Vec<(u64, bool)>> {
        let mut out = Vec::new();
        aig.to_cnf(root, |c| out.push(c.to_vec()));
        out
    }

    /// spec 028 FR9: `mkGateCached`'s folding: a `false` input wins over a `true` one, `x ∧ x` is
    /// `x`, `x ∧ ¬x` is `false`, and only a new pair of distinct nodes makes a gate.
    #[test]
    fn gates_fold_constants_as_lean_does() {
        let mut aig: Aig<u32> = Aig::default();
        let a = aig.mk_atom(7);
        let b = aig.mk_atom(8);
        assert_eq!(a, Fanin::new(1, false));
        assert_eq!(aig.mk_atom(7), a);
        let t = Fanin::constant(true);
        let f = Fanin::constant(false);
        assert_eq!(aig.mk_and(t, f), f);
        assert_eq!(aig.mk_and(f, t), f);
        assert_eq!(aig.mk_and(t, a), a);
        assert_eq!(aig.mk_and(a, t), a);
        assert_eq!(aig.mk_and(a, a), a);
        assert_eq!(aig.mk_and(a, a.not()), f);
        assert_eq!(aig.size(), 3);
        let g = aig.mk_and(b, a);
        assert_eq!(g, Fanin::new(3, false));
        // Ordered by node: `a ∧ b` is the same gate.
        assert_eq!(aig.mk_and(a, b), g);
        assert_eq!(aig.node(3), Node::Gate(a, b));
        assert_eq!(aig.mk_or(a, b), Fanin::new(4, true));
        assert_eq!(aig.node(4), Node::Gate(a.not(), b.not()));
    }

    /// spec 028 FR9: `toCNF`'s clauses for a gate (inputs first, atom equivalence clauses for
    /// `Decl.atom a` at `a + decls.size` as Lean v4.34.1 emits them, the unit clause last) and the
    /// `false` node's unit clause.
    #[test]
    fn cnf_of_a_gate_and_of_false() {
        let mut aig: Aig<u32> = Aig::default();
        let a = aig.mk_atom(0);
        let b = aig.mk_atom(1);
        let g = aig.mk_and(a, b.not());
        assert_eq!(aig.size(), 4);
        assert_eq!(
            cnf(&aig, g),
            vec![
                vec![(1, true), (4, false)],
                vec![(1, false), (4, true)],
                vec![(2, true), (5, false)],
                vec![(2, false), (5, true)],
                vec![(3, false), (1, true)],
                vec![(3, false), (2, false)],
                vec![(3, true), (1, false), (2, true)],
                vec![(3, true)],
            ]
        );
        assert_eq!(
            cnf(&aig, Fanin::constant(true)),
            vec![vec![(0, false)], vec![(0, false)]]
        );
        assert_eq!(
            cnf(&aig, a.not()),
            vec![
                vec![(1, true), (4, false)],
                vec![(1, false), (4, true)],
                vec![(1, false)],
            ]
        );
    }

    /// spec 028 FR9: an if-then-else is `mkIfCached`'s three gates, each with its Tseitin clauses
    /// in `toCNF.go`'s order (v4.34.1 reads no if-then-else pattern back), after the three atoms'
    /// equivalence clauses.
    #[test]
    fn cnf_of_an_if_then_else() {
        let mut aig: Aig<u32> = Aig::default();
        let c = aig.mk_atom(0);
        let t = aig.mk_atom(1);
        let e = aig.mk_atom(2);
        let r = aig.mk_if(c, t, e);
        assert_eq!(aig.size(), 7);
        assert_eq!(r, Fanin::new(6, true));
        // Node 4 is `c ∧ t`, node 5 `¬c ∧ e`, node 6 `¬4 ∧ ¬5`, and the root `¬6`.
        assert_eq!(
            cnf(&aig, r),
            vec![
                vec![(1, true), (7, false)],
                vec![(1, false), (7, true)],
                vec![(2, true), (8, false)],
                vec![(2, false), (8, true)],
                vec![(4, false), (1, true)],
                vec![(4, false), (2, true)],
                vec![(4, true), (1, false), (2, false)],
                vec![(3, true), (9, false)],
                vec![(3, false), (9, true)],
                vec![(5, false), (1, false)],
                vec![(5, false), (3, true)],
                vec![(5, true), (1, true), (3, false)],
                vec![(6, false), (4, false)],
                vec![(6, false), (5, false)],
                vec![(6, true), (4, true), (5, true)],
                vec![(6, false)],
            ]
        );
    }
}
