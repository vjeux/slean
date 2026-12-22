//! And-inverter graphs as Lean v4.36.0's `Std.Sat.AIG` builds them (src/Std/Sat/AIG/Basic.lean,
//! Cached.lean, CachedGates.lean, If.lean, RefVec.lean, RefVecOperator/*.lean and CNF.lean,
//! Copyright (c) 2024 Lean FRO, LLC, Apache 2.0), over flat vectors (spec 028 FR9).
//!
//! Every constructor makes exactly the declarations, in exactly the order, of its Lean original:
//! the same gate cache hits, the same constant folding in `mkGateCached`, the same operand order.
//! So a circuit built here has the decl indices of the one `bv_decide` builds, and
//! [`Aig::to_cnf`] emits `AIG.toCNF`'s clauses in its order: the DIMACS text, and with it the
//! solver's proof and the `.olean` certificate, stay Lean's.
//!
//! A declaration is `false` (always index 0), an atom, or a gate over two [`Fanin`]s (a node
//! index and an inverter bit, packed as `Fanin`'s `val`, `gate * 2 | invert`). A [`Fanin`] doubles
//! as Lean's `Ref`: a node with an inverter bit.

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::ops::Not;

/// The FxHash of rustc: the caches hash small integer keys, where SipHash's cost dominates.
#[derive(Default, Clone, Copy)]
pub struct FxHasher(u64);

impl Hasher for FxHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.write_u64(b as u64);
        }
    }
    #[inline]
    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
    }
    #[inline]
    fn write_u32(&mut self, n: u32) {
        self.write_u64(n as u64);
    }
    #[inline]
    fn write_u8(&mut self, n: u8) {
        self.write_u64(n as u64);
    }
    #[inline]
    fn write_usize(&mut self, n: usize) {
        self.write_u64(n as u64);
    }
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
}

/// A `HashMap` with [`FxHasher`].
pub type FxHashMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHasher>>;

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

/// `Std.Sat.AIG.Decl`, an atom by its index into [`Aig::atoms`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Decl {
    False,
    Atom(u32),
    Gate(Fanin, Fanin),
}

/// `Std.Sat.AIG α` with its `Cache`: the declarations, the atoms (`α`) they name, and the cache
/// of atoms and gates (`HashMap (Decl α) Nat`).
pub struct Aig<A: Eq + Hash + Clone> {
    pub decls: Vec<Decl>,
    pub atoms: Vec<A>,
    atom_cache: FxHashMap<A, u64>,
    gate_cache: FxHashMap<(Fanin, Fanin), u64>,
}

impl<A: Eq + Hash + Clone> Default for Aig<A> {
    fn default() -> Self {
        Self::new()
    }
}

impl<A: Eq + Hash + Clone> Aig<A> {
    /// `AIG.empty`: the `false` node alone.
    pub fn new() -> Aig<A> {
        Aig {
            decls: vec![Decl::False],
            atoms: Vec::new(),
            atom_cache: FxHashMap::default(),
            gate_cache: FxHashMap::default(),
        }
    }

    /// `aig.decls.size`.
    pub fn len(&self) -> usize {
        self.decls.len()
    }

    /// Always `false`: the `false` node is always there.
    pub fn is_empty(&self) -> bool {
        false
    }

    /// `mkAtomCached aig n`.
    pub fn mk_atom(&mut self, a: A) -> Fanin {
        if let Some(&idx) = self.atom_cache.get(&a) {
            return Fanin::new(idx, false);
        }
        let g = self.decls.len() as u64;
        self.atom_cache.insert(a.clone(), g);
        let atom = u32::try_from(self.atoms.len()).expect("fewer than 2^32 atoms");
        self.decls.push(Decl::Atom(atom));
        self.atoms.push(a);
        Fanin::new(g, false)
    }

    /// `getConstant aig ref`: the value of a reference to the `false` node.
    #[inline]
    pub fn get_constant(&self, r: Fanin) -> Option<bool> {
        match self.decls[r.gate() as usize] {
            Decl::False => Some(r.invert()),
            _ => None,
        }
    }

    /// `isConstant aig ref b`.
    #[inline]
    pub fn is_constant(&self, r: Fanin, b: bool) -> bool {
        self.get_constant(r) == Some(b)
    }

    /// `mkGateCached aig ⟨lhs, rhs⟩`: the inputs ordered by node, then the cache, then the one-level
    /// rules of Brummayer and Biere as Lean applies them (a `false` input first, then a `true` one,
    /// then equal nodes).
    pub fn mk_gate(&mut self, lhs: Fanin, rhs: Fanin) -> Fanin {
        if lhs.gate() < rhs.gate() {
            self.mk_gate_go(lhs, rhs)
        } else {
            self.mk_gate_go(rhs, lhs)
        }
    }

    fn mk_gate_go(&mut self, lhs: Fanin, rhs: Fanin) -> Fanin {
        if let Some(&idx) = self.gate_cache.get(&(lhs, rhs)) {
            return Fanin::new(idx, false);
        }
        match (self.get_constant(lhs), self.get_constant(rhs)) {
            (Some(false), _) | (_, Some(false)) => Fanin::constant(false),
            (Some(true), _) => rhs,
            (_, Some(true)) => lhs,
            _ => {
                if lhs.gate() == rhs.gate() {
                    if lhs.invert() == rhs.invert() {
                        lhs
                    } else {
                        Fanin::constant(false)
                    }
                } else {
                    let g = self.decls.len() as u64;
                    self.gate_cache.insert((lhs, rhs), g);
                    self.decls.push(Decl::Gate(lhs, rhs));
                    Fanin::new(g, false)
                }
            }
        }
    }

    /// `AIG.toCNF ⟨aig, root⟩` (CNF.lean): the Tseitin clauses of the nodes reachable from `root`,
    /// variable `i` for node `i`, in `toCNF'.go`'s order (a node's inputs first, an
    /// if-then-else pattern `detectIte` finds as one 4-clause node over its three inputs), then
    /// the unit clause asserting the root. Each clause goes to `emit` as `(variable, polarity)`
    /// literals in `CNF.Clause`'s order.
    pub fn to_cnf(&self, root: Fanin, mut emit: impl FnMut(&[(u64, bool)])) {
        let mut marks = vec![false; self.decls.len()];
        // `go` without recursion: a frame is a node whose inputs are being visited, its pattern
        // decided on entry, as `go` decides it.
        struct Frame {
            node: u64,
            kids: [u64; 3],
            nkids: u8,
            next: u8,
            ite: Option<(Fanin, Fanin, Fanin)>,
        }
        let mut stack: Vec<Frame> = Vec::new();
        let enter =
            |node: u64, marks: &mut Vec<bool>, stack: &mut Vec<Frame>, emit: &mut Emit<'_>| {
                if marks[node as usize] {
                    return;
                }
                match self.decls[node as usize] {
                    Decl::False => {
                        emit(&[(node, false)]);
                        marks[node as usize] = true;
                    }
                    Decl::Atom(a) => {
                        let atom = a as u64 + self.decls.len() as u64;
                        emit(&[(node, true), (atom, false)]);
                        emit(&[(node, false), (atom, true)]);
                        marks[node as usize] = true;
                    }
                    Decl::Gate(l, r) => match self.detect_ite(node) {
                        Some((c, t, f)) => stack.push(Frame {
                            node,
                            kids: [c.gate(), t.gate(), f.gate()],
                            nkids: 3,
                            next: 0,
                            ite: Some((c, t, f)),
                        }),
                        None => stack.push(Frame {
                            node,
                            kids: [l.gate(), r.gate(), 0],
                            nkids: 2,
                            next: 0,
                            ite: None,
                        }),
                    },
                }
            };
        enter(root.gate(), &mut marks, &mut stack, &mut emit);
        while let Some(top) = stack.last_mut() {
            if top.next < top.nkids {
                let kid = top.kids[top.next as usize];
                top.next += 1;
                enter(kid, &mut marks, &mut stack, &mut emit);
                continue;
            }
            let frame = stack.pop().expect("a frame");
            let o = frame.node;
            match frame.ite {
                Some((c, t, f)) => {
                    let (cv, tv, fv) = (c.gate(), t.gate(), f.gate());
                    let (ci, ti, fi) = (c.invert(), t.invert(), f.invert());
                    emit(&[(cv, ci), (tv, ti), (o, true)]);
                    emit(&[(cv, ci), (tv, !ti), (o, false)]);
                    emit(&[(cv, !ci), (fv, fi), (o, true)]);
                    emit(&[(cv, !ci), (fv, !fi), (o, false)]);
                }
                None => {
                    let Decl::Gate(l, r) = self.decls[o as usize] else {
                        unreachable!("a gate frame")
                    };
                    let (lv, rv) = (l.gate(), r.gate());
                    let (li, ri) = (l.invert(), r.invert());
                    emit(&[(o, false), (lv, !li)]);
                    emit(&[(o, false), (rv, !ri)]);
                    emit(&[(o, true), (lv, li), (rv, ri)]);
                }
            }
            marks[o as usize] = true;
        }
        emit(&[(root.gate(), !root.invert())]);
    }

    /// `toCNF.detectIte aig root`: a gate `¬(c ∧ t') ∧ ¬(¬c ∧ f')` as `(c, ¬t', ¬f')`, the four
    /// pairings tried in Lean's order.
    fn detect_ite(&self, root: u64) -> Option<(Fanin, Fanin, Fanin)> {
        let Decl::Gate(l, r) = self.decls[root as usize] else {
            return None;
        };
        if !l.invert() || !r.invert() {
            return None;
        }
        let (Decl::Gate(l0, l1), Decl::Gate(r0, r1)) =
            (self.decls[l.gate() as usize], self.decls[r.gate() as usize])
        else {
            return None;
        };
        if l0 == r0.not() {
            Some((l0, l1.not(), r1.not()))
        } else if l0 == r1.not() {
            Some((l0, l1.not(), r0.not()))
        } else if l1 == r0.not() {
            Some((l1, l0.not(), r1.not()))
        } else if l1 == r1.not() {
            Some((l1, l0.not(), r0.not()))
        } else {
            None
        }
    }
}

/// The AIG operations [`crate::bitblast`]'s circuits build with: Lean's `mkAtomCached`,
/// `mkGateCached` and `getConstant`, and the composites CachedGates.lean, If.lean and RefVec's
/// helpers make of them, gate by gate in their order. [`Aig`] is slean-sat's flat AIG; slean-init
/// implements it over Lean's own `Std.Sat.AIG` objects, so that the same circuits extend an AIG
/// compiled code holds (CEGAR's `bitblastWithCache`, through `BVPred.bitblast`).
pub trait AigOps: Sized {
    /// The atoms' type (`α`).
    type Atom;

    /// `mkAtomCached aig a`.
    fn mk_atom(&mut self, a: Self::Atom) -> Fanin;

    /// `mkGateCached aig ⟨lhs, rhs⟩`.
    fn mk_gate(&mut self, lhs: Fanin, rhs: Fanin) -> Fanin;

    /// `getConstant aig ref`: the value of a reference to the `false` node.
    fn get_constant(&self, r: Fanin) -> Option<bool>;

    /// `isConstant aig ref b`.
    #[inline]
    fn is_constant(&self, r: Fanin, b: bool) -> bool {
        self.get_constant(r) == Some(b)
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

    /// `RefVec.countKnown`: how many of `vec` refer to the `false` node.
    fn count_known(&self, vec: &[Fanin]) -> usize {
        vec.iter()
            .filter(|&&r| self.get_constant(r).is_some())
            .count()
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

impl<A: Eq + Hash + Clone> AigOps for Aig<A> {
    type Atom = A;

    #[inline]
    fn mk_atom(&mut self, a: A) -> Fanin {
        Aig::mk_atom(self, a)
    }

    #[inline]
    fn mk_gate(&mut self, lhs: Fanin, rhs: Fanin) -> Fanin {
        Aig::mk_gate(self, lhs, rhs)
    }

    #[inline]
    fn get_constant(&self, r: Fanin) -> Option<bool> {
        Aig::get_constant(self, r)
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
        let mut aig: Aig<u32> = Aig::new();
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
        assert_eq!(aig.len(), 3);
        let g = aig.mk_and(b, a);
        assert_eq!(g, Fanin::new(3, false));
        // Ordered by node: `a ∧ b` is the same gate.
        assert_eq!(aig.mk_and(a, b), g);
        assert_eq!(aig.decls[3], Decl::Gate(a, b));
        assert_eq!(aig.mk_or(a, b), Fanin::new(4, true));
        assert_eq!(aig.decls[4], Decl::Gate(a.not(), b.not()));
    }

    /// spec 028 FR9: `toCNF`'s clauses for a gate (inputs first, atom equivalence clauses for
    /// `Decl.atom a` at `a + decls.size` as Lean v4.35.0 emits them, the unit clause last) and the
    /// `false` node's unit clause.
    #[test]
    fn cnf_of_a_gate_and_of_false() {
        let mut aig: Aig<u32> = Aig::new();
        let a = aig.mk_atom(0);
        let b = aig.mk_atom(1);
        let g = aig.mk_and(a, b.not());
        assert_eq!(aig.len(), 4);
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

    /// spec 028 FR9: `mkIfCached` makes the pattern `detectIte` reads back: one 4-clause node over
    /// the condition and both branches, the two inner gates skipped (after the three atoms' v4.35.0
    /// equivalence clauses).
    #[test]
    fn cnf_of_an_if_then_else() {
        let mut aig: Aig<u32> = Aig::new();
        let c = aig.mk_atom(0);
        let t = aig.mk_atom(1);
        let e = aig.mk_atom(2);
        let r = aig.mk_if(c, t, e);
        assert_eq!(aig.len(), 7);
        assert_eq!(r, Fanin::new(6, true));
        // Node 6 is `¬ite c t e`, read back as `ite c ¬t ¬e`.
        assert_eq!(
            cnf(&aig, r),
            vec![
                vec![(1, true), (7, false)],
                vec![(1, false), (7, true)],
                vec![(2, true), (8, false)],
                vec![(2, false), (8, true)],
                vec![(3, true), (9, false)],
                vec![(3, false), (9, true)],
                vec![(1, false), (2, true), (6, true)],
                vec![(1, false), (2, false), (6, false)],
                vec![(1, true), (3, true), (6, true)],
                vec![(1, true), (3, false), (6, false)],
                vec![(6, false)],
            ]
        );
    }
}
