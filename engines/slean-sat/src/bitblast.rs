//! `bv_decide`'s bitblaster as Lean v4.36.0's `Std.Tactic.BVDecide` builds it
//! (src/Std/Tactic/BVDecide/Bitblast/BVExpr/Circuit/Impl/*.lean and Operations/*.lean,
//! Copyright (c) 2024 Lean FRO, LLC, Apache 2.0), over [`crate::aig`]'s flat AIG (spec 028 FR9).
//!
//! A [`Problem`] holds a `BVLogicalExpr` (`BoolExpr BVPred`) as arenas: bit-vector expressions
//! hash-consed by structure, so that a node's id is the key of `BVExpr.Cache` (`(w, expr)`,
//! compared structurally), and boolean nodes as a tree. [`bitblast`] is
//! `BVLogicalExpr.bitblast`: the boolean structure walked with no cache, as Lean walks it; each
//! predicate's operands through the shared expression cache; every circuit built gate by gate in
//! its Lean original's order, so the AIG and its CNF are Lean's.
//!
//! Recursion is replaced by explicit stacks: Lean's compiled code recurses on its own stack, and a
//! deep expression must not overflow a Rust thread's.

use crate::aig::{Aig, AigOps, Fanin};
use slean_base::hash::table::FxHashMap;
use std::ops::Not;

/// An expression's id in [`Problem`].
pub type BvId = u32;
/// A boolean node's id in [`Problem`].
pub type BoolId = u32;

/// `Std.Tactic.BVDecide.BVBinOp`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum BinOp {
    And,
    Or,
    Xor,
    Add,
    Mul,
    Udiv,
    Umod,
}

/// `Std.Tactic.BVDecide.BVUnOp`: `n` its distance as the expression says it, `by` a rotation's reduced
/// modulo the width. (Two rotations that turn alike are two expressions of `BVExpr.Cache`.)
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum UnOp {
    Not,
    RotateLeft { by: u64, n: u64 },
    RotateRight { by: u64, n: u64 },
    ArithShiftRightConst { n: u64 },
    Reverse,
    Clz,
    Cpop,
}

/// `Std.Tactic.BVDecide.BVExpr`, its widths as the constructor holds them and its operands by id. A
/// number no width bounds (a variable's index, a distance, a start, a count) is itself below 2^63;
/// one past that is a number from 2^63 on that the reader gave it, another for another
/// (slean-sat-lean's `Reader`): no vector is that long, and only equality tells such numbers apart.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum BvNode {
    Var {
        w: u64,
        idx: u64,
    },
    /// The value's little-endian 64-bit limbs, without leading zeros.
    Const {
        w: u64,
        limbs: Vec<u64>,
    },
    Extract {
        w: u64,
        start: u64,
        len: u64,
        expr: BvId,
    },
    Bin {
        w: u64,
        lhs: BvId,
        op: BinOp,
        rhs: BvId,
    },
    Un {
        w: u64,
        op: UnOp,
        expr: BvId,
    },
    Append {
        l: u64,
        r: u64,
        w: u64,
        lhs: BvId,
        rhs: BvId,
    },
    Replicate {
        w: u64,
        w2: u64,
        n: u64,
        expr: BvId,
    },
    ShiftLeft {
        m: u64,
        n: u64,
        lhs: BvId,
        rhs: BvId,
    },
    ShiftRight {
        m: u64,
        n: u64,
        lhs: BvId,
        rhs: BvId,
    },
    ArithShiftRight {
        m: u64,
        n: u64,
        lhs: BvId,
        rhs: BvId,
    },
}

impl BvNode {
    /// The expression's width (its type's index).
    pub fn width(&self) -> u64 {
        match *self {
            BvNode::Var { w, .. }
            | BvNode::Const { w, .. }
            | BvNode::Bin { w, .. }
            | BvNode::Un { w, .. }
            | BvNode::Append { w, .. } => w,
            BvNode::Extract { len, .. } => len,
            BvNode::Replicate { w2, .. } => w2,
            BvNode::ShiftLeft { m, .. }
            | BvNode::ShiftRight { m, .. }
            | BvNode::ArithShiftRight { m, .. } => m,
        }
    }

    /// The operands, left to right.
    fn operands(&self) -> ([BvId; 2], usize) {
        match *self {
            BvNode::Var { .. } | BvNode::Const { .. } => ([0, 0], 0),
            BvNode::Extract { expr, .. }
            | BvNode::Un { expr, .. }
            | BvNode::Replicate { expr, .. } => ([expr, 0], 1),
            BvNode::Bin { lhs, rhs, .. }
            | BvNode::Append { lhs, rhs, .. }
            | BvNode::ShiftLeft { lhs, rhs, .. }
            | BvNode::ShiftRight { lhs, rhs, .. }
            | BvNode::ArithShiftRight { lhs, rhs, .. } => ([lhs, rhs], 2),
        }
    }
}

/// `Std.Tactic.BVDecide.BVBinPred`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum BinPred {
    Eq,
    Ult,
}

/// `Std.Tactic.BVDecide.BVPred`; `getLsbD`'s index saturated at `u64::MAX`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Pred {
    Bin { lhs: BvId, op: BinPred, rhs: BvId },
    GetLsbD { expr: BvId, idx: u64 },
}

/// `Std.Tactic.BVDecide.Gate`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum GateOp {
    And,
    Xor,
    Beq,
    Or,
}

/// `Std.Tactic.BVDecide.BoolExpr BVPred`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum BoolNode {
    Literal(Pred),
    Const(bool),
    Not(BoolId),
    Gate(GateOp, BoolId, BoolId),
    Ite(BoolId, BoolId, BoolId),
}

/// `Std.Tactic.BVDecide.BVBit`: bit `idx` of the `w`-bit variable `var`, an AIG atom.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct BvBit {
    pub var: u64,
    pub w: u64,
    pub idx: u64,
}

/// A `BVLogicalExpr` in arenas.
#[derive(Default)]
pub struct Problem {
    bv: Vec<BvNode>,
    bv_ids: FxHashMap<BvNode, BvId>,
    bools: Vec<BoolNode>,
}

impl Problem {
    pub fn new() -> Problem {
        Problem::default()
    }

    /// The id of `node`, structurally equal nodes sharing one.
    pub fn bv(&mut self, node: BvNode) -> BvId {
        if let Some(&id) = self.bv_ids.get(&node) {
            return id;
        }
        let id = BvId::try_from(self.bv.len()).expect("fewer than 2^32 expressions");
        self.bv.push(node.clone());
        self.bv_ids.insert(node, id);
        id
    }

    /// A new boolean node.
    pub fn bool(&mut self, node: BoolNode) -> BoolId {
        let id = BoolId::try_from(self.bools.len()).expect("fewer than 2^32 formulas");
        self.bools.push(node);
        id
    }

    /// The expression `id`.
    pub fn bv_node(&self, id: BvId) -> &BvNode {
        &self.bv[id as usize]
    }

    /// The boolean node `id`.
    pub fn bool_node(&self, id: BoolId) -> BoolNode {
        self.bools[id as usize]
    }
}

/// `BVLogicalExpr.bitblast root`: the AIG and the reference to its output.
pub fn bitblast(p: &Problem, root: BoolId) -> (Aig<BvBit>, Fanin) {
    let mut aig = Aig::default();
    let out = bitblast_with_cache(p, root, &mut aig, &mut NoCache);
    (aig, out)
}

/// `BVLogicalExpr.bitblastWithCache root aig cache` (its `goCache`): the reference to its output in the AIG
/// extended, its formulas' references and its expressions' bits taken from `cache` when an equal one was blasted
/// before, and added to it otherwise.
pub fn bitblast_with_cache<G: AigOps<Atom = BvBit>, C: ExprCache>(
    p: &Problem,
    root: BoolId,
    aig: &mut G,
    cache: &mut C,
) -> Fanin {
    Blaster::new(p, aig, cache).blast_bool(root, true)
}

/// `bitblastWithCache.go aig root cache`: the same, the root itself neither looked up nor added.
pub fn bitblast_go<G: AigOps<Atom = BvBit>, C: ExprCache>(
    p: &Problem,
    root: BoolId,
    aig: &mut G,
    cache: &mut C,
) -> Fanin {
    Blaster::new(p, aig, cache).blast_bool(root, false)
}

/// `BVPred.bitblast aig ⟨pred, cache⟩` (Circuit/Impl/Pred.lean): the predicate's reference, its
/// operands' bits taken from `cache` when an equal expression was blasted before (by this call
/// or an earlier one) and added to it otherwise, every new gate added to `aig`. CEGAR's
/// `bitblastWithCache` runs it on Lean's own AIG and `BVExpr.Cache` (slean-init's `AigOps` and
/// `ExprCache` over those objects), one predicate at a time.
pub fn bitblast_pred<G: AigOps<Atom = BvBit>, C: ExprCache>(
    p: &Problem,
    pred: Pred,
    aig: &mut G,
    cache: &mut C,
) -> Fanin {
    Blaster::new(p, aig, cache).blast_pred(pred)
}

/// A `BVExpr.Cache` that outlives one bitblast: Lean's, carried from one predicate to the next
/// (`bitblastWithCache`). Looked up before an expression's operands are blasted, as `goCache`
/// does, and given each expression blasted, after its operands, in `goCache`'s order.
pub trait ExprCache {
    /// `cache.get? expr` for the expression `id`.
    fn get(&mut self, id: BvId) -> Option<Vec<Fanin>>;
    /// `cache.insert expr refs` for the expression `id`.
    fn insert(&mut self, id: BvId, refs: &[Fanin]);
    /// `cache.get? expr` of a `BVLogicalExpr.Cache` for the formula `id`; a cache of expressions has none.
    #[inline]
    fn get_bool(&mut self, _: BoolId) -> Option<Fanin> {
        None
    }
    /// `cache.insert expr ref` of a `BVLogicalExpr.Cache` for the formula `id`.
    #[inline]
    fn insert_bool(&mut self, _: BoolId, _: Fanin) {}
}

/// No cache beyond the bitblast's own memo: a whole formula's (`BVLogicalExpr.bitblast` starts
/// from the empty cache and keeps none).
pub struct NoCache;

impl ExprCache for NoCache {
    #[inline]
    fn get(&mut self, _: BvId) -> Option<Vec<Fanin>> {
        None
    }
    #[inline]
    fn insert(&mut self, _: BvId, _: &[Fanin]) {}
}

struct Blaster<'p, 'a, G: AigOps<Atom = BvBit>, C: ExprCache> {
    p: &'p Problem,
    aig: &'a mut G,
    /// The cache beyond this bitblast ([`NoCache`] for a whole formula).
    cache: &'a mut C,
    /// `BVExpr.Cache` within this bitblast, by expression id.
    memo: Vec<Option<Vec<Fanin>>>,
    /// `BVLogicalExpr.Cache.map` within this bitblast, by formula id.
    formulas: Vec<Option<Fanin>>,
}

impl<'p, 'a, G: AigOps<Atom = BvBit>, C: ExprCache> Blaster<'p, 'a, G, C> {
    fn new(p: &'p Problem, aig: &'a mut G, cache: &'a mut C) -> Self {
        Blaster {
            p,
            aig,
            cache,
            memo: vec![None; p.bv.len()],
            formulas: vec![None; p.bools.len()],
        }
    }

    /// `bitblastWithCache.goCache`, or `go` where the root isn't `cached`: the boolean structure, each formula of it
    /// once.
    fn blast_bool(&mut self, root: BoolId, cached: bool) -> Fanin {
        // A frame is a node whose operands' results accumulate in `vals`.
        let mut stack: Vec<(BoolId, usize)> = vec![(root, 0)];
        let mut vals: Vec<Fanin> = Vec::new();
        while let Some(&(id, next)) = stack.last() {
            let cached = cached || stack.len() > 1;
            if cached && next == 0 {
                // `goCache`: the cache first, the operands only on a miss.
                let known = self.formulas[id as usize].or_else(|| self.cache.get_bool(id));
                if let Some(r) = known {
                    self.formulas[id as usize] = Some(r);
                    stack.pop();
                    vals.push(r);
                    continue;
                }
            }
            let node = self.p.bool_node(id);
            let (kids, nkids): ([BoolId; 3], usize) = match node {
                BoolNode::Literal(_) | BoolNode::Const(_) => ([0; 3], 0),
                BoolNode::Not(e) => ([e, 0, 0], 1),
                BoolNode::Gate(_, l, r) => ([l, r, 0], 2),
                BoolNode::Ite(d, l, r) => ([d, l, r], 3),
            };
            stack.pop();
            if next < nkids {
                stack.extend([(id, next + 1), (kids[next], 0)]);
                continue;
            }
            let out = match node {
                BoolNode::Literal(pred) => self.blast_pred(pred),
                BoolNode::Const(b) => Fanin::constant(b),
                BoolNode::Not(_) => vals.pop().expect("an operand").not(),
                BoolNode::Gate(g, _, _) => {
                    let r = vals.pop().expect("an operand");
                    let l = vals.pop().expect("an operand");
                    match g {
                        GateOp::And => self.aig.mk_and(l, r),
                        GateOp::Xor => self.aig.mk_xor(l, r),
                        GateOp::Beq => self.aig.mk_beq(l, r),
                        GateOp::Or => self.aig.mk_or(l, r),
                    }
                }
                BoolNode::Ite(..) => {
                    let r = vals.pop().expect("an operand");
                    let l = vals.pop().expect("an operand");
                    let d = vals.pop().expect("an operand");
                    self.aig.mk_if(d, l, r)
                }
            };
            if cached {
                self.cache.insert_bool(id, out);
                self.formulas[id as usize] = Some(out);
            }
            vals.push(out);
        }
        vals.pop().expect("the root's value")
    }

    /// `BVPred.bitblast`.
    fn blast_pred(&mut self, pred: Pred) -> Fanin {
        match pred {
            Pred::Bin { lhs, op, rhs } => {
                let l = self.blast_bv(lhs);
                let r = self.blast_bv(rhs);
                match op {
                    BinPred::Eq => mk_eq(&mut *self.aig, &l, &r),
                    BinPred::Ult => mk_ult(&mut *self.aig, &l, &r),
                }
            }
            Pred::GetLsbD { expr, idx } => {
                let v = self.blast_bv(expr);
                // `blastGetLsbD`
                if idx < v.len() as u64 {
                    v[idx as usize]
                } else {
                    Fanin::constant(false)
                }
            }
        }
    }

    /// `BVExpr.bitblast` (`goCache`): the expression's bits, from the cache when an equal
    /// expression was blasted before; operands left to right before their node.
    fn blast_bv(&mut self, root: BvId) -> Vec<Fanin> {
        if let Some(v) = &self.memo[root as usize] {
            return v.clone();
        }
        let mut stack: Vec<(BvId, bool)> = vec![(root, false)];
        while let Some((id, expanded)) = stack.pop() {
            if self.memo[id as usize].is_some() {
                continue;
            }
            let p = self.p;
            let node = p.bv_node(id);
            if !expanded {
                // `goCache`: the cache first, the operands only on a miss.
                if let Some(v) = self.cache.get(id) {
                    self.memo[id as usize] = Some(v);
                    continue;
                }
                stack.push((id, true));
                let (ops, n) = node.operands();
                for &op in ops[..n].iter().rev() {
                    if self.memo[op as usize].is_none() {
                        stack.push((op, false));
                    }
                }
                continue;
            }
            let v = self.blast_node(node);
            self.cache.insert(id, &v);
            self.memo[id as usize] = Some(v);
        }
        self.memo[root as usize].clone().expect("blasted")
    }

    fn operand(&self, id: BvId) -> &[Fanin] {
        self.memo[id as usize]
            .as_deref()
            .expect("an operand blasted first")
    }

    /// `bitblast.go` for one node whose operands are blasted.
    fn blast_node(&mut self, node: &BvNode) -> Vec<Fanin> {
        match *node {
            BvNode::Var { w, idx } => {
                // `blastVar`
                (0..w)
                    .map(|curr| {
                        self.aig.mk_atom(BvBit {
                            var: idx,
                            w,
                            idx: curr,
                        })
                    })
                    .collect()
            }
            BvNode::Const { w, ref limbs } => blast_const_limbs(w, limbs),
            BvNode::Bin { lhs, op, rhs, .. } => {
                let l = self.operand(lhs).to_vec();
                let r = self.operand(rhs).to_vec();
                let aig = &mut *self.aig;
                match op {
                    BinOp::And => aig.zip(&l, &r, |a, x, y| a.mk_and(x, y)),
                    BinOp::Or => aig.zip(&l, &r, |a, x, y| a.mk_or(x, y)),
                    BinOp::Xor => aig.zip(&l, &r, |a, x, y| a.mk_xor(x, y)),
                    BinOp::Add => blast_add(aig, &l, &r),
                    BinOp::Mul => blast_mul(aig, &l, &r),
                    BinOp::Udiv => blast_udiv(aig, &l, &r),
                    BinOp::Umod => blast_umod(aig, &l, &r),
                }
            }
            BvNode::Un { op, expr, .. } => {
                let e = self.operand(expr).to_vec();
                let aig = &mut *self.aig;
                match op {
                    UnOp::Not => blast_not(&e),
                    UnOp::RotateLeft { by, .. } => blast_rotate_left(&e, by),
                    UnOp::RotateRight { by, .. } => blast_rotate_right(&e, by),
                    UnOp::ArithShiftRightConst { n } => blast_arith_shift_right_const(&e, n),
                    UnOp::Reverse => e.iter().rev().copied().collect(),
                    UnOp::Clz => blast_clz(aig, &e),
                    UnOp::Cpop => blast_cpop(aig, &e),
                }
            }
            BvNode::Append { lhs, rhs, .. } => {
                // `blastAppend`: the right operand's bits are the low ones.
                let mut v = self.operand(rhs).to_vec();
                v.extend_from_slice(self.operand(lhs));
                v
            }
            BvNode::Replicate { n, expr, .. } => {
                let e = self.operand(expr);
                // No bits, however many times.
                let n = if e.is_empty() { 0 } else { n as usize };
                e.repeat(n)
            }
            BvNode::Extract {
                start, len, expr, ..
            } => blast_extract(self.operand(expr), start, len),
            BvNode::ShiftLeft { lhs, rhs, .. } => {
                let l = self.operand(lhs).to_vec();
                let r = self.operand(rhs).to_vec();
                blast_arbitrary_shift(&mut *self.aig, &l, &r, Shift::Left)
            }
            BvNode::ShiftRight { lhs, rhs, .. } => {
                let l = self.operand(lhs).to_vec();
                let r = self.operand(rhs).to_vec();
                blast_arbitrary_shift(&mut *self.aig, &l, &r, Shift::Right)
            }
            BvNode::ArithShiftRight { lhs, rhs, .. } => {
                let l = self.operand(lhs).to_vec();
                let r = self.operand(rhs).to_vec();
                blast_arbitrary_shift(&mut *self.aig, &l, &r, Shift::Arith)
            }
        }
    }
}

/// Bit `i` of a little-endian limb vector.
fn bit(limbs: &[u64], i: u64) -> bool {
    let (word, off) = ((i / 64) as usize, i % 64);
    word < limbs.len() && (limbs[word] >> off) & 1 != 0
}

/// `blastConst` of a value given by its limbs: one constant reference per bit.
fn blast_const_limbs(w: u64, limbs: &[u64]) -> Vec<Fanin> {
    (0..w).map(|i| Fanin::constant(bit(limbs, i))).collect()
}

/// `blastConst aig (v : BitVec w)` for a small natural `v` (taken modulo `2 ^ w`).
fn blast_const(w: u64, v: u64) -> Vec<Fanin> {
    blast_const_limbs(w, &[v])
}

/// `blastNot`: `RefVec.map` of `mkNotCached`.
fn blast_not(v: &[Fanin]) -> Vec<Fanin> {
    v.iter().map(|r| r.not()).collect()
}

/// `blastExtract`: `len` bits from `start`, `false` past the end.
fn blast_extract(v: &[Fanin], start: u64, len: u64) -> Vec<Fanin> {
    (0..len)
        .map(|curr| match start.checked_add(curr) {
            Some(i) if i < v.len() as u64 => v[i as usize],
            _ => Fanin::constant(false),
        })
        .collect()
}

/// `blastZeroExtend`: the first `new_width` bits, `false` past the end.
fn blast_zero_extend(v: &[Fanin], new_width: u64) -> Vec<Fanin> {
    blast_extract(v, 0, new_width)
}

/// `blastRotateLeft` by a distance already reduced modulo the width.
fn blast_rotate_left(v: &[Fanin], d: u64) -> Vec<Fanin> {
    let w = v.len() as u64;
    (0..w)
        .map(|curr| {
            if curr < d {
                v[(w - d + curr) as usize]
            } else {
                v[(curr - d) as usize]
            }
        })
        .collect()
}

/// `blastRotateRight` by a distance already reduced modulo the width.
fn blast_rotate_right(v: &[Fanin], d: u64) -> Vec<Fanin> {
    let w = v.len() as u64;
    (0..w)
        .map(|curr| {
            if curr < w - d {
                v[(d + curr) as usize]
            } else {
                v[(curr - (w - d)) as usize]
            }
        })
        .collect()
}

/// `blastShiftLeftConst`.
fn blast_shift_left_const(v: &[Fanin], distance: u64) -> Vec<Fanin> {
    (0..v.len() as u64)
        .map(|curr| {
            if curr < distance {
                Fanin::constant(false)
            } else {
                v[(curr - distance) as usize]
            }
        })
        .collect()
}

/// `blastShiftRightConst`.
fn blast_shift_right_const(v: &[Fanin], distance: u64) -> Vec<Fanin> {
    let w = v.len() as u64;
    (0..w)
        .map(|curr| match distance.checked_add(curr) {
            Some(i) if i < w => v[i as usize],
            _ => Fanin::constant(false),
        })
        .collect()
}

/// `blastArithShiftRightConst`.
fn blast_arith_shift_right_const(v: &[Fanin], distance: u64) -> Vec<Fanin> {
    let w = v.len() as u64;
    (0..w)
        .map(|curr| match distance.checked_add(curr) {
            Some(i) if i < w => v[i as usize],
            _ => v[(w - 1) as usize],
        })
        .collect()
}

#[derive(Clone, Copy)]
enum Shift {
    Left,
    Right,
    Arith,
}

/// `blastShiftLeft`, `blastShiftRight` and `blastArithShiftRight`: one `twoPowShift` stage per
/// distance bit, the stage for bit `pow` shifting by `2 ^ pow` when the bit is set.
fn blast_arbitrary_shift<G: AigOps>(
    aig: &mut G,
    input: &[Fanin],
    distance: &[Fanin],
    kind: Shift,
) -> Vec<Fanin> {
    let n = distance.len() as u64;
    if n == 0 {
        return input.to_vec();
    }
    let two_pow_shift = |aig: &mut G, lhs: &[Fanin], pow: u64| -> Vec<Fanin> {
        if pow < n {
            // `2 ^ pow` saturated: past 63 it exceeds every width.
            let d = if pow < 64 { 1u64 << pow } else { u64::MAX };
            let shifted = match kind {
                Shift::Left => blast_shift_left_const(lhs, d),
                Shift::Right => blast_shift_right_const(lhs, d),
                Shift::Arith => blast_arith_shift_right_const(lhs, d),
            };
            aig.ite_vec(distance[pow as usize], &shifted, lhs)
        } else {
            lhs.to_vec()
        }
    };
    let mut acc = two_pow_shift(aig, input, 0);
    let mut curr = 0;
    while curr < n - 1 {
        acc = two_pow_shift(aig, &acc, curr + 1);
        curr += 1;
    }
    acc
}

/// `mkFullAdderOut`: `(lhs ^ rhs) ^ cin`.
fn mk_full_adder_out<G: AigOps>(aig: &mut G, lhs: Fanin, rhs: Fanin, cin: Fanin) -> Fanin {
    let sub = aig.mk_xor(lhs, rhs);
    aig.mk_xor(sub, cin)
}

/// `mkFullAdderCarry`: `((lhs ^ rhs) ∧ cin) ∨ (lhs ∧ rhs)`.
fn mk_full_adder_carry<G: AigOps>(aig: &mut G, lhs: Fanin, rhs: Fanin, cin: Fanin) -> Fanin {
    let sub = aig.mk_xor(lhs, rhs);
    let lor = aig.mk_and(sub, cin);
    let ror = aig.mk_and(lhs, rhs);
    aig.mk_or(lor, ror)
}

/// `blastAdd`: a ripple-carry adder, the operand with fewer constant bits on the left.
fn blast_add<G: AigOps>(aig: &mut G, lhs: &[Fanin], rhs: &[Fanin]) -> Vec<Fanin> {
    let (lhs, rhs) = if aig.count_known(lhs) < aig.count_known(rhs) {
        (lhs, rhs)
    } else {
        (rhs, lhs)
    };
    let mut cin = Fanin::constant(false);
    let mut out = Vec::with_capacity(lhs.len());
    for i in 0..lhs.len() {
        // `mkFullAdder`: the sum bit, then the carry.
        let o = mk_full_adder_out(aig, lhs[i], rhs[i], cin);
        let c = mk_full_adder_carry(aig, lhs[i], rhs[i], cin);
        out.push(o);
        cin = c;
    }
    out
}

/// `blastMul`: shift-and-add over the right operand's bits (the one with more constant bits), a
/// constant `false` bit skipped.
fn blast_mul<G: AigOps>(aig: &mut G, lhs: &[Fanin], rhs: &[Fanin]) -> Vec<Fanin> {
    let (lhs, rhs) = if aig.count_known(lhs) < aig.count_known(rhs) {
        (lhs, rhs)
    } else {
        (rhs, lhs)
    };
    let w = lhs.len();
    if w == 0 {
        return Vec::new();
    }
    let zero = blast_const(w as u64, 0);
    let mut acc = aig.ite_vec(rhs[0], lhs, &zero);
    for (curr, &bit) in rhs.iter().enumerate().skip(1) {
        if aig.is_constant(bit, false) {
            continue;
        }
        let shifted = blast_shift_left_const(lhs, curr as u64);
        let added = blast_add(aig, &acc, &shifted);
        acc = aig.ite_vec(bit, &added, &acc);
    }
    acc
}

/// `blastNeg`: `~x + 1`.
fn blast_neg<G: AigOps>(aig: &mut G, v: &[Fanin]) -> Vec<Fanin> {
    let not = blast_not(v);
    let one = blast_const(v.len() as u64, 1);
    blast_add(aig, &not, &one)
}

/// `blastSub`: `lhs + -rhs`.
fn blast_sub<G: AigOps>(aig: &mut G, lhs: &[Fanin], rhs: &[Fanin]) -> Vec<Fanin> {
    let neg = blast_neg(aig, rhs);
    blast_add(aig, lhs, &neg)
}

/// `BVPred.mkEq`: the conjunction, from `true`, of the bitwise equalities.
fn mk_eq<G: AigOps>(aig: &mut G, lhs: &[Fanin], rhs: &[Fanin]) -> Fanin {
    let bits = aig.zip(lhs, rhs, |a, x, y| a.mk_beq(x, y));
    aig.fold(&bits, |a, x, y| a.mk_and(x, y))
}

/// `BVPred.mkUlt`: no carry out of `lhs + ~rhs + 1` (`mkOverflowBit`).
fn mk_ult<G: AigOps>(aig: &mut G, lhs: &[Fanin], rhs: &[Fanin]) -> Fanin {
    let rhs_not = blast_not(rhs);
    let mut cin = Fanin::constant(true);
    for i in 0..lhs.len() {
        cin = mk_full_adder_carry(aig, lhs[i], rhs_not[i], cin);
    }
    cin.not()
}

/// `blastUdiv.blastShiftConcat`: `bit` followed by all but the top bit of `v`.
fn blast_shift_concat(v: &[Fanin], bit: Fanin) -> Vec<Fanin> {
    let mut new = Vec::with_capacity(v.len() + 1);
    new.push(bit);
    new.extend_from_slice(v);
    blast_zero_extend(&new, v.len() as u64)
}

/// `blastUdiv.go aig w n d w 0 zero zero`: `w` steps of `blastDivSubtractShift` from a zero
/// quotient and remainder (its `wr` counter feeds no circuit), the dividend's bits from the top.
fn blast_udiv_go<G: AigOps>(aig: &mut G, n: &[Fanin], d: &[Fanin]) -> (Vec<Fanin>, Vec<Fanin>) {
    let w = n.len();
    let mut q = blast_const(w as u64, 0);
    let mut r = q.clone();
    for wn in (0..w).rev() {
        // `blastDivSubtractShift`
        let r2 = blast_shift_concat(&r, n[wn]);
        let pos_q = blast_shift_concat(&q, Fanin::constant(false));
        let neg_q = blast_shift_concat(&q, Fanin::constant(true));
        let neg_r = blast_sub(aig, &r2, d);
        let discr = mk_ult(aig, &r2, d);
        q = aig.ite_vec(discr, &pos_q, &neg_q);
        r = aig.ite_vec(discr, &r2, &neg_r);
    }
    (q, r)
}

/// `blastUdiv`: the shift-subtract quotient, `0` for a zero divisor.
fn blast_udiv<G: AigOps>(aig: &mut G, lhs: &[Fanin], rhs: &[Fanin]) -> Vec<Fanin> {
    let w = lhs.len() as u64;
    let zero = blast_const(w, 0);
    let discr = mk_eq(aig, rhs, &zero);
    let (q, _) = blast_udiv_go(aig, lhs, rhs);
    aig.ite_vec(discr, &zero, &q)
}

/// `blastUmod`: the shift-subtract remainder, `lhs` for a zero divisor.
fn blast_umod<G: AigOps>(aig: &mut G, lhs: &[Fanin], rhs: &[Fanin]) -> Vec<Fanin> {
    let zero = blast_const(lhs.len() as u64, 0);
    let discr = mk_eq(aig, rhs, &zero);
    let (_, r) = blast_udiv_go(aig, lhs, rhs);
    aig.ite_vec(discr, lhs, &r)
}

/// `blastClz`: from `w`, each bit from the lowest up selecting `w - 1 - curr` when set.
fn blast_clz<G: AigOps>(aig: &mut G, x: &[Fanin]) -> Vec<Fanin> {
    let w = x.len() as u64;
    let mut acc = blast_const(w, w);
    for curr in 0..w {
        let lhs = blast_const(w, w - 1 - curr);
        acc = aig.ite_vec(x[curr as usize], &lhs, &acc);
    }
    acc
}

/// `blastCpop`: each bit zero-extended to `w` bits (`blastExtractAndExtend`), then summed by a
/// tree of adders (`blastCpopTree`).
fn blast_cpop<G: AigOps>(aig: &mut G, x: &[Fanin]) -> Vec<Fanin> {
    let w = x.len() as u64;
    if w > 1 {
        let mut layer: Vec<Fanin> = Vec::with_capacity((w * w) as usize);
        for idx in 0..w {
            let bit = blast_extract(x, idx, 1);
            layer.extend(blast_zero_extend(&bit, w));
        }
        let mut len = w;
        while len > 1 {
            // `blastCpopLayer`: pairs added in order, a missing second operand `false`.
            let mut new_layer: Vec<Fanin> = Vec::new();
            let mut iter = 0u64;
            while iter * 2 < len {
                let op1 = blast_extract(&layer, 2 * iter * w, w);
                let op2 = blast_extract(&layer, (2 * iter + 1) * w, w);
                let add = blast_add(aig, &op1, &op2);
                new_layer.extend_from_slice(&add);
                iter += 1;
            }
            layer = new_layer;
            len = len.div_ceil(2);
        }
        layer
    } else {
        // `w = 1`: the bit itself; `w = 0`: no bits.
        x.to_vec()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::aig::Nodes as _;

    fn var(p: &mut Problem, w: u64, idx: u64) -> BvId {
        p.bv(BvNode::Var { w, idx })
    }

    /// spec 028 FR9: structurally equal expressions share an id, so the second use of `x + y`
    /// costs no gate.
    #[test]
    fn equal_expressions_are_blasted_once() {
        let mut p = Problem::new();
        let x = var(&mut p, 4, 0);
        let y = var(&mut p, 4, 1);
        let s1 = p.bv(BvNode::Bin {
            w: 4,
            lhs: x,
            op: BinOp::Add,
            rhs: y,
        });
        let s2 = p.bv(BvNode::Bin {
            w: 4,
            lhs: x,
            op: BinOp::Add,
            rhs: y,
        });
        assert_eq!(s1, s2);
        let e = p.bool(BoolNode::Literal(Pred::Bin {
            lhs: s1,
            op: BinPred::Eq,
            rhs: s2,
        }));
        let (aig, out) = bitblast(&p, e);
        // `x + y = x + y` folds to `true` through `mkBEqCached`'s equal-inputs rule.
        assert_eq!(out, Fanin::constant(true));
        assert!(aig.size() > 9);
    }

    /// spec 028 FR9: shifts by a symbolic distance stage `2 ^ pow` shifts, saturating past 63
    /// bits of distance.
    #[test]
    fn wide_shift_distances_saturate() {
        let v: Vec<Fanin> = (1..=4).map(|g| Fanin::new(g, false)).collect();
        assert_eq!(
            blast_shift_left_const(&v, u64::MAX),
            vec![Fanin::constant(false); 4]
        );
        assert_eq!(blast_shift_right_const(&v, 1)[3], Fanin::constant(false));
        assert_eq!(blast_arith_shift_right_const(&v, u64::MAX), vec![v[3]; 4]);
        assert_eq!(blast_rotate_left(&v, 1), vec![v[3], v[0], v[1], v[2]]);
        assert_eq!(blast_rotate_right(&v, 1), vec![v[1], v[2], v[3], v[0]]);
        assert_eq!(
            blast_shift_concat(&v, Fanin::constant(true))[0],
            Fanin::constant(true)
        );
    }
}
