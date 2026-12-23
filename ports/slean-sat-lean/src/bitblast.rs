//! `bv_decide`'s bitblasting by slean-sat's flat bitblaster (spec 028 FR9): a `BVLogicalExpr`
//! read once into slean-sat's arenas, bitblasted to a flat AIG with exactly the nodes of
//! `Std.Tactic.BVDecide`'s bitblaster, and turned into CNF with exactly `AIG.toCNF`'s clauses,
//! with no Lean object built in between.
//!
//! - `Std.Tactic.BVDecide.Reflect.verifyBVExpr` (src/Std/Tactic/BVDecide/Reflect.lean, Copyright
//!   (c) 2024 Lean FRO, LLC, Apache 2.0), which `bv_decide`'s proof term evaluates: the CNF goes
//!   straight into the flat LRAT buffer, then the certificate, then the check.
//! - [`read`] and [`slean_sat::bitblast::bitblast`] for the tactic's own bitblasting
//!   (`lratBitblaster`).
//!
//! Every verdict is Lean's. A vector of more than 2^32 bits, or a formula of 2^32 literals, which takes
//! Lean tens of GiB, has none: the process ends as one out of memory does ([`crate::lrat::give_up`]).

use lean_obj::{LString, Nat as LNat, Value};
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{
    BVBinOp, BVBinPred, BVExpr, BVExprView, BVPred, BVPredView, BVUnOpView,
};
use slean_base::hash::table::FxHashMap;
use slean_sat::aig::Nodes;
use slean_sat::bitblast::{
    BinOp, BinPred, BoolId, BoolNode, BvId, BvNode, GateOp, Pred, Problem, UnOp,
};
use slean_sat::lrat::Nat;

/// `Std.Tactic.BVDecide.BVLogicalExpr`: from v4.37 an inductive of its own (the same
/// constructors, with a computed `hashCode`) instead of `BoolExpr BVPred`.
pub use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr;
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{
    BVLogicalExprView as BoolExprView, Gate,
};

/// The longest vector blasted, in bits: Lean makes an object or more for each.
const LONGEST: u64 = 1 << 32;

/// The width `n`; `None` past [`LONGEST`].
fn width(n: &LNat) -> Option<u64> {
    n.to_small().map(|v| v as u64).filter(|&v| v <= LONGEST)
}

/// The numbers [`Reader`] gives to those past 2^63 start here.
const NAMED: u64 = 1 << 63;

/// `n % m` for `m > 0`.
fn rem(n: &LNat, m: u64) -> u64 {
    n.modulo(&LNat::from_u64(m)).low_u64()
}

/// The little-endian limbs of a constant, without leading zeros.
fn limbs(n: &LNat) -> Vec<u64> {
    match n.to_small() {
        Some(0) => Vec::new(),
        Some(v) => vec![v as u64],
        None => n.limbs().expect("a big number").to_vec(),
    }
}

/// Reads a `BVLogicalExpr` into arenas, each Lean object once; also a predicate at a time, for
/// slean-init's `BVPred.bitblast`, which keeps the first object of each expression to look it
/// up in Lean's `BVExpr.Cache`.
#[derive(Default)]
pub struct Reader {
    p: Problem,
    bv_memo: FxHashMap<usize, BvId>,
    bool_memo: FxHashMap<usize, BoolId>,
    /// The first object read of each expression, by id.
    objs: Vec<BVExpr>,
    /// The object read of each formula, by id.
    bool_objs: Vec<BVLogicalExpr>,
    /// The numbers past 2^63 read that no width bounds: the arenas have `NAMED + i` for the `i`-th.
    big: Vec<LNat>,
    big_ids: FxHashMap<Vec<u64>, u64>,
}

impl Reader {
    fn bv_operands(e: &BVExpr) -> ([&BVExpr; 2], usize) {
        match e.view() {
            BVExprView::Var { .. } | BVExprView::Const { .. } => ([e, e], 0),
            BVExprView::Extract { expr, .. }
            | BVExprView::Un { operand: expr, .. }
            | BVExprView::Replicate { expr, .. } => ([expr, expr], 1),
            BVExprView::Bin { lhs, rhs, .. }
            | BVExprView::Append { lhs, rhs, .. }
            | BVExprView::ShiftLeft { lhs, rhs, .. }
            | BVExprView::ShiftRight { lhs, rhs, .. }
            | BVExprView::ArithShiftRight { lhs, rhs, .. } => ([lhs, rhs], 2),
            BVExprView::_Phantom(..) => unreachable!(),
        }
    }

    /// What the arenas have for the number `n`: itself below 2^63 (Lean's boxed numbers), else one from
    /// there on, the same for equal numbers.
    fn number(&mut self, n: &LNat) -> u64 {
        if let Some(v) = n.to_small() {
            return v as u64;
        }
        let next = NAMED + self.big.len() as u64;
        let id = *self.big_ids.entry(limbs(n)).or_insert(next);
        if id == next {
            self.big.push(n.clone());
        }
        id
    }

    /// The number the arenas have `n` for ([`Reader::number`]): a variable's index.
    pub fn number_of(&self, n: u64) -> LNat {
        match n.checked_sub(NAMED) {
            Some(i) => self.big[i as usize].clone(),
            None => LNat::from_u64(n),
        }
    }

    /// The id of `root` (and of every subexpression), `None` for a vector past [`LONGEST`].
    pub fn bv(&mut self, root: &BVExpr) -> Option<BvId> {
        let mut stack: Vec<(&BVExpr, bool)> = vec![(root, false)];
        while let Some((e, expanded)) = stack.pop() {
            let addr = e.as_obj().addr();
            if self.bv_memo.contains_key(&addr) {
                continue;
            }
            let (ops, n) = Self::bv_operands(e);
            if !expanded {
                stack.push((e, true));
                for op in ops[..n].iter().rev() {
                    if !self.bv_memo.contains_key(&op.as_obj().addr()) {
                        stack.push((op, false));
                    }
                }
                continue;
            }
            let id = |r: &Reader, o: &BVExpr| r.bv_memo[&o.as_obj().addr()];
            let node = match e.view() {
                BVExprView::Var { w, idx } => BvNode::Var {
                    w: width(w)?,
                    idx: self.number(idx),
                },
                BVExprView::Const { w, val } => BvNode::Const {
                    w: width(w)?,
                    limbs: limbs(<LNat as Value>::cast_ref(val.as_obj())),
                },
                BVExprView::Extract {
                    w,
                    start,
                    len,
                    expr,
                } => BvNode::Extract {
                    w: width(w)?,
                    start: self.number(start),
                    len: width(len)?,
                    expr: id(self, expr),
                },
                BVExprView::Bin { w, lhs, op, rhs } => BvNode::Bin {
                    w: width(w)?,
                    lhs: id(self, lhs),
                    op: match op {
                        BVBinOp::And => BinOp::And,
                        BVBinOp::Or => BinOp::Or,
                        BVBinOp::Xor => BinOp::Xor,
                        BVBinOp::Add => BinOp::Add,
                        BVBinOp::Mul => BinOp::Mul,
                        BVBinOp::Udiv => BinOp::Udiv,
                        BVBinOp::Umod => BinOp::Umod,
                    },
                    rhs: id(self, rhs),
                },
                BVExprView::Un { w, op, operand } => {
                    let w = width(w)?;
                    let by = |n: &LNat| if w == 0 { 0 } else { rem(n, w) };
                    BvNode::Un {
                        w,
                        op: match op.view() {
                            BVUnOpView::Not => UnOp::Not,
                            BVUnOpView::RotateLeft { n } => UnOp::RotateLeft {
                                by: by(n),
                                n: self.number(n),
                            },
                            BVUnOpView::RotateRight { n } => UnOp::RotateRight {
                                by: by(n),
                                n: self.number(n),
                            },
                            BVUnOpView::ArithShiftRightConst { n } => {
                                UnOp::ArithShiftRightConst { n: self.number(n) }
                            }
                            BVUnOpView::Reverse => UnOp::Reverse,
                            BVUnOpView::Clz => UnOp::Clz,
                            BVUnOpView::Cpop => UnOp::Cpop,
                            BVUnOpView::_Phantom(..) => unreachable!(),
                        },
                        expr: id(self, operand),
                    }
                }
                BVExprView::Append { l, r, w, lhs, rhs } => BvNode::Append {
                    l: width(l)?,
                    r: width(r)?,
                    w: width(w)?,
                    lhs: id(self, lhs),
                    rhs: id(self, rhs),
                },
                BVExprView::Replicate {
                    w,
                    w_prime,
                    n,
                    expr,
                } => BvNode::Replicate {
                    w: width(w)?,
                    w2: width(w_prime)?,
                    n: self.number(n),
                    expr: id(self, expr),
                },
                BVExprView::ShiftLeft { m, n, lhs, rhs } => BvNode::ShiftLeft {
                    m: width(m)?,
                    n: width(n)?,
                    lhs: id(self, lhs),
                    rhs: id(self, rhs),
                },
                BVExprView::ShiftRight { m, n, lhs, rhs } => BvNode::ShiftRight {
                    m: width(m)?,
                    n: width(n)?,
                    lhs: id(self, lhs),
                    rhs: id(self, rhs),
                },
                BVExprView::ArithShiftRight { m, n, lhs, rhs } => BvNode::ArithShiftRight {
                    m: width(m)?,
                    n: width(n)?,
                    lhs: id(self, lhs),
                    rhs: id(self, rhs),
                },
                BVExprView::_Phantom(..) => unreachable!(),
            };
            let id = self.p.bv(node);
            if id as usize == self.objs.len() {
                self.objs.push(e.clone());
            }
            self.bv_memo.insert(addr, id);
        }
        Some(self.bv_memo[&root.as_obj().addr()])
    }

    /// `p` with its operands read, `None` for a vector past [`LONGEST`].
    pub fn pred(&mut self, p: &BVPred) -> Option<Pred> {
        Some(match p.view() {
            BVPredView::Bin { lhs, op, rhs, .. } => Pred::Bin {
                lhs: self.bv(lhs)?,
                op: match op {
                    BVBinPred::Eq => BinPred::Eq,
                    BVBinPred::Ult => BinPred::Ult,
                },
                rhs: self.bv(rhs)?,
            },
            BVPredView::GetLsbD { expr, idx, .. } => Pred::GetLsbD {
                expr: self.bv(expr)?,
                idx: self.number(idx),
            },
            BVPredView::_Phantom(..) => unreachable!(),
        })
    }

    fn bool_operands(e: &BVLogicalExpr) -> ([&BVLogicalExpr; 3], usize) {
        match e.view() {
            BoolExprView::Literal { .. } | BoolExprView::Const { .. } => ([e, e, e], 0),
            BoolExprView::Not { a0 } => ([a0, a0, a0], 1),
            BoolExprView::Gate { a1, a2, .. } => ([a1, a2, a2], 2),
            BoolExprView::Ite { a0, a1, a2 } => ([a0, a1, a2], 3),
            BoolExprView::_Phantom(..) => unreachable!(),
        }
    }

    fn boolean(&mut self, root: &BVLogicalExpr) -> Option<BoolId> {
        let mut stack: Vec<(&BVLogicalExpr, bool)> = vec![(root, false)];
        while let Some((e, expanded)) = stack.pop() {
            let addr = e.as_obj().addr();
            if self.bool_memo.contains_key(&addr) {
                continue;
            }
            let (ops, n) = Self::bool_operands(e);
            if !expanded {
                stack.push((e, true));
                for op in ops[..n].iter().rev() {
                    if !self.bool_memo.contains_key(&op.as_obj().addr()) {
                        stack.push((op, false));
                    }
                }
                continue;
            }
            let id = |r: &Reader, o: &BVLogicalExpr| r.bool_memo[&o.as_obj().addr()];
            let node = match e.view() {
                BoolExprView::Literal { a0 } => BoolNode::Literal(self.pred(a0)?),
                BoolExprView::Const { a0 } => BoolNode::Const(a0),
                BoolExprView::Not { a0 } => BoolNode::Not(id(self, a0)),
                BoolExprView::Gate { a0, a1, a2 } => BoolNode::Gate(
                    match a0 {
                        Gate::And => GateOp::And,
                        Gate::Xor => GateOp::Xor,
                        Gate::Beq => GateOp::Beq,
                        Gate::Or => GateOp::Or,
                    },
                    id(self, a1),
                    id(self, a2),
                ),
                BoolExprView::Ite { a0, a1, a2 } => {
                    BoolNode::Ite(id(self, a0), id(self, a1), id(self, a2))
                }
                BoolExprView::_Phantom(..) => unreachable!(),
            };
            let id = self.p.bool(node);
            debug_assert_eq!(id as usize, self.bool_objs.len());
            self.bool_objs.push(e.clone());
            self.bool_memo.insert(addr, id);
        }
        Some(self.bool_memo[&root.as_obj().addr()])
    }
}

impl Reader {
    /// The arenas read so far.
    pub fn problem(&self) -> &Problem {
        &self.p
    }

    /// The first object read of the expression `id`.
    pub fn bv_obj(&self, id: BvId) -> &BVExpr {
        &self.objs[id as usize]
    }

    /// The object read of the formula `id`.
    pub fn bool_obj(&self, id: BoolId) -> &BVLogicalExpr {
        &self.bool_objs[id as usize]
    }
}

/// `expr` read into slean-sat's arenas, with its root; `None` for a vector past [`LONGEST`].
pub fn read(expr: &BVLogicalExpr) -> Option<(Reader, BoolId)> {
    let mut r = Reader::default();
    let root = r.boolean(expr)?;
    Some((r, root))
}

/// Ends the process, for a vector past [`LONGEST`].
pub fn too_long() -> ! {
    crate::lrat::give_up("a bit vector of more than 2^32 bits")
}

/// The verdict of `verifyBVExpr`, or none (spec 028 FR3).
fn verify_flat(bv: &BVLogicalExpr, cert: &LString) -> bool {
    let (r, root) = read(bv).unwrap_or_else(|| too_long());
    let (aig, out) = slean_sat::bitblast::bitblast(r.problem(), root);
    let bytes = cert.as_str().as_bytes();
    // (Every atom of the formula is a node.)
    let mut prob = slean_sat::lrat::Problem::with_capacity(8 * aig.size(), bytes.len() / 3)
        .with_atoms(aig.size());
    let mut clauses = 0u64;
    aig.to_cnf(out, |c| {
        clauses += 1;
        let lits = c.iter().map(|&(v, b)| (Nat::Small(v), b));
        crate::lrat::known(prob.push_formula_clause(lits));
    });
    // spec 001 FR5: a heartbeat per node and per clause, where Lean's bitblaster allocates
    // several objects for each.
    lean_obj::charge(aig.size() as u64 + clauses);
    crate::lrat::parsed(bytes, &mut prob) && crate::lrat::check_charged(prob)
}

/// `verifyBVExpr` certificate parameter: owned `LString` in >= v4.36, borrowed `&LString` in
/// <= v4.35 (spec 036 FR4).
type CertArg<'a> = LString;

/// `Reflect.verifyBVExpr bv cert`: `verifyCert (AIG.toCNF bv.bitblast.relabelNat) cert`.
/// `relabelNat` only renames the atoms, which `toCNF` never reads (its variables are node
/// indices), so the flat AIG's CNF is the one `verifyCert` gets.
#[lean_obj::lean_export("Std.Tactic.BVDecide.Reflect.verifyBVExpr", boxed)]
pub fn verify_bv_expr(bv: BVLogicalExpr, cert: CertArg<'_>) -> bool {
    let cert_ref: &LString = &cert;
    verify_flat(&bv, cert_ref)
}
