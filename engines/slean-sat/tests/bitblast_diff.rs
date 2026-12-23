//! The flat bitblaster against Lean's own compiled `Std.Tactic.BVDecide` bitblaster (spec 028
//! FR9): random `BVLogicalExpr`s over every operation, with shared subexpressions, constants that
//! trigger the AIG's folding, widths from 0, out-of-range indices and huge distances, bitblasted
//! and turned into CNF by both; the AIG sizes and the DIMACS texts must be equal. Runs Lean
//! v4.37.0's `lean` (the branch's release) (`$LEAN_SYSROOT/bin/lean`, or `SLEAN_SAT_LEAN`), and is skipped without one;
//! `SLEAN_SAT_CASES` runs more cases than the default, which is sized for CI.

mod common;

use slean_base::random::Random;
use slean_sat::aig::Nodes as _;
use slean_sat::bitblast::{
    BinOp, BinPred, BoolId, BoolNode, BvId, BvNode, GateOp, Pred, Problem, UnOp, bitblast,
};
use slean_sat::lrat::DimacsWriter;

/// A random expression generator writing the Lean text and the [`Problem`] side by side.
struct Gen<'a> {
    rng: &'a mut Random,
    p: Problem,
    /// Expressions made so far, for reuse: (width, text, id).
    pool: Vec<(u64, String, BvId)>,
}

impl Gen<'_> {
    fn width(&mut self) -> u64 {
        match self.rng.below(10) {
            0 => 0,
            1..=6 => 1 + self.rng.below(5),
            7 | 8 => 6 + self.rng.below(5),
            _ => *self.rng.pick(&[12, 16, 24]),
        }
    }

    /// A value for a `w`-bit constant (`w ≤ 128`), leaning to all-zeros and all-ones.
    fn value(&mut self, w: u64) -> u128 {
        let mask = if w >= 128 {
            u128::MAX
        } else {
            (1u128 << w) - 1
        };
        match self.rng.below(5) {
            0 => 0,
            1 => mask,
            2 => 1 & mask,
            _ => ((self.rng.bits() as u128) << 64 | self.rng.bits() as u128) & mask,
        }
    }

    /// A distance: small, around the width, or beyond 64 bits.
    fn distance(&mut self, w: u64) -> u128 {
        match self.rng.below(6) {
            0 => 1u128 << (64 + self.rng.below(10)),
            1 => (w as u128) * (1 + self.rng.below(3) as u128) + self.rng.below(3) as u128,
            _ => self.rng.below(w + 3) as u128,
        }
    }

    fn bv(&mut self, w: u64, depth: u32) -> (String, BvId) {
        if self.rng.chance(1, 4) {
            let same: Vec<usize> = (0..self.pool.len())
                .filter(|&i| self.pool[i].0 == w)
                .collect();
            if !same.is_empty() {
                let i = *self.rng.pick(&same);
                let (_, t, id) = &self.pool[i];
                return (t.clone(), *id);
            }
        }
        let leaf = depth == 0 || self.rng.chance(1, 4);
        let (t, id) = if leaf {
            if self.rng.chance(2, 3) {
                let idx = self.rng.below(4);
                (format!("v {w} {idx}"), self.p.bv(BvNode::Var { w, idx }))
            } else {
                let v = self.value(w.min(128));
                let limbs: Vec<u64> = [v as u64, (v >> 64) as u64]
                    .into_iter()
                    .rev()
                    .skip_while(|&l| l == 0)
                    .collect::<Vec<_>>()
                    .into_iter()
                    .rev()
                    .collect();
                (format!("c {w} {v}"), self.p.bv(BvNode::Const { w, limbs }))
            }
        } else {
            self.compound(w, depth - 1)
        };
        self.pool.push((w, t.clone(), id));
        (t, id)
    }

    fn compound(&mut self, w: u64, d: u32) -> (String, BvId) {
        match self.rng.below(8) {
            0 => {
                let wi = self.rng.below(w + 5);
                let start = match self.rng.below(5) {
                    0 => u64::MAX,
                    _ => self.rng.below(wi + 3),
                };
                let (t, e) = self.bv(wi, d);
                let start_text = if start == u64::MAX {
                    "1180591620717411303424".to_string()
                } else {
                    start.to_string()
                };
                (
                    format!("x {start_text} {w} {t}"),
                    self.p.bv(BvNode::Extract {
                        w: wi,
                        start,
                        len: w,
                        expr: e,
                    }),
                )
            }
            1 | 2 => {
                let ops = [
                    BinOp::And,
                    BinOp::Or,
                    BinOp::Xor,
                    BinOp::Add,
                    BinOp::Mul,
                    BinOp::Udiv,
                    BinOp::Umod,
                ];
                let mut k = self.rng.below(7) as usize;
                // Keep multipliers and dividers small.
                if k >= 4 && w > 10 {
                    k = 3;
                }
                let (t1, e1) = self.bv(w, d);
                let (t2, e2) = self.bv(w, d);
                (
                    format!("b {k} {t1} {t2}"),
                    self.p.bv(BvNode::Bin {
                        w,
                        lhs: e1,
                        op: ops[k],
                        rhs: e2,
                    }),
                )
            }
            3 => {
                let k = self.rng.below(7);
                let (op_text, op) = match k {
                    1..=3 => {
                        let n = self.distance(w);
                        let text = format!("u {k} {n}");
                        let by = if w == 0 { 0 } else { (n % w as u128) as u64 };
                        // (one past 2^63 as a reader gives it: these differ in their high halves)
                        let n = match u64::try_from(n) {
                            Ok(v) => v,
                            Err(_) => 1 << 63 | (n >> 64) as u64,
                        };
                        let op = match k {
                            1 => UnOp::RotateLeft { by, n },
                            2 => UnOp::RotateRight { by, n },
                            _ => UnOp::ArithShiftRightConst { n },
                        };
                        (text, op)
                    }
                    0 => ("u 0".to_string(), UnOp::Not),
                    4 => ("u 4".to_string(), UnOp::Reverse),
                    5 => ("u 5".to_string(), UnOp::Clz),
                    _ => ("u 6".to_string(), UnOp::Cpop),
                };
                let (t, e) = self.bv(w, d);
                (
                    format!("{op_text} {t}"),
                    self.p.bv(BvNode::Un { w, op, expr: e }),
                )
            }
            4 => {
                let l = self.rng.below(w + 1);
                let r = w - l;
                let (t1, e1) = self.bv(l, d);
                let (t2, e2) = self.bv(r, d);
                (
                    format!("a {t1} {t2}"),
                    self.p.bv(BvNode::Append {
                        l,
                        r,
                        w,
                        lhs: e1,
                        rhs: e2,
                    }),
                )
            }
            5 => {
                let (wi, n) = if w == 0 {
                    if self.rng.chance(1, 2) {
                        (1 + self.rng.below(3), 0)
                    } else {
                        (0, 2)
                    }
                } else {
                    let divs: Vec<u64> = (1..=4).filter(|n| w.is_multiple_of(*n)).collect();
                    let n = *self.rng.pick(&divs);
                    (w / n, n)
                };
                let (t, e) = self.bv(wi, d);
                (
                    format!("r {n} {t}"),
                    self.p.bv(BvNode::Replicate {
                        w: wi,
                        w2: w,
                        n,
                        expr: e,
                    }),
                )
            }
            _ => {
                let n = self.rng.below(5);
                let (t1, e1) = self.bv(w, d);
                let (t2, e2) = self.bv(n, d);
                let (c, node) = match self.rng.below(3) {
                    0 => (
                        'l',
                        BvNode::ShiftLeft {
                            m: w,
                            n,
                            lhs: e1,
                            rhs: e2,
                        },
                    ),
                    1 => (
                        's',
                        BvNode::ShiftRight {
                            m: w,
                            n,
                            lhs: e1,
                            rhs: e2,
                        },
                    ),
                    _ => (
                        't',
                        BvNode::ArithShiftRight {
                            m: w,
                            n,
                            lhs: e1,
                            rhs: e2,
                        },
                    ),
                };
                (format!("{c} {t1} {t2}"), self.p.bv(node))
            }
        }
    }

    fn pred(&mut self, depth: u32) -> (String, Pred) {
        let w = self.width();
        if self.rng.chance(1, 4) {
            let (t, e) = self.bv(w, depth);
            let idx = self.rng.below(w + 2);
            (format!("B {t} {idx}"), Pred::GetLsbD { expr: e, idx })
        } else {
            let (t1, e1) = self.bv(w, depth);
            let (t2, e2) = self.bv(w, depth);
            let ult = self.rng.chance(1, 2);
            let op = if ult { BinPred::Ult } else { BinPred::Eq };
            (
                format!("P {} {t1} {t2}", ult as u8),
                Pred::Bin {
                    lhs: e1,
                    op,
                    rhs: e2,
                },
            )
        }
    }

    fn boolean(&mut self, depth: u32) -> (String, BoolId) {
        if depth == 0 || self.rng.chance(1, 3) {
            if self.rng.chance(1, 8) {
                let b = self.rng.chance(1, 2);
                return (format!("C {}", b as u8), self.p.bool(BoolNode::Const(b)));
            }
            let (t, pred) = self.pred(3);
            return (format!("L {t}"), self.p.bool(BoolNode::Literal(pred)));
        }
        match self.rng.below(5) {
            0 => {
                let (t, e) = self.boolean(depth - 1);
                (format!("N {t}"), self.p.bool(BoolNode::Not(e)))
            }
            1 => {
                let (t1, e1) = self.boolean(depth - 1);
                let (t2, e2) = self.boolean(depth - 1);
                let (t3, e3) = self.boolean(depth - 1);
                (
                    format!("I {t1} {t2} {t3}"),
                    self.p.bool(BoolNode::Ite(e1, e2, e3)),
                )
            }
            _ => {
                let k = self.rng.below(4);
                let g = [GateOp::And, GateOp::Xor, GateOp::Beq, GateOp::Or][k as usize];
                let (t1, e1) = self.boolean(depth - 1);
                let (t2, e2) = self.boolean(depth - 1);
                (
                    format!("G {k} {t1} {t2}"),
                    self.p.bool(BoolNode::Gate(g, e1, e2)),
                )
            }
        }
    }
}

/// The AIG size and DIMACS text of the flat bitblaster for `root`.
fn flat(p: &Problem, root: BoolId) -> (usize, String) {
    let (aig, out) = bitblast(p, root);
    let mut w = DimacsWriter::new();
    aig.to_cnf(out, |c| assert!(w.clause(c.iter().copied())));
    (aig.size(), String::from_utf8(w.finish()).unwrap())
}

/// spec 028 FR9: the flat bitblaster's AIG has the size of Lean's, and its CNF is Lean's DIMACS
/// text byte for byte, on random expressions over every operation.
#[test]
fn bitblast_random_cases_match_lean() {
    let Some(lean) = common::lean() else { return };
    let n = common::cases(500);
    let mut rng = Random::new(0xb17b_1a57);
    let mut lines = String::new();
    let mut ours = Vec::new();
    for _ in 0..n {
        let mut g = Gen {
            rng: &mut rng,
            p: Problem::new(),
            pool: Vec::new(),
        };
        let depth = 1 + g.rng.below(3) as u32;
        let (text, root) = g.boolean(depth);
        lines.push_str(&text);
        lines.push('\n');
        ours.push((text, flat(&g.p, root)));
    }
    let dir = std::env::temp_dir().join(format!("slean-sat-bitblast-diff-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let input = dir.join("cases.txt");
    std::fs::write(&input, &lines).unwrap();
    let driver = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/BitblastDiff.lean");
    let out = std::process::Command::new(&lean)
        .arg("--run")
        .arg(&driver)
        .arg(&input)
        .output()
        .expect("run lean");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        out.status.success(),
        "lean failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let text = String::from_utf8(out.stdout).unwrap();
    let blocks: Vec<&str> = text.split("====\n").filter(|b| !b.is_empty()).collect();
    assert_eq!(blocks.len(), n, "one block per case");
    let (mut gates, mut clauses) = (0usize, 0usize);
    for (block, (case, (size, dimacs))) in blocks.iter().zip(&ours) {
        let (lean_size, lean_dimacs) = block.split_once('\n').unwrap();
        assert_eq!(
            lean_size.parse::<usize>().unwrap(),
            *size,
            "AIG sizes differ on {case}"
        );
        assert_eq!(lean_dimacs, dimacs, "CNFs differ on {case}");
        gates += size;
        clauses += dimacs.lines().count() - 1;
    }
    eprintln!("{n} cases: {gates} AIG nodes and {clauses} clauses, all equal to Lean's");
}
