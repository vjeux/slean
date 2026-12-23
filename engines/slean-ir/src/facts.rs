//! Ranges of the natural numbers in compiled code (spec 047), so that the native lowering of `Nat`
//! arithmetic (`jit/ops.rs`) can leave out the tests a number that is known to be small never
//! needs.
//!
//! They come from the code alone. [`analyze`] runs the numbers of a function body forward: literals,
//! `Nat` primitives (`x % 256 < 256`, `UInt8.toNat x < 256`, array sizes), comparisons made
//! before, join point parameters (a fixpoint over the jumps, widened). What a type says of a
//! value (`Fin 256`, a character's) is only as true as the program's proofs, and is never used
//! (FR1).

use crate::c_fn::{ArrayOp, CFn, NatOp, ScalarsOp, StringOp, Word, WordOp};
use crate::code::FxMap;
use crate::name::Name;
use crate::types::{
    Arg, Expr, FnBody, Instr, IrType, JoinPointId, LitVal, Nat, Param, Terminal, VarId,
};

/// The largest natural number a tagged scalar holds (`LEAN_MAX_SMALL_NAT` on a 64-bit platform).
/// Lean keeps every natural number up to it a scalar and every larger one a big number object,
/// so a value known to be at most this is a scalar.
pub const MAX_SMALL: u128 = (1 << 63) - 1;

/// An inclusive range of natural numbers; `hi == None` stands for unbounded (`+∞`), enforced by
/// type so arithmetic (`sub`, `div`, `mod`, `shiftRight`, `log2`, `refine`) can never treat an
/// unbounded upper bound as a finite number `2^128 - 1` (spec 047 FR2, FR11).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub struct Range {
    pub lo: u128,
    pub hi: Option<u128>,
}

/// Minimum of two optional inclusive upper bounds (`None` = `+∞`).
#[inline]
fn min_hi(a: Option<u128>, b: Option<u128>) -> Option<u128> {
    match (a, b) {
        (Some(x), Some(y)) => Some(x.min(y)),
        (Some(x), None) | (None, Some(x)) => Some(x),
        (None, None) => None,
    }
}

impl Range {
    /// Any natural number.
    pub const ANY: Range = Range { lo: 0, hi: None };

    /// Bounded interval `[lo, hi]`.
    pub const fn bounded(lo: u128, hi: u128) -> Range {
        Range { lo, hi: Some(hi) }
    }

    /// Lower-bounded interval `[lo, +∞)`.
    pub const fn at_least(lo: u128) -> Range {
        Range { lo, hi: None }
    }

    /// Exactly `n`.
    pub const fn exact(n: u128) -> Range {
        Range { lo: n, hi: Some(n) }
    }

    /// The numbers below `n` (any number when `n` is 0).
    pub fn below(n: u128) -> Range {
        if n == 0 {
            Range::ANY
        } else {
            Range {
                lo: 0,
                hi: Some(n - 1),
            }
        }
    }

    /// Whether every value is a tagged scalar.
    pub fn small(&self) -> bool {
        self.hi.is_some_and(|h| h <= MAX_SMALL)
    }

    /// Whether no value is 0.
    pub fn nonzero(&self) -> bool {
        self.lo >= 1
    }

    /// The smallest range holding both.
    pub fn hull(self, o: Range) -> Range {
        Range {
            lo: self.lo.min(o.lo),
            hi: self.hi.zip(o.hi).map(|(a, b)| a.max(b)),
        }
    }

    /// The numbers in both (`self` when they share none: the code holding such a value is never
    /// reached).
    pub fn meet(self, o: Range) -> Range {
        let lo = self.lo.max(o.lo);
        let hi = min_hi(self.hi, o.hi);
        if hi.is_some_and(|h| lo > h) {
            self
        } else {
            Range { lo, hi }
        }
    }
}

/// `2^w - 1` when it fits in `u128`, else unbounded (`None`).
fn pow2_minus_1(w: u128) -> Option<u128> {
    if w >= 128 {
        None
    } else if w == 0 {
        Some(0)
    } else {
        Some((1u128 << w) - 1)
    }
}

/// The range of the natural number that a call of `f` returns, if it returns one whose range is known, its
/// arguments' ranges in `a` (erased arguments included, as the IR passes them).
fn primitive(f: CFn, a: &[Range]) -> Option<Range> {
    let bin = |f: &dyn Fn(Range, Range) -> Range| -> Option<Range> {
        (a.len() == 2).then(|| f(a[0], a[1]))
    };
    let bits = |hi: Option<u128>| -> Option<u128> {
        hi.and_then(|h| {
            let w = 128 - h.leading_zeros() as u128;
            if w == 128 {
                Some(u128::MAX)
            } else {
                pow2_minus_1(w)
            }
        })
    };
    // The largest size of an array, a byte array or a string (bytes, or characters, at most
    // the bytes): its storage fits in memory, below 2^63 bytes.
    const SIZE: Range = Range::bounded(0, MAX_SMALL);
    Some(match f {
        CFn::Nat(NatOp::Add) => bin(&|x, y| Range {
            lo: x.lo.saturating_add(y.lo),
            hi: x.hi.zip(y.hi).and_then(|(a, b)| a.checked_add(b)),
        })?,
        CFn::Nat(NatOp::Sub) => bin(&|x, y| Range {
            lo: y.hi.map_or(0, |yh| x.lo.saturating_sub(yh)),
            hi: x.hi.map(|xh| xh.saturating_sub(y.lo)),
        })?,
        CFn::Nat(NatOp::Mul) => bin(&|x, y| Range {
            lo: x.lo.saturating_mul(y.lo),
            hi: if x.hi == Some(0) || y.hi == Some(0) {
                Some(0)
            } else {
                x.hi.zip(y.hi).and_then(|(a, b)| a.checked_mul(b))
            },
        })?,
        // `x / 0 = 0`.
        CFn::Nat(NatOp::Div) => bin(&|x, y| {
            if y.lo >= 1 {
                Range {
                    lo: y.hi.map_or(0, |yh| x.lo / yh.max(1)),
                    hi: x.hi.map(|xh| xh / y.lo),
                }
            } else {
                Range { lo: 0, hi: x.hi }
            }
        })?,
        // `x % 0 = x`; `x % y ≤ x`; `x % y < y` for `y > 0`; `x % y = x` for `x < y`.
        CFn::Nat(NatOp::Mod) => bin(&|x, y| {
            if y.lo >= 1 && x.hi.is_some_and(|xh| xh < y.lo) {
                x
            } else if y.lo >= 1 {
                Range {
                    lo: 0,
                    hi: min_hi(x.hi, y.hi.map(|yh| yh - 1)),
                }
            } else {
                Range { lo: 0, hi: x.hi }
            }
        })?,
        CFn::Nat(NatOp::Land) => bin(&|x, y| Range {
            lo: 0,
            hi: min_hi(x.hi, y.hi),
        })?,
        CFn::Nat(NatOp::Lor | NatOp::Xor) => bin(&|x, y| Range {
            lo: 0,
            hi: bits(x.hi.zip(y.hi).map(|(a, b)| a.max(b))),
        })?,
        CFn::Nat(NatOp::Shr) => bin(&|x, y| Range {
            lo: y.hi.map_or(0, |yh| if yh >= 128 { 0 } else { x.lo >> yh }),
            hi: x.hi.map(|xh| if y.lo >= 128 { 0 } else { xh >> y.lo }),
        })?,
        CFn::Nat(NatOp::Shl) => bin(&|x, y| Range {
            lo: if y.lo >= 128 || x.lo == 0 {
                0
            } else {
                x.lo.checked_shl(y.lo as u32).unwrap_or(0)
            },
            hi: if x.hi == Some(0) {
                Some(0)
            } else {
                x.hi.zip(y.hi).and_then(|(xh, yh)| {
                    (yh < 128 && (xh.leading_zeros() as u128) >= yh).then(|| xh << yh)
                })
            },
        })?,
        // `Nat.log2` is unbounded on arbitrary `Nat` (`Nat.log2 (1 <<< 200) = 200`), bounded only
        // when its operand has a finite upper bound.
        CFn::Nat(NatOp::Log2) => {
            if a.len() != 1 {
                return None;
            }
            let x = a[0];
            Range {
                lo: if x.lo == 0 {
                    0
                } else {
                    (127 - x.lo.leading_zeros()) as u128
                },
                hi: x.hi.map(|xh| {
                    if xh == 0 {
                        0
                    } else {
                        (127 - xh.leading_zeros()) as u128
                    }
                }),
            }
        }
        CFn::Nat(NatOp::Gcd) => bin(&|x, y| Range {
            lo: 0,
            hi: x.hi.zip(y.hi).map(|(a, b)| a.max(b)),
        })?,
        CFn::Word(w, WordOp::ToNat) => Range::below(match w {
            Word::U8 => 1 << 8,
            Word::U16 => 1 << 16,
            Word::U32 => 1 << 32,
            Word::U64 | Word::Usize => 1 << 64,
        }),
        CFn::Array(ArrayOp::GetSize)
        | CFn::Scalars(ScalarsOp::BytesSize | ScalarsOp::FloatsSize)
        | CFn::String(StringOp::Length | StringOp::Utf8ByteSize) => SIZE,
        // (of any other nothing is known, which is always right)
        _ => return None,
    })
}

/// A comparison of natural numbers (`Nat.decLt`, `Nat.decLe`, `Nat.decEq`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Cmp {
    Lt,
    Le,
    Eq,
}

/// spec 047 FR11: the ranges of `x` and `y` where `x cmp y` is `holds`, from their ranges `rx`
/// and `ry` before the test (the test itself proves them, whatever any type says: a big `x`
/// is no less than a small `y`).
pub fn refine(cmp: Cmp, holds: bool, rx: Range, ry: Range) -> (Range, Range) {
    let at_most = |hi: Option<u128>| Range { lo: 0, hi };
    let pred_hi = |hi: Option<u128>| hi.map(|h| h.saturating_sub(1));
    match (cmp, holds) {
        // `x < y`: `x <= y.hi - 1` (stays unbounded when `y.hi` is `None`), `y >= x.lo + 1`.
        (Cmp::Lt, true) => (
            rx.meet(at_most(pred_hi(ry.hi))),
            ry.meet(Range::at_least(rx.lo.saturating_add(1))),
        ),
        // `x >= y`.
        (Cmp::Lt, false) => (rx.meet(Range::at_least(ry.lo)), ry.meet(at_most(rx.hi))),
        (Cmp::Le, true) => (rx.meet(at_most(ry.hi)), ry.meet(Range::at_least(rx.lo))),
        // `x > y`.
        (Cmp::Le, false) => (
            rx.meet(Range::at_least(ry.lo.saturating_add(1))),
            ry.meet(at_most(pred_hi(rx.hi))),
        ),
        (Cmp::Eq, true) => (rx.meet(ry), ry.meet(rx)),
        (Cmp::Eq, false) => (rx, ry),
    }
}

/// Whether each alternative of a `case` on a `Bool` unambiguously selects `true` or `false`:
/// `Bool.true` is `cidx == 1`, `Bool.false` is `cidx == 0`, and a `Default` alternative is known
/// only when the other constructor is explicitly handled (otherwise `None`, e.g. a degenerate
/// single-default `case`).
pub fn bool_alts(alts: &[crate::types::Alt]) -> Vec<Option<bool>> {
    use crate::types::Alt;
    let has_true = alts
        .iter()
        .any(|a| matches!(a, Alt::Ctor(i, _) if i.cidx == 1));
    let has_false = alts
        .iter()
        .any(|a| matches!(a, Alt::Ctor(i, _) if i.cidx == 0));
    alts.iter()
        .map(|a| match a {
            Alt::Ctor(i, _) => Some(i.cidx == 1),
            Alt::Default(_) if has_true && !has_false => Some(false),
            Alt::Default(_) if has_false && !has_true => Some(true),
            Alt::Default(_) => None,
        })
        .collect()
}

/// The ranges of a function's natural number variables (any other variable's range is
/// meaningless and never read: only `Nat` primitives' arguments are asked for).
#[derive(Default, Debug)]
pub struct FnRanges {
    vars: FxMap<VarId, Range>,
    /// The variables the IR defines as natural number literals, with their values.
    lits: FxMap<VarId, u128>,
    /// The variables the IR defines as comparisons of natural numbers, with their operands.
    cmps: FxMap<VarId, (Cmp, Arg, Arg)>,
}

impl FnRanges {
    /// The range of `x`'s values.
    pub fn get(&self, x: VarId) -> Range {
        self.vars.get(&x).copied().unwrap_or(Range::ANY)
    }

    /// The range of an argument's values (an erased argument: any).
    pub fn arg(&self, a: &Arg) -> Range {
        match a {
            Arg::Var(x) => self.get(*x),
            Arg::Erased => Range::ANY,
        }
    }

    /// The value of an argument the IR defines as a literal (`let x := 256`): known whatever any
    /// proof says.
    pub fn literal(&self, a: &Arg) -> Option<u128> {
        match a {
            Arg::Var(x) => self.lits.get(x).copied(),
            Arg::Erased => None,
        }
    }

    /// The comparison the IR defines `b` as (`let b := Nat.decLt x y`), with its operands.
    pub fn comparison(&self, b: VarId) -> Option<(Cmp, Arg, Arg)> {
        self.cmps.get(&b).copied()
    }
}

/// The C function that a callee is, if it is one ([`crate::types::Signature::c_function`]): all that is
/// known of what it does.
pub type Symbols<'a> = dyn Fn(&Name) -> Option<CFn> + 'a;

/// The comparison of natural numbers that `f` is.
fn cmp_of(f: CFn) -> Option<Cmp> {
    match f {
        CFn::Nat(NatOp::DecLt) => Some(Cmp::Lt),
        CFn::Nat(NatOp::DecLe) => Some(Cmp::Le),
        CFn::Nat(NatOp::DecEq) => Some(Cmp::Eq),
        _ => None,
    }
}

/// How many rounds a join point parameter's range may grow before it is widened to any value.
const WIDEN_AFTER: usize = 3;

struct Analysis<'a> {
    symbols: &'a Symbols<'a>,
    /// The function's parameters.
    params: Vec<VarId>,
    vars: FxMap<VarId, Range>,
    lits: FxMap<VarId, u128>,
    cmps: FxMap<VarId, (Cmp, Arg, Arg)>,
    /// The function whose self tail calls are recorded in `back` (the loop's back edges).
    self_name: Option<&'a Name>,
    /// The hull of each parameter's arguments in the self tail calls (`None`: none seen).
    back: Option<Vec<Range>>,
    /// Whether every self tail call passes each parameter on unchanged.
    passed_on: Option<Vec<bool>>,
    /// Ranges assumed of variables the body defines (a loop guard's checks, FR11).
    assume: &'a FxMap<VarId, Range>,
    /// Each join point's parameters and the hull of the arguments of the jumps seen to it (`None`:
    /// no jump yet).
    jps: FxMap<JoinPointId, (Vec<VarId>, Vec<Option<Range>>)>,
    /// How many rounds each join point's parameters grew.
    grew: FxMap<JoinPointId, usize>,
    changed: bool,
}

impl Analysis<'_> {
    fn range(&self, x: VarId) -> Range {
        self.vars.get(&x).copied().unwrap_or(Range::ANY)
    }

    fn arg(&self, a: &Arg) -> Range {
        match a {
            Arg::Var(x) => self.range(*x),
            Arg::Erased => Range::ANY,
        }
    }

    fn expr(&self, e: &Expr) -> Range {
        match e {
            Expr::Lit(LitVal::Num(n), _) => match n {
                Nat::Small(n) => Range::exact(*n as u128),
                Nat::Big(limbs) if limbs.len() == 2 => {
                    Range::exact(limbs[0] as u128 | ((limbs[1] as u128) << 64))
                }
                Nat::Big(_) => Range::at_least(u128::MAX),
            },
            Expr::Fap(f, ys) => {
                let args: Vec<Range> = ys.iter().map(|a| self.arg(a)).collect();
                let symbol = (self.symbols)(f);
                (symbol.and_then(|f| primitive(f, &args))).unwrap_or(Range::ANY)
            }
            _ => Range::ANY,
        }
    }

    /// (Its type says nothing here: a user's `@[tagged_return]` makes a result `tagged`, whatever it is.)
    fn set(&mut self, x: VarId, r: Range) {
        let r = match self.assume.get(&x) {
            Some(a) => r.meet(*a),
            None => r,
        };
        self.vars.insert(x, r);
    }

    fn body(&mut self, b: &FnBody) {
        for (k, i) in b.instrs.iter().enumerate() {
            match i {
                Instr::Vdecl(x, _, e) => {
                    let r = self.expr(e);
                    if let Expr::Lit(LitVal::Num(Nat::Small(n)), _) = e {
                        self.lits.insert(*x, *n as u128);
                    }
                    if let Expr::Fap(f, ys) = e
                        && let [a, b] = ys.as_slice()
                        && let Some(c) = (self.symbols)(f).and_then(cmp_of)
                    {
                        self.cmps.insert(*x, (c, *a, *b));
                    }
                    // A self tail call, as the native lowering finds it: a jump back to the
                    // function's start with these arguments.
                    if let (Some(me), Expr::Fap(c, ys)) = (self.self_name, e)
                        && k + 1 == b.instrs.len()
                        && matches!(b.term, Terminal::Ret(Arg::Var(r)) if r == *x)
                        && !ys.is_empty()
                        && c == me
                    {
                        let args: Vec<Range> = ys.iter().map(|a| self.arg(a)).collect();
                        self.back = Some(match self.back.take() {
                            None => args,
                            Some(old) => old.iter().zip(&args).map(|(o, a)| o.hull(*a)).collect(),
                        });
                        let same: Vec<bool> = ys
                            .iter()
                            .zip(&self.params)
                            .map(|(a, p)| *a == Arg::Var(*p))
                            .collect();
                        self.passed_on = Some(match self.passed_on.take() {
                            None => same,
                            Some(old) => old.iter().zip(&same).map(|(o, s)| *o && *s).collect(),
                        });
                    }
                    self.set(*x, r);
                }
                Instr::Jdecl(j, ps, v) => {
                    let known = self.jps.get(j).map(|(_, rs)| rs.clone());
                    let rs = known.unwrap_or_else(|| vec![None; ps.len()]);
                    for (p, r) in ps.iter().zip(&rs) {
                        let r = r.unwrap_or(Range::ANY);
                        self.set(p.x, r);
                    }
                    self.jps
                        .entry(*j)
                        .or_insert_with(|| (ps.iter().map(|p| p.x).collect(), rs));
                    self.body(v);
                }
                _ => {}
            }
        }
        match &b.term {
            Terminal::Case { x, alts, .. } => {
                // spec 047 FR11: an alternative of a case on a comparison knows its outcome.
                let cmp = self.cmps.get(x).copied();
                let truth = bool_alts(alts);
                for (a, holds) in alts.iter().zip(truth) {
                    let (Some(holds), Some((c, Arg::Var(l), Arg::Var(r)))) = (holds, cmp) else {
                        self.body(a.body());
                        continue;
                    };
                    let (rl, rr) = (self.range(l), self.range(r));
                    let (nl, nr) = refine(c, holds, rl, rr);
                    self.vars.insert(l, nl);
                    self.vars.insert(r, if l == r { nl } else { nr });
                    self.body(a.body());
                    self.vars.insert(l, rl);
                    self.vars.insert(r, rr);
                }
            }
            Terminal::Jmp(j, ys) => {
                let args: Vec<Range> = ys.iter().map(|a| self.arg(a)).collect();
                if let Some((_, rs)) = self.jps.get_mut(j) {
                    let mut grew = false;
                    for (slot, a) in rs.iter_mut().zip(args) {
                        let new = match *slot {
                            None => a,
                            Some(old) => old.hull(a),
                        };
                        if *slot != Some(new) {
                            *slot = Some(new);
                            grew = true;
                        }
                    }
                    if grew {
                        let n = self.grew.entry(*j).or_insert(0);
                        *n += 1;
                        if *n > WIDEN_AFTER {
                            for slot in rs.iter_mut() {
                                *slot = Some(Range::ANY);
                            }
                        }
                        self.changed = true;
                    }
                }
            }
            Terminal::Ret(_) | Terminal::Unreachable => {}
        }
    }
}

/// The ranges of the natural number variables of a function with parameters `params`, of any value,
/// and body `body`.
pub fn analyze(params: &[Param], body: &FnBody, symbols: &Symbols) -> FnRanges {
    analyze_assuming(params, &[], &FxMap::default(), body, symbols)
}

/// [`analyze`] assuming what a loop guard checked (spec 047 FR7, FR11): the parameters in
/// `param_ranges` (any value past its end), and the variables of `assume`, which the body defines.
pub fn analyze_assuming(
    params: &[Param],
    param_ranges: &[Range],
    assume: &FxMap<VarId, Range>,
    body: &FnBody,
    symbols: &Symbols,
) -> FnRanges {
    run(params, param_ranges, assume, body, symbols, None).0
}

/// What [`run`] learns of a function's self tail calls: the hull of each parameter's arguments,
/// and whether every one passes each parameter on unchanged.
type BackEdges = (Vec<Range>, Vec<bool>);

/// [`analyze_assuming`], and the self tail calls of the function `self_name` (`None` when it makes
/// none).
fn run(
    params: &[Param],
    param_ranges: &[Range],
    assume: &FxMap<VarId, Range>,
    body: &FnBody,
    symbols: &Symbols,
    self_name: Option<&Name>,
) -> (FnRanges, Option<BackEdges>) {
    let mut a = Analysis {
        symbols,
        params: params.iter().map(|p| p.x).collect(),
        vars: FxMap::default(),
        lits: FxMap::default(),
        cmps: FxMap::default(),
        self_name,
        back: None,
        passed_on: None,
        assume,
        jps: FxMap::default(),
        grew: FxMap::default(),
        changed: true,
    };
    // Each round runs the body with the join points' parameters from the jumps of the rounds
    // before; widening bounds the number of rounds (each join point grows at most
    // `WIDEN_AFTER + 1` times).
    let mut rounds = 0;
    while a.changed && rounds < 64 {
        a.changed = false;
        a.vars.clear();
        a.back = None;
        a.passed_on = None;
        for (i, p) in params.iter().enumerate() {
            let r = param_ranges.get(i).copied().unwrap_or(Range::ANY);
            a.set(p.x, r);
        }
        a.body(body);
        rounds += 1;
    }
    if a.changed {
        // Never seen: a body whose join points keep growing past the widening's bound. Nothing is
        // assumed.
        return (FnRanges::default(), None);
    }
    let back = a.back.zip(a.passed_on);
    (
        FnRanges {
            vars: a.vars,
            lits: a.lits,
            cmps: a.cmps,
        },
        back,
    )
}

/// The most IR instructions a function [`loop_guards`] versions may have (its body is compiled
/// twice).
const LOOP_MAX_INSTRS: usize = 256;

/// spec 047 FR7, FR11: what a loop's guard checks before an iteration runs the copy compiled
/// with its ranges.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoopGuards {
    /// For each parameter, the range it must be a scalar in (`None`: unchecked).
    pub params: Vec<Option<Range>>,
    /// Fields of parameters passed on unchanged that the body reads first (a `for` loop's bound
    /// and step in its range structure), each with the range it must be a scalar in.
    pub fields: Vec<FieldGuard>,
}

/// spec 047 FR11: a parameter's field a loop guard checks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FieldGuard {
    /// The variable the body binds the field to (`let var := proj[field] obj`).
    pub var: VarId,
    /// The parameter, an object every self tail call passes on unchanged.
    pub obj: VarId,
    pub field: u32,
    pub range: Range,
}

impl LoopGuards {
    /// The ranges the guarded fields' variables have where the guard held.
    pub fn assumed(&self) -> FxMap<VarId, Range> {
        self.fields.iter().map(|g| (g.var, g.range)).collect()
    }
}

/// The range a loop guard checks a loop-invariant number in (a parameter passed on unchanged, or
/// a field of one): small with room for sums of a few of them, so `i < n` and `i + k` of guarded
/// `n` and `k` stay small.
const INVARIANT: Range = Range::bounded(0, 1 << 61);

/// spec 047 FR7, FR11: the guards of a self-recursive function's loop (its self tail calls, which
/// the native lowering compiles as jumps back to its start).
/// - A parameter the self tail calls change is guarded in the least range containing their
///   arguments whenever the guarded values are in their ranges (widened), when that range is
///   small.
/// - A parameter they pass on unchanged, and a field of one the body reads first, is guarded in
///   [`INVARIANT`] when the body uses it as a natural number: an `i < n` then makes `i` small
///   (FR11).
///
/// `None` when the function makes no self tail call, guards nothing, or is too large to compile
/// twice.
pub fn loop_guards(
    name: &Name,
    params: &[Param],
    body: &FnBody,
    symbols: &Symbols,
) -> Option<LoopGuards> {
    if count_instrs(body) > LOOP_MAX_INSTRS || !self_tail_calls(name, body) {
        return None;
    }
    let n = params.len();
    let object = |ty: &IrType| matches!(ty, IrType::Object | IrType::TObject);
    let (_, passed_on) = run(params, &[], &FxMap::default(), body, symbols, Some(name)).1?;
    let mut used = crate::code::FxSet::default();
    nat_operands(body, symbols, &mut used);
    // Invariant numbers: parameters passed on unchanged, and fields of them read first.
    let invariant: Vec<bool> = params
        .iter()
        .zip(&passed_on)
        .map(|(p, same)| *same && object(&p.ty) && used.contains(&p.x))
        .collect();
    // An object passed on is the same one, and its fields may still change: a loop whose state is
    // its only reference writes them in place.
    let mut written = crate::code::FxSet::default();
    written_objects(body, &mut written);
    let fields: Vec<FieldGuard> = body
        .instrs
        .iter()
        .filter_map(|i| match i {
            Instr::Vdecl(var, _, Expr::Proj(field, obj)) if used.contains(var) => params
                .iter()
                .zip(&passed_on)
                .any(|(p, same)| *same && p.x == *obj && object(&p.ty) && !written.contains(obj))
                .then_some(FieldGuard {
                    var: *var,
                    obj: *obj,
                    field: *field,
                    range: INVARIANT,
                }),
            _ => None,
        })
        .collect();
    let assume: FxMap<VarId, Range> = fields.iter().map(|g| (g.var, g.range)).collect();
    let mut r: Vec<Option<Range>> = (0..n).map(|i| invariant[i].then_some(INVARIANT)).collect();
    let mut grew = vec![0usize; n];
    for _ in 0..4 * (WIDEN_AFTER + 1) {
        let pr: Vec<Range> = r.iter().map(|x| x.unwrap_or(Range::ANY)).collect();
        let (back, _) = run(params, &pr, &assume, body, symbols, Some(name)).1?;
        let mut changed = false;
        for i in 0..n {
            if invariant[i] {
                continue;
            }
            let new = match r[i] {
                None => back[i],
                Some(old) => old.hull(back[i]),
            };
            if r[i] != Some(new) {
                grew[i] += 1;
                r[i] = Some(if grew[i] > WIDEN_AFTER {
                    Range::ANY
                } else {
                    new
                });
                changed = true;
            }
        }
        if !changed {
            let guards = LoopGuards {
                params: params
                    .iter()
                    .zip(&r)
                    .map(|(p, x)| x.filter(|x| x.small() && object(&p.ty)))
                    .collect(),
                fields,
            };
            let any = guards.params.iter().any(Option::is_some) || !guards.fields.is_empty();
            return any.then_some(guards);
        }
    }
    None
}

/// The objects a body writes to in place (a field, or its constructor), its join points and alternatives
/// included.
fn written_objects(b: &FnBody, out: &mut crate::code::FxSet<VarId>) {
    for i in &b.instrs {
        match i {
            Instr::Set(x, ..) | Instr::SetTag(x, _) => {
                out.insert(*x);
            }
            Instr::Jdecl(_, _, v) => written_objects(v, out),
            _ => {}
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        for a in alts {
            written_objects(a.body(), out);
        }
    }
}

/// The variables a body uses as operands of natural number primitives or comparisons.
fn nat_operands(b: &FnBody, symbols: &Symbols, out: &mut crate::code::FxSet<VarId>) {
    for i in &b.instrs {
        match i {
            Instr::Vdecl(_, _, Expr::Fap(f, ys)) => {
                if symbols(f).is_some_and(inline_nat_op) {
                    out.extend(ys.iter().filter_map(|a| match a {
                        Arg::Var(x) => Some(*x),
                        Arg::Erased => None,
                    }));
                }
            }
            Instr::Jdecl(_, _, v) => nat_operands(v, symbols, out),
            _ => {}
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        for a in alts {
            nat_operands(a.body(), symbols, out);
        }
    }
}

/// The number of instructions of a body, its join points' and alternatives' included.
/// Whether a body makes a self tail call of the function `name`, as the analysis and the native
/// lowering find one (`let r := name ys; ret r`): only then is there a loop to version.
fn self_tail_calls(name: &Name, b: &FnBody) -> bool {
    let here = match (b.instrs.last(), &b.term) {
        (Some(Instr::Vdecl(x, _, Expr::Fap(c, ys))), Terminal::Ret(Arg::Var(r))) => {
            x == r && !ys.is_empty() && c == name
        }
        _ => false,
    };
    here || b
        .instrs
        .iter()
        .any(|i| matches!(i, Instr::Jdecl(_, _, v) if self_tail_calls(name, v)))
        || matches!(&b.term, Terminal::Case { alts, .. }
            if alts.iter().any(|a| self_tail_calls(name, a.body())))
}

fn count_instrs(b: &FnBody) -> usize {
    let mut n = b.instrs.len();
    for i in &b.instrs {
        if let Instr::Jdecl(_, _, v) = i {
            n += count_instrs(v);
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        n += alts.iter().map(|a| count_instrs(a.body())).sum::<usize>();
    }
    n
}

/// Whether `f` is an operation on natural numbers that has machine code of its own (`jit/ops.rs`).
fn inline_nat_op(f: CFn) -> bool {
    matches!(f, CFn::Nat(_)) && crate::jit::ops::has_machine_code(f)
}

/// The `Nat` primitives of a body whose two operands `r` knows small: the tag tests the native
/// lowering leaves out.
pub fn small_nat_ops(b: &FnBody, r: &FnRanges, symbols: &Symbols) -> usize {
    let mut n = 0;
    for i in &b.instrs {
        match i {
            Instr::Vdecl(_, _, Expr::Fap(f, ys))
                if ys.len() == 2
                    && ys.iter().all(|a| r.arg(a).small())
                    && symbols(f).is_some_and(inline_nat_op) =>
            {
                n += 1
            }
            Instr::Jdecl(_, _, v) => n += small_nat_ops(v, r, symbols),
            _ => {}
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        n += alts
            .iter()
            .map(|a| small_nat_ops(a.body(), r, symbols))
            .sum::<usize>();
    }
    n
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::LitObj;

    fn lit(x: VarId, n: u64) -> Instr {
        Instr::Vdecl(
            x,
            IrType::Tagged,
            Expr::Lit(LitVal::Num(Nat::Small(n)), LitObj::default()),
        )
    }

    fn fap(x: VarId, f: &str, ys: &[VarId]) -> Instr {
        Instr::Vdecl(
            x,
            IrType::TObject,
            Expr::Fap(
                Name::from_dotted(f),
                ys.iter().map(|y| Arg::Var(*y)).collect(),
            ),
        )
    }

    /// The C function of a name of Lean's: `Nat.decLt` is `lean_nat_dec_lt`.
    fn c(f: &Name) -> Option<CFn> {
        let f = f
            .to_string()
            .replace("decLt", "dec_lt")
            .replace("toNat", "to_nat");
        CFn::of(&format!("lean_{}", f.to_lowercase().replace('.', "_")))
    }

    /// spec 047 FR1: a callee is what its declaration says, whatever its name: a `Nat.mod` of the user's own
    /// has no range.
    #[test]
    fn a_function_with_a_name_of_leans_is_not_leans() {
        let body = FnBody {
            instrs: vec![lit(2, 256), fap(3, "Nat.mod", &[1, 2])],
            term: Terminal::Ret(Arg::Var(3)),
        };
        assert_eq!(
            analyze(&[param(1)], &body, &c).get(3),
            Range::bounded(0, 255)
        );
        assert_eq!(analyze(&[param(1)], &body, &|_| None).get(3), Range::ANY);
    }

    fn param(x: VarId) -> Param {
        Param {
            x,
            borrow: false,
            ty: IrType::TObject,
        }
    }

    /// spec 047 FR2: a `Nat` primitive's result range follows from its arguments': `x % 256` is
    /// below 256 whatever `x` is, a sum of two numbers below 256 is below 511.
    #[test]
    fn primitives_bound_their_results() {
        let body = FnBody {
            instrs: vec![
                lit(2, 256),
                fap(3, "Nat.mod", &[1, 2]),
                fap(4, "Nat.add", &[3, 3]),
                fap(5, "Nat.mul", &[1, 2]),
                fap(6, "UInt8.toNat", &[1]),
            ],
            term: Terminal::Ret(Arg::Var(4)),
        };
        let r = analyze(&[param(1)], &body, &c);
        assert_eq!(r.get(3), Range::bounded(0, 255));
        assert_eq!(r.get(4), Range::bounded(0, 510));
        assert!(r.get(4).small());
        assert!(!r.get(5).small());
        assert_eq!(r.get(6), Range::bounded(0, 255));
    }

    /// spec 047 FR2, FR11: an unbounded range (`hi: None`) MUST remain unbounded across `Nat.log2`,
    /// `Nat.shiftRight`, `Nat.div`, `Nat.sub`, `Nat.mod`, `Nat.lor`/`Nat.xor`, `Nat.gcd`, and
    /// `refine` on `x < y` / `x > y`, so big `Nat` values are never misclassified as small scalars.
    #[test]
    fn unbounded_ranges_stay_unbounded_through_primitives_and_refine() {
        let big = Range::ANY;
        let big_lo = Range::at_least(u128::MAX);
        assert_eq!(primitive(CFn::Nat(NatOp::Log2), &[big]), Some(Range::ANY));
        assert_eq!(
            primitive(CFn::Nat(NatOp::Log2), &[Range::bounded(16, 255)]),
            Some(Range::bounded(4, 7))
        );
        assert_eq!(
            primitive(CFn::Nat(NatOp::Shr), &[big, Range::exact(128)]),
            Some(Range::ANY)
        );
        assert_eq!(
            primitive(CFn::Nat(NatOp::Shr), &[big, Range::exact(65)]),
            Some(Range::ANY)
        );
        assert_eq!(
            primitive(CFn::Nat(NatOp::Div), &[big, Range::exact(1u128 << 65)]),
            Some(Range::ANY)
        );
        assert_eq!(
            primitive(CFn::Nat(NatOp::Div), &[big_lo, big]),
            Some(Range::ANY)
        );
        assert_eq!(
            primitive(CFn::Nat(NatOp::Sub), &[big, Range::exact(1u128 << 127)]),
            Some(Range::ANY)
        );
        assert_eq!(
            primitive(CFn::Nat(NatOp::Mod), &[big, Range::at_least(1)]),
            Some(Range::ANY)
        );
        assert_eq!(
            primitive(CFn::Nat(NatOp::Lor), &[big, Range::exact(1)]),
            Some(Range::ANY)
        );
        assert_eq!(
            primitive(CFn::Nat(NatOp::Gcd), &[big, Range::exact(0)]),
            Some(Range::ANY)
        );
        let (rx, _) = refine(Cmp::Lt, true, big, big);
        assert_eq!(rx.hi, None);
        let (_, ry) = refine(Cmp::Le, false, big, big);
        assert_eq!(ry.hi, None);
    }

    /// Stock Lean's compiled function `symbol`, which takes objects and gives one.
    fn of_stock(symbol: &str) -> usize {
        use crate::abi;
        let stock = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
        abi::load_toolchain(&slean_base::toolchain::Toolchain::at(stock)).expect("libleanshared");
        // SAFETY: the runtime is loaded.
        unsafe { abi::lean_initialize_runtime_module() };
        let p = abi::lookup_symbol(symbol);
        assert!(!p.is_null(), "{symbol}");
        p as usize
    }

    /// What the function `p` of `of_stock` gives for the numbers `of`, one or two.
    fn gives(p: usize, of: &[u128]) -> crate::abi::Obj {
        use crate::abi::{self, Obj};
        let nat = |n: &u128| {
            let digits = std::ffi::CString::new(n.to_string()).unwrap();
            // SAFETY: a number's digits.
            unsafe { abi::lean_cstr_to_nat(digits.as_ptr()) }
        };
        let of: Vec<Obj> = of.iter().map(nat).collect();
        // SAFETY: the boxed version of a function of this many numbers.
        unsafe {
            match of[..] {
                [x] => std::mem::transmute::<usize, extern "C" fn(Obj) -> Obj>(p)(x),
                [x, y] => std::mem::transmute::<usize, extern "C" fn(Obj, Obj) -> Obj>(p)(x, y),
                _ => panic!("{} numbers", of.len()),
            }
        }
    }

    /// The number `o`; none past what a range can say.
    fn value(o: crate::abi::Obj) -> Option<u128> {
        if crate::abi::lean_is_scalar(o) {
            return Some(crate::abi::lean_unbox(o) as u128);
        }
        // SAFETY: a big number that a function just gave.
        let limbs = unsafe { crate::abi::mpz_limbs(o) };
        let past = limbs.iter().skip(2).any(|l| *l != 0);
        let at = |i: usize| u128::from(limbs.get(i).copied().unwrap_or(0));
        (!past).then(|| at(1) << 64 | at(0))
    }

    fn within(r: Range, n: Option<u128>) -> bool {
        match n {
            Some(n) => r.lo <= n && r.hi.is_none_or(|h| n <= h),
            None => r.hi.is_none(),
        }
    }

    /// Numbers around which a small number, a word or two words end.
    fn edges() -> Vec<u128> {
        let around = |k: u32| (1u128 << k) - 1..=(1u128 << k) + 1;
        let ends = [6, 7, 8, 31, 32, 62, 63, 64, 65, 127];
        let ends = ends.into_iter().flat_map(around);
        [0, 1, 2, 3, 7, 300]
            .into_iter()
            .chain(ends)
            .chain([u128::MAX])
            .collect()
    }

    /// What may be known of the number `n`: itself, what it lies between, or nothing.
    fn known(n: u128) -> [Range; 4] {
        let (lo, hi) = (n - n / 3, n.saturating_add(n / 3 + 1));
        [
            Range::exact(n),
            Range::bounded(lo, hi),
            Range::at_least(lo),
            Range::ANY,
        ]
    }

    fn pairs(x: u128, y: u128) -> impl Iterator<Item = (Range, Range)> {
        known(x)
            .into_iter()
            .flat_map(move |rx| known(y).map(|ry| (rx, ry)))
    }

    /// spec 015 FR100, spec 047 FR2: what stock Lean's function gives for two numbers is in the range that is said of its
    /// result, whatever is known of the two. Whoever says a range of another function names it here.
    #[test]
    fn what_a_function_gives_is_in_the_range_said_of_it() {
        let named = [
            (NatOp::Add, "add"),
            (NatOp::Sub, "sub"),
            (NatOp::Mul, "mul"),
            (NatOp::Div, "div"),
            (NatOp::Mod, "mod"),
            (NatOp::Gcd, "gcd"),
            (NatOp::Land, "land"),
            (NatOp::Lor, "lor"),
            (NatOp::Xor, "xor"),
            (NatOp::Shl, "shiftLeft"),
            (NatOp::Shr, "shiftRight"),
        ];
        let mut asked = Vec::new();
        for (op, name) in named {
            let f = CFn::Nat(op);
            asked.push(f);
            let p = of_stock(&format!("l_Nat_{name}___boxed"));
            for x in edges() {
                // (a number with 2^63 digits has no room)
                for y in edges()
                    .into_iter()
                    .filter(|y| op != NatOp::Shl || *y <= 300)
                {
                    let n = value(gives(p, &[x, y]));
                    for (rx, ry) in pairs(x, y) {
                        let said = primitive(f, &[rx, ry]).expect("a range");
                        assert!(
                            within(said, n),
                            "{name} {x} {y}, {rx:?} {ry:?}: {n:?}, {said:?}"
                        );
                    }
                }
            }
        }
        let log2 = CFn::Nat(NatOp::Log2);
        asked.push(log2);
        let p = of_stock("l_Nat_log2___boxed");
        for x in edges() {
            let n = value(gives(p, &[x]));
            for rx in known(x) {
                let said = primitive(log2, &[rx]).expect("a range");
                assert!(within(said, n), "log2 {x}, {rx:?}: {n:?}, {said:?}");
            }
        }
        for (w, name, bits) in [
            (Word::U8, "UInt8", 8),
            (Word::U16, "UInt16", 16),
            (Word::U32, "UInt32", 32),
            (Word::U64, "UInt64", 64),
            (Word::Usize, "USize", 64),
        ] {
            let f = CFn::Word(w, WordOp::ToNat);
            asked.push(f);
            let largest = u64::MAX >> (64 - bits);
            let boxed = match bits {
                64 => crate::abi::lean_box_uint64(largest),
                _ => crate::abi::lean_box(largest as usize),
            };
            let p = of_stock(&format!("l_{name}_toNat___boxed"));
            // SAFETY: the boxed version of a function of one number of this size.
            let g: extern "C" fn(crate::abi::Obj) -> crate::abi::Obj =
                unsafe { std::mem::transmute(p) };
            let n = value(g(boxed));
            assert_eq!(n, Some(u128::from(largest)));
            assert!(
                within(primitive(f, &[Range::ANY]).expect("a range"), n),
                "{name}"
            );
        }
        // How long something is: at most as many bytes as an address reaches.
        let is_a_size = |f: &CFn| {
            matches!(
                f,
                CFn::Array(ArrayOp::GetSize)
                    | CFn::Scalars(ScalarsOp::BytesSize | ScalarsOp::FloatsSize)
                    | CFn::String(StringOp::Length | StringOp::Utf8ByteSize)
            )
        };
        for f in CFn::all().filter(|f| !asked.contains(f) && !is_a_size(f)) {
            let any = [Range::ANY; 2];
            assert!(
                (1..=2).all(|n| primitive(f, &any[..n]).is_none()),
                "{f:?} isn't asked"
            );
        }
    }

    /// spec 015 FR100, spec 047 FR11: two numbers that stock Lean compared are in the ranges that are taken for them where
    /// its answer is known, whatever was known of them before; and nothing else is taken for a comparison.
    #[test]
    fn what_a_comparison_says_of_its_numbers_is_so() {
        let named = [
            (NatOp::DecLt, "decLt"),
            (NatOp::DecLe, "decLe"),
            (NatOp::DecEq, "decEq"),
        ];
        for (op, name) in named {
            let c = cmp_of(CFn::Nat(op)).expect("a comparison");
            let p = of_stock(&format!("l_Nat_{name}___boxed"));
            for x in edges() {
                for y in edges() {
                    let holds = crate::abi::lean_unbox(gives(p, &[x, y])) == 1;
                    for (rx, ry) in pairs(x, y) {
                        let (sx, sy) = refine(c, holds, rx, ry);
                        let right = within(sx, Some(x)) && within(sy, Some(y));
                        assert!(
                            right,
                            "{name} {x} {y} is {holds}, {rx:?} {ry:?}: {sx:?} {sy:?}"
                        );
                    }
                }
            }
        }
        for f in CFn::all().filter(|f| named.iter().all(|(op, _)| CFn::Nat(*op) != *f)) {
            assert_eq!(cmp_of(f), None, "{f:?}");
        }
    }

    /// spec 047 FR2: a join point parameter takes the hull of its jumps' arguments, and one that
    /// keeps growing around a loop is widened to any value (a counter), while one the loop keeps
    /// bounded (an accumulator taken modulo 256) stays bounded.
    #[test]
    fn join_points_take_the_hull_of_their_jumps_and_widen() {
        // block_1 (x_10 acc, x_11 i) := let x_12 := acc + i; let x_13 := x_12 % 256;
        //   let x_14 := i + 1; jmp block_1 x_13 x_14
        // jmp block_1 0 0
        let jp_body = FnBody {
            instrs: vec![
                lit(15, 256),
                lit(16, 1),
                fap(12, "Nat.add", &[10, 11]),
                fap(13, "Nat.mod", &[12, 15]),
                fap(14, "Nat.add", &[11, 16]),
            ],
            term: Terminal::Jmp(1, vec![Arg::Var(13), Arg::Var(14)]),
        };
        let body = FnBody {
            instrs: vec![
                Instr::Jdecl(1, vec![param(10), param(11)], jp_body),
                lit(20, 0),
            ],
            term: Terminal::Jmp(1, vec![Arg::Var(20), Arg::Var(20)]),
        };
        let r = analyze(&[], &body, &c);
        assert_eq!(r.get(10), Range::bounded(0, 255));
        assert_eq!(r.get(11), Range::ANY);
        assert_eq!(r.get(13), Range::bounded(0, 255));
    }

    /// spec 047 FR7: a loop compiled as self tail calls keeps an accumulator taken modulo a
    /// literal in range, whatever it started from, so the accumulator is guarded; a counter grows
    /// and a parameter passed on unchanged can be anything, so neither is.
    #[test]
    fn loops_keep_their_accumulators_in_range() {
        // loop (acc i n) := if i < n then loop ((acc * 7 + i % 1000) % 1000003) (i + 1) n
        //   else acc
        let f = Name::from_dotted("Test.loop");
        let call = Instr::Vdecl(
            20,
            IrType::TObject,
            Expr::Fap(f.clone(), vec![Arg::Var(16), Arg::Var(18), Arg::Var(3)]),
        );
        let step = FnBody {
            instrs: vec![
                lit(10, 7),
                fap(11, "Nat.mul", &[1, 10]),
                lit(12, 1000),
                fap(13, "Nat.mod", &[2, 12]),
                fap(14, "Nat.add", &[11, 13]),
                lit(15, 1000003),
                fap(16, "Nat.mod", &[14, 15]),
                lit(17, 1),
                fap(18, "Nat.add", &[2, 17]),
                call,
            ],
            term: Terminal::Ret(Arg::Var(20)),
        };
        let body = FnBody {
            instrs: vec![Instr::Vdecl(
                4,
                IrType::UInt8,
                Expr::Fap(
                    Name::from_dotted("Nat.decLt"),
                    vec![Arg::Var(2), Arg::Var(3)],
                ),
            )],
            term: Terminal::Case {
                tid: Name::from_dotted("Bool").into(),
                x: 4,
                x_ty: IrType::UInt8,
                alts: vec![
                    crate::types::Alt::Ctor(
                        crate::types::CtorInfo {
                            name: Name::from_dotted("Bool.false"),
                            cidx: 0,
                            size: 0,
                            usize: 0,
                            ssize: 0,
                        },
                        FnBody {
                            instrs: vec![],
                            term: Terminal::Ret(Arg::Var(1)),
                        },
                    ),
                    crate::types::Alt::Default(step),
                ],
            },
        };
        let params = [param(1), param(2), param(3)];
        let guards = loop_guards(&f, &params, &body, &c).expect("guards");
        // `acc` in its modulus; `n`, passed on unchanged and a bound, in `INVARIANT`; `i`, below
        // `n` where the loop goes on (FR11), up to `n`'s bound.
        assert_eq!(
            guards.params,
            vec![
                Some(Range::bounded(0, 1000002)),
                Some(Range {
                    lo: 1,
                    hi: INVARIANT.hi
                }),
                Some(INVARIANT)
            ]
        );
        assert!(guards.fields.is_empty());
        let in_range = [Range::bounded(0, 1000002)];
        let fast = analyze_assuming(&params, &in_range, &FxMap::default(), &body, &c);
        let slow = analyze(&params, &body, &c);
        // In range, `acc * 7`, the sum and the remainder need no tag test.
        assert!(small_nat_ops(&body, &fast, &c) > small_nat_ops(&body, &slow, &c));
        assert_eq!(fast.get(14), Range::bounded(0, 7001013));
    }

    /// spec 047 FR11: in the alternative where `i < 1000` holds, `i` is below 1000, so `i + 1`
    /// is at most 1000: a counter tested against a small bound is guarded around its loop, and
    /// where the test fails `i` is at least 1000.
    #[test]
    fn tests_refine_their_operands() {
        // loop (acc i) := if i < 1000 then loop (acc + i) (i + 1) else acc
        let f = Name::from_dotted("Test.count");
        let step = FnBody {
            instrs: vec![
                fap(10, "Nat.add", &[1, 2]),
                lit(11, 1),
                fap(12, "Nat.add", &[2, 11]),
                Instr::Vdecl(
                    13,
                    IrType::TObject,
                    Expr::Fap(f.clone(), vec![Arg::Var(10), Arg::Var(12)]),
                ),
            ],
            term: Terminal::Ret(Arg::Var(13)),
        };
        let done = FnBody {
            instrs: vec![fap(20, "Nat.sub", &[3, 2])],
            term: Terminal::Ret(Arg::Var(1)),
        };
        let body = FnBody {
            instrs: vec![
                lit(3, 1000),
                Instr::Vdecl(
                    4,
                    IrType::UInt8,
                    Expr::Fap(
                        Name::from_dotted("Nat.decLt"),
                        vec![Arg::Var(2), Arg::Var(3)],
                    ),
                ),
            ],
            term: Terminal::Case {
                tid: Name::from_dotted("Bool").into(),
                x: 4,
                x_ty: IrType::UInt8,
                alts: vec![
                    crate::types::Alt::Ctor(
                        crate::types::CtorInfo {
                            name: Name::from_dotted("Bool.false"),
                            cidx: 0,
                            size: 0,
                            usize: 0,
                            ssize: 0,
                        },
                        done,
                    ),
                    crate::types::Alt::Default(step),
                ],
            },
        };
        let params = [param(1), param(2)];
        let r = analyze(&params, &body, &c);
        assert_eq!(r.get(12), Range::bounded(1, 1000));
        // Where `i < 1000` fails, `i` is at least 1000, so `1000 - i` is 0.
        assert_eq!(r.get(20), Range::exact(0));
        assert_eq!(r.comparison(4).map(|c| c.0), Some(Cmp::Lt));
        let guards = loop_guards(&f, &params, &body, &c).expect("guards");
        assert_eq!(guards.params, vec![None, Some(Range::bounded(1, 1000))]);
        assert_eq!(
            refine(Cmp::Le, false, Range::ANY, Range::exact(7)),
            (Range::at_least(8), Range::exact(7))
        );
    }

    /// spec 047 FR11: a field the loop writes is not guarded, though every iteration passes its
    /// object on: the guard is checked before the first iteration alone, and the field's number may
    /// outgrow it in the next.
    #[test]
    fn a_field_the_loop_writes_is_not_guarded() {
        // loop s := let a := s.0; let b := s.1; if a < b then (s.0 := a * a; loop s) else a - b
        let f = Name::from_dotted("Test.square");
        let proj = |x: VarId, i: u32| Instr::Vdecl(x, IrType::TObject, Expr::Proj(i, 1));
        let again = |write: bool| {
            let mut instrs = vec![fap(10, "Nat.mul", &[2, 2])];
            if write {
                instrs.push(Instr::Set(1, 0, Arg::Var(10)));
            }
            let call = Expr::Fap(f.clone(), vec![Arg::Var(1)]);
            instrs.push(Instr::Vdecl(11, IrType::TObject, call));
            FnBody {
                instrs,
                term: Terminal::Ret(Arg::Var(11)),
            }
        };
        let body = |write: bool| FnBody {
            instrs: vec![
                proj(2, 0),
                proj(3, 1),
                Instr::Vdecl(
                    4,
                    IrType::UInt8,
                    Expr::Fap(
                        Name::from_dotted("Nat.decLt"),
                        vec![Arg::Var(2), Arg::Var(3)],
                    ),
                ),
            ],
            term: Terminal::Case {
                tid: Name::from_dotted("Bool").into(),
                x: 4,
                x_ty: IrType::UInt8,
                alts: vec![
                    crate::types::Alt::Ctor(
                        crate::types::CtorInfo {
                            name: Name::from_dotted("Bool.false"),
                            cidx: 0,
                            size: 0,
                            usize: 0,
                            ssize: 0,
                        },
                        FnBody {
                            instrs: vec![fap(20, "Nat.sub", &[2, 3])],
                            term: Terminal::Ret(Arg::Var(20)),
                        },
                    ),
                    crate::types::Alt::Default(again(write)),
                ],
            },
        };
        let guarded = |write: bool| {
            let guards = loop_guards(&f, &[param(1)], &body(write), &c);
            guards.is_some_and(|g| !g.fields.is_empty())
        };
        assert!(guarded(false));
        assert!(!guarded(true));
    }

    /// spec 047 FR11: a `for i in [0:n]` loop's bound and step are fields of its range, which
    /// every iteration passes on unchanged and reads first: guarded, they make `i` small where
    /// `i < stop` holds, and `i + step` small too, so the counter is guarded.
    #[test]
    fn a_ranges_bound_and_step_are_guarded_and_bound_the_counter() {
        // loop (r acc i) := let stop := r.1; let step := r.2;
        //   if i < stop then loop r (acc + i) (i + step) else acc
        let f = Name::from_dotted("Test.forIn");
        let proj = |x: VarId, i: u32| Instr::Vdecl(x, IrType::TObject, Expr::Proj(i, 1));
        let step = FnBody {
            instrs: vec![
                fap(10, "Nat.add", &[2, 3]),
                fap(11, "Nat.add", &[3, 5]),
                Instr::Vdecl(
                    12,
                    IrType::TObject,
                    Expr::Fap(f.clone(), vec![Arg::Var(1), Arg::Var(10), Arg::Var(11)]),
                ),
            ],
            term: Terminal::Ret(Arg::Var(12)),
        };
        let body = FnBody {
            instrs: vec![
                proj(4, 1),
                proj(5, 2),
                Instr::Vdecl(
                    6,
                    IrType::UInt8,
                    Expr::Fap(
                        Name::from_dotted("Nat.decLt"),
                        vec![Arg::Var(3), Arg::Var(4)],
                    ),
                ),
            ],
            term: Terminal::Case {
                tid: Name::from_dotted("Bool").into(),
                x: 6,
                x_ty: IrType::UInt8,
                alts: vec![
                    crate::types::Alt::Ctor(
                        crate::types::CtorInfo {
                            name: Name::from_dotted("Bool.false"),
                            cidx: 0,
                            size: 0,
                            usize: 0,
                            ssize: 0,
                        },
                        FnBody {
                            instrs: vec![],
                            term: Terminal::Ret(Arg::Var(2)),
                        },
                    ),
                    crate::types::Alt::Default(step),
                ],
            },
        };
        let params = [
            Param {
                x: 1,
                borrow: true,
                ty: IrType::Object,
            },
            param(2),
            param(3),
        ];
        let guards = loop_guards(&f, &params, &body, &c).expect("guards");
        assert_eq!(
            guards.fields,
            vec![
                FieldGuard {
                    var: 4,
                    obj: 1,
                    field: 1,
                    range: INVARIANT
                },
                FieldGuard {
                    var: 5,
                    obj: 1,
                    field: 2,
                    range: INVARIANT
                }
            ]
        );
        let i = Range::bounded(0, 2 * INVARIANT.hi.unwrap() - 1);
        assert_eq!(guards.params, vec![None, None, Some(i)]);
        let in_range = [Range::ANY, Range::ANY, i];
        let fast = analyze_assuming(&params, &in_range, &guards.assumed(), &body, &c);
        // Where `i < stop` holds, `i + step` is small.
        assert!(fast.get(11).small());
    }
}
