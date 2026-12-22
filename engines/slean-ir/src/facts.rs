//! Value facts for native code (spec 047): what a natural number in compiled code is known to
//! be, so that the native lowering of `Nat` arithmetic (`jit/ops.rs`) can leave out the tests a
//! value that is known to be a small number never needs.
//!
//! Two sources, both read only by the native backends (the IR, the `.olean` files and what Lean
//! code sees are unchanged, spec 001 FR3):
//! - **Kernel types.** A declaration's type says more than its IR: `Fin 256`, `BitVec 16`,
//!   `{ x : Nat // x < 1000 }`, `{ y : Nat // y ≠ 0 }`, and `Fin n` for a parameter `n`, which
//!   LCNF erases (`toLCNFType` turns every value argument of a type into `lcAny`). [`decl_facts`]
//!   reads them, for the parameters and the result, from the type of the constant of the IR
//!   declaration's name.
//! - **The IR itself.** [`analyze`] runs the numbers of a function body forward: literals,
//!   `Nat` primitives (`x % 256 < 256`, `UInt8.toNat x < 256`, array sizes), the results of
//!   calls whose callee's type bounds them, join point parameters (a fixpoint over the jumps,
//!   widened).

use crate::code::FxMap;
use crate::decode::{Decoder, Result, View};
use crate::name::{Comp, Name};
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

    /// The numbers below `n` (any number when `n` is 0: an empty `Fin 0` has no values, and its
    /// variables are never reached).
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

/// What a value of a declaration's parameter or result is known to be from its kernel type.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ValFact {
    /// Nothing.
    Any,
    /// A number in the range.
    Range(Range),
    /// A number below the value of parameter `i` (`Fin n`, `n` the parameter).
    BelowParam(usize),
    /// A number below `2^w`, `w` the value of parameter `i` (`BitVec w`).
    BelowPow2Param(usize),
}

impl ValFact {
    /// The range of such a value, given the ranges of the parameters' values.
    pub fn range(&self, params: &[Range]) -> Range {
        match *self {
            ValFact::Any => Range::ANY,
            ValFact::Range(r) => r,
            ValFact::BelowParam(i) => match params.get(i).and_then(|p| p.hi) {
                Some(h) => Range::below(h),
                None => Range::ANY,
            },
            ValFact::BelowPow2Param(i) => match params.get(i).and_then(|p| p.hi) {
                Some(h) => Range {
                    lo: 0,
                    hi: pow2_minus_1(h),
                },
                None => Range::ANY,
            },
        }
    }
}

/// The facts the kernel type of a declaration gives its IR declaration: one per IR parameter, in
/// order, and the result's.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct DeclFacts {
    pub params: Vec<ValFact>,
    pub ret: ValFact,
    /// The length `n` of a `Vector α n` (a literal), for each parameter and then the result; empty
    /// when none is such a vector.
    pub lens: Vec<Option<u128>>,
    /// Whether each parameter is instance-implicit (`[inst : C α]`: a type class dictionary);
    /// empty when none is.
    pub insts: Vec<bool>,
}

impl DeclFacts {
    /// No facts about a declaration of `arity` parameters.
    pub fn none(arity: usize) -> DeclFacts {
        DeclFacts {
            params: vec![ValFact::Any; arity],
            ret: ValFact::Any,
            lens: Vec::new(),
            insts: Vec::new(),
        }
    }

    /// The length of parameter `i`, a `Vector α n`.
    pub fn param_len(&self, i: usize) -> Option<u128> {
        self.lens.get(i).copied().flatten()
    }

    /// The length of the result, a `Vector α n`.
    pub fn ret_len(&self) -> Option<u128> {
        self.lens.get(self.params.len()).copied().flatten()
    }

    /// Whether parameter `i` is a type class dictionary (an instance-implicit binder).
    pub fn is_inst(&self, i: usize) -> bool {
        self.insts.get(i).copied().unwrap_or(false)
    }

    /// The range of the result of a call with arguments in `args`.
    pub fn ret_range(&self, args: &[Range]) -> Range {
        self.ret.range(args)
    }

    /// The ranges of the parameters' values inside the declaration (a parameter bounded by another
    /// parameter is bounded by that parameter's own range).
    pub fn param_ranges(&self) -> Vec<Range> {
        let own: Vec<Range> = self
            .params
            .iter()
            .map(|f| match f {
                ValFact::Range(r) => *r,
                _ => Range::ANY,
            })
            .collect();
        self.params.iter().map(|f| f.range(&own)).collect()
    }

    /// Whether any fact says something.
    pub fn is_informative(&self) -> bool {
        self.ret != ValFact::Any
            || self.params.iter().any(|f| *f != ValFact::Any)
            || self.lens.iter().any(Option::is_some)
            || self.insts.iter().any(|i| *i)
    }
}

// --- Kernel types

/// The parts of a kernel expression ([`decl_facts`] reads), from a `Lean.Expr` object
/// ([`Objs`]) or a pack's term table (`packobj::PackExprs`).
pub enum Node<E> {
    /// A bound variable, by its de Bruijn index.
    BVar(u64),
    /// A constant, by its dotted name.
    Const(String),
    /// `f a`
    App(E, E),
    /// `fun (_ : ty) => body`
    Lam(E, E),
    /// `(_ : ty) → body`, and whether the binder is instance-implicit (`[inst : C α]`).
    Pi(E, E, bool),
    /// A natural number literal (`None`: at least 2^128).
    Nat(Option<u128>),
    /// `mdata _ e`
    MData(E),
    /// `Sort u`
    Sort,
    /// Anything else.
    Other,
}

/// Where kernel expressions are read from.
pub trait Exprs {
    type E: Copy;
    /// The node of `e`.
    fn node(&mut self, e: Self::E) -> Result<Node<Self::E>>;
}

/// `Lean.Expr` constructor tags (`src/Lean/Expr.lean`).
const BVAR: u8 = 0;
const SORT: u8 = 3;
const CONST: u8 = 4;
const APP: u8 = 5;
const LAM: u8 = 6;
const FORALL: u8 = 7;
const LIT: u8 = 9;
const MDATA: u8 = 10;

/// `Lean.Expr` objects, read through [`View`].
pub struct Objs<'d, V> {
    pub dec: &'d mut Decoder,
    _v: std::marker::PhantomData<V>,
}

impl<'d, V> Objs<'d, V> {
    pub fn new(dec: &'d mut Decoder) -> Self {
        Objs {
            dec,
            _v: std::marker::PhantomData,
        }
    }
}

impl<V: View> Exprs for Objs<'_, V> {
    type E = V;
    fn node(&mut self, e: V) -> Result<Node<V>> {
        if e.is_scalar() {
            return Ok(Node::Other);
        }
        Ok(match e.tag()? {
            BVAR => match self.dec.nat(e.field(0)?)?.to_u64() {
                Some(i) => Node::BVar(i),
                None => Node::Other,
            },
            SORT => Node::Sort,
            CONST => Node::Const(self.dec.name(e.field(0)?)?.to_string()),
            APP => Node::App(e.field(0)?, e.field(1)?),
            LAM => Node::Lam(e.field(1)?, e.field(2)?),
            // `binderInfo` is the byte after the cached `Expr.Data` (8 bytes) behind the three
            // object fields; `instImplicit` is 3.
            FORALL => Node::Pi(e.field(1)?, e.field(2)?, e.ctor_u8(3 * 8 + 8)? == 3),
            LIT => {
                let l = e.field(0)?;
                // `Literal.natVal` (tag 0), not `strVal`.
                if l.is_scalar() || l.tag()? != 0 {
                    return Ok(Node::Other);
                }
                Node::Nat(match self.dec.nat(l.field(0)?)? {
                    Nat::Small(n) => Some(n as u128),
                    Nat::Big(limbs) if limbs.len() == 2 => {
                        Some(limbs[0] as u128 | ((limbs[1] as u128) << 64))
                    }
                    Nat::Big(_) => None,
                })
            }
            MDATA => Node::MData(e.field(1)?),
            _ => Node::Other,
        })
    }
}

/// The expression under its metadata.
fn strip<X: Exprs>(x: &mut X, mut e: X::E) -> Result<(X::E, Node<X::E>)> {
    loop {
        match x.node(e)? {
            Node::MData(b) => e = b,
            n => return Ok((e, n)),
        }
    }
}

/// The head constant and the arguments of an application of a constant (or of a constant).
fn head_const<X: Exprs>(x: &mut X, e: X::E) -> Result<Option<(String, Vec<X::E>)>> {
    let mut args = Vec::new();
    let (_, mut n) = strip(x, e)?;
    loop {
        match n {
            Node::App(f, a) => {
                args.push(a);
                n = strip(x, f)?.1;
            }
            Node::Const(c) => {
                args.reverse();
                return Ok(Some((c, args)));
            }
            _ => return Ok(None),
        }
    }
}

/// Whether `e` is the constant `c`.
fn is_const<X: Exprs>(x: &mut X, e: X::E, c: &str) -> Result<bool> {
    Ok(matches!(strip(x, e)?.1, Node::Const(n) if n == c))
}

/// A natural number literal: `Expr.lit (.natVal n)` or `@OfNat.ofNat Nat (lit n) (instOfNatNat (lit n))`.
/// Requires the canonical `instOfNatNat` instance on the same literal so a custom `OfNat Nat n`
/// instance (e.g. `⟨100⟩ : OfNat Nat 10`) can never forge a smaller upper bound (spec 047 FR1).
fn nat_lit<X: Exprs>(x: &mut X, e: X::E) -> Result<Option<u128>> {
    if let Node::Nat(n) = strip(x, e)?.1 {
        return Ok(n);
    }
    if let Some((h, args)) = head_const(x, e)?
        && h == "OfNat.ofNat"
        && args.len() == 3
        && is_const(x, args[0], "Nat")?
        && let Node::Nat(Some(n)) = strip(x, args[1])?.1
        && let Some((ih, iargs)) = head_const(x, args[2])?
        && ih == "instOfNatNat"
        && iargs.len() == 1
        && let Node::Nat(Some(m)) = strip(x, iargs[0])?.1
        && n == m
    {
        return Ok(Some(n));
    }
    Ok(None)
}

/// A bound variable's index.
fn bvar<X: Exprs>(x: &mut X, e: X::E) -> Result<Option<u64>> {
    Ok(match strip(x, e)?.1 {
        Node::BVar(i) => Some(i),
        _ => None,
    })
}

/// What a value of type `ty` is known to be, `ty` under `depth` binders of the telescope (a bound
/// variable `j` of `ty` is binder `depth - 1 - j`).
fn type_fact<X: Exprs>(x: &mut X, ty: X::E, depth: usize) -> Result<ValFact> {
    let Some((h, args)) = head_const(x, ty)? else {
        return Ok(ValFact::Any);
    };
    let binder = |j: u64| ((j as usize) < depth).then(|| depth - 1 - j as usize);
    match (h.as_str(), args.len()) {
        ("Fin", 1) => {
            if let Some(n) = nat_lit(x, args[0])? {
                return Ok(ValFact::Range(Range::below(n)));
            }
            Ok(match bvar(x, args[0])?.and_then(binder) {
                Some(i) => ValFact::BelowParam(i),
                None => ValFact::Any,
            })
        }
        ("BitVec", 1) => {
            if let Some(w) = nat_lit(x, args[0])? {
                return Ok(ValFact::Range(Range {
                    lo: 0,
                    hi: pow2_minus_1(w),
                }));
            }
            Ok(match bvar(x, args[0])?.and_then(binder) {
                Some(i) => ValFact::BelowPow2Param(i),
                None => ValFact::Any,
            })
        }
        ("Subtype", 2) if is_const(x, args[0], "Nat")? => match strip(x, args[1])?.1 {
            Node::Lam(_, body) => Ok(match predicate(x, body)? {
                Some(r) => ValFact::Range(r),
                None => ValFact::Any,
            }),
            _ => Ok(ValFact::Any),
        },
        _ => Ok(ValFact::Any),
    }
}

/// The values of `x` (bound variable 0) a predicate allows: `x < c`, `x ≤ c`, `c < x`, `x > c`,
/// `x ≥ c`, `c ≤ x`, `x ≠ 0`, and conjunctions of them; `None` for anything else.
fn predicate<X: Exprs>(x: &mut X, body: X::E) -> Result<Option<Range>> {
    let Some((h, args)) = head_const(x, body)? else {
        return Ok(None);
    };
    let at_least = |c: u128| Range::at_least(c);
    let at_most = |c: u128| Range::bounded(0, c);
    // `(lhs, rhs)` of a comparison of natural numbers, each the variable or a literal.
    let sides = |x: &mut X, a: X::E, b: X::E| -> Result<Option<(bool, u128)>> {
        if bvar(x, a)? == Some(0) {
            return Ok(nat_lit(x, b)?.map(|c| (true, c)));
        }
        if bvar(x, b)? == Some(0) {
            return Ok(nat_lit(x, a)?.map(|c| (false, c)));
        }
        Ok(None)
    };
    Ok(match (h.as_str(), args.len()) {
        // `x < c` / `c < x`; `x > c` is `GT.gt x c`. Requires canonical `instLTNat` so a custom
        // `LT Nat` instance (e.g. reversed order) can never forge a bound (spec 047 FR1).
        ("LT.lt", 4) | ("GT.gt", 4)
            if is_const(x, args[0], "Nat")? && is_const(x, args[1], "instLTNat")? =>
        {
            match (h == "LT.lt", sides(x, args[2], args[3])?) {
                (true, Some((true, c))) | (false, Some((false, c))) => Some(Range::below(c)),
                (true, Some((false, c))) | (false, Some((true, c))) => {
                    Some(at_least(c.saturating_add(1)))
                }
                (_, None) => None,
            }
        }
        // Requires canonical `instLENat` for the same reason.
        ("LE.le", 4) | ("GE.ge", 4)
            if is_const(x, args[0], "Nat")? && is_const(x, args[1], "instLENat")? =>
        {
            match (h == "LE.le", sides(x, args[2], args[3])?) {
                (true, Some((true, c))) | (false, Some((false, c))) => Some(at_most(c)),
                (true, Some((false, c))) | (false, Some((true, c))) => Some(at_least(c)),
                (_, None) => None,
            }
        }
        ("Ne", 3) if is_const(x, args[0], "Nat")? => match sides(x, args[1], args[2])? {
            Some((_, 0)) => Some(at_least(1)),
            _ => None,
        },
        ("And", 2) => match (predicate(x, args[0])?, predicate(x, args[1])?) {
            (Some(a), Some(b)) => Some(a.meet(b)),
            (Some(a), None) | (None, Some(a)) => Some(a),
            (None, None) => None,
        },
        _ => None,
    })
}

/// spec 047 FR1: whether `f` is a name the compiler makes for a helper: a component of it other than a
/// leading `_private` starts with `_` (`_closed_0`, `_lam_0`, `_redArg`, `_boxed`,
/// `List.foldl._at_.f.spec_0`). The kernel never has a helper: a constant of its name is one the user
/// declared, which nothing forbids, and its type says nothing of the helper.
fn is_a_helpers(f: &Name) -> bool {
    f.comps().iter().enumerate().any(|(i, c)| match c {
        Comp::Str(s) => s.starts_with('_') && !(i == 0 && &**s == "_private"),
        Comp::Num(_) => false,
    })
}

/// The facts of the IR declaration `f` of `arity` parameters, whose name a constant of kernel type
/// `ty` (`ConstantVal.type`) has, read from `x`: `None` when the declaration is a helper of the
/// compiler's ([`is_a_helpers`]), or the type has fewer than `arity` leading binders (the IR's
/// parameters then do not match them one by one) or says nothing.
pub fn decl_facts<X: Exprs>(
    x: &mut X,
    f: &Name,
    ty: X::E,
    arity: usize,
) -> Result<Option<DeclFacts>> {
    if is_a_helpers(f) {
        return Ok(None);
    }
    let mut params = Vec::with_capacity(arity);
    let mut lens = Vec::with_capacity(arity + 1);
    let mut insts = Vec::with_capacity(arity);
    let mut t = ty;
    for i in 0..arity {
        let Node::Pi(dom, body, inst) = strip(x, t)?.1 else {
            return Ok(None);
        };
        params.push(type_fact(x, dom, i)?);
        lens.push(vector_len(x, dom)?);
        insts.push(inst);
        t = body;
    }
    let ret = type_fact(x, t, arity)?;
    lens.push(vector_len(x, t)?);
    if lens.iter().all(Option::is_none) {
        lens.clear();
    }
    if !insts.iter().any(|i| *i) {
        insts.clear();
    }
    let f = DeclFacts {
        params,
        ret,
        lens,
        insts,
    };
    Ok(f.is_informative().then_some(f))
}

/// The length of `Vector α n`, a literal `n`.
fn vector_len<X: Exprs>(x: &mut X, ty: X::E) -> Result<Option<u128>> {
    match head_const(x, ty)? {
        Some((h, args)) if h == "Vector" && args.len() == 2 => nat_lit(x, args[1]),
        _ => Ok(None),
    }
}

/// The kernel type of a `ConstantInfo` object (`ConstantInfo.*Info val`, `val.toConstantVal`,
/// `ConstantVal.type`).
pub fn constant_type<V: View>(cinfo: V) -> Result<V> {
    cinfo.field(0)?.field(0)?.field(2)
}

// --- The IR

/// The range of a natural number primitive's result (`name`, the IR's callee), its arguments'
/// ranges in `a` (erased arguments included, as the IR passes them).
fn primitive(name: &str, a: &[Range]) -> Option<Range> {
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
    Some(match name {
        "Nat.add" => bin(&|x, y| Range {
            lo: x.lo.saturating_add(y.lo),
            hi: x.hi.zip(y.hi).and_then(|(a, b)| a.checked_add(b)),
        })?,
        "Nat.sub" => bin(&|x, y| Range {
            lo: y.hi.map_or(0, |yh| x.lo.saturating_sub(yh)),
            hi: x.hi.map(|xh| xh.saturating_sub(y.lo)),
        })?,
        "Nat.mul" => bin(&|x, y| Range {
            lo: x.lo.saturating_mul(y.lo),
            hi: if x.hi == Some(0) || y.hi == Some(0) {
                Some(0)
            } else {
                x.hi.zip(y.hi).and_then(|(a, b)| a.checked_mul(b))
            },
        })?,
        // `x / 0 = 0`.
        "Nat.div" => bin(&|x, y| {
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
        "Nat.mod" => bin(&|x, y| {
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
        "Nat.land" => bin(&|x, y| Range {
            lo: 0,
            hi: min_hi(x.hi, y.hi),
        })?,
        "Nat.lor" | "Nat.xor" => bin(&|x, y| Range {
            lo: 0,
            hi: bits(x.hi.zip(y.hi).map(|(a, b)| a.max(b))),
        })?,
        "Nat.shiftRight" => bin(&|x, y| Range {
            lo: y.hi.map_or(0, |yh| if yh >= 128 { 0 } else { x.lo >> yh }),
            hi: x.hi.map(|xh| if y.lo >= 128 { 0 } else { xh >> y.lo }),
        })?,
        "Nat.shiftLeft" => bin(&|x, y| Range {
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
        "Nat.log2" => {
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
        "Nat.gcd" => bin(&|x, y| Range {
            lo: 0,
            hi: x.hi.zip(y.hi).map(|(a, b)| a.max(b)),
        })?,
        "UInt8.toNat" => Range::below(1 << 8),
        "UInt16.toNat" => Range::below(1 << 16),
        "UInt32.toNat" => Range::below(1 << 32),
        "UInt64.toNat" | "USize.toNat" => Range::below(1 << 64),
        "Char.toNat" => Range::below(0x110000),
        "Array.size"
        | "ByteArray.size"
        | "FloatArray.size"
        | "String.length"
        | "String.utf8ByteSize" => SIZE,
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

/// The comparison of natural numbers an IR callee is.
fn cmp_of(f: &Name) -> Option<Cmp> {
    match f.to_string().as_str() {
        "Nat.decLt" => Some(Cmp::Lt),
        "Nat.decLe" => Some(Cmp::Le),
        "Nat.decEq" | "Nat.beq" => Some(Cmp::Eq),
        "Nat.blt" => Some(Cmp::Lt),
        "Nat.ble" => Some(Cmp::Le),
        _ => None,
    }
}

/// How many rounds a join point parameter's range may grow before it is widened to any value.
const WIDEN_AFTER: usize = 3;

struct Analysis<'a> {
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
    ret_of: &'a dyn Fn(&Name, &[Range]) -> Option<Range>,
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
                primitive(&f.to_string(), &args)
                    .or_else(|| (self.ret_of)(f, &args))
                    .unwrap_or(Range::ANY)
            }
            _ => Range::ANY,
        }
    }

    fn set(&mut self, x: VarId, ty: &IrType, r: Range) {
        let r = match self.assume.get(&x) {
            Some(a) => r.meet(*a),
            None => r,
        };
        // A tagged value is a scalar: a natural number held as one is at most `MAX_SMALL`.
        let r = if matches!(ty, IrType::Tagged) {
            r.meet(Range::bounded(0, MAX_SMALL))
        } else {
            r
        };
        self.vars.insert(x, r);
    }

    fn body(&mut self, b: &FnBody) {
        for (k, i) in b.instrs.iter().enumerate() {
            match i {
                Instr::Vdecl(x, ty, e) => {
                    let r = self.expr(e);
                    if let Expr::Lit(LitVal::Num(Nat::Small(n)), _) = e {
                        self.lits.insert(*x, *n as u128);
                    }
                    if let Expr::Fap(f, ys) = e
                        && let (Some(c), [a, b]) = (cmp_of(f), ys.as_slice())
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
                    self.set(*x, ty, r);
                }
                Instr::Jdecl(j, ps, v) => {
                    let known = self.jps.get(j).map(|(_, rs)| rs.clone());
                    let rs = known.unwrap_or_else(|| vec![None; ps.len()]);
                    for (p, r) in ps.iter().zip(&rs) {
                        let r = r.unwrap_or(Range::ANY);
                        self.set(p.x, &p.ty, r);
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

/// The ranges of the natural number variables of a function with parameters `params` (their
/// values in `param_ranges`, any value past its end) and body `body`; `ret_of(f, args)` is the
/// range of a call of `f` with arguments in `args`, when its type bounds it.
pub fn analyze(
    params: &[Param],
    param_ranges: &[Range],
    body: &FnBody,
    ret_of: &dyn Fn(&Name, &[Range]) -> Option<Range>,
) -> FnRanges {
    run(params, param_ranges, &FxMap::default(), body, ret_of, None).0
}

/// [`analyze`] assuming the ranges `assume` of variables the body defines (spec 047 FR11: the
/// parameters' fields a loop guard checked).
pub fn analyze_assuming(
    params: &[Param],
    param_ranges: &[Range],
    assume: &FxMap<VarId, Range>,
    body: &FnBody,
    ret_of: &dyn Fn(&Name, &[Range]) -> Option<Range>,
) -> FnRanges {
    run(params, param_ranges, assume, body, ret_of, None).0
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
    ret_of: &dyn Fn(&Name, &[Range]) -> Option<Range>,
    self_name: Option<&Name>,
) -> (FnRanges, Option<BackEdges>) {
    let mut a = Analysis {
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
        ret_of,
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
            a.set(p.x, &p.ty, r);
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
/// twice. `own` are the ranges its kernel type gives its parameters.
pub fn loop_guards(
    name: &Name,
    params: &[Param],
    own: &[Range],
    body: &FnBody,
    ret_of: &dyn Fn(&Name, &[Range]) -> Option<Range>,
) -> Option<LoopGuards> {
    if count_instrs(body) > LOOP_MAX_INSTRS || !self_tail_calls(name, body) {
        return None;
    }
    let n = params.len();
    let base = |i: usize| own.get(i).copied().unwrap_or(Range::ANY);
    let object = |ty: &IrType| matches!(ty, IrType::Object | IrType::TObject);
    let plain: Vec<Range> = (0..n).map(base).collect();
    let (_, passed_on) = run(params, &plain, &FxMap::default(), body, ret_of, Some(name)).1?;
    let mut used = crate::code::FxSet::default();
    nat_operands(body, &mut used);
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
        let pr: Vec<Range> = (0..n)
            .map(|i| r[i].map_or(base(i), |x| x.meet(base(i))))
            .collect();
        let (back, _) = run(params, &pr, &assume, body, ret_of, Some(name)).1?;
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
fn nat_operands(b: &FnBody, out: &mut crate::code::FxSet<VarId>) {
    for i in &b.instrs {
        match i {
            Instr::Vdecl(_, _, Expr::Fap(f, ys)) => {
                let s = f.to_string();
                if INLINE_NAT_OPS.contains(&s.as_str()) || cmp_of(f).is_some() {
                    out.extend(ys.iter().filter_map(|a| match a {
                        Arg::Var(x) => Some(*x),
                        Arg::Erased => None,
                    }));
                }
            }
            Instr::Jdecl(_, _, v) => nat_operands(v, out),
            _ => {}
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        for a in alts {
            nat_operands(a.body(), out);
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

/// The `Nat` primitives the native lowering compiles inline (`jit/ops.rs`).
const INLINE_NAT_OPS: &[&str] = &[
    "Nat.add",
    "Nat.sub",
    "Nat.mul",
    "Nat.div",
    "Nat.mod",
    "Nat.decEq",
    "Nat.decLt",
    "Nat.decLe",
];

/// The `Nat` primitives of a body whose two operands `r` knows small: the tag tests the native
/// lowering leaves out.
pub fn small_nat_ops(b: &FnBody, r: &FnRanges) -> usize {
    let mut n = 0;
    for i in &b.instrs {
        match i {
            Instr::Vdecl(_, _, Expr::Fap(f, ys))
                if ys.len() == 2
                    && INLINE_NAT_OPS.contains(&f.to_string().as_str())
                    && ys.iter().all(|a| r.arg(a).small()) =>
            {
                n += 1
            }
            Instr::Jdecl(_, _, v) => n += small_nat_ops(v, r),
            _ => {}
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        n += alts
            .iter()
            .map(|a| small_nat_ops(a.body(), r))
            .sum::<usize>();
    }
    n
}

#[cfg(test)]
mod kernel_type_tests {
    use super::*;
    use crate::decode::DecodeError;

    /// A Lean object built in memory: a scalar, a string or a constructor.
    enum Fake {
        Scalar(usize),
        Str(String),
        /// A constructor: its tag, object fields and scalar bytes.
        Ctor {
            tag: u8,
            fields: Vec<Fake>,
            bytes: Vec<u8>,
        },
    }

    #[derive(Clone, Copy)]
    struct FakeRef<'a>(&'a Fake);

    impl View for FakeRef<'_> {
        fn is_scalar(self) -> bool {
            matches!(self.0, Fake::Scalar(_))
        }
        fn unbox(self) -> usize {
            match self.0 {
                Fake::Scalar(n) => *n,
                _ => 0,
            }
        }
        fn addr(self) -> usize {
            self.0 as *const Fake as usize
        }
        fn tag(self) -> Result<u8> {
            match self.0 {
                Fake::Ctor { tag, .. } => Ok(*tag),
                _ => Err(DecodeError("not a constructor".into())),
            }
        }
        fn num_objs(self) -> Result<usize> {
            match self.0 {
                Fake::Ctor { fields, .. } => Ok(fields.len()),
                _ => Err(DecodeError("not a constructor".into())),
            }
        }
        fn field(self, i: usize) -> Result<Self> {
            match self.0 {
                Fake::Ctor { fields, .. } => fields
                    .get(i)
                    .map(FakeRef)
                    .ok_or_else(|| DecodeError("no such field".into())),
                _ => Err(DecodeError("not a constructor".into())),
            }
        }
        fn ctor_u8(self, offset: usize) -> Result<u8> {
            match self.0 {
                Fake::Ctor { fields, bytes, .. } => offset
                    .checked_sub(8 * fields.len())
                    .and_then(|i| bytes.get(i).copied())
                    .ok_or_else(|| DecodeError("no such byte".into())),
                _ => Err(DecodeError("not a constructor".into())),
            }
        }
        fn string(self) -> Result<String> {
            match self.0 {
                Fake::Str(s) => Ok(s.clone()),
                _ => Err(DecodeError("not a string".into())),
            }
        }
        fn mpz_limbs(self) -> Result<Vec<u64>> {
            Err(DecodeError("unused".into()))
        }
        fn array(self) -> Result<Vec<Self>> {
            Err(DecodeError("unused".into()))
        }
    }

    fn name(dotted: &str) -> Fake {
        dotted.split('.').fold(Fake::Scalar(0), |p, c| Fake::Ctor {
            tag: 1,
            fields: vec![p, Fake::Str(c.to_string())],
            bytes: vec![],
        })
    }

    fn cnst(n: &str) -> Fake {
        Fake::Ctor {
            tag: CONST,
            fields: vec![name(n), Fake::Scalar(0)],
            bytes: vec![],
        }
    }

    fn app(f: Fake, args: Vec<Fake>) -> Fake {
        args.into_iter().fold(f, |f, a| Fake::Ctor {
            tag: APP,
            fields: vec![f, a],
            bytes: vec![],
        })
    }

    fn bvar(i: usize) -> Fake {
        Fake::Ctor {
            tag: BVAR,
            fields: vec![Fake::Scalar(i)],
            bytes: vec![],
        }
    }

    /// `@OfNat.ofNat Nat n (instOfNatNat n)`, as numerals elaborate.
    fn num(n: usize) -> Fake {
        let mk_lit = || Fake::Ctor {
            tag: LIT,
            fields: vec![Fake::Ctor {
                tag: 0,
                fields: vec![Fake::Scalar(n)],
                bytes: vec![],
            }],
            bytes: vec![],
        };
        app(
            cnst("OfNat.ofNat"),
            vec![
                cnst("Nat"),
                mk_lit(),
                app(cnst("instOfNatNat"), vec![mk_lit()]),
            ],
        )
    }

    /// A binder (`fun` or `∀`) of binder info `bi`: the cached `Expr.Data`, then the info.
    fn binder_bi(tag: u8, bi: u8, ty: Fake, body: Fake) -> Fake {
        let mut bytes = vec![0; 8];
        bytes.push(bi);
        Fake::Ctor {
            tag,
            fields: vec![name("x"), ty, body],
            bytes,
        }
    }

    fn binder(tag: u8, ty: Fake, body: Fake) -> Fake {
        binder_bi(tag, 0, ty, body)
    }

    fn arrow(tys: Vec<Fake>, ret: Fake) -> Fake {
        tys.into_iter()
            .rev()
            .fold(ret, |body, ty| binder(FORALL, ty, body))
    }

    fn subtype(pred: Fake) -> Fake {
        app(
            cnst("Subtype"),
            vec![cnst("Nat"), binder(LAM, cnst("Nat"), pred)],
        )
    }

    fn facts(ty: &Fake, arity: usize) -> Option<DeclFacts> {
        let mut dec = Decoder::new();
        let f = Name::from_dotted("Facts.f");
        decl_facts(&mut Objs::new(&mut dec), &f, FakeRef(ty), arity).unwrap()
    }

    /// spec 047 FR1: a constant that has a helper's name gives the helper no facts, wherever in the
    /// name the compiler's part is; `_private` in front is no helper's.
    #[test]
    fn a_helpers_name_gives_no_facts() {
        let ty = app(cnst("Fin"), vec![num(4)]);
        let known = |f: &str| {
            let mut dec = Decoder::new();
            let f = Name::from_dotted(f);
            let facts = decl_facts(&mut Objs::new(&mut dec), &f, FakeRef(&ty), 0);
            facts.unwrap().is_some()
        };
        for f in ["f", "_private.M.0.f", "f_1", "f.spec_0"] {
            assert!(known(f), "{f}");
        }
        for f in [
            "f._closed_2",
            "f._lam_0._boxed",
            "List.foldl._at_.f.spec_0",
            "_private.M.0.f._redArg",
            "_eval",
        ] {
            assert!(!known(f), "{f}");
        }
    }

    /// spec 047 FR1: `Fin n` bounds a value by a literal or by another parameter, `BitVec w` by
    /// `2^w`: `Fin.add (n : Nat) (a b : Fin n) : Fin n` gives its result below its first
    /// argument, which LCNF's types (`Fin lcAny`) no longer say.
    #[test]
    fn fin_and_bitvec_bound_parameters_and_results() {
        let fin_add = arrow(
            vec![
                cnst("Nat"),
                app(cnst("Fin"), vec![bvar(0)]),
                app(cnst("Fin"), vec![bvar(1)]),
            ],
            app(cnst("Fin"), vec![bvar(2)]),
        );
        let f = facts(&fin_add, 3).expect("facts");
        assert_eq!(
            f.params,
            vec![ValFact::Any, ValFact::BelowParam(0), ValFact::BelowParam(0)]
        );
        assert_eq!(f.ret, ValFact::BelowParam(0));
        assert_eq!(
            f.ret_range(&[Range::exact(256), Range::ANY, Range::ANY]),
            Range::bounded(0, 255)
        );
        let lits = arrow(
            vec![
                app(cnst("Fin"), vec![num(256)]),
                app(cnst("BitVec"), vec![num(16)]),
            ],
            cnst("Nat"),
        );
        let f = facts(&lits, 2).expect("facts");
        assert_eq!(
            f.param_ranges(),
            vec![Range::bounded(0, 255), Range::bounded(0, 65535)]
        );
        assert_eq!(f.ret, ValFact::Any);
        // More parameters than the type has binders: the IR's parameters do not match them.
        assert_eq!(facts(&lits, 3), None);
        // Nothing to say.
        assert_eq!(facts(&arrow(vec![cnst("Nat")], cnst("Nat")), 1), None);
    }

    /// spec 047 FR9: a `Vector α n` parameter or result has the literal length `n`, and an
    /// instance-implicit binder (`[inst : Add α]`) is a type class dictionary.
    #[test]
    fn vectors_have_lengths_and_instances_are_marked() {
        // `{α : Type} → [inst : Add α] → Vector α 4 → Vector α 4`
        let vec4 = |a: Fake| app(cnst("Vector"), vec![a, num(4)]);
        let ty = binder(
            FORALL,
            Fake::Ctor {
                tag: 3,
                fields: vec![Fake::Scalar(0)],
                bytes: vec![],
            },
            binder_bi(
                FORALL,
                3,
                app(cnst("Add"), vec![bvar(0)]),
                binder(FORALL, vec4(bvar(1)), vec4(bvar(2))),
            ),
        );
        let f = facts(&ty, 3).expect("facts");
        assert_eq!(f.param_len(2), Some(4));
        assert_eq!(f.param_len(0), None);
        assert_eq!(f.ret_len(), Some(4));
        assert!(f.is_inst(1));
        assert!(!f.is_inst(0) && !f.is_inst(2));
    }

    /// spec 047 FR1: a subtype of `Nat` bounds its values by its predicate: `x < c`, `x ≤ c`,
    /// `x ≠ 0`, `c < x`, and their conjunctions.
    #[test]
    fn subtype_predicates_bound_values() {
        let lt = |a: Fake, b: Fake| app(cnst("LT.lt"), vec![cnst("Nat"), cnst("instLTNat"), a, b]);
        let ne0 = app(cnst("Ne"), vec![cnst("Nat"), bvar(0), num(0)]);
        let ty = arrow(
            vec![
                subtype(lt(bvar(0), num(1000))),
                subtype(ne0),
                subtype(app(
                    cnst("And"),
                    vec![lt(num(9), bvar(0)), lt(bvar(0), num(20))],
                )),
            ],
            subtype(app(
                cnst("LE.le"),
                vec![cnst("Nat"), cnst("instLENat"), bvar(0), num(7)],
            )),
        );
        let f = facts(&ty, 3).expect("facts");
        assert_eq!(
            f.param_ranges(),
            vec![
                Range::bounded(0, 999),
                Range::at_least(1),
                Range::bounded(10, 19),
            ]
        );
        assert_eq!(f.ret, ValFact::Range(Range::bounded(0, 7)));
    }

    /// spec 047 FR1: custom `LT Nat`, `LE Nat`, and `OfNat Nat` instances must never forge bounds.
    #[test]
    fn custom_lt_le_and_ofnat_instances_are_ignored() {
        let rev_lt = app(
            cnst("LT.lt"),
            vec![cnst("Nat"), cnst("revLT"), bvar(0), num(10)],
        );
        let rev_le = app(
            cnst("LE.le"),
            vec![cnst("Nat"), cnst("revLE"), bvar(0), num(10)],
        );
        let bad_ofnat = app(
            cnst("OfNat.ofNat"),
            vec![
                cnst("Nat"),
                Fake::Ctor {
                    tag: LIT,
                    fields: vec![Fake::Ctor {
                        tag: 0,
                        fields: vec![Fake::Scalar(10)],
                        bytes: vec![],
                    }],
                    bytes: vec![],
                },
                cnst("badOfNat"),
            ],
        );
        let ty = arrow(
            vec![
                subtype(rev_lt),
                subtype(rev_le),
                app(cnst("Fin"), vec![bad_ofnat]),
            ],
            cnst("Nat"),
        );
        assert_eq!(facts(&ty, 3), None);
    }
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

    fn param(x: VarId) -> Param {
        Param {
            x,
            borrow: false,
            ty: IrType::TObject,
        }
    }

    fn none(_: &Name, _: &[Range]) -> Option<Range> {
        None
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
        let r = analyze(&[param(1)], &[], &body, &none);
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
        assert_eq!(primitive("Nat.log2", &[big]), Some(Range::ANY));
        assert_eq!(
            primitive("Nat.log2", &[Range::bounded(16, 255)]),
            Some(Range::bounded(4, 7))
        );
        assert_eq!(
            primitive("Nat.shiftRight", &[big, Range::exact(128)]),
            Some(Range::ANY)
        );
        assert_eq!(
            primitive("Nat.shiftRight", &[big, Range::exact(65)]),
            Some(Range::ANY)
        );
        assert_eq!(
            primitive("Nat.div", &[big, Range::exact(1u128 << 65)]),
            Some(Range::ANY)
        );
        assert_eq!(primitive("Nat.div", &[big_lo, big]), Some(Range::ANY));
        assert_eq!(
            primitive("Nat.sub", &[big, Range::exact(1u128 << 127)]),
            Some(Range::ANY)
        );
        assert_eq!(
            primitive("Nat.mod", &[big, Range::at_least(1)]),
            Some(Range::ANY)
        );
        assert_eq!(
            primitive("Nat.lor", &[big, Range::exact(1)]),
            Some(Range::ANY)
        );
        assert_eq!(
            primitive("Nat.gcd", &[big, Range::exact(0)]),
            Some(Range::ANY)
        );
        let (rx, _) = refine(Cmp::Lt, true, big, big);
        assert_eq!(rx.hi, None);
        let (_, ry) = refine(Cmp::Le, false, big, big);
        assert_eq!(ry.hi, None);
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
        let r = analyze(&[], &[], &body, &none);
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
                tid: Name::from_dotted("Bool"),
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
        let guards = loop_guards(&f, &params, &[], &body, &none).expect("guards");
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
        let fast = analyze(
            &params,
            &[Range::bounded(0, 1000002), Range::ANY, Range::ANY],
            &body,
            &none,
        );
        let slow = analyze(&params, &[], &body, &none);
        // In range, `acc * 7`, the sum and the remainder need no tag test.
        assert!(small_nat_ops(&body, &fast) > small_nat_ops(&body, &slow));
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
                tid: Name::from_dotted("Bool"),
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
        let r = analyze(&params, &[], &body, &none);
        assert_eq!(r.get(12), Range::bounded(1, 1000));
        // Where `i < 1000` fails, `i` is at least 1000, so `1000 - i` is 0.
        assert_eq!(r.get(20), Range::exact(0));
        assert_eq!(r.comparison(4).map(|c| c.0), Some(Cmp::Lt));
        let guards = loop_guards(&f, &params, &[], &body, &none).expect("guards");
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
                tid: Name::from_dotted("Bool"),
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
            let guards = loop_guards(&f, &[param(1)], &[], &body(write), &none);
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
                tid: Name::from_dotted("Bool"),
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
        let guards = loop_guards(&f, &params, &[], &body, &none).expect("guards");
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
        let fast = analyze_assuming(
            &params,
            &[Range::ANY, Range::ANY, i],
            &guards.assumed(),
            &body,
            &none,
        );
        // Where `i < stop` holds, `i + step` is small.
        assert!(fast.get(11).small());
    }

    /// spec 047 FR1: a call's result takes the range its callee's type gives it, from the
    /// arguments' (`Fin.add n a b < n`).
    #[test]
    fn calls_take_their_callees_result_facts() {
        let facts = DeclFacts {
            params: vec![ValFact::Any, ValFact::BelowParam(0), ValFact::BelowParam(0)],
            ret: ValFact::BelowParam(0),
            lens: vec![],
            insts: vec![],
        };
        let ret_of = |f: &Name, args: &[Range]| -> Option<Range> {
            (f.to_string() == "Fin.add").then(|| facts.ret_range(args))
        };
        let body = FnBody {
            instrs: vec![lit(3, 256), fap(4, "Fin.add", &[3, 1, 2])],
            term: Terminal::Ret(Arg::Var(4)),
        };
        let r = analyze(&[param(1), param(2)], &[], &body, &ret_of);
        assert_eq!(r.get(4), Range::bounded(0, 255));
        assert_eq!(
            facts.param_ranges(),
            vec![Range::ANY, Range::ANY, Range::ANY]
        );
    }
}
