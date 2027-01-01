//! Lean v4.36.0's `src/Lean/Meta/Offset.lean` and `NatInstTesters.lean` (Copyright (c) 2019 Microsoft Corporation, Apache
//! 2.0). `evalNat` and `isOffset?`, for both forms of a term (spec 027 FR66), and `isDefEqOffset`, by which the engine
//! compares `s + k₁` with `t + k₂` and numerals.

use crate::Checker;
use crate::R;
use crate::defeq::{LB, is_expr_def_eq_aux};
use crate::form::MetaForm;
use crate::inst_testers::{LibInst, is_inst, nat};
use crate::terms::name;
use crate::trace::{self, Class, Piece};
use crate::{ArenaCtx, Transparency, inst};
use slean_base::name;
use slean_base::names::NameLit;
use slean_base::number::Natural;
use slean_term::form::{Form as _, View};
use slean_term::{ExprId, ExprView, NameId, NatValue, Terms as _, TermsMut as _};
use smallvec::SmallVec;

/// `e.consumeMData` (reads 16-byte `ExprNode` directly, zero cold-table access).
#[inline]
pub fn consume_mdata<C: crate::ReduceCtx>(chk: &Checker<'_, C>, mut e: ExprId) -> ExprId {
    loop {
        let n = chk.st.expr(e);
        if n.kind() != slean_term::ExprKind::MData {
            return e;
        }
        e = ExprId(n.raw_b());
    }
}

/// What a function of `Nat`'s does, in whichever way it's written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum NatOp {
    /// The number itself (`OfNat.ofNat`).
    Number,
    Succ,
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Pow,
    /// One that `evalNat` doesn't know: `reduceNat?`'s.
    Other,
    /// None: an annotation of a type, which `match_expr` leaves out (`Expr.cleanupAnnotations`).
    Annotation,
}

/// A function of `Nat`'s written in one way: its name, how many arguments it has, and, where it's a class's, which
/// instance it has to have.
pub struct NatHead {
    /// The constant.
    pub name: NameLit,
    op: NatOp,
    arity: usize,
    inst: Option<&'static LibInst>,
}

const fn own(name: NameLit, op: NatOp, arity: usize) -> NatHead {
    NatHead {
        name,
        op,
        arity,
        inst: None,
    }
}

const fn of_class(name: NameLit, op: NatOp, arity: usize, inst: &'static LibInst) -> NatHead {
    NatHead {
        name,
        op,
        arity,
        inst: Some(inst),
    }
}

/// The constants that `evalNat`, `isOffset?` and `reduceNat?` look at.
pub const NAT_HEADS: &[NatHead] = &[
    of_class(name!("OfNat.ofNat"), NatOp::Number, 3, &nat::OF_NAT),
    own(name!("Nat.succ"), NatOp::Succ, 1),
    own(name!("Nat.add"), NatOp::Add, 2),
    of_class(name!("Add.add"), NatOp::Add, 4, &nat::ADD),
    of_class(name!("HAdd.hAdd"), NatOp::Add, 6, &nat::HADD),
    own(name!("Nat.sub"), NatOp::Sub, 2),
    of_class(name!("Sub.sub"), NatOp::Sub, 4, &nat::SUB),
    of_class(name!("HSub.hSub"), NatOp::Sub, 6, &nat::HSUB),
    own(name!("Nat.mul"), NatOp::Mul, 2),
    of_class(name!("Mul.mul"), NatOp::Mul, 4, &nat::MUL),
    of_class(name!("HMul.hMul"), NatOp::Mul, 6, &nat::HMUL),
    own(name!("Nat.div"), NatOp::Div, 2),
    of_class(name!("Div.div"), NatOp::Div, 4, &nat::DIV),
    of_class(name!("HDiv.hDiv"), NatOp::Div, 6, &nat::HDIV),
    own(name!("Nat.mod"), NatOp::Mod, 2),
    of_class(name!("Mod.mod"), NatOp::Mod, 4, &nat::MOD),
    of_class(name!("HMod.hMod"), NatOp::Mod, 6, &nat::HMOD),
    own(name!("Nat.pow"), NatOp::Pow, 2),
    of_class(name!("NatPow.pow"), NatOp::Pow, 4, &nat::NAT_POW),
    of_class(name!("Pow.pow"), NatOp::Pow, 5, &nat::POW),
    of_class(name!("HPow.hPow"), NatOp::Pow, 6, &nat::HPOW),
    own(name!("Nat.gcd"), NatOp::Other, 2),
    own(name!("Nat.beq"), NatOp::Other, 2),
    own(name!("Nat.ble"), NatOp::Other, 2),
    own(name!("Nat.land"), NatOp::Other, 2),
    own(name!("Nat.lor"), NatOp::Other, 2),
    own(name!("Nat.xor"), NatOp::Other, 2),
    own(name!("Nat.shiftLeft"), NatOp::Other, 2),
    own(name!("Nat.shiftRight"), NatOp::Other, 2),
    own(name!("optParam"), NatOp::Annotation, 2),
    own(name!("autoParam"), NatOp::Annotation, 2),
    own(name!("outParam"), NatOp::Annotation, 1),
    own(name!("semiOutParam"), NatOp::Annotation, 1),
];

/// The function of `Nat`'s at the head of `e`, metadata left out. Few terms have one, so this is asked before anything else.
fn head_of<F: MetaForm>(f: &mut F, mut e: F::Expr) -> Option<&'static NatHead> {
    loop {
        e = match f.app(e) {
            Some((g, _)) => g,
            None => match f.view(e) {
                View::MData(_, x) => x,
                View::Const(c, _) => return f.nat_head(c),
                _ => return None,
            },
        }
    }
}

/// `e` as `match_expr` sees it, where it's a function of `Nat`'s with all its arguments: which, and those.
fn nat_app<F: MetaForm>(
    f: &mut F,
    e: F::Expr,
) -> Option<(&'static NatHead, SmallVec<[F::Expr; 8]>)> {
    head_of(f, e)?;
    let mut args = SmallVec::new();
    let mut e = f.cleanup_annotations(e);
    while let Some((g, a)) = f.app(e) {
        args.push(a);
        e = f.cleanup_annotations(g);
    }
    args.reverse();
    let View::Const(c, _) = f.view(e) else {
        return None;
    };
    let h = f.nat_head(c)?;
    (h.arity == args.len()).then_some((h, args))
}

/// What an `evalNat` looks at.
#[derive(Default)]
struct Looked {
    /// How many terms and instances.
    at: u64,
    /// Whether a power is one of them.
    power: bool,
}

/// `evalNat e`
pub fn eval_nat<F: MetaForm>(f: &mut F, e: F::Expr) -> Result<Option<Natural>, F::Error> {
    let mut looked = Looked::default();
    let v = eval_nat_visit(f, e, &mut looked);
    f.charge(crate::beats::EVAL_NAT * looked.at);
    v
}

/// `evalNat.visit e`. A value that the form knows from before counts as many terms as when it was worked out.
fn eval_nat_visit<F: MetaForm>(
    f: &mut F,
    mut e: F::Expr,
    looked: &mut Looked,
) -> Result<Option<Natural>, F::Error> {
    looked.at = looked.at.saturating_add(1);
    loop {
        match f.view(e) {
            View::MData(_, x) => e = x,
            View::Nat(n) => return Ok(Some(f.natural(n))),
            View::Const(c, _) => {
                return Ok((c == f.known(name!("Nat.zero"))).then_some(Natural::ZERO));
            }
            View::App(..) | View::MVar(_) => break,
            _ => return Ok(None),
        }
    }
    if let Some((v, at)) = f.nat_value(e) {
        looked.at = looked.at.saturating_add(at);
        return Ok(Some(v));
    }
    let mut below = Looked::default();
    let v = eval_nat_app(f, e, &mut below);
    looked.at = looked.at.saturating_add(below.at);
    looked.power |= below.power;
    // A power depends on the options where it's asked (`exponentiation.threshold`, and whether a refusal warns), which a
    // simproc can change inside a question. So neither it nor what it's a part of is kept.
    if let Ok(Some(v)) = &v
        && !below.power
    {
        f.keep_nat_value(e, v, below.at);
    }
    v
}

/// [`eval_nat_visit`] of an application or a metavariable.
fn eval_nat_app<F: MetaForm>(
    f: &mut F,
    e: F::Expr,
    looked: &mut Looked,
) -> Result<Option<Natural>, F::Error> {
    // A metavariable whose value is a number is none of `evalNat.visit`'s patterns.
    let e = f.instantiate_if_mvar_app(e);
    let Some((h, args)) = nat_app(f, e) else {
        return Ok(None);
    };
    looked.at += h.inst.map_or(0, LibInst::depth);
    let inst = |f: &mut F, at: usize| h.inst.is_none_or(|i| is_inst(f, i, args[at]));
    let [.., x, y] = args[..] else {
        // `Nat.succ`, or an annotation
        return Ok(match h.op {
            NatOp::Succ => eval_nat_visit(f, args[0], looked)?.map(|n| n + Natural::ONE),
            _ => None,
        });
    };
    if h.op == NatOp::Number {
        // `@OfNat.ofNat _ x y`
        return match inst(f, 2) {
            true => eval_nat_visit(f, x, looked),
            false => Ok(None),
        };
    }
    if h.inst.is_some() && !inst(f, h.arity - 3) {
        return Ok(None);
    }
    if h.op == NatOp::Pow {
        looked.power = true;
        // `evalPow`: `guard (← checkExponent n)`, a warning and no value past `exponentiation.threshold`.
        let Some(n) = eval_nat_visit(f, y, looked)? else {
            return Ok(None);
        };
        if !f.check_exponent(&n)? {
            return Ok(None);
        }
        return Ok(eval_nat_visit(f, x, looked)?.map(|b| f.nat_pow(&b, &n)));
    }
    let op: fn(Natural, Natural) -> Natural = match h.op {
        NatOp::Add => |a, b| a + b,
        NatOp::Sub => |a, b| a - b,
        NatOp::Mul => |a, b| a * b,
        NatOp::Div => |a, b| a / b,
        NatOp::Mod => |a, b| a % b,
        _ => return Ok(None),
    };
    let Some(x) = eval_nat_visit(f, x, looked)? else {
        return Ok(None);
    };
    Ok(eval_nat_visit(f, y, looked)?.map(|y| op(x, y)))
}

/// `isOffset? e`: `a` and `k`, where `e` is `a + k`.
///
/// Lean's calls itself for each `+ k` and each `Nat.succ`, and takes the same heartbeats for each: an instance search whose goals get longer at
/// each step, like `HasCoerce a (Top n.succ)` from `HasCoerce a (Bot n)`, ends by them.
pub fn is_offset<F: MetaForm>(
    f: &mut F,
    e: F::Expr,
) -> Result<Option<(F::Expr, Natural)>, F::Error> {
    let (mut at, mut sum, mut steps) = (e, None::<Natural>, 0);
    let r = loop {
        match less_than(f, at) {
            Ok(Some((a, k))) => {
                steps += 1;
                sum = Some(match sum {
                    Some(s) => s + k,
                    None => k,
                });
                at = a;
            }
            Ok(None) => break Ok(sum.map(|k| (at, k))),
            Err(e) => break Err(e),
        }
    };
    f.charge(crate::beats::OFFSET * steps);
    r
}

/// One step of [`is_offset`]: `a` and `k` where `e` is written `a + k`, or `1` where it's `Nat.succ a`.
fn less_than<F: MetaForm>(f: &mut F, e: F::Expr) -> Result<Option<(F::Expr, Natural)>, F::Error> {
    let e = f.instantiate_if_mvar_app(e);
    let Some((h, args)) = nat_app(f, e) else {
        return Ok(None);
    };
    if h.op == NatOp::Succ {
        return Ok(Some((args[0], Natural::ONE)));
    }
    if h.op != NatOp::Add {
        return Ok(None);
    }
    if let Some(inst) = h.inst {
        let inst = f.lib_inst(inst);
        if !f.matches_instance(args[h.arity - 3], inst)? {
            return Ok(None);
        }
    }
    let (a, b) = (args[h.arity - 2], args[h.arity - 1]);
    Ok(eval_nat(f, b)?.map(|b| (a, b)))
}

/// What the engine's constant `c` is of [`NAT_HEADS`].
#[inline]
pub(crate) fn nat_head<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    c: NameId,
) -> Option<&'static NatHead> {
    if let Some(hit) = C::lookup_nat_head(chk, c) {
        return hit;
    }
    let h = crate::NatHeads::from_entries(NAT_HEADS.iter().map(|h| (name(chk, h.name), h)));
    let hit = h.get(c);
    C::set_nat_heads(chk, h);
    hit
}

/// `matchesInstance i inst`: `withNewMCtxDepth (withTransparency .instances (isDefEq i inst))`.
pub(crate) fn matches_instance<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    i: ExprId,
    inst_e: ExprId,
) -> R<bool> {
    let i = inst(chk, i);
    let mut cfg = chk.ctx.config();
    cfg.transparency = Transparency::Instances;
    crate::with_new_mctx_depth(chk, |chk| {
        C::with_config(chk, cfg, |chk| crate::defeq::is_def_eq(chk, i, inst_e))
    })
}

fn nat_ty(chk: &mut Checker<'_, impl ArenaCtx>) -> ExprId {
    let n = name(chk, name!("Nat"));
    let ls = chk.st.intern_levels(&[]);
    chk.st.mk_const(n, ls)
}

fn zero_levels(chk: &mut Checker<'_, impl ArenaCtx>, k: usize) -> slean_term::LevelsId {
    let z = chk.st.intern_level(slean_term::LevelView::Zero);
    chk.st.intern_levels(&vec![z; k])
}

/// `mkNatLit n`: `OfNat.ofNat Nat n (instOfNatNat n)`.
pub(crate) fn mk_nat_lit(chk: &mut Checker<'_, impl ArenaCtx>, v: &Natural) -> ExprId {
    let r = chk.st.mk_nat_lit(v);
    let ofnat = name(chk, name!("OfNat.ofNat"));
    let ls = zero_levels(chk, 1);
    let f = chk.st.mk_const(ofnat, ls);
    let t = nat_ty(chk);
    let i = name(chk, name!("instOfNatNat"));
    let ls0 = chk.st.intern_levels(&[]);
    let ic = chk.st.mk_const(i, ls0);
    let inst_e = chk.st.mk_app(ic, r);
    chk.mk_apps(f, &[t, r, inst_e])
}

/// `mkNatAdd a b`
pub(crate) fn mk_nat_add(chk: &mut Checker<'_, impl ArenaCtx>, a: ExprId, b: ExprId) -> ExprId {
    let n = name(chk, name!("HAdd.hAdd"));
    let ls = zero_levels(chk, 3);
    let f = chk.st.mk_const(n, ls);
    let t = nat_ty(chk);
    let i = nat::HADD.term(chk);
    chk.mk_apps(f, &[t, t, t, i, a, b])
}

/// `mkOffset e k`
fn mk_offset<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId, k: Natural) -> R<ExprId> {
    Ok(if k == Natural::ZERO {
        e
    } else if eval_nat(chk, e)?.is_some_and(|v| v == Natural::ZERO) {
        mk_nat_lit(chk, &k)
    } else {
        let lit = mk_nat_lit(chk, &k);
        mk_nat_add(chk, e, lit)
    })
}

/// `cleanupNatOffsetMajor e` (Lean v4.36.0's `src/Lean/Meta/WHNF.lean`): an offset `a + k`
/// (`isOffset?`) as the application of `Nat.succ` a recursor's rule matches, `a.succ` or
/// `(a + (k - 1)).succ`; `a` when `k` is 0, and any other term as it is.
pub fn cleanup_nat_offset_major<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    let Some((a, k)) = is_offset(chk, e)? else {
        return Ok(e);
    };
    if k == Natural::ZERO {
        return Ok(a);
    }
    let pred = k - Natural::ONE;
    let a = if pred == Natural::ZERO {
        a
    } else {
        let lit = mk_nat_lit(chk, &pred);
        mk_nat_add(chk, a, lit)
    };
    let succ = name(chk, name!("Nat.succ"));
    let ls = chk.st.intern_levels(&[]);
    let succ = chk.st.mk_const(succ, ls);
    Ok(chk.st.mk_app(succ, a))
}

/// `isDefEqOffset s t`
pub(crate) fn is_def_eq_offset<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    s: ExprId,
    t: ExprId,
) -> R<LB> {
    if !chk.ctx.config().offset_cnstrs {
        return Ok(LB::Undef);
    }
    // `ifNatExpr`: `s`'s type is `Nat` (in a new metavariable context depth: nothing assigned).
    let if_nat = |chk: &mut Checker<'_, C>| -> R<bool> {
        let ty = crate::infer::infer_type(chk, s)?;
        let ty = inst(chk, ty);
        let nat = nat_ty(chk);
        // `withNewMCtxDepth <| Meta.isExprDefEqAux type (mkConst ``Nat)`
        if chk.st.expr(ty).has_mvar() {
            let frozen = chk.ctx.mctx_mut().freeze();
            let depths = chk.ctx.mctx_mut().enter_depth();
            let r = is_expr_def_eq_aux(chk, ty, nat);
            let m = chk.ctx.mctx_mut();
            m.thaw(frozen);
            (m.depth, m.level_assign_depth) = depths;
            return r;
        }
        is_expr_def_eq_aux(chk, ty, nat)
    };
    let def_eq = |chk: &mut Checker<'_, C>, a: ExprId, b: ExprId| -> R<LB> {
        if !if_nat(chk)? {
            return Ok(LB::Undef);
        }
        Ok(LB::of(is_expr_def_eq_aux(chk, a, b)?))
    };
    match is_offset(chk, s)? {
        Some((s1, k1)) => match is_offset(chk, t)? {
            Some((t1, k2)) => {
                if k1 == k2 {
                    def_eq(chk, s1, t1)
                } else if k1 < k2 {
                    let t2 = mk_offset(chk, t1, k2 - k1)?;
                    def_eq(chk, s1, t2)
                } else {
                    let s2 = mk_offset(chk, s1, k1 - k2)?;
                    def_eq(chk, s2, t1)
                }
            }
            None => match eval_nat(chk, t)? {
                Some(v2) => {
                    if v2 >= k1 {
                        let lit = mk_nat_lit(chk, &(v2 - k1));
                        def_eq(chk, s1, lit)
                    } else if if_nat(chk)? {
                        Ok(LB::False)
                    } else {
                        Ok(LB::Undef)
                    }
                }
                None => Ok(LB::Undef),
            },
        },
        None => match eval_nat(chk, s)? {
            Some(v1) => match is_offset(chk, t)? {
                Some((t1, k2)) => {
                    if v1 >= k2 {
                        let lit = mk_nat_lit(chk, &(v1 - k2));
                        def_eq(chk, lit, t1)
                    } else if if_nat(chk)? {
                        Ok(LB::False)
                    } else {
                        Ok(LB::Undef)
                    }
                }
                None => match eval_nat(chk, t)? {
                    Some(v2) => {
                        if if_nat(chk)? {
                            Ok(LB::of(v1 == v2))
                        } else {
                            Ok(LB::Undef)
                        }
                    }
                    None => Ok(LB::Undef),
                },
            },
            None => Ok(LB::Undef),
        },
    }
}

/// `withNatValue a k`'s value: `a` instantiated, without free variables or metavariables, its
/// `whnf` `Nat.zero` or a literal.
fn with_nat_value<C: ArenaCtx>(chk: &mut Checker<'_, C>, a: ExprId) -> R<Option<Natural>> {
    if !chk.st.expr(a).has_expr_mvar() && chk.st.expr(a).has_fvar() {
        return Ok(None);
    }
    let a = inst(chk, a);
    if chk.st.expr(a).has_expr_mvar() || chk.st.expr(a).has_fvar() {
        return Ok(None);
    }
    let a = chk.whnf(a)?;
    Ok(match chk.st.expr_view(a) {
        ExprView::Const(c, _) if c == name(chk, name!("Nat.zero")) => Some(Natural::ZERO),
        ExprView::Nat(NatValue::Small(n)) => Some(Natural::from(n)),
        ExprView::Nat(NatValue::Big(n)) => Some(chk.st.nat(n).clone()),
        _ => None,
    })
}

/// Whether `reduceNat?` computes with `op`, one of [`NAT_HEADS`], applied to `arity` arguments.
pub fn computes(op: &str, arity: usize) -> bool {
    let of_two = [
        "Nat.add",
        "Nat.sub",
        "Nat.mul",
        "Nat.div",
        "Nat.mod",
        "Nat.pow",
        "Nat.gcd",
        "Nat.beq",
        "Nat.ble",
        "Nat.land",
        "Nat.lor",
        "Nat.xor",
        "Nat.shiftLeft",
        "Nat.shiftRight",
    ];
    match arity {
        1 => op == "Nat.succ",
        2 => of_two.contains(&op),
        _ => false,
    }
}

/// What `reduceNat?` computes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Computed {
    /// A number.
    Nat(Natural),
    /// A comparison's answer.
    Bool(bool),
}

/// What `reduceNat?` makes of `op` on numbers, if it computes with it ([`computes`]). (Of a power its exponent was looked at before.)
pub fn computed<F: MetaForm>(f: &F, op: &str, values: &[Natural]) -> Option<Computed> {
    let (a, b) = match values {
        [a] if op == "Nat.succ" => return Some(Computed::Nat(a + &Natural::ONE)),
        [a, b] => (a, b),
        _ => return None,
    };
    Some(Computed::Nat(match op {
        "Nat.beq" => return Some(Computed::Bool(a == b)),
        "Nat.ble" => return Some(Computed::Bool(a <= b)),
        "Nat.add" => a + b,
        "Nat.sub" => a - b,
        "Nat.mul" => a * b,
        "Nat.div" => a / b,
        "Nat.mod" => a % b,
        "Nat.pow" => f.nat_pow(a, b),
        "Nat.gcd" => a.gcd(b),
        "Nat.land" => a & b,
        "Nat.lor" => a | b,
        "Nat.xor" => a ^ b,
        "Nat.shiftLeft" => f.nat_shift_left(a, b),
        "Nat.shiftRight" => b.to_usize().map_or(Natural::ZERO, |k| a >> k),
        _ => return None,
    }))
}

/// What `trace.Meta.isDefEq.whnf.reduceBinOp` says of it: two numbers with a word between them, if it's no comparison.
pub fn says(op: &str, values: &[Natural]) -> Option<[String; 3]> {
    let by = match op {
        "Nat.beq" | "Nat.ble" => return None,
        "Nat.pow" => " ^ ",
        _ => " op ",
    };
    let [a, b] = values else {
        return None;
    };
    Some([a.to_string(), by.into(), b.to_string()])
}

/// `reduceNat? e`: a `Nat` operation on literals evaluated (`Nat.succ`, the arithmetic, the
/// comparisons `beq`/`ble`, the bitwise operations and shifts).
pub fn reduce_nat<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Option<ExprId>> {
    let Some(op) = head_of(chk, e).map(|h| h.name.text()) else {
        return Ok(None);
    };
    let mut args = Vec::new();
    chk.st.app_spine(e, &mut args);
    if !computes(op, args.len()) {
        return Ok(None);
    }
    let mut values = Vec::with_capacity(args.len());
    for a in args {
        let Some(n) = with_nat_value(chk, a)? else {
            return Ok(None);
        };
        values.push(n);
    }
    // `guard (← checkExponent b)`
    if op == "Nat.pow" && !C::check_exponent(chk, &values[1], true) {
        return Ok(None);
    }
    if C::traces(chk, Class::ReduceBinOp)
        && let Some(says) = says(op, &values)
    {
        trace::line(chk, Class::ReduceBinOp, || says.map(Piece::Given));
    }
    Ok(match computed(chk, op, &values) {
        Some(Computed::Nat(n)) => Some(chk.st.mk_nat_lit(&n)),
        Some(Computed::Bool(b)) => {
            let c = if b {
                name!("Bool.true")
            } else {
                name!("Bool.false")
            };
            let c = name(chk, c);
            Some(chk.st.mk_const(c, slean_term::LevelsId::EMPTY))
        }
        None => None,
    })
}

/// `isDefEqNat s t`: closed `Nat` operations on literals evaluated.
pub(crate) fn is_def_eq_nat<C: ArenaCtx>(chk: &mut Checker<'_, C>, s: ExprId, t: ExprId) -> R<LB> {
    let closed = |chk: &Checker<'_, C>, e: ExprId| {
        let n = chk.st.expr(e);
        !n.has_fvar() && !n.has_mvar()
    };
    if !closed(chk, s) || !closed(chk, t) {
        return Ok(LB::Undef);
    }
    let s2 = reduce_nat(chk, s)?;
    let t2 = reduce_nat(chk, t)?;
    match (s2, t2) {
        (None, None) => Ok(LB::Undef),
        (s2, t2) => Ok(LB::of(is_expr_def_eq_aux(
            chk,
            s2.unwrap_or(s),
            t2.unwrap_or(t),
        )?)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_ctx::{TestCtx, with_test_checker};
    use slean_term::LevelsId;

    fn konst(chk: &mut Checker<'_, TestCtx>, c: &str) -> ExprId {
        let n = chk.st.mk_name_from_dotted(c);
        chk.st.mk_const(n, LevelsId::EMPTY)
    }

    /// spec 027 DEC-2: `NatHeads` finds every head it was made of, and no other name.
    #[test]
    fn nat_heads_bloom_filter_matches_all_entries() {
        let id = |i: usize| NameId((i * i * 977 + 1) as u32);
        let entries = NAT_HEADS.iter().enumerate();
        let table = crate::NatHeads::from_entries(entries.map(|(i, h)| (id(i), h)));
        for (i, h) in NAT_HEADS.iter().enumerate() {
            assert!(table.get(id(i)).is_some_and(|found| std::ptr::eq(found, h)));
        }
        for i in 0..NAT_HEADS.len() {
            assert!(table.get(NameId(id(i).0 + 1)).is_none());
        }
    }

    /// spec 001 FR5: neither a power nor what it's a part of is kept in a question's values, as the options where it's
    /// asked decide it; what has none in it is.
    #[test]
    fn a_power_is_not_kept_in_a_questions_values() {
        with_test_checker(|chk| {
            let (add, pow) = (konst(chk, "Nat.add"), konst(chk, "Nat.pow"));
            let [one, two, five] = [1, 2, 5].map(|n| chk.st.mk_nat_small(n));
            let mut sum = one;
            for _ in 0..20 {
                sum = chk.mk_apps(add, &[sum, one]);
            }
            let power = chk.mk_apps(pow, &[two, five]);
            let both = chk.mk_apps(add, &[sum, power]);
            assert_eq!(eval_nat(chk, both).unwrap(), Some(Natural::from(53u64)));
            let kept = |e| chk.ctx.mctx().nat_values.get(e).is_some();
            assert_eq!([sum, power, both].map(kept), [true, false, false]);
        });
    }

    /// spec 027 FR47: what's computed is what's said to be, for each of `Nat`'s functions, and nothing else is.
    #[test]
    fn what_computes_is_computed() {
        with_test_checker(|chk| {
            let [five, three] = [5u32, 3].map(Natural::from);
            let nat = |n: u32| Some(Computed::Nat(Natural::from(n)));
            for (op, r) in [
                ("Nat.add", nat(8)),
                ("Nat.sub", nat(2)),
                ("Nat.mul", nat(15)),
                ("Nat.div", nat(1)),
                ("Nat.mod", nat(2)),
                ("Nat.pow", nat(125)),
                ("Nat.gcd", nat(1)),
                ("Nat.beq", Some(Computed::Bool(false))),
                ("Nat.ble", Some(Computed::Bool(false))),
                ("Nat.land", nat(1)),
                ("Nat.lor", nat(7)),
                ("Nat.xor", nat(6)),
                ("Nat.shiftLeft", nat(40)),
                ("Nat.shiftRight", nat(0)),
                ("Nat.succ", None),
                ("Nat.log2", None),
            ] {
                let two = [five.clone(), three.clone()];
                assert_eq!(computed(chk, op, &two), r, "{op}");
                assert_eq!(computes(op, 2), r.is_some(), "{op}");
                let one = computed(chk, op, &two[..1]);
                assert_eq!(one, (op == "Nat.succ").then(|| nat(6)).flatten(), "{op}");
                assert_eq!(computes(op, 1), one.is_some(), "{op}");
            }
        });
    }

    /// spec 027 FR20: `Nat.shiftLeft` and `Nat.pow` of literals reduce as Lean's do: a shift by 2^25 to
    /// a literal of 4 MiB, a power only up to `exponentiation.threshold`.
    #[test]
    fn reduce_nat_shifts_and_powers() {
        with_test_checker(|chk| {
            let shl = konst(chk, "Nat.shiftLeft");
            let pow = konst(chk, "Nat.pow");
            let one = chk.st.mk_nat_small(1);
            let two = chk.st.mk_nat_small(2);
            let mid_exp = chk.st.mk_nat_small(1u64 << 25);

            let e_shl_mid = chk.mk_apps(shl, &[one, mid_exp]);
            let r_mid = reduce_nat(chk, e_shl_mid)
                .unwrap()
                .expect("1 <<< (1 << 25) reduces");
            assert!(matches!(
                chk.st.expr_view(r_mid),
                ExprView::Nat(NatValue::Big(_))
            ));

            // `checkExponent` refuses 257 (`exponentiation.threshold` is 256).
            let past = chk.st.mk_nat_small(257);
            let e_pow_past = chk.mk_apps(pow, &[two, past]);
            assert_eq!(reduce_nat(chk, e_pow_past).unwrap(), None);

            let ten = chk.st.mk_nat_small(10);
            let e_pow10 = chk.mk_apps(pow, &[two, ten]);
            let expected_1024 = chk.st.mk_nat_small(1024);
            assert_eq!(reduce_nat(chk, e_pow10).unwrap(), Some(expected_1024));
        });
    }
}
