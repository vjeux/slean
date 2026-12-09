//! Port of Lean v4.36.0's `src/Lean/Meta/Offset.lean` and `src/Lean/Meta/NatInstTesters.lean`
//! (Copyright Microsoft Corporation, Apache 2.0) on SAFETY.md's safe API: `evalNat`, the `Nat`
//! offset view `isOffset?` (`e + k`), `mkOffset` and the unifier's `isDefEqOffset`.

use crate::basic::{MetaM, MetaOps, TransparencyMode};
use crate::imports::MetaResult;
use lean_calls::lean as lc;
use lean_obj::Nat;
use slean_core::rt::views::*;

slean_core::static_name! {
    N_NAT = "Nat";
    N_NAT_ZERO = "Nat.zero";
    N_NAT_SUCC = "Nat.succ";
    N_NAT_ADD = "Nat.add";
    N_NAT_SUB = "Nat.sub";
    N_NAT_MUL = "Nat.mul";
    N_NAT_DIV = "Nat.div";
    N_NAT_MOD = "Nat.mod";
    N_NAT_POW = "Nat.pow";
    N_OF_NAT = "OfNat.ofNat";
    N_ADD = "Add.add";
    N_HADD = "HAdd.hAdd";
    N_SUB = "Sub.sub";
    N_HSUB = "HSub.hSub";
    N_MUL = "Mul.mul";
    N_HMUL = "HMul.hMul";
    N_DIV = "Div.div";
    N_HDIV = "HDiv.hDiv";
    N_MOD = "Mod.mod";
    N_HMOD = "HMod.hMod";
    N_NAT_POW_POW = "NatPow.pow";
    N_POW = "Pow.pow";
    N_HPOW = "HPow.hPow";
    N_INST_OF_NAT_NAT = "instOfNatNat";
    N_INST_ADD_NAT = "instAddNat";
    N_INST_SUB_NAT = "instSubNat";
    N_INST_MUL_NAT = "instMulNat";
    N_NAT_INST_DIV = "Nat.instDiv";
    N_NAT_INST_MOD = "Nat.instMod";
    N_INST_NAT_POW_NAT = "instNatPowNat";
    N_INST_POW_NAT = "instPowNat";
    N_INST_HADD = "instHAdd";
    N_INST_HSUB = "instHSub";
    N_INST_HMUL = "instHMul";
    N_INST_HDIV = "instHDiv";
    N_INST_HMOD = "instHMod";
    N_INST_HPOW = "instHPow";
}

/// `instantiateMVarsIfMVarApp e`: what `let_expr … ← e` and a `match_expr e with` `do`
/// element (`meta := true`, the default) match on.
pub fn instantiate_mvars_if_mvar_app(m: &mut MetaM<'_>, e: &Expr) -> Expr {
    if e.get_app_fn().is_mvar() {
        m.instantiate_mvars(e.clone())
    } else {
        e.clone()
    }
}

/// `let_expr c a₁ … aₙ ← e`: `instantiateMVarsIfMVarApp e`, then the arguments when
/// `e.cleanupAnnotations` is `c a₁ … aₙ`.
fn let_expr_m(m: &mut MetaM<'_>, e: &Expr, c: &Name, n: usize) -> Option<Vec<Expr>> {
    let e = instantiate_mvars_if_mvar_app(m, e);
    let_expr(&e, c, n)
}

/// `match_expr e with | c a₁ … aₙ => …`: the arguments when `e.cleanupAnnotations` is
/// `c a₁ … aₙ`.
fn let_expr(e: &Expr, c: &Name, n: usize) -> Option<Vec<Expr>> {
    let e = lc::expr::cleanup_annotations(e.clone());
    if lc::expr::is_app_of_arity(&e, c, Nat::small(n)) {
        Some(e.get_app_args().to_vec())
    } else {
        None
    }
}

/// `Structural.isInst… e` for a constant instance: `let_expr c ← e`.
fn is_inst_const(m: &mut MetaM<'_>, e: &Expr, c: &Name) -> bool {
    let_expr_m(m, e, c, 0).is_some()
}

/// `Structural.isInstH… e`: `let_expr instH… _ i ← e | false; isInst… i`.
fn is_inst_h(
    m: &mut MetaM<'_>,
    e: &Expr,
    hc: &Name,
    n: usize,
    inner: impl Fn(&mut MetaM<'_>, &Expr) -> bool,
) -> bool {
    match let_expr_m(m, e, hc, n) {
        Some(args) => inner(m, &args[n - 1]),
        None => false,
    }
}

fn is_inst_of_nat_nat(m: &mut MetaM<'_>, e: &Expr) -> bool {
    let_expr_m(m, e, N_INST_OF_NAT_NAT.get(), 1).is_some()
}
fn is_inst_add_nat(m: &mut MetaM<'_>, e: &Expr) -> bool {
    is_inst_const(m, e, N_INST_ADD_NAT.get())
}
fn is_inst_sub_nat(m: &mut MetaM<'_>, e: &Expr) -> bool {
    is_inst_const(m, e, N_INST_SUB_NAT.get())
}
fn is_inst_mul_nat(m: &mut MetaM<'_>, e: &Expr) -> bool {
    is_inst_const(m, e, N_INST_MUL_NAT.get())
}
fn is_inst_div_nat(m: &mut MetaM<'_>, e: &Expr) -> bool {
    is_inst_const(m, e, N_NAT_INST_DIV.get())
}
fn is_inst_mod_nat(m: &mut MetaM<'_>, e: &Expr) -> bool {
    is_inst_const(m, e, N_NAT_INST_MOD.get())
}
fn is_inst_nat_pow_nat(m: &mut MetaM<'_>, e: &Expr) -> bool {
    is_inst_const(m, e, N_INST_NAT_POW_NAT.get())
}
fn is_inst_pow_nat(m: &mut MetaM<'_>, e: &Expr) -> bool {
    is_inst_h(m, e, N_INST_POW_NAT.get(), 2, is_inst_nat_pow_nat)
}
fn is_inst_hadd_nat(m: &mut MetaM<'_>, e: &Expr) -> bool {
    is_inst_h(m, e, N_INST_HADD.get(), 2, is_inst_add_nat)
}
fn is_inst_hsub_nat(m: &mut MetaM<'_>, e: &Expr) -> bool {
    is_inst_h(m, e, N_INST_HSUB.get(), 2, is_inst_sub_nat)
}
fn is_inst_hmul_nat(m: &mut MetaM<'_>, e: &Expr) -> bool {
    is_inst_h(m, e, N_INST_HMUL.get(), 2, is_inst_mul_nat)
}
fn is_inst_hdiv_nat(m: &mut MetaM<'_>, e: &Expr) -> bool {
    is_inst_h(m, e, N_INST_HDIV.get(), 2, is_inst_div_nat)
}
fn is_inst_hmod_nat(m: &mut MetaM<'_>, e: &Expr) -> bool {
    is_inst_h(m, e, N_INST_HMOD.get(), 2, is_inst_mod_nat)
}
fn is_inst_hpow_nat(m: &mut MetaM<'_>, e: &Expr) -> bool {
    is_inst_h(m, e, N_INST_HPOW.get(), 3, is_inst_pow_nat)
}

/// `b ^ n` by squaring.
fn nat_pow(b: &Nat, n: &Nat) -> Nat {
    let mut n = n.to_u64().unwrap_or(u64::MAX);
    let mut base = b.clone();
    let mut acc = Nat::small(1);
    while n > 0 {
        if n & 1 == 1 {
            acc = acc.mul(&base);
        }
        n >>= 1;
        if n > 0 {
            base = base.mul(&base);
        }
    }
    acc
}

/// `evalNat e`.
pub fn eval_nat(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Nat>> {
    match e.view() {
        ExprView::Lit { a0 } => match a0.view() {
            lean_types::lean::expr::LiteralView::NatVal { val } => Ok(Some(val.clone())),
            _ => Ok(None),
        },
        ExprView::Mdata { expr, .. } => {
            let e = expr.clone();
            eval_nat(m, &e)
        }
        ExprView::Const { decl_name, .. } if *decl_name == *N_NAT_ZERO.get() => {
            Ok(Some(Nat::small(0)))
        }
        ExprView::App { .. } | ExprView::Mvar { .. } => eval_nat_visit(m, e),
        _ => Ok(None),
    }
}

/// `evalNat.evalPow b n`.
fn eval_pow(m: &mut MetaM<'_>, b: &Expr, n: &Expr) -> MetaResult<Option<Nat>> {
    let Some(n) = eval_nat(m, n)? else {
        return Ok(None);
    };
    if !lc::util::safe_exponentiation::check_exponent(m.inner_mut(), n.clone(), true)? {
        return Ok(None);
    }
    let Some(b) = eval_nat(m, b)? else {
        return Ok(None);
    };
    Ok(Some(nat_pow(&b, &n)))
}

fn bin(
    m: &mut MetaM<'_>,
    a: &Expr,
    b: &Expr,
    op: fn(&Nat, &Nat) -> Nat,
) -> MetaResult<Option<Nat>> {
    let Some(a) = eval_nat(m, a)? else {
        return Ok(None);
    };
    let Some(b) = eval_nat(m, b)? else {
        return Ok(None);
    };
    Ok(Some(op(&a, &b)))
}

/// `evalNat.visit e`.
fn eval_nat_visit(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Nat>> {
    // `match_expr e with` as a `do` element (`meta := true`): `instantiateMVarsIfMVarApp e` first.
    let e = instantiate_mvars_if_mvar_app(m, e);
    let e2 = lc::expr::cleanup_annotations(e);
    let f = e2.get_app_fn();
    let Some(c) = f.const_name().cloned() else {
        return Ok(None);
    };
    let args = e2.get_app_args();
    let n = args.len();
    let is = |name: &'static LeanLazyName, k: usize| *name.get() == c && n == k;
    let add = |a: &Nat, b: &Nat| a.add(b);
    let sub = |a: &Nat, b: &Nat| a.sub(b);
    let mul = |a: &Nat, b: &Nat| a.mul(b);
    let div = |a: &Nat, b: &Nat| a.div(b);
    let modulo = |a: &Nat, b: &Nat| a.modulo(b);
    if is(&N_OF_NAT, 3) {
        if !is_inst_of_nat_nat(m, &args[2]) {
            return Ok(None);
        }
        return eval_nat(m, &args[1]);
    }
    if is(&N_NAT_SUCC, 1) {
        return Ok(eval_nat(m, &args[0])?.map(|v| v.add(&Nat::small(1))));
    }
    if is(&N_NAT_ADD, 2) {
        return bin(m, &args[0], &args[1], add);
    }
    if is(&N_ADD, 4) {
        return if is_inst_add_nat(m, &args[1]) {
            bin(m, &args[2], &args[3], add)
        } else {
            Ok(None)
        };
    }
    if is(&N_HADD, 6) {
        return if is_inst_hadd_nat(m, &args[3]) {
            bin(m, &args[4], &args[5], add)
        } else {
            Ok(None)
        };
    }
    if is(&N_NAT_SUB, 2) {
        return bin(m, &args[0], &args[1], sub);
    }
    if is(&N_SUB, 4) {
        return if is_inst_sub_nat(m, &args[1]) {
            bin(m, &args[2], &args[3], sub)
        } else {
            Ok(None)
        };
    }
    if is(&N_HSUB, 6) {
        return if is_inst_hsub_nat(m, &args[3]) {
            bin(m, &args[4], &args[5], sub)
        } else {
            Ok(None)
        };
    }
    if is(&N_NAT_MUL, 2) {
        return bin(m, &args[0], &args[1], mul);
    }
    if is(&N_MUL, 4) {
        return if is_inst_mul_nat(m, &args[1]) {
            bin(m, &args[2], &args[3], mul)
        } else {
            Ok(None)
        };
    }
    if is(&N_HMUL, 6) {
        return if is_inst_hmul_nat(m, &args[3]) {
            bin(m, &args[4], &args[5], mul)
        } else {
            Ok(None)
        };
    }
    if is(&N_NAT_DIV, 2) {
        return bin(m, &args[0], &args[1], div);
    }
    if is(&N_DIV, 4) {
        return if is_inst_div_nat(m, &args[1]) {
            bin(m, &args[2], &args[3], div)
        } else {
            Ok(None)
        };
    }
    if is(&N_HDIV, 6) {
        return if is_inst_hdiv_nat(m, &args[3]) {
            bin(m, &args[4], &args[5], div)
        } else {
            Ok(None)
        };
    }
    if is(&N_NAT_MOD, 2) {
        return bin(m, &args[0], &args[1], modulo);
    }
    if is(&N_MOD, 4) {
        return if is_inst_mod_nat(m, &args[1]) {
            bin(m, &args[2], &args[3], modulo)
        } else {
            Ok(None)
        };
    }
    if is(&N_HMOD, 6) {
        return if is_inst_hmod_nat(m, &args[3]) {
            bin(m, &args[4], &args[5], modulo)
        } else {
            Ok(None)
        };
    }
    if is(&N_NAT_POW, 2) {
        return eval_pow(m, &args[0], &args[1]);
    }
    if is(&N_NAT_POW_POW, 4) {
        return if is_inst_nat_pow_nat(m, &args[1]) {
            eval_pow(m, &args[2], &args[3])
        } else {
            Ok(None)
        };
    }
    if is(&N_POW, 5) {
        return if is_inst_pow_nat(m, &args[2]) {
            eval_pow(m, &args[3], &args[4])
        } else {
            Ok(None)
        };
    }
    if is(&N_HPOW, 6) {
        return if is_inst_hpow_nat(m, &args[3]) {
            eval_pow(m, &args[4], &args[5])
        } else {
            Ok(None)
        };
    }
    Ok(None)
}

type LeanLazyName = lean_obj::LeanLazy<Name>;

/// `matchesInstance e inst`.
pub fn matches_instance(m: &mut MetaM<'_>, e: &Expr, inst: &Expr) -> MetaResult<bool> {
    m.with_new_mctx_depth(false, |m| {
        m.with_transparency(TransparencyMode::Instances, |m| {
            m.is_def_eq(e.clone(), inst.clone())
        })
    })
}

/// `getOffset e`.
fn get_offset(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<(Expr, Nat)> {
    Ok(is_offset_q(m, e)?.unwrap_or_else(|| (e.clone(), Nat::small(0))))
}

/// `isOffset? e`.
pub fn is_offset_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<(Expr, Nat)>> {
    let add = |m: &mut MetaM<'_>, a: &Expr, b: &Expr| -> MetaResult<Option<(Expr, Nat)>> {
        let Some(v) = eval_nat(m, b)? else {
            return Ok(None);
        };
        let (s, k) = get_offset(m, a)?;
        Ok(Some((s, k.add(&v))))
    };
    // `match_expr e with` as a `do` element (`meta := true`): `instantiateMVarsIfMVarApp e` first.
    let e = instantiate_mvars_if_mvar_app(m, e);
    let e2 = lc::expr::cleanup_annotations(e);
    let Some(c) = e2.get_app_fn().const_name().cloned() else {
        return Ok(None);
    };
    let args = e2.get_app_args();
    let n = args.len();
    if c == *N_NAT_SUCC.get() && n == 1 {
        let (s, k) = get_offset(m, &args[0])?;
        return Ok(Some((s, k.add(&Nat::small(1)))));
    }
    if c == *N_NAT_ADD.get() && n == 2 {
        return add(m, &args[0], &args[1]);
    }
    if c == *N_ADD.get() && n == 4 {
        if !matches_instance(m, &args[1], lc::expr::NAT_MK_INST_ADD.get())? {
            return Ok(None);
        }
        return add(m, &args[2], &args[3]);
    }
    if c == *N_HADD.get() && n == 6 {
        if !matches_instance(m, &args[3], lc::expr::NAT_MK_INST_H_ADD.get())? {
            return Ok(None);
        }
        return add(m, &args[4], &args[5]);
    }
    Ok(None)
}

/// `isNatZero e`.
fn is_nat_zero(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    Ok(eval_nat(m, e)?.is_some_and(|v| v.is_zero()))
}

/// `mkOffset e offset`.
pub fn mk_offset(m: &mut MetaM<'_>, e: Expr, offset: Nat) -> MetaResult<Expr> {
    if offset.is_zero() {
        return Ok(e);
    }
    if is_nat_zero(m, &e)? {
        return Ok(lc::expr::mk_nat_lit(offset));
    }
    Ok(lc::expr::mk_nat_add(e, lc::expr::mk_nat_lit(offset)))
}

/// `LBool`'s constructors.
const LFALSE: u8 = 0;
const LTRUE: u8 = 1;
const LUNDEF: u8 = 2;

/// `isDefEqOffset s t`.
pub fn is_def_eq_offset(m: &mut MetaM<'_>, s: &Expr, t: &Expr) -> MetaResult<u8> {
    use lean_types::lean::meta::basic::ConfigApi as _;
    let if_nat_expr = |m: &mut MetaM<'_>,
                       x: &mut dyn FnMut(&mut MetaM<'_>) -> MetaResult<u8>|
     -> MetaResult<u8> {
        let ty = m.infer_type(s.clone())?;
        let nat = Expr::r#const(N_NAT.get().clone(), List::nil());
        if m.with_new_mctx_depth(false, |m| {
            crate::expr_def_eq::is_expr_def_eq_aux_impl(m, ty, nat)
        })? {
            x(m)
        } else {
            Ok(LUNDEF)
        }
    };
    let is_def_eq = |m: &mut MetaM<'_>, a: Expr, b: Expr| -> MetaResult<u8> {
        if_nat_expr(m, &mut |m| {
            Ok(
                if crate::expr_def_eq::is_expr_def_eq_aux_impl(m, a.clone(), b.clone())? {
                    LTRUE
                } else {
                    LFALSE
                },
            )
        })
    };
    if !m.config_ref().offset_cnstrs() {
        return Ok(LUNDEF);
    }
    match is_offset_q(m, s)? {
        Some((s2, k1)) => match is_offset_q(m, t)? {
            Some((t2, k2)) => {
                if k1 == k2 {
                    is_def_eq(m, s2, t2)
                } else if k1 < k2 {
                    let t3 = mk_offset(m, t2, k2.sub(&k1))?;
                    is_def_eq(m, s2, t3)
                } else {
                    let s3 = mk_offset(m, s2, k1.sub(&k2))?;
                    is_def_eq(m, s3, t2)
                }
            }
            None => match eval_nat(m, t)? {
                Some(v2) => {
                    if v2 >= k1 {
                        is_def_eq(m, s2, lc::expr::mk_nat_lit(v2.sub(&k1)))
                    } else {
                        if_nat_expr(m, &mut |_| Ok(LFALSE))
                    }
                }
                None => Ok(LUNDEF),
            },
        },
        None => match eval_nat(m, s)? {
            Some(v1) => match is_offset_q(m, t)? {
                Some((t2, k2)) => {
                    if v1 >= k2 {
                        is_def_eq(m, lc::expr::mk_nat_lit(v1.sub(&k2)), t2)
                    } else {
                        if_nat_expr(m, &mut |_| Ok(LFALSE))
                    }
                }
                None => match eval_nat(m, t)? {
                    Some(v2) => {
                        let r = if v1 == v2 { LTRUE } else { LFALSE };
                        if_nat_expr(m, &mut |_| Ok(r))
                    }
                    None => Ok(LUNDEF),
                },
            },
            None => Ok(LUNDEF),
        },
    }
}

/// The compiled Offset functions, for Rust callers while the port's entries are pending.
pub mod compiled {
    use super::*;

    /// `evalNat e`, compiled.
    pub fn eval_nat(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Nat>> {
        Ok(lc::meta::offset::eval_nat(m, e.clone())?.get().cloned())
    }
    /// `matchesInstance e inst`, compiled.
    pub fn matches_instance(m: &mut MetaM<'_>, e: &Expr, inst: &Expr) -> MetaResult<bool> {
        lc::meta::offset::matches_instance(m, e.clone(), inst.clone())
    }
    /// `isOffset? e`, compiled.
    pub fn is_offset_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<(Expr, Nat)>> {
        Ok(lc::meta::offset::is_offset_q(m, e.clone())?
            .get()
            .map(|p| (p.fst().clone(), p.snd().clone())))
    }
    /// `isDefEqOffset s t`, compiled.
    pub fn is_def_eq_offset(m: &mut MetaM<'_>, s: &Expr, t: &Expr) -> MetaResult<u8> {
        lc::meta::offset::is_def_eq_offset(m, s.clone(), t.clone())
    }
}

/// The compiled entries (signatures as the IR has them).
pub mod exports {
    use super::*;

    pub fn eval_nat(m: &mut MetaM<'_>, e: Expr) -> MetaResult<lean_types::Option<Nat>> {
        Ok(lean_types::Option::from_option(super::eval_nat(m, &e)?))
    }
    pub fn matches_instance(m: &mut MetaM<'_>, e: Expr, inst: Expr) -> MetaResult<bool> {
        super::matches_instance(m, &e, &inst)
    }
    pub fn is_offset_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> MetaResult<lean_types::Option<lean_types::Prod<Expr, Nat>>> {
        Ok(lean_types::Option::from_option(
            super::is_offset_q(m, &e)?.map(|(a, b)| lean_types::Prod::new(a, b)),
        ))
    }
    pub fn mk_offset(m: &mut MetaM<'_>, e: Expr, k: Nat) -> MetaResult<Expr> {
        super::mk_offset(m, e, k)
    }
    pub fn is_def_eq_offset(
        m: &mut MetaM<'_>,
        s: Expr,
        t: Expr,
    ) -> MetaResult<lean_types::lean::data::l_bool::LBool> {
        let r = super::is_def_eq_offset(m, &s, &t)?;
        Ok(match r {
            LFALSE => lean_types::lean::data::l_bool::LBool::False,
            LTRUE => lean_types::lean::data::l_bool::LBool::True,
            _ => lean_types::lean::data::l_bool::LBool::Undef,
        })
    }
}
