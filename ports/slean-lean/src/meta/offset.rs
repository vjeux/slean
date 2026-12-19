//! Port of Lean v4.36.0's `src/Lean/Meta/Offset.lean` and `src/Lean/Meta/NatInstTesters.lean`
//! (Copyright Microsoft Corporation, Apache 2.0) on SAFETY.md's safe API: `evalNat`, the `Nat`
//! offset view `isOffset?` (`e + k`), `mkOffset` and the unifier's `isDefEqOffset`.

use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps, TransparencyMode};
use crate::meta::imports::MetaResult;
use lean_obj::Nat;

crate::static_name! {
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
    instantiate_mvars_if_mvar_app_ref(m, e).into_owned()
}

/// [`instantiate_mvars_if_mvar_app`] borrowed when `e` is not a metavariable application (no new
/// reference on the common path).
pub fn instantiate_mvars_if_mvar_app_ref<'a>(
    m: &mut MetaM<'_>,
    e: &'a Expr,
) -> std::borrow::Cow<'a, Expr> {
    if e.get_app_fn().is_mvar() {
        std::borrow::Cow::Owned(m.instantiate_mvars(e.clone()))
    } else {
        std::borrow::Cow::Borrowed(e)
    }
}

/// `let_expr c a₁ … aₙ ← e`: `instantiateMVarsIfMVarApp e`, then the arguments when
/// `e.cleanupAnnotations` is `c a₁ … aₙ`.
fn let_expr_m(m: &mut MetaM<'_>, e: &Expr, c: &Name, n: usize) -> Option<Vec<Expr>> {
    let e = instantiate_mvars_if_mvar_app_ref(m, e);
    let_expr(&e, c, n)
}

/// `match_expr e with | c a₁ … aₙ => …`: the arguments when `e.cleanupAnnotations` is
/// `c a₁ … aₙ`.
fn let_expr(e: &Expr, c: &Name, n: usize) -> Option<Vec<Expr>> {
    crate::meta::expr_match::safe::app_args(e, c, n)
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
        ExprView::App { .. } => eval_nat_app(m, e),
        ExprView::Mvar { .. } => eval_nat_visit(m, e),
        _ => Ok(None),
    }
}

// -------------------------------------------------------------------------------------------------
// spec 027 FR10: `evalNat` of an application without metavariables, memoized by object.
//
// The unifier calls `isDefEqOffsetNat` at each step of lazy delta reduction, and it evaluates both
// sides from the top: on the large sums `norm_num [Nat.pow_succ, Nat.mul_succ]` leaves (121 copies
// of `11 ^ n`), `evalNat` walked the same shared subterms millions of times (a fifth of a 460 s
// `omega`, Lean-workbook 37427). Without expression metavariables, `instantiateMVarsIfMVarApp`
// changes nothing and the evaluation reads neither the environment nor any context: its value is
// the term's. Evaluations that check an exponent (`checkExponent` reads the threshold option and
// logs when it refuses) are never memoized. A hit charges the heartbeats the evaluation charged,
// so counts are those of the evaluation itself.

/// A memoized evaluation: the term (kept alive, so its address stays its own), its value and
/// the heartbeats its evaluation charged.
struct EvalNatMemo {
    map: slean_leanobj::fx::FxHashMap<usize, (Expr, Option<Nat>, u64)>,
}

/// At most this many memoized evaluations per thread: the memo is emptied when it is full.
const EVAL_NAT_MEMO_MAX: usize = 1 << 16;

/// This thread's memo, in its session. A [`Kept`](slean_rt::containers::regions::Kept): its terms may
/// lie in the imports' regions, which `freeRegions` unmaps (spec 003 FR17).
const EVAL_NAT_MEMO: crate::session::Field<
    std::cell::RefCell<slean_rt::containers::regions::Kept<EvalNatMemo>>,
> = crate::session::Field(|s| &s.offset.eval_nat);
/// The exponent checks this thread made in its session (`eval_pow`): an evaluation during which
/// it grew is not memoized.
const EXPONENT_CHECKS: crate::session::Field<std::cell::Cell<u64>> =
    crate::session::Field(|s| &s.offset.exponent_checks);

/// `evalNat`'s part of this thread's elaboration session ([`crate::session::ElabSession`]).
#[derive(Default)]
pub(crate) struct Session {
    eval_nat: std::cell::RefCell<slean_rt::containers::regions::Kept<EvalNatMemo>>,
    exponent_checks: std::cell::Cell<u64>,
}

impl Session {
    pub(crate) fn reset(&self) {
        crate::session::clear(&self.eval_nat);
        self.exponent_checks.set(0);
    }
}

/// `evalNat` of an application: memoized when it holds no expression metavariable.
fn eval_nat_app(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Nat>> {
    use lean_obj::Value as _;
    use lean_types::expr_data::ExprDataApi as _;
    if e.has_expr_mvar() {
        return eval_nat_visit(m, e);
    }
    let addr = e.as_obj().addr();
    let hit = EVAL_NAT_MEMO.with(|c| {
        c.borrow_mut()
            .get()
            .and_then(|memo| memo.map.get(&addr))
            .map(|(_, v, hb)| (v.clone(), *hb))
    });
    if let Some((v, hb)) = hit {
        if hb > 0 {
            slean_leanobj::abi::add_heartbeats(hb);
        }
        return Ok(v);
    }
    // Without metavariables `instantiateMVarsIfMVarApp e` is `e`. A head `evalNat` has no
    // alternative for answers at once: nothing to memoize.
    let (head, args) = crate::meta::expr_match::safe::spine_ref(e);
    let Some(c) = head.const_name() else {
        return Ok(None);
    };
    if !is_eval_nat_head(c, args.len()) {
        return Ok(None);
    }
    let checks = EXPONENT_CHECKS.with(|c| c.get());
    let hb0 = slean_leanobj::abi::heartbeats();
    let v = eval_nat_spine(m, c, &args)?;
    if EXPONENT_CHECKS.with(|c| c.get()) == checks {
        let hb = slean_leanobj::abi::heartbeats().saturating_sub(hb0);
        let entry = (e.clone(), v.clone(), hb);
        let old = EVAL_NAT_MEMO.with(|c| {
            let mut kept = c.borrow_mut();
            match kept.get_mut() {
                Some(memo) if memo.map.len() < EVAL_NAT_MEMO_MAX => {
                    memo.map.insert(addr, entry);
                    None
                }
                _ => {
                    let mut map = slean_leanobj::fx::FxHashMap::default();
                    map.insert(addr, entry);
                    Some(kept.replace(EvalNatMemo { map }))
                }
            }
        });
        // The replaced memo is released (or forgotten, regions freed) outside the borrow.
        drop(old);
    }
    Ok(v)
}

/// `evalNat.evalPow b n`.
fn eval_pow(m: &mut MetaM<'_>, b: &Expr, n: &Expr) -> MetaResult<Option<Nat>> {
    let Some(n) = eval_nat(m, n)? else {
        return Ok(None);
    };
    // spec 027 FR10: an evaluation that checks an exponent is never memoized.
    EXPONENT_CHECKS.with(|c| c.set(c.get() + 1));
    if !crate::env::safe_exponentiation::check_exponent(m.inner_mut(), n.clone(), true)? {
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
    // The alternatives' heads as `match_expr` compares them (spec 027).
    let e = instantiate_mvars_if_mvar_app_ref(m, e);
    let (head, args) = crate::meta::expr_match::safe::spine_ref(&e);
    let Some(c) = head.const_name() else {
        return Ok(None);
    };
    eval_nat_spine(m, c, &args)
}

/// Whether `match_expr` in `evalNat.visit` has an alternative for the head constant `c` applied
/// to `n` arguments (the arities tested first, as in [`eval_nat_spine`]).
fn is_eval_nat_head(c: &Name, n: usize) -> bool {
    let is = |name: &'static LeanLazyName| *name.get() == *c;
    match n {
        1 => is(&N_NAT_SUCC),
        2 => {
            is(&N_NAT_ADD)
                || is(&N_NAT_SUB)
                || is(&N_NAT_MUL)
                || is(&N_NAT_DIV)
                || is(&N_NAT_MOD)
                || is(&N_NAT_POW)
        }
        3 => is(&N_OF_NAT),
        4 => {
            is(&N_ADD) || is(&N_SUB) || is(&N_MUL) || is(&N_DIV) || is(&N_MOD) || is(&N_NAT_POW_POW)
        }
        5 => is(&N_POW),
        6 => is(&N_HADD) || is(&N_HSUB) || is(&N_HMUL) || is(&N_HDIV) || is(&N_HMOD) || is(&N_HPOW),
        _ => false,
    }
}

/// `evalNat.visit`'s alternatives, on the head constant `c` and the arguments `args` of the
/// discriminant's spine.
fn eval_nat_spine(m: &mut MetaM<'_>, c: &Name, args: &[&Expr]) -> MetaResult<Option<Nat>> {
    let n = args.len();
    // The arity first: a pure test, so the order changes nothing but skips most name comparisons
    // (`name_beq` under `eval_nat` was half of its samples on lean-bench core/simp).
    let is = |name: &'static LeanLazyName, k: usize| n == k && *name.get() == *c;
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
    let e = instantiate_mvars_if_mvar_app_ref(m, e);
    let (head, args) = crate::meta::expr_match::safe::spine_ref(&e);
    let Some(c) = head.const_name() else {
        return Ok(None);
    };
    let n = args.len();
    // Arity tests first (pure; they skip most name comparisons, as in `eval_nat_visit`).
    if n == 1 && *c == *N_NAT_SUCC.get() {
        let (s, k) = get_offset(m, &args[0])?;
        return Ok(Some((s, k.add(&Nat::small(1)))));
    }
    if n == 2 && *c == *N_NAT_ADD.get() {
        return add(m, &args[0], &args[1]);
    }
    if n == 4 && *c == *N_ADD.get() {
        if !matches_instance(
            m,
            &args[1],
            crate::lean_globals::lean::expr::NAT_MK_INST_ADD.get(),
        )? {
            return Ok(None);
        }
        return add(m, &args[2], &args[3]);
    }
    if n == 6 && *c == *N_HADD.get() {
        if !matches_instance(
            m,
            &args[3],
            crate::lean_globals::lean::expr::NAT_MK_INST_H_ADD.get(),
        )? {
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
        return Ok(crate::data::vocab::expr::mk_nat_lit(offset));
    }
    Ok(crate::data::vocab::expr3::mk_nat_add(
        e,
        crate::data::vocab::expr::mk_nat_lit(offset),
    ))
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
            crate::meta::expr_def_eq::is_expr_def_eq_aux_impl(m, ty, nat)
        })? {
            x(m)
        } else {
            Ok(LUNDEF)
        }
    };
    let is_def_eq = |m: &mut MetaM<'_>, a: Expr, b: Expr| -> MetaResult<u8> {
        if_nat_expr(m, &mut |m| {
            Ok(
                if crate::meta::expr_def_eq::is_expr_def_eq_aux_impl(m, a.clone(), b.clone())? {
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
                        is_def_eq(m, s2, crate::data::vocab::expr::mk_nat_lit(v2.sub(&k1)))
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
                        is_def_eq(m, crate::data::vocab::expr::mk_nat_lit(v1.sub(&k2)), t2)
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

/// The compiled entries (signatures as the IR has them).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.evalNat", boxed)]
    pub fn eval_nat(m: &mut MetaM<'_>, e: Expr) -> MetaResult<lean_types::Option<Nat>> {
        Ok(lean_types::Option::from_option(super::eval_nat(m, &e)?))
    }
    #[lean_obj::lean_export("Lean.Meta.matchesInstance", boxed)]
    pub fn matches_instance(m: &mut MetaM<'_>, e: Expr, inst: Expr) -> MetaResult<bool> {
        super::matches_instance(m, &e, &inst)
    }
    #[lean_obj::lean_export("Lean.Meta.isOffset?", boxed)]
    pub fn is_offset_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> MetaResult<lean_types::Option<lean_types::Prod<Expr, Nat>>> {
        Ok(lean_types::Option::from_option(
            super::is_offset_q(m, &e)?.map(|(a, b)| lean_types::Prod::new(a, b)),
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.mkOffset", boxed)]
    pub fn mk_offset(m: &mut MetaM<'_>, e: Expr, k: Nat) -> MetaResult<Expr> {
        super::mk_offset(m, e, k)
    }
    #[lean_obj::lean_export("Lean.Meta.isDefEqOffset", boxed, ret_repr = u8)]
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
