//! Port of Lean v4.36.0's `src/Lean/Meta/AppBuilder.lean` (Copyright Microsoft Corporation, Apache
//! 2.0) on SAFETY.md's safe API: the proof-term builders (`mkEq`, `mkEqRefl`, `mkEqTrans`,
//! `mkCongrArg`, `mkCongrFun`, `mkCongr`, `mkEqNDRec`, …) and `mkAppM`/`mkAppOptM`, which elaborate
//! a constant's implicit and instance arguments. `mkNoConfusion` and `mkProjection` stay compiled.

use crate::core::rt::message::{indent_d, indent_expr, of_expr, of_list, of_name};
use crate::core::rt::trace::{
    add_trace, default_trace_result, is_tracing_enabled_for, with_trace_node,
};
use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps, TransparencyMode};
use crate::meta::imports::{self as lean, MetaResult};
use lean_obj::{LArray, Nat};

crate::static_name! {
    N_ID = "id";
    N_MK_PROJECTION_OP = "mkProjection";
    N_NO_CONFUSION_OP = "noConfusion";
    N_NO_CONFUSION_OF_NAT = "noConfusion_of_Nat";
    N_P = "P";
    N_EQ = "Eq";
    N_HEQ = "HEq";
    N_EQ_REFL = "Eq.refl";
    N_HEQ_REFL = "HEq.refl";
    N_ABSURD = "absurd";
    N_FALSE_ELIM = "False.elim";
    N_EQ_SYMM = "Eq.symm";
    N_EQ_TRANS = "Eq.trans";
    N_HEQ_SYMM = "HEq.symm";
    N_HEQ_TRANS = "HEq.trans";
    N_EQ_OF_HEQ = "eq_of_heq";
    N_HEQ_OF_EQ = "heq_of_eq";
    N_CONGR_ARG = "congrArg";
    N_CONGR_FUN = "congrFun";
    N_CONGR = "congr";
    N_EQ_NDREC = "Eq.ndrec";
    N_EQ_REC = "Eq.rec";
    N_EQ_MP = "Eq.mp";
    N_EQ_MPR = "Eq.mpr";
    N_PURE = "Pure.pure";
    N_LIST_NIL = "List.nil";
    N_LIST_CONS = "List.cons";
    N_LIST_TO_ARRAY = "List.toArray";
    N_OPTION_NONE = "Option.none";
    N_OPTION_SOME = "Option.some";
    N_DECIDE = "Decidable.decide";
    N_BOOL_TRUE = "Bool.true";
    N_OF_DECIDE_EQ_TRUE = "of_decide_eq_true";
    N_LT_LT = "LT.lt";
    N_LE_LE = "LE.le";
    N_DEFAULT = "Inhabited.default";
    N_OF_NONEMPTY = "Classical.ofNonempty";
    N_FUNEXT = "funext";
    N_PROPEXT = "propext";
    N_LET_CONGR = "let_congr";
    N_LET_FUN = "letFun";
    N_LET_VAL_CONGR = "let_val_congr";
    N_LET_BODY_CONGR = "let_body_congr";
    N_EQ_FALSE = "eq_false";
    N_OF_EQ_FALSE = "of_eq_false";
    N_EQ_TRUE = "eq_true";
    N_OF_EQ_TRUE = "of_eq_true";
    N_EQ_FALSE_PRIME = "eq_false'";
    N_IMPLIES_CONGR = "implies_congr";
    N_IMPLIES_CONGR_CTX = "implies_congr_ctx";
    N_IMPLIES_DEP_CONGR_CTX = "implies_dep_congr_ctx";
    N_FORALL_CONGR = "forall_congr";
    N_MONAD = "Monad";
    N_OF_NAT = "OfNat";
    N_OF_NAT_OF_NAT = "OfNat.ofNat";
    N_HADD = "HAdd";
    N_HADD_HADD = "HAdd.hAdd";
    N_HSUB = "HSub";
    N_HSUB_HSUB = "HSub.hSub";
    N_HMUL = "HMul";
    N_HMUL_HMUL = "HMul.hMul";
    N_LE = "LE";
    N_LT = "LT";
    N_IFF_OF_EQ = "Iff.of_eq";
    N_TRUE_INTRO = "True.intro";
    N_TRUE = "True";
    N_AND_INTRO = "And.intro";
    N_AND = "And";
    N_X = "x";
    N_F = "f";
    N_MK_APP_M = "mkAppM";
    N_MK_APP_OPT_M = "mkAppOptM";
    C_APP_BUILDER = "Meta.appBuilder";
    C_APP_BUILDER_RESULT = "Meta.appBuilder.result";
    C_APP_BUILDER_ERROR = "Meta.appBuilder.error";
}

/// `MetavarKind`'s constructors.
const KIND_NATURAL: u8 = 0;
const KIND_SYNTHETIC: u8 = 1;

fn levels(us: Vec<Level>) -> List<Level> {
    us.into_iter()
        .rev()
        .fold(List::nil(), |l, u| List::cons(u, l))
}

fn mk_const(n: &Name, us: Vec<Level>) -> Expr {
    Expr::r#const(n.clone(), levels(us))
}

fn mk_app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, a.clone()))
}

fn level_one() -> Level {
    Level::succ(Level::zero())
}

fn get_level(m: &mut MetaM<'_>, ty: &Expr) -> MetaResult<Level> {
    crate::meta::infer_type::get_level(m, ty)
}

fn get_dec_level(m: &mut MetaM<'_>, ty: &Expr) -> MetaResult<Level> {
    crate::meta::dec_level::get_dec_level(m, ty)
}

/// `e.app3? fName`/`e.app4? fName` (Lean/Util/Recognizers.lean), read in place: the arguments
/// when `e` is `fName` applied to exactly `N` arguments (`isAppOfArity`: no metadata skipped).
fn app_n<'e, const N: usize>(e: &'e Expr, f_name: &Name) -> Option<[&'e Expr; N]> {
    let mut args: [Option<&'e Expr>; N] = [None; N];
    let mut cur = e;
    for slot in args.iter_mut().rev() {
        let ExprView::App { r#fn, arg } = cur.view() else {
            return None;
        };
        *slot = Some(arg);
        cur = r#fn;
    }
    match cur.view() {
        ExprView::Const { decl_name, .. } if decl_name == f_name => {
            Some(args.map(|a| a.expect("each argument set")))
        }
        _ => None,
    }
}

fn eq_q(e: &Expr) -> Option<(Expr, Expr, Expr)> {
    let [a, b, c] = app_n::<3>(e, N_EQ.get())?;
    Some((a.clone(), b.clone(), c.clone()))
}

fn heq_q(e: &Expr) -> Option<(Expr, Expr, Expr, Expr)> {
    let [a, b, c, d] = app_n::<4>(e, N_HEQ.get())?;
    Some((a.clone(), b.clone(), c.clone(), d.clone()))
}

fn arrow_q(e: &Expr) -> Option<(Expr, Expr)> {
    crate::data::util::recognizers::arrow_q(e)
        .get()
        .map(|p| (p.fst().clone(), p.snd().clone()))
}

/// `e.isAppOf n`, read in place.
pub fn is_app_of(e: &Expr, n: &Name) -> bool {
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    matches!(f.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

/// `e.isAppOfArity n k`, read in place.
pub fn is_app_of_arity(e: &Expr, n: &Name, k: usize) -> bool {
    let mut f = e;
    for _ in 0..k {
        let ExprView::App { r#fn, .. } = f.view() else {
            return false;
        };
        f = r#fn;
    }
    matches!(f.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

/// `e.isRawNatLit`.
pub fn is_raw_nat_lit(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Lit { a0 } if matches!(a0.view(), lean_types::lean::expr::LiteralView::NatVal { .. }))
}

/// `e.isStringLit`.
pub fn is_string_lit(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Lit { a0 } if matches!(a0.view(), lean_types::lean::expr::LiteralView::StrVal { .. }))
}

fn app_arg(e: &Expr) -> Expr {
    crate::data::vocab::expr::app_arg_bang(e)
}

fn beta(f: &Expr, args: Vec<Expr>) -> Expr {
    crate::data::vocab::expr2::beta(f.clone(), LArray::from_vec(args))
}

/// `mkId e`.
pub fn mk_id(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    let ty = m.infer_type(e.clone())?;
    let u = get_level(m, &ty)?;
    Ok(mk_app_n(mk_const(N_ID.get(), vec![u]), &[ty, e]))
}

/// `mkExpectedTypeHintCore e expectedType expectedTypeUniv`.
pub fn mk_expected_type_hint_core(e: Expr, expected_type: Expr, u: Level) -> Expr {
    mk_app_n(mk_const(N_ID.get(), vec![u]), &[expected_type, e])
}

/// `mkExpectedPropHint proof expectedProp`.
pub fn mk_expected_prop_hint(proof: Expr, expected_prop: Expr) -> Expr {
    mk_expected_type_hint_core(proof, expected_prop, Level::zero())
}

/// `mkExpectedTypeHint e expectedType`.
pub fn mk_expected_type_hint(m: &mut MetaM<'_>, e: Expr, expected_type: Expr) -> MetaResult<Expr> {
    let u = get_level(m, &expected_type)?;
    Ok(mk_expected_type_hint_core(e, expected_type, u))
}

/// `mkEq a b`.
pub fn mk_eq(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<Expr> {
    let ty = m.infer_type(a.clone())?;
    let u = get_level(m, &ty)?;
    Ok(mk_app_n(mk_const(N_EQ.get(), vec![u]), &[ty, a, b]))
}

/// `mkHEq a b`.
pub fn mk_heq(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<Expr> {
    let a_ty = m.infer_type(a.clone())?;
    let b_ty = m.infer_type(b.clone())?;
    let u = get_level(m, &a_ty)?;
    Ok(mk_app_n(
        mk_const(N_HEQ.get(), vec![u]),
        &[a_ty, a, b_ty, b],
    ))
}

/// `mkEqHEq a b`.
pub fn mk_eq_heq(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<Expr> {
    let a_ty = m.infer_type(a.clone())?;
    let b_ty = m.infer_type(b.clone())?;
    let u = get_level(m, &a_ty)?;
    if m.is_def_eq(a_ty.clone(), b_ty.clone())? {
        Ok(mk_app_n(mk_const(N_EQ.get(), vec![u]), &[a_ty, a, b]))
    } else {
        Ok(mk_app_n(
            mk_const(N_HEQ.get(), vec![u]),
            &[a_ty, a, b_ty, b],
        ))
    }
}

/// `mkEqRefl a`.
pub fn mk_eq_refl(m: &mut MetaM<'_>, a: Expr) -> MetaResult<Expr> {
    let ty = m.infer_type(a.clone())?;
    let u = get_level(m, &ty)?;
    Ok(mk_app_n(mk_const(N_EQ_REFL.get(), vec![u]), &[ty, a]))
}

/// `mkHEqRefl a`.
pub fn mk_heq_refl(m: &mut MetaM<'_>, a: Expr) -> MetaResult<Expr> {
    let ty = m.infer_type(a.clone())?;
    let u = get_level(m, &ty)?;
    Ok(mk_app_n(mk_const(N_HEQ_REFL.get(), vec![u]), &[ty, a]))
}

/// `mkAbsurd e hp hnp`.
pub fn mk_absurd(m: &mut MetaM<'_>, e: Expr, hp: Expr, hnp: Expr) -> MetaResult<Expr> {
    let p = m.infer_type(hp.clone())?;
    let u = get_level(m, &e)?;
    Ok(mk_app_n(
        mk_const(N_ABSURD.get(), vec![u]),
        &[p, e, hp, hnp],
    ))
}

/// `mkFalseElim e h`.
pub fn mk_false_elim(m: &mut MetaM<'_>, e: Expr, h: Expr) -> MetaResult<Expr> {
    let u = get_level(m, &e)?;
    Ok(mk_app_n(mk_const(N_FALSE_ELIM.get(), vec![u]), &[e, h]))
}

/// `infer h`: the weak head normal form (default transparency) of `h`'s type.
fn infer(m: &mut MetaM<'_>, h: &Expr) -> MetaResult<Expr> {
    let t = m.infer_type(h.clone())?;
    m.whnf_d(t)
}

/// `hasTypeMsg e type`.
fn has_type_msg(e: &Expr, ty: &Expr) -> MessageData {
    m!(indent_expr(e), "\nhas type", indent_expr(ty))
}

/// `throwAppBuilderException op msg`.
fn throw_app_builder_exception<T>(m: &mut MetaM<'_>, op: &Name, msg: MessageData) -> MetaResult<T> {
    lean::throw_error_meta(m, m!("AppBuilder for `", of_name(op), "`, ", msg))
}

/// `mkEqSymm h`.
pub fn mk_eq_symm(m: &mut MetaM<'_>, h: Expr) -> MetaResult<Expr> {
    if is_app_of(&h, N_EQ_REFL.get()) {
        return Ok(h);
    }
    let h_ty = infer(m, &h)?;
    match eq_q(&h_ty) {
        Some((alpha, a, b)) => {
            let u = get_level(m, &alpha)?;
            Ok(mk_app_n(
                mk_const(N_EQ_SYMM.get(), vec![u]),
                &[alpha, a, b, h],
            ))
        }
        None => {
            let msg = m!("equality proof expected", has_type_msg(&h, &h_ty));
            throw_app_builder_exception(m, N_EQ_SYMM.get(), msg)
        }
    }
}

/// `@Eq.trans α a b c h₁ h₂` at level `u` (`mkEqTrans`'s application).
pub fn mk_eq_trans_core(
    u: Level,
    alpha: Expr,
    a: Expr,
    b: Expr,
    c: Expr,
    h1: Expr,
    h2: Expr,
) -> Expr {
    mk_app_n(
        mk_const(N_EQ_TRANS.get(), vec![u]),
        &[alpha, a, b, c, h1, h2],
    )
}

/// `@Eq.trans Prop a b c h₁ h₂`.
pub fn mk_eq_trans_core_prop(a: Expr, b: Expr, c: Expr, h1: Expr, h2: Expr) -> Expr {
    mk_eq_trans_core(level_one(), Expr::sort(Level::zero()), a, b, c, h1, h2)
}

/// `mkEqTrans h₁ h₂`.
pub fn mk_eq_trans(m: &mut MetaM<'_>, h1: Expr, h2: Expr) -> MetaResult<Expr> {
    if is_app_of(&h1, N_EQ_REFL.get()) {
        return Ok(h2);
    }
    if is_app_of(&h2, N_EQ_REFL.get()) {
        return Ok(h1);
    }
    let t1 = infer(m, &h1)?;
    let t2 = infer(m, &h2)?;
    match (eq_q(&t1), eq_q(&t2)) {
        (Some((alpha, a, b)), Some((_, _, c))) => {
            let u = get_level(m, &alpha)?;
            Ok(mk_eq_trans_core(u, alpha, a, b, c, h1, h2))
        }
        (None, _) => {
            let msg = m!("equality proof expected", has_type_msg(&h1, &t1));
            throw_app_builder_exception(m, N_EQ_TRANS.get(), msg)
        }
        (_, None) => {
            let msg = m!("equality proof expected", has_type_msg(&h2, &t2));
            throw_app_builder_exception(m, N_EQ_TRANS.get(), msg)
        }
    }
}

/// `mkEqTrans? h₁? h₂?`.
pub fn mk_eq_trans_q(
    m: &mut MetaM<'_>,
    h1: Option<Expr>,
    h2: Option<Expr>,
) -> MetaResult<Option<Expr>> {
    match (h1, h2) {
        (None, None) => Ok(None),
        (None, Some(h)) | (Some(h), None) => Ok(Some(h)),
        (Some(h1), Some(h2)) => Ok(Some(mk_eq_trans(m, h1, h2)?)),
    }
}

/// `mkHEqSymm h`.
pub fn mk_heq_symm(m: &mut MetaM<'_>, h: Expr) -> MetaResult<Expr> {
    if is_app_of(&h, N_HEQ_REFL.get()) {
        return Ok(h);
    }
    let h_ty = infer(m, &h)?;
    match heq_q(&h_ty) {
        Some((alpha, a, beta, b)) => {
            let u = get_level(m, &alpha)?;
            Ok(mk_app_n(
                mk_const(N_HEQ_SYMM.get(), vec![u]),
                &[alpha, beta, a, b, h],
            ))
        }
        None => {
            let msg = m!(
                "heterogeneous equality proof expected",
                has_type_msg(&h, &h_ty)
            );
            throw_app_builder_exception(m, N_HEQ_SYMM.get(), msg)
        }
    }
}

/// `mkHEqTrans h₁ h₂`.
pub fn mk_heq_trans(m: &mut MetaM<'_>, h1: Expr, h2: Expr) -> MetaResult<Expr> {
    if is_app_of(&h1, N_HEQ_REFL.get()) {
        return Ok(h2);
    }
    if is_app_of(&h2, N_HEQ_REFL.get()) {
        return Ok(h1);
    }
    let t1 = infer(m, &h1)?;
    let t2 = infer(m, &h2)?;
    match (heq_q(&t1), heq_q(&t2)) {
        (Some((alpha, a, beta, b)), Some((_, _, gamma, c))) => {
            let u = get_level(m, &alpha)?;
            Ok(mk_app_n(
                mk_const(N_HEQ_TRANS.get(), vec![u]),
                &[alpha, beta, gamma, a, b, c, h1, h2],
            ))
        }
        (None, _) => {
            let msg = m!(
                "heterogeneous equality proof expected",
                has_type_msg(&h1, &t1)
            );
            throw_app_builder_exception(m, N_HEQ_TRANS.get(), msg)
        }
        (_, None) => {
            let msg = m!(
                "heterogeneous equality proof expected",
                has_type_msg(&h2, &t2)
            );
            throw_app_builder_exception(m, N_HEQ_TRANS.get(), msg)
        }
    }
}

/// `mkEqOfHEq h check`.
pub fn mk_eq_of_heq(m: &mut MetaM<'_>, h: Expr, check: bool) -> MetaResult<Expr> {
    let h_ty = infer(m, &h)?;
    match heq_q(&h_ty) {
        Some((alpha, a, beta, b)) => {
            if check && !m.is_def_eq(alpha.clone(), beta.clone())? {
                let msg = m!(
                    "heterogeneous equality types are not definitionally equal",
                    indent_expr(&alpha),
                    "\nis not definitionally equal to",
                    indent_expr(&beta)
                );
                return throw_app_builder_exception(m, N_EQ_OF_HEQ.get(), msg);
            }
            let u = get_level(m, &alpha)?;
            Ok(mk_app_n(
                mk_const(N_EQ_OF_HEQ.get(), vec![u]),
                &[alpha, a, b, h],
            ))
        }
        None => {
            let msg = m!("heterogeneous equality proof expected", indent_expr(&h));
            throw_app_builder_exception(m, N_EQ_OF_HEQ.get(), msg)
        }
    }
}

/// `mkHEqOfEq h`.
pub fn mk_heq_of_eq(m: &mut MetaM<'_>, h: Expr) -> MetaResult<Expr> {
    let h_ty = infer(m, &h)?;
    let Some((alpha, a, b)) = eq_q(&h_ty) else {
        let msg = m!("equality proof expected", indent_expr(&h));
        return throw_app_builder_exception(m, N_HEQ_OF_EQ.get(), msg);
    };
    let u = get_level(m, &alpha)?;
    Ok(mk_app_n(
        mk_const(N_HEQ_OF_EQ.get(), vec![u]),
        &[alpha, a, b, h],
    ))
}

/// `isRefl? e`.
pub fn is_refl_q(e: &Expr) -> Option<Expr> {
    if is_app_of_arity(e, N_EQ_REFL.get(), 2) {
        Some(app_arg(e))
    } else {
        None
    }
}

/// `congrArg? e`.
pub fn congr_arg_q(e: &Expr) -> Option<(Expr, Expr, Expr)> {
    if is_app_of_arity(e, N_CONGR_ARG.get(), 6) {
        let args = e.get_app_args();
        return Some((args[0].clone(), args[4].clone(), args[5].clone()));
    }
    if is_app_of_arity(e, N_CONGR_FUN.get(), 6) {
        let args = e.get_app_args();
        let (alpha, beta_, a) = (args[0].clone(), args[1].clone(), args[5].clone());
        let alpha2 = Expr::forall_e(
            N_X.get().clone(),
            alpha,
            beta(&beta_, vec![Expr::bvar(Nat::small(0))]),
            BinderInfo::Default,
        );
        let f2 = Expr::lam(
            N_F.get().clone(),
            alpha2.clone(),
            Expr::app(Expr::bvar(Nat::small(0)), a),
            BinderInfo::Default,
        );
        return Some((alpha2, f2, args[4].clone()));
    }
    None
}

/// `mkCongrArg f h`.
pub fn mk_congr_arg(m: &mut MetaM<'_>, f: Expr, h: Expr) -> MetaResult<Expr> {
    if let Some(a) = is_refl_q(&h) {
        return mk_eq_refl(m, Expr::app(f, a));
    }
    if let Some((alpha, f1, h1)) = congr_arg_q(&h) {
        let body = beta(&f, vec![beta(&f1, vec![Expr::bvar(Nat::small(0))])]);
        let f2 = Expr::lam(N_X.get().clone(), alpha, body, BinderInfo::Default);
        return mk_congr_arg(m, f2, h1);
    }
    let h_ty = infer(m, &h)?;
    let f_ty = infer(m, &f)?;
    match (arrow_q(&f_ty), eq_q(&h_ty)) {
        (Some((alpha, beta_)), Some((_, a, b))) => {
            let u = get_level(m, &alpha)?;
            let v = get_level(m, &beta_)?;
            Ok(mk_app_n(
                mk_const(N_CONGR_ARG.get(), vec![u, v]),
                &[alpha, beta_, a, b, f, h],
            ))
        }
        (None, _) => {
            let msg = m!("non-dependent function expected", has_type_msg(&f, &f_ty));
            throw_app_builder_exception(m, N_CONGR_ARG.get(), msg)
        }
        (_, None) => {
            let msg = m!("equality proof expected", has_type_msg(&h, &h_ty));
            throw_app_builder_exception(m, N_CONGR_ARG.get(), msg)
        }
    }
}

/// `mkCongrFun h a`.
pub fn mk_congr_fun(m: &mut MetaM<'_>, h: Expr, a: Expr) -> MetaResult<Expr> {
    if let Some(f) = is_refl_q(&h) {
        return mk_eq_refl(m, Expr::app(f, a));
    }
    if let Some((alpha, f1, h1)) = congr_arg_q(&h) {
        let body = beta(&f1, vec![Expr::bvar(Nat::small(0)), a]);
        let f2 = Expr::lam(N_X.get().clone(), alpha, body, BinderInfo::Default);
        return mk_congr_arg(m, f2, h1);
    }
    let h_ty = infer(m, &h)?;
    match eq_q(&h_ty) {
        Some((rho, f, g)) => {
            let rho = m.whnf_d(rho)?;
            match rho.view() {
                ExprView::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    ..
                } => {
                    let alpha = binder_type.clone();
                    let beta2 = Expr::lam(
                        binder_name.clone(),
                        alpha.clone(),
                        body.clone(),
                        BinderInfo::Default,
                    );
                    let u = get_level(m, &alpha)?;
                    let v = get_level(m, &Expr::app(beta2.clone(), a.clone()))?;
                    Ok(mk_app_n(
                        mk_const(N_CONGR_FUN.get(), vec![u, v]),
                        &[alpha, beta2, f, g, h, a],
                    ))
                }
                _ => {
                    let msg = m!(
                        "equality proof between functions expected",
                        has_type_msg(&h, &h_ty)
                    );
                    throw_app_builder_exception(m, N_CONGR_FUN.get(), msg)
                }
            }
        }
        None => {
            let msg = m!("equality proof expected", has_type_msg(&h, &h_ty));
            throw_app_builder_exception(m, N_CONGR_FUN.get(), msg)
        }
    }
}

/// `mkCongr h₁ h₂`.
pub fn mk_congr(m: &mut MetaM<'_>, h1: Expr, h2: Expr) -> MetaResult<Expr> {
    if is_app_of(&h1, N_EQ_REFL.get()) {
        return mk_congr_arg(m, app_arg(&h1), h2);
    }
    if is_app_of(&h2, N_EQ_REFL.get()) {
        return mk_congr_fun(m, h1, app_arg(&h2));
    }
    let t1 = infer(m, &h1)?;
    let t2 = infer(m, &h2)?;
    match (eq_q(&t1), eq_q(&t2)) {
        (Some((rho, f, g)), Some((alpha, a, b))) => {
            let rho = m.whnf_d(rho)?;
            match arrow_q(&rho) {
                Some((_, beta_)) => {
                    let u = get_level(m, &alpha)?;
                    let v = get_level(m, &beta_)?;
                    Ok(mk_app_n(
                        mk_const(N_CONGR.get(), vec![u, v]),
                        &[alpha, beta_, f, g, a, b, h1, h2],
                    ))
                }
                None => {
                    let msg = m!("non-dependent function expected", has_type_msg(&h1, &t1));
                    throw_app_builder_exception(m, N_CONGR.get(), msg)
                }
            }
        }
        (None, _) => {
            let msg = m!("equality proof expected", has_type_msg(&h1, &t1));
            throw_app_builder_exception(m, N_CONGR.get(), msg)
        }
        (_, None) => {
            let msg = m!("equality proof expected", has_type_msg(&h2, &t2));
            throw_app_builder_exception(m, N_CONGR.get(), msg)
        }
    }
}

/// `mkAppMFinal methodName f args instMVars`.
fn mk_app_m_final(
    m: &mut MetaM<'_>,
    method_name: &Name,
    f: Expr,
    args: &[Expr],
    inst_mvars: &[MVarId],
) -> MetaResult<Expr> {
    for id in inst_mvars {
        let decl = m.get_mvar_decl(id)?;
        let val = crate::meta::synth_instance::synth_instance(
            m,
            {
                use lean_types::lean::metavar_context::MetavarDeclApi as _;
                decl.r#type().clone()
            },
            None,
        )?;
        lean::mvar_id_assign(m, id.clone(), val)?;
    }
    let result = m.instantiate_mvars(mk_app_n(f, args));
    if crate::meta::has_assignable_mvar::exports::has_assignable_mvar(m, result.clone())? {
        let msg = m!("result contains metavariables", indent_expr(&result));
        return throw_app_builder_exception(m, method_name, msg);
    }
    Ok(result)
}

fn instantiate_rev_range(e: &Expr, begin: usize, args: &[Expr]) -> Expr {
    crate::meta::imports::instantiate_rev_range_slice(e, begin, args.len(), args)
}

fn mvar_id_of(e: &Expr) -> MVarId {
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_id.clone(),
        _ => unreachable!("mkFreshExprMVar: a metavariable"),
    }
}

/// `mkAppMArgs f fType xs`.
fn mk_app_m_args(m: &mut MetaM<'_>, f: Expr, f_type: Expr, xs: &[Expr]) -> MetaResult<Expr> {
    let mut ty = f_type;
    let mut i = 0;
    let mut j = 0;
    let mut args: Vec<Expr> = Vec::new();
    let mut inst_mvars: Vec<MVarId> = Vec::new();
    loop {
        if i >= xs.len() {
            return mk_app_m_final(m, N_MK_APP_M.get(), f, &args, &inst_mvars);
        }
        match ty.view() {
            ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let d = instantiate_rev_range(binder_type, j, &args);
                let (n, b) = (binder_name.clone(), body.clone());
                match binder_info {
                    BinderInfo::Implicit | BinderInfo::StrictImplicit => {
                        let mvar = crate::meta::meta_basic::mk_fresh_expr_mvar(
                            m,
                            Some(d),
                            KIND_NATURAL,
                            n,
                        );
                        args.push(mvar);
                    }
                    BinderInfo::InstImplicit => {
                        let mvar = crate::meta::meta_basic::mk_fresh_expr_mvar(
                            m,
                            Some(d),
                            KIND_SYNTHETIC,
                            n,
                        );
                        inst_mvars.push(mvar_id_of(&mvar));
                        args.push(mvar);
                    }
                    _ => {
                        let x = xs[i].clone();
                        let x_ty = m.infer_type(x.clone())?;
                        let ok =
                            lean::with_at_least_transparency(m, TransparencyMode::Default, |m| {
                                m.is_def_eq(d, x_ty)
                            })?;
                        if !ok {
                            return ::lean_obj::retype_result(
                                crate::meta::check::exports::throw_app_type_mismatch(
                                    m,
                                    mk_app_n(f, &args),
                                    x,
                                ),
                            );
                        }
                        args.push(x);
                        i += 1;
                    }
                }
                ty = b;
            }
            _ => {
                let t = instantiate_rev_range(&ty, j, &args);
                let t = m.whnf_d(t)?;
                if t.is_forall() {
                    ty = t;
                    j = args.len();
                } else {
                    let msg = m!(
                        "too many explicit arguments provided to",
                        indent_expr(&f),
                        "\narguments",
                        indent_d(msg_exprs(xs))
                    );
                    return throw_app_builder_exception(m, N_MK_APP_M.get(), msg);
                }
            }
        }
    }
}

/// `toMessageData (xs : Array Expr)`: a list `[a, b]`.
pub fn msg_exprs(es: &[Expr]) -> MessageData {
    let mut l = List::nil();
    for e in es.iter().rev() {
        l = List::cons(of_expr(e), l);
    }
    of_list(l)
}

/// `toMessageData (xs : Array (Option Expr))`: `<not-available>` for `none`.
fn msg_opt_exprs(es: &[Option<Expr>]) -> MessageData {
    let mut l = List::nil();
    for e in es.iter().rev() {
        let d = match e {
            Some(e) => of_expr(e),
            None => crate::core::rt::message::of_str("<not-available>"),
        };
        l = List::cons(d, l);
    }
    of_list(l)
}

/// `mkFun constName`: the constant at fresh universe metavariables, and its type.
fn mk_fun(m: &mut MetaM<'_>, const_name: &Name) -> MetaResult<(Expr, Expr)> {
    use lean_types::lean::declaration::ConstantValApi as _;
    let cinfo = lean::get_const_val_ref(m, &const_name)?;
    let n = cinfo.level_params().len();
    let mut us = Vec::with_capacity(n);
    for _ in 0..n {
        us.push(m.mk_fresh_level_mvar()?);
    }
    let f = mk_const(const_name, us.clone());
    let f_type = lean::instantiate_type_level_params(m, cinfo, levels(us))?;
    Ok((f, f_type))
}

/// `withAppBuilderTrace f xs k`.
fn with_app_builder_trace(
    m: &mut MetaM<'_>,
    f: MessageData,
    xs: MessageData,
    k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<Expr>,
) -> MetaResult<Expr> {
    use crate::core::rt::core_m::CoreOps;
    if !m.inner().options().has_trace() {
        return k(m);
    }
    with_trace_node(
        m,
        C_APP_BUILDER.get(),
        default_trace_result,
        |_, _| Ok(m!("f: ", f, ", xs: ", xs)),
        |m| match k(m) {
            Ok(res) => {
                if is_tracing_enabled_for(m.inner(), C_APP_BUILDER_RESULT.get()) {
                    add_trace(m, C_APP_BUILDER_RESULT.get(), of_expr(&res))?;
                }
                Ok(res)
            }
            Err(ex) => {
                if crate::core::rt::trace::is_uncatchable(&ex) {
                    return Err(ex);
                }
                if is_tracing_enabled_for(m.inner(), C_APP_BUILDER_ERROR.get()) {
                    let msg = crate::core::rt::imports::exception_to_message_data(ex.clone());
                    add_trace(m, C_APP_BUILDER_ERROR.get(), msg)?;
                }
                Err(ex)
            }
        },
        true,
        "",
    )
}

/// `mkAppM constName xs`.
pub fn mk_app_m(m: &mut MetaM<'_>, const_name: &Name, xs: &[Expr]) -> MetaResult<Expr> {
    with_app_builder_trace(m, of_name(const_name), msg_exprs(xs), |m| {
        m.with_new_mctx_depth(false, |m| {
            let (f, f_type) = mk_fun(m, const_name)?;
            mk_app_m_args(m, f, f_type, xs)
        })
    })
}

/// `mkAppM' f xs`.
pub fn mk_app_m_prime(m: &mut MetaM<'_>, f: Expr, xs: &[Expr]) -> MetaResult<Expr> {
    let f_type = m.infer_type(f.clone())?;
    with_app_builder_trace(m, of_expr(&f), msg_exprs(xs), |m| {
        m.with_new_mctx_depth(false, |m| mk_app_m_args(m, f, f_type, xs))
    })
}

/// `mkAppOptMAux f xs i args j instMVars type`.
fn mk_app_opt_m_aux(
    m: &mut MetaM<'_>,
    f: Expr,
    xs: &[Option<Expr>],
    f_type: Expr,
) -> MetaResult<Expr> {
    let mut ty = f_type;
    let mut i = 0;
    let mut j = 0;
    let mut args: Vec<Expr> = Vec::new();
    let mut inst_mvars: Vec<MVarId> = Vec::new();
    loop {
        match ty.view() {
            ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let d = instantiate_rev_range(binder_type, j, &args);
                let (n, b) = (binder_name.clone(), body.clone());
                if i < xs.len() {
                    match &xs[i] {
                        None => {
                            if binder_info == BinderInfo::InstImplicit {
                                let mvar = crate::meta::meta_basic::mk_fresh_expr_mvar(
                                    m,
                                    Some(d),
                                    KIND_SYNTHETIC,
                                    n,
                                );
                                inst_mvars.push(mvar_id_of(&mvar));
                                args.push(mvar);
                            } else {
                                let mvar = crate::meta::meta_basic::mk_fresh_expr_mvar(
                                    m,
                                    Some(d),
                                    KIND_NATURAL,
                                    n,
                                );
                                args.push(mvar);
                            }
                        }
                        Some(x) => {
                            let x_ty = m.infer_type(x.clone())?;
                            if !m.is_def_eq(d, x_ty)? {
                                return ::lean_obj::retype_result(
                                    crate::meta::check::exports::throw_app_type_mismatch(
                                        m,
                                        mk_app_n(f, &args),
                                        x.clone(),
                                    ),
                                );
                            }
                            args.push(x.clone());
                        }
                    }
                    i += 1;
                    ty = b;
                } else {
                    return mk_app_m_final(m, N_MK_APP_OPT_M.get(), f, &args, &inst_mvars);
                }
            }
            _ => {
                let t = instantiate_rev_range(&ty, j, &args);
                let t = m.whnf_d(t)?;
                if t.is_forall() {
                    ty = t;
                    j = args.len();
                } else if i == xs.len() {
                    return mk_app_m_final(m, N_MK_APP_OPT_M.get(), f, &args, &inst_mvars);
                } else {
                    let given: Vec<Expr> = xs.iter().filter_map(|x| x.clone()).collect();
                    let msg = m!(
                        "too many arguments provided to",
                        indent_expr(&f),
                        crate::core::rt::message::of_format({
                            use lean_types::init::data::format::basic::FormatApi as _;
                            lean_types::init::data::format::basic::Format::line()
                        }),
                        "arguments",
                        msg_exprs(&given)
                    );
                    return throw_app_builder_exception(m, N_MK_APP_OPT_M.get(), msg);
                }
            }
        }
    }
}

/// `mkAppOptM constName xs`.
pub fn mk_app_opt_m(m: &mut MetaM<'_>, const_name: &Name, xs: &[Option<Expr>]) -> MetaResult<Expr> {
    with_app_builder_trace(m, of_name(const_name), msg_opt_exprs(xs), |m| {
        m.with_new_mctx_depth(false, |m| {
            let (f, f_type) = mk_fun(m, const_name)?;
            mk_app_opt_m_aux(m, f, xs, f_type)
        })
    })
}

/// `mkAppOptM' f xs`.
pub fn mk_app_opt_m_prime(m: &mut MetaM<'_>, f: Expr, xs: &[Option<Expr>]) -> MetaResult<Expr> {
    let f_type = m.infer_type(f.clone())?;
    with_app_builder_trace(m, of_expr(&f), msg_opt_exprs(xs), |m| {
        m.with_new_mctx_depth(false, |m| mk_app_opt_m_aux(m, f, xs, f_type))
    })
}

/// `mkEqNDRec motive h1 h2`.
pub fn mk_eq_nd_rec(m: &mut MetaM<'_>, motive: Expr, h1: Expr, h2: Expr) -> MetaResult<Expr> {
    if is_app_of(&h2, N_EQ_REFL.get()) {
        return Ok(h1);
    }
    let h2_ty = infer(m, &h2)?;
    let Some((alpha, a, b)) = eq_q(&h2_ty) else {
        let msg = m!("equality proof expected", has_type_msg(&h2, &h2_ty));
        return throw_app_builder_exception(m, N_EQ_NDREC.get(), msg);
    };
    let u2 = get_level(m, &alpha)?;
    let motive_ty = infer(m, &motive)?;
    if let ExprView::ForallE { body, .. } = motive_ty.view() {
        if let ExprView::Sort { u: u1 } = body.view() {
            let c = mk_const(N_EQ_NDREC.get(), vec![u1.clone(), u2]);
            return Ok(mk_app_n(c, &[alpha, a, motive, h1, b, h2]));
        }
    }
    let msg = m!("invalid motive", indent_expr(&motive));
    throw_app_builder_exception(m, N_EQ_NDREC.get(), msg)
}

/// `mkEqRec motive h1 h2`.
pub fn mk_eq_rec(m: &mut MetaM<'_>, motive: Expr, h1: Expr, h2: Expr) -> MetaResult<Expr> {
    if is_app_of(&h2, N_EQ_REFL.get()) {
        return Ok(h1);
    }
    let h2_ty = infer(m, &h2)?;
    let Some((alpha, a, b)) = eq_q(&h2_ty) else {
        let msg = m!("equality proof expected", indent_expr(&h2));
        return throw_app_builder_exception(m, N_EQ_REC.get(), msg);
    };
    let u2 = get_level(m, &alpha)?;
    let motive_ty = infer(m, &motive)?;
    if let ExprView::ForallE { body, .. } = motive_ty.view() {
        if let ExprView::ForallE { body: body2, .. } = body.view() {
            if let ExprView::Sort { u: u1 } = body2.view() {
                let c = mk_const(N_EQ_REC.get(), vec![u1.clone(), u2]);
                return Ok(mk_app_n(c, &[alpha, a, motive, h1, b, h2]));
            }
        }
    }
    let msg = m!("invalid motive", indent_expr(&motive));
    throw_app_builder_exception(m, N_EQ_REC.get(), msg)
}

/// `@Eq.mp α β h a` at `α`'s level, the types unchecked.
pub fn mk_eq_mp_core(
    m: &mut MetaM<'_>,
    alpha: Expr,
    beta_: Expr,
    h: Expr,
    a: Expr,
) -> MetaResult<Expr> {
    let u = get_level(m, &alpha)?;
    Ok(mk_app_n(
        mk_const(N_EQ_MP.get(), vec![u]),
        &[alpha, beta_, h, a],
    ))
}

/// `mkEqMP eqProof pr`: `mkAppM ``Eq.mp #[eqProof, pr]`, which unifies through definitions and
/// reports its own error.
pub fn mk_eq_mp(m: &mut MetaM<'_>, eq_proof: Expr, pr: Expr) -> MetaResult<Expr> {
    mk_app_m(m, N_EQ_MP.get(), &[eq_proof, pr])
}

/// `mkEqMPR eqProof pr`.
pub fn mk_eq_mpr(m: &mut MetaM<'_>, eq_proof: Expr, pr: Expr) -> MetaResult<Expr> {
    mk_app_m(m, N_EQ_MPR.get(), &[eq_proof, pr])
}

/// `mkNoConfusion target h`: from `h : a = b` between constructor applications, a proof of
/// `target`. Different constructors go through `ctorIdx` and `noConfusion_of_Nat`; the same
/// constructor goes through its `noConfusion`, applied to reflexivity proofs for the index
/// equalities it expects and to `h` (as a `HEq` when the last domain is one).
pub fn mk_no_confusion(m: &mut MetaM<'_>, target: Expr, h: Expr) -> MetaResult<Expr> {
    use lean_types::lean::declaration::{
        ConstantValApi as _, ConstructorValApi as _, InductiveValApi as _,
    };
    let ty = m.infer_type(h.clone())?;
    let ty = m.whnf(ty)?;
    let Some((alpha, a, b)) = eq_q(&ty) else {
        return throw_app_builder_exception(
            m,
            N_NO_CONFUSION_OP.get(),
            m!("equality expected", has_type_msg(&h, &ty)),
        );
    };
    let alpha = m.whnf_d(alpha)?;
    let fail = |m: &mut MetaM<'_>, alpha: &Expr| {
        throw_app_builder_exception(
            m,
            N_NO_CONFUSION_OP.get(),
            m!("inductive type expected", indent_expr(alpha)),
        )
    };
    let ExprView::Const { decl_name, us } = alpha.get_app_fn().view() else {
        return fail(m, &alpha);
    };
    let (decl_name, us) = (decl_name.clone(), us.clone());
    // `matchConstInduct` (MonadEnv's `matchConst`): `env.find?`, whatever the transparency.
    let ind_val = match crate::meta::imports::environment_find_q(&m.env(), &decl_name) {
        Some(info) => match info.view() {
            lean_types::lean::declaration::ConstantInfoView::InductInfo { val } => val.clone(),
            _ => return fail(m, &alpha),
        },
        None => return fail(m, &alpha),
    };
    let u = get_level(m, &target)?;
    let ctor_a = crate::meta::dec_level::constructor_app_prime_q(m, &a)?;
    if let Some((ctor_a, ys1)) = ctor_a {
        if let Some((ctor_b, ys2)) = crate::meta::dec_level::constructor_app_prime_q(m, &b)? {
            let env = m.env();
            if ctor_a.cidx() != ctor_b.cidx() {
                let ctor_idx_name = lean_types::init::prelude::Name::str(
                    ind_val.to_constant_val().name().clone(),
                    LString::new("ctorIdx"),
                );
                if crate::env::environment::contains(env.clone(), ctor_idx_name.clone(), true)
                    && crate::env::environment::contains(
                        env,
                        N_NO_CONFUSION_OF_NAT.get().clone(),
                        true,
                    )
                {
                    let ctor_idx = mk_app_n(
                        Expr::r#const(ctor_idx_name, us.clone()),
                        &alpha.get_app_args(),
                    );
                    let v = get_level(m, &alpha)?;
                    return Ok(Expr::app(
                        Expr::app(mk_const(N_FALSE_ELIM.get(), vec![u]), target),
                        mk_app_n(
                            mk_const(N_NO_CONFUSION_OF_NAT.get(), vec![v]),
                            &[alpha, ctor_idx, a, b, h],
                        ),
                    ));
                }
                return lean::throw_error_meta(
                    m,
                    m!(
                        "mkNoConfusion: Missing ",
                        of_name(&ctor_idx_name),
                        " or ",
                        of_name(N_NO_CONFUSION_OF_NAT.get())
                    ),
                );
            }
            // The same constructor: its own `noConfusion`.
            if ctor_a.num_fields().is_zero() {
                return m.with_local_decl(
                    N_P.get().clone(),
                    lean_types::lean::expr::BinderInfo::Default,
                    target,
                    |m, p| {
                        crate::meta::binding::mk_lambda_fvars(
                            m,
                            &LArray::from_vec(vec![p.clone()]),
                            p,
                            false,
                            true,
                            false,
                            true,
                            lean_types::lean::expr::BinderInfo::Implicit,
                        )
                    },
                );
            }
            let no_confusion_name = lean_types::init::prelude::Name::str(
                ctor_a.to_constant_val().name().clone(),
                LString::new("noConfusion"),
            );
            if !crate::env::environment::contains(env, no_confusion_name.clone(), true) {
                return lean::throw_error_meta(
                    m,
                    m!("mkNoConfusion: Missing ", of_name(&no_confusion_name)),
                );
            }
            let no_confusion_info = crate::meta::imports::get_const_val_ref(m, &no_confusion_name)?;
            let num_params = ctor_a
                .num_params()
                .to_u64()
                .map_or(usize::MAX, |n| n as usize);
            let alpha_args = alpha.get_app_args();
            let xs = &alpha_args[..num_params.min(alpha_args.len())];
            let mut lvls = vec![u];
            lvls.extend(us.iter().cloned());
            let no_confusion = mk_app_n(mk_const(&no_confusion_name, lvls), xs);
            let fields1 = &ys1[num_params.min(ys1.len())..];
            let fields2 = &ys2[num_params.min(ys2.len())..];
            let mut args = vec![target];
            args.extend(fields1.iter().cloned());
            args.extend(fields2.iter().cloned());
            let mut e = mk_app_n(no_confusion, &args);
            let arity = crate::data::vocab::expr::get_num_head_foralls(no_confusion_info.r#type());
            let used = Nat::small(xs.len() + fields1.len() + fields2.len() + 3);
            if arity < used {
                return panic_assert(
                    509,
                    10,
                    "assertion violation: arity \u{2265} xs.size + fields1.size + fields2.size + 3\n          ",
                );
            }
            // The index equalities this constructor's noConfusion expects (fewer than the
            // inductive's indices when the constructor fixes some).
            let num_ind_eqs = arity.sub(&used).to_u64().map_or(usize::MAX, |n| n as usize);
            for _ in 0..num_ind_eqs {
                let te = m.infer_type(e.clone())?;
                let te = whnf_forall(m, te)?;
                let eq = m.whnf(crate::data::vocab::expr::binding_domain_bang(&te))?;
                if let Some((_, i, _, _)) = heq_q(&eq) {
                    let r = mk_heq_refl(m, i)?;
                    e = Expr::app(e, r);
                } else if let Some((_, i, _)) = eq_q(&eq) {
                    let r = mk_eq_refl(m, i)?;
                    e = Expr::app(e, r);
                } else {
                    let te = m.infer_type(e.clone())?;
                    return lean::throw_error_meta(
                        m,
                        m!(
                            "mkNoConfusion: unexpected equality `",
                            of_expr(&eq),
                            "` as next argument to",
                            crate::data::vocab::message_inline::inline_expr(te, Nat::small(30))
                        ),
                    );
                }
            }
            let te = m.infer_type(e.clone())?;
            let te = whnf_forall(m, te)?;
            let eq = crate::data::vocab::expr::binding_domain_bang(&te);
            let last = if is_app_of_arity(&eq, N_HEQ.get(), 4) {
                mk_heq_of_eq(m, h)?
            } else {
                h
            };
            return Ok(Expr::app(e, last));
        }
    }
    lean::throw_error_meta(
        m,
        m!(
            "mkNoConfusion: No manifest constructors in ",
            of_expr(&a),
            " = ",
            of_expr(&b)
        ),
    )
}

/// `mkProjection s fieldName`: the projection function for the field, or a path through the
/// subobject fields (each attempt backtracked with `<|>`).
pub fn mk_projection(m: &mut MetaM<'_>, s: Expr, field_name: &Name) -> MetaResult<Expr> {
    let ty = m.infer_type(s.clone())?;
    let ty = m.whnf(ty)?;
    let fail = |m: &mut MetaM<'_>, msg: MessageData| {
        throw_app_builder_exception(m, N_MK_PROJECTION_OP.get(), msg)
    };
    let ExprView::Const { decl_name, us } = ty.get_app_fn().view() else {
        return fail(m, m!("structure expected", has_type_msg(&s, &ty)));
    };
    let (struct_name, us) = (decl_name.clone(), us.clone());
    let env = m.env();
    if !crate::env::structure::is_structure(env.clone(), struct_name.clone()) {
        return fail(m, m!("structure expected", has_type_msg(&s, &ty)));
    }
    if let Some(proj_fn) = crate::env::structure::get_proj_fn_for_field_q(
        env.clone(),
        struct_name.clone(),
        field_name.clone(),
    )
    .get()
    .cloned()
    {
        let params = ty.get_app_args();
        return Ok(Expr::app(mk_app_n(Expr::r#const(proj_fn, us), &params), s));
    }
    let fields = crate::env::structure::get_structure_fields(env.clone(), struct_name.clone());
    for field in fields.iter() {
        if crate::env::structure::is_subobject_field_q(
            env.clone(),
            struct_name.clone(),
            field.clone(),
        )
        .get()
        .is_none()
        {
            continue;
        }
        let parent = mk_projection(m, s.clone(), field)?;
        // `(do let r ← mkProjection parent fieldName; return some r) <|> pure none`.
        let saved = crate::meta::basic_state::save_state(m)?;
        let r = lean_obj::except::try_catch(
            m,
            |m| mk_projection(m, parent.clone(), field_name).map(Some),
            |m, _| {
                crate::meta::basic_state::saved_state_restore(m, &saved)?;
                Ok(None)
            },
        )?;
        if let Some(r) = r {
            return Ok(r);
        }
    }
    let name_str = slean_init::core_data::init::data::to_string::name::name_to_string(
        field_name.clone(),
        true,
    );
    fail(
        m,
        m!(
            "invalid field name '",
            name_str.as_str(),
            "' for",
            has_type_msg(&s, &ty)
        ),
    )
}

/// `whnfForall e`.
fn whnf_forall(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    let e2 = m.whnf(e.clone())?;
    Ok(if e2.is_forall() { e2 } else { e })
}

/// A failed `assert!` in this module's MetaM code: Lean's panic message, then the default
/// exception the `Inhabited (MetaM α)` instance throws.
fn panic_assert<T>(line: usize, col: usize, msg: &str) -> MetaResult<T> {
    let text = format!("PANIC at Lean.Meta.mkNoConfusion Lean.Meta.AppBuilder:{line}:{col}: {msg}");
    let _: Nat = lean_types::externs::init::prelude::panic_core(
        &lean_types::init::prelude::Inhabited::mk(Nat::small(0)),
        LString::new(&text),
    );
    use lean_types::init::prelude::InhabitedApi as _;
    Err(
        crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
            .get()
            .default()
            .clone(),
    )
}

/// `mkPure monad e`.
pub fn mk_pure(m: &mut MetaM<'_>, monad: Expr, e: Expr) -> MetaResult<Expr> {
    mk_app_opt_m(m, N_PURE.get(), &[Some(monad), None, None, Some(e)])
}

/// `mkListLit type xs`.
pub fn mk_list_lit(m: &mut MetaM<'_>, ty: Expr, xs: &[Expr]) -> MetaResult<Expr> {
    let u = get_dec_level(m, &ty)?;
    let nil = Expr::app(mk_const(N_LIST_NIL.get(), vec![u.clone()]), ty.clone());
    if xs.is_empty() {
        return Ok(nil);
    }
    let cons = Expr::app(mk_const(N_LIST_CONS.get(), vec![u]), ty);
    Ok(xs.iter().rev().fold(nil, |acc, x| {
        Expr::app(Expr::app(cons.clone(), x.clone()), acc)
    }))
}

/// `mkArrayLit type xs`.
pub fn mk_array_lit(m: &mut MetaM<'_>, ty: Expr, xs: &[Expr]) -> MetaResult<Expr> {
    let u = get_dec_level(m, &ty)?;
    let list_lit = mk_list_lit(m, ty.clone(), xs)?;
    Ok(Expr::app(
        Expr::app(mk_const(N_LIST_TO_ARRAY.get(), vec![u]), ty),
        list_lit,
    ))
}

/// `mkNone type`.
pub fn mk_none(m: &mut MetaM<'_>, ty: Expr) -> MetaResult<Expr> {
    let u = get_dec_level(m, &ty)?;
    Ok(Expr::app(mk_const(N_OPTION_NONE.get(), vec![u]), ty))
}

/// `mkSome type value`.
pub fn mk_some(m: &mut MetaM<'_>, ty: Expr, value: Expr) -> MetaResult<Expr> {
    let u = get_dec_level(m, &ty)?;
    Ok(mk_app_n(
        mk_const(N_OPTION_SOME.get(), vec![u]),
        &[ty, value],
    ))
}

/// `mkDecide p`.
pub fn mk_decide(m: &mut MetaM<'_>, p: Expr) -> MetaResult<Expr> {
    mk_app_opt_m(m, N_DECIDE.get(), &[Some(p), None])
}

/// `mkDecideProof p`.
pub fn mk_decide_proof(m: &mut MetaM<'_>, p: Expr) -> MetaResult<Expr> {
    let dec_p = mk_decide(m, p)?;
    let t = mk_const(N_BOOL_TRUE.get(), vec![]);
    let dec_eq_true = mk_eq(m, dec_p, t.clone())?;
    let h = mk_eq_refl(m, t)?;
    let h = mk_expected_prop_hint(h, dec_eq_true);
    mk_app_m(m, N_OF_DECIDE_EQ_TRUE.get(), &[h])
}

/// `mkLt a b`.
pub fn mk_lt(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<Expr> {
    mk_app_m(m, N_LT_LT.get(), &[a, b])
}

/// `mkLe a b`.
pub fn mk_le(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<Expr> {
    mk_app_m(m, N_LE_LE.get(), &[a, b])
}

/// `mkDefault α`.
pub fn mk_default(m: &mut MetaM<'_>, alpha: Expr) -> MetaResult<Expr> {
    mk_app_opt_m(m, N_DEFAULT.get(), &[Some(alpha), None])
}

/// `mkOfNonempty α`.
pub fn mk_of_nonempty(m: &mut MetaM<'_>, alpha: Expr) -> MetaResult<Expr> {
    mk_app_opt_m(m, N_OF_NONEMPTY.get(), &[Some(alpha), None])
}

/// `mkFunExt h`.
pub fn mk_fun_ext(m: &mut MetaM<'_>, h: Expr) -> MetaResult<Expr> {
    mk_app_m(m, N_FUNEXT.get(), &[h])
}

/// `mkPropExt h`.
pub fn mk_prop_ext(m: &mut MetaM<'_>, h: Expr) -> MetaResult<Expr> {
    mk_app_m(m, N_PROPEXT.get(), &[h])
}

/// `mkLetCongr h₁ h₂`.
pub fn mk_let_congr(m: &mut MetaM<'_>, h1: Expr, h2: Expr) -> MetaResult<Expr> {
    mk_app_m(m, N_LET_CONGR.get(), &[h1, h2])
}

/// `mkLetValCongr b h`.
pub fn mk_let_val_congr(m: &mut MetaM<'_>, b: Expr, h: Expr) -> MetaResult<Expr> {
    mk_app_m(m, N_LET_VAL_CONGR.get(), &[b, h])
}

/// `mkLetBodyCongr a h`.
pub fn mk_let_body_congr(m: &mut MetaM<'_>, a: Expr, h: Expr) -> MetaResult<Expr> {
    mk_app_m(m, N_LET_BODY_CONGR.get(), &[a, h])
}

/// `match_expr h with | c _ h => some h | _ => none` (`match_expr` cleans up annotations first).
fn match_app2(h: &Expr, c: &Name) -> Option<Expr> {
    crate::meta::expr_match::safe::app_args(h, c, 2).map(|a| a[1].clone())
}

/// `mkOfEqFalseCore p h`.
pub fn mk_of_eq_false_core(p: Expr, h: Expr) -> Expr {
    match match_app2(&h, N_EQ_FALSE.get()) {
        Some(h) => h,
        None => mk_app_n(mk_const(N_OF_EQ_FALSE.get(), vec![]), &[p, h]),
    }
}

/// `mkOfEqFalse h`.
pub fn mk_of_eq_false(m: &mut MetaM<'_>, h: Expr) -> MetaResult<Expr> {
    // `match_expr h with` as a `do` element: matched after `instantiateMVarsIfMVarApp h`.
    let hi = crate::meta::offset::instantiate_mvars_if_mvar_app_ref(m, &h);
    match match_app2(&hi, N_EQ_FALSE.get()) {
        Some(h) => Ok(h),
        None => mk_app_m(m, N_OF_EQ_FALSE.get(), &[h]),
    }
}

/// `mkOfEqTrueCore p h`.
pub fn mk_of_eq_true_core(p: Expr, h: Expr) -> Expr {
    match match_app2(&h, N_EQ_TRUE.get()) {
        Some(h) => h,
        None => mk_app_n(mk_const(N_OF_EQ_TRUE.get(), vec![]), &[p, h]),
    }
}

/// `mkOfEqTrue h`.
pub fn mk_of_eq_true(m: &mut MetaM<'_>, h: Expr) -> MetaResult<Expr> {
    // `match_expr h with` as a `do` element: matched after `instantiateMVarsIfMVarApp h`.
    let hi = crate::meta::offset::instantiate_mvars_if_mvar_app_ref(m, &h);
    match match_app2(&hi, N_EQ_TRUE.get()) {
        Some(h) => Ok(h),
        None => mk_app_m(m, N_OF_EQ_TRUE.get(), &[h]),
    }
}

/// `mkEqTrueCore p h`.
pub fn mk_eq_true_core(p: Expr, h: Expr) -> Expr {
    match match_app2(&h, N_OF_EQ_TRUE.get()) {
        Some(h) => h,
        None => mk_app_n(mk_const(N_EQ_TRUE.get(), vec![]), &[p, h]),
    }
}

/// `mkEqTrue h`.
pub fn mk_eq_true(m: &mut MetaM<'_>, h: Expr) -> MetaResult<Expr> {
    // `match_expr h with` as a `do` element: matched after `instantiateMVarsIfMVarApp h`.
    let hi = crate::meta::offset::instantiate_mvars_if_mvar_app_ref(m, &h);
    match match_app2(&hi, N_OF_EQ_TRUE.get()) {
        Some(h) => Ok(h),
        None => {
            let p = m.infer_type(h.clone())?;
            Ok(mk_app_n(mk_const(N_EQ_TRUE.get(), vec![]), &[p, h]))
        }
    }
}

/// `mkEqFalse h`.
pub fn mk_eq_false(m: &mut MetaM<'_>, h: Expr) -> MetaResult<Expr> {
    match match_app2(&h, N_OF_EQ_FALSE.get()) {
        Some(h) => Ok(h),
        None => mk_app_m(m, N_EQ_FALSE.get(), &[h]),
    }
}

/// `mkEqFalse' h`.
pub fn mk_eq_false_prime(m: &mut MetaM<'_>, h: Expr) -> MetaResult<Expr> {
    mk_app_m(m, N_EQ_FALSE_PRIME.get(), &[h])
}

/// `mkImpCongr h₁ h₂`.
pub fn mk_imp_congr(m: &mut MetaM<'_>, h1: Expr, h2: Expr) -> MetaResult<Expr> {
    mk_app_m(m, N_IMPLIES_CONGR.get(), &[h1, h2])
}

/// `mkImpCongrCtx h₁ h₂`.
pub fn mk_imp_congr_ctx(m: &mut MetaM<'_>, h1: Expr, h2: Expr) -> MetaResult<Expr> {
    mk_app_m(m, N_IMPLIES_CONGR_CTX.get(), &[h1, h2])
}

/// `mkImpDepCongrCtx h₁ h₂`.
pub fn mk_imp_dep_congr_ctx(m: &mut MetaM<'_>, h1: Expr, h2: Expr) -> MetaResult<Expr> {
    mk_app_m(m, N_IMPLIES_DEP_CONGR_CTX.get(), &[h1, h2])
}

/// `mkForallCongr h`.
pub fn mk_forall_congr(m: &mut MetaM<'_>, h: Expr) -> MetaResult<Expr> {
    mk_app_m(m, N_FORALL_CONGR.get(), &[h])
}

/// `isMonad? m`.
pub fn is_monad_q(m: &mut MetaM<'_>, mo: Expr) -> MetaResult<Option<Expr>> {
    lean_obj::except::try_catch(
        m,
        |m| {
            let monad_type = mk_app_m(m, N_MONAD.get(), &[mo])?;
            Ok(
                match crate::meta::synth_instance::try_synth_instance(m, monad_type, None)? {
                    crate::meta::basic::LOption::Some(inst) => Some(inst),
                    _ => None,
                },
            )
        },
        |_, _| Ok(None),
    )
}

/// `mkNumeral type n`.
pub fn mk_numeral(m: &mut MetaM<'_>, ty: Expr, n: Nat) -> MetaResult<Expr> {
    let u = get_dec_level(m, &ty)?;
    let lit = crate::data::vocab::expr::mk_raw_nat_lit(n);
    let cls = mk_app_n(
        mk_const(N_OF_NAT.get(), vec![u.clone()]),
        &[ty.clone(), lit.clone()],
    );
    let inst = crate::meta::synth_instance::synth_instance(m, cls, None)?;
    Ok(mk_app_n(
        mk_const(N_OF_NAT_OF_NAT.get(), vec![u]),
        &[ty, lit, inst],
    ))
}

/// `mkBinaryOp className opName a b`.
fn mk_binary_op(
    m: &mut MetaM<'_>,
    class_name: &Name,
    op_name: &Name,
    a: Expr,
    b: Expr,
) -> MetaResult<Expr> {
    let a_ty = m.infer_type(a.clone())?;
    let u = get_dec_level(m, &a_ty)?;
    let us = vec![u.clone(), u.clone(), u];
    let cls = mk_app_n(
        mk_const(class_name, us.clone()),
        &[a_ty.clone(), a_ty.clone(), a_ty.clone()],
    );
    let inst = crate::meta::synth_instance::synth_instance(m, cls, None)?;
    Ok(mk_app_n(
        mk_const(op_name, us),
        &[a_ty.clone(), a_ty.clone(), a_ty, inst, a, b],
    ))
}

/// `mkAdd a b`.
pub fn mk_add(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<Expr> {
    mk_binary_op(m, N_HADD.get(), N_HADD_HADD.get(), a, b)
}

/// `mkSub a b`.
pub fn mk_sub(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<Expr> {
    mk_binary_op(m, N_HSUB.get(), N_HSUB_HSUB.get(), a, b)
}

/// `mkMul a b`.
pub fn mk_mul(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<Expr> {
    mk_binary_op(m, N_HMUL.get(), N_HMUL_HMUL.get(), a, b)
}

/// `mkBinaryRel className rName a b`.
fn mk_binary_rel(
    m: &mut MetaM<'_>,
    class_name: &Name,
    r_name: &Name,
    a: Expr,
    b: Expr,
) -> MetaResult<Expr> {
    let a_ty = m.infer_type(a.clone())?;
    let u = get_dec_level(m, &a_ty)?;
    let cls = Expr::app(mk_const(class_name, vec![u.clone()]), a_ty.clone());
    let inst = crate::meta::synth_instance::synth_instance(m, cls, None)?;
    Ok(mk_app_n(mk_const(r_name, vec![u]), &[a_ty, inst, a, b]))
}

/// `mkLE a b`.
pub fn mk_le_rel(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<Expr> {
    mk_binary_rel(m, N_LE.get(), N_LE_LE.get(), a, b)
}

/// `mkLT a b`.
pub fn mk_lt_rel(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<Expr> {
    mk_binary_rel(m, N_LT.get(), N_LT_LT.get(), a, b)
}

/// `mkIffOfEq h`.
pub fn mk_iff_of_eq(m: &mut MetaM<'_>, h: Expr) -> MetaResult<Expr> {
    if is_app_of_arity(&h, N_PROPEXT.get(), 3) {
        Ok(app_arg(&h))
    } else {
        mk_app_m(m, N_IFF_OF_EQ.get(), &[h])
    }
}

/// `mkAndIntroN hs`.
pub fn mk_and_intro_n(m: &mut MetaM<'_>, hs: &[Expr]) -> MetaResult<Expr> {
    Ok(mk_and_intro_n_go(m, hs)?.0)
}

fn mk_and_intro_n_go(m: &mut MetaM<'_>, hs: &[Expr]) -> MetaResult<(Expr, Expr)> {
    match hs {
        [] => Ok((
            mk_const(N_TRUE_INTRO.get(), vec![]),
            mk_const(N_TRUE.get(), vec![]),
        )),
        [h] => {
            let p = m.infer_type(h.clone())?;
            Ok((h.clone(), p))
        }
        [h, rest @ ..] => {
            let (h2, p2) = mk_and_intro_n_go(m, rest)?;
            let p = m.infer_type(h.clone())?;
            Ok((
                mk_app_n(
                    mk_const(N_AND_INTRO.get(), vec![]),
                    &[p.clone(), p2.clone(), h.clone(), h2],
                ),
                mk_app_n(mk_const(N_AND.get(), vec![]), &[p, p2]),
            ))
        }
    }
}

/// The compiled entries (signatures as the IR has them).
/// `mkLetFun x v e` (deprecated for `mkLetFVars`): `letFun v (fun x => e)`, where `x` is a free
/// variable or a metavariable that the function abstracts in `e`.
pub fn mk_let_fun(m: &mut MetaM<'_>, x: Expr, v: Expr, e: Expr) -> MetaResult<Expr> {
    use lean_types::lean::expr::BinderInfo;
    // If `x` is an `ldecl`, then the result of `mkLambdaFVars` is a let expression.
    let ensure_lambda = |e: Expr| -> Expr {
        match e.view() {
            ExprView::LetE {
                decl_name,
                r#type,
                body,
                ..
            } => Expr::lam(
                decl_name.clone(),
                r#type.clone(),
                body.clone(),
                BinderInfo::Default,
            ),
            ExprView::Lam { .. } => e.clone(),
            _ => lean_types::externs::init::prelude::panic_core(
                crate::lean_globals::lean::expr::INST_INHABITED_EXPR.get(),
                lean_obj::LString::new(
                    "PANIC at Lean.Meta.mkLetFun Lean.Meta.AppBuilder:49:25: unreachable code has been reached",
                ),
            ),
        }
    };
    let xs = LArray::from_vec(vec![x.clone()]);
    let abstract_x = |m: &mut MetaM<'_>, b: Expr| {
        crate::meta::binding::mk_lambda_fvars(
            m,
            &xs,
            b,
            false,
            false,
            false,
            true,
            BinderInfo::Implicit,
        )
    };
    let f = ensure_lambda(abstract_x(m, e.clone())?);
    let ety = m.infer_type(e)?;
    let alpha = m.infer_type(x)?;
    let beta = ensure_lambda(abstract_x(m, ety.clone())?);
    let u1 = get_level(m, &alpha)?;
    let u2 = get_level(m, &ety)?;
    Ok(mk_app_n(
        mk_const(N_LET_FUN.get(), vec![u1, u2]),
        &[alpha, beta, v, f],
    ))
}

pub mod exports {

    #[lean_obj::lean_export("Lean.Meta.mkLetFun", boxed)]
    pub fn mk_let_fun(m: &mut MetaM<'_>, x: Expr, v: Expr, e: Expr) -> MetaResult<Expr> {
        super::mk_let_fun(m, x, v, e)
    }

    #[lean_obj::lean_export("Lean.Meta.mkProjection", boxed)]
    pub fn mk_projection(m: &mut MetaM<'_>, s: Expr, field_name: Name) -> MetaResult<Expr> {
        super::mk_projection(m, s, &field_name)
    }

    #[lean_obj::lean_export("Lean.Meta.mkNoConfusion", boxed)]
    pub fn mk_no_confusion(m: &mut MetaM<'_>, target: Expr, h: Expr) -> MetaResult<Expr> {
        super::mk_no_confusion(m, target, h)
    }

    // The helpers' own entries (the module's sweep).

    #[lean_obj::lean_export("Lean.Meta.mkExpectedTypeHintCore")]
    pub fn mk_expected_type_hint_core_e(e: Expr, expected_type: Expr, u: Level) -> Expr {
        super::mk_expected_type_hint_core(e, expected_type, u)
    }
    #[lean_obj::lean_export("Lean.Meta.mkExpectedPropHint")]
    pub fn mk_expected_prop_hint_e(proof: Expr, expected_prop: Expr) -> Expr {
        super::mk_expected_prop_hint(proof, expected_prop)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.AppBuilder.0.Lean.Meta.infer", boxed)]
    pub fn infer_e(m: &mut MetaM<'_>, h: Expr) -> MetaResult<Expr> {
        super::infer(m, &h)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.AppBuilder.0.Lean.Meta.hasTypeMsg")]
    pub fn has_type_msg_e(e: Expr, ty: Expr) -> MessageData {
        super::has_type_msg(&e, &ty)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.AppBuilder.0.Lean.Meta.throwAppBuilderException", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn throw_app_builder_exception_obj(
        m: &mut MetaM<'_>,
        op: Name,
        msg: MessageData,
    ) -> MetaResult<lean_obj::Obj> {
        super::throw_app_builder_exception(m, &op, msg)
    }
    #[lean_obj::lean_export("Lean.Meta.isRefl?", boxed)]
    pub fn is_refl_q_e(e: &Expr) -> lean_types::Option<Expr> {
        lean_types::Option::from_option(super::is_refl_q(e))
    }
    #[lean_obj::lean_export("Lean.Meta.congrArg?", boxed)]
    pub fn congr_arg_q_e(
        _m: &mut MetaM<'_>,
        e: Expr,
    ) -> MetaResult<lean_types::Option<lean_types::Prod<Expr, lean_types::Prod<Expr, Expr>>>> {
        Ok(lean_types::Option::from_option(super::congr_arg_q(&e).map(
            |(a, b, c)| lean_types::Prod::new(a, lean_types::Prod::new(b, c)),
        )))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.AppBuilder.0.Lean.Meta.mkAppMFinal", boxed)]
    pub fn mk_app_m_final_e(
        m: &mut MetaM<'_>,
        method_name: Name,
        f: Expr,
        args: &LArray<Expr>,
        inst_mvars: &LArray<MVarId>,
    ) -> MetaResult<Expr> {
        let args: Vec<Expr> = args.iter().cloned().collect();
        let ids: Vec<MVarId> = inst_mvars.iter().cloned().collect();
        super::mk_app_m_final(m, &method_name, f, &args, &ids)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.AppBuilder.0.Lean.Meta.mkAppMArgs", boxed)]
    pub fn mk_app_m_args_e(
        m: &mut MetaM<'_>,
        f: Expr,
        f_type: Expr,
        xs: &LArray<Expr>,
    ) -> MetaResult<Expr> {
        let xs: Vec<Expr> = xs.iter().cloned().collect();
        super::mk_app_m_args(m, f, f_type, &xs)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.AppBuilder.0.Lean.Meta.mkFun", boxed)]
    pub fn mk_fun_e(
        m: &mut MetaM<'_>,
        const_name: Name,
    ) -> MetaResult<lean_types::Prod<Expr, Expr>> {
        let (f, t) = super::mk_fun(m, &const_name)?;
        Ok(lean_types::Prod::new(f, t))
    }
    #[lean_obj::lean_export("Lean.Meta.mkOfEqFalseCore")]
    pub fn mk_of_eq_false_core_e(p: Expr, h: Expr) -> Expr {
        super::mk_of_eq_false_core(p, h)
    }
    #[lean_obj::lean_export("Lean.Meta.mkOfEqTrueCore")]
    pub fn mk_of_eq_true_core_e(p: Expr, h: Expr) -> Expr {
        super::mk_of_eq_true_core(p, h)
    }
    #[lean_obj::lean_export("Lean.Meta.mkEqTrueCore")]
    pub fn mk_eq_true_core_e(p: Expr, h: Expr) -> Expr {
        super::mk_eq_true_core(p, h)
    }
    use super::*;
    type R = MetaResult<Expr>;

    fn v(xs: &LArray<Expr>) -> Vec<Expr> {
        xs.iter().cloned().collect()
    }
    fn vo(xs: &LArray<lean_types::Option<Expr>>) -> Vec<Option<Expr>> {
        xs.iter().map(|x| x.get().cloned()).collect()
    }

    #[lean_obj::lean_export("Lean.Meta.mkId", boxed)]
    pub fn mk_id(m: &mut MetaM<'_>, e: Expr) -> R {
        super::mk_id(m, e)
    }
    #[lean_obj::lean_export("Lean.Meta.mkExpectedTypeHint", boxed)]
    pub fn mk_expected_type_hint(m: &mut MetaM<'_>, e: Expr, t: Expr) -> R {
        super::mk_expected_type_hint(m, e, t)
    }
    #[lean_obj::lean_export("Lean.Meta.mkEq", boxed)]
    pub fn mk_eq(m: &mut MetaM<'_>, a: Expr, b: Expr) -> R {
        super::mk_eq(m, a, b)
    }
    #[lean_obj::lean_export("Lean.Meta.mkHEq", boxed)]
    pub fn mk_heq(m: &mut MetaM<'_>, a: Expr, b: Expr) -> R {
        super::mk_heq(m, a, b)
    }
    #[lean_obj::lean_export("Lean.Meta.mkEqHEq", boxed)]
    pub fn mk_eq_heq(m: &mut MetaM<'_>, a: Expr, b: Expr) -> R {
        super::mk_eq_heq(m, a, b)
    }
    #[lean_obj::lean_export("Lean.Meta.mkEqRefl", boxed)]
    pub fn mk_eq_refl(m: &mut MetaM<'_>, a: Expr) -> R {
        super::mk_eq_refl(m, a)
    }
    #[lean_obj::lean_export("Lean.Meta.mkHEqRefl", boxed)]
    pub fn mk_heq_refl(m: &mut MetaM<'_>, a: Expr) -> R {
        super::mk_heq_refl(m, a)
    }
    #[lean_obj::lean_export("Lean.Meta.mkAbsurd", boxed)]
    pub fn mk_absurd(m: &mut MetaM<'_>, e: Expr, hp: Expr, hnp: Expr) -> R {
        super::mk_absurd(m, e, hp, hnp)
    }
    #[lean_obj::lean_export("Lean.Meta.mkFalseElim", boxed)]
    pub fn mk_false_elim(m: &mut MetaM<'_>, e: Expr, h: Expr) -> R {
        super::mk_false_elim(m, e, h)
    }
    #[lean_obj::lean_export("Lean.Meta.mkEqSymm", boxed)]
    pub fn mk_eq_symm(m: &mut MetaM<'_>, h: Expr) -> R {
        super::mk_eq_symm(m, h)
    }
    #[lean_obj::lean_export("Lean.Meta.mkEqTrans", boxed)]
    pub fn mk_eq_trans(m: &mut MetaM<'_>, h1: Expr, h2: Expr) -> R {
        super::mk_eq_trans(m, h1, h2)
    }
    #[lean_obj::lean_export("Lean.Meta.mkEqTrans?", boxed)]
    pub fn mk_eq_trans_q(
        m: &mut MetaM<'_>,
        h1: lean_types::Option<Expr>,
        h2: lean_types::Option<Expr>,
    ) -> MetaResult<lean_types::Option<Expr>> {
        Ok(lean_types::Option::from_option(super::mk_eq_trans_q(
            m,
            h1.get().cloned(),
            h2.get().cloned(),
        )?))
    }
    #[lean_obj::lean_export("Lean.Meta.mkHEqSymm", boxed)]
    pub fn mk_heq_symm(m: &mut MetaM<'_>, h: Expr) -> R {
        super::mk_heq_symm(m, h)
    }
    #[lean_obj::lean_export("Lean.Meta.mkHEqTrans", boxed)]
    pub fn mk_heq_trans(m: &mut MetaM<'_>, h1: Expr, h2: Expr) -> R {
        super::mk_heq_trans(m, h1, h2)
    }
    #[lean_obj::lean_export("Lean.Meta.mkEqOfHEq", boxed)]
    pub fn mk_eq_of_heq(m: &mut MetaM<'_>, h: Expr, check: bool) -> R {
        super::mk_eq_of_heq(m, h, check)
    }
    #[lean_obj::lean_export("Lean.Meta.mkHEqOfEq", boxed)]
    pub fn mk_heq_of_eq(m: &mut MetaM<'_>, h: Expr) -> R {
        super::mk_heq_of_eq(m, h)
    }
    #[lean_obj::lean_export("Lean.Meta.mkCongrArg", boxed)]
    pub fn mk_congr_arg(m: &mut MetaM<'_>, f: Expr, h: Expr) -> R {
        super::mk_congr_arg(m, f, h)
    }
    #[lean_obj::lean_export("Lean.Meta.mkCongrFun", boxed)]
    pub fn mk_congr_fun(m: &mut MetaM<'_>, h: Expr, a: Expr) -> R {
        super::mk_congr_fun(m, h, a)
    }
    #[lean_obj::lean_export("Lean.Meta.mkCongr", boxed)]
    pub fn mk_congr(m: &mut MetaM<'_>, h1: Expr, h2: Expr) -> R {
        super::mk_congr(m, h1, h2)
    }
    #[lean_obj::lean_export("Lean.Meta.mkAppM", boxed)]
    pub fn mk_app_m(m: &mut MetaM<'_>, c: Name, xs: LArray<Expr>) -> R {
        super::mk_app_m(m, &c, &v(&xs))
    }
    #[lean_obj::lean_export("Lean.Meta.mkAppM'", boxed)]
    pub fn mk_app_m_prime(m: &mut MetaM<'_>, f: Expr, xs: LArray<Expr>) -> R {
        super::mk_app_m_prime(m, f, &v(&xs))
    }
    #[lean_obj::lean_export("Lean.Meta.mkAppOptM", boxed)]
    pub fn mk_app_opt_m(m: &mut MetaM<'_>, c: Name, xs: LArray<lean_types::Option<Expr>>) -> R {
        super::mk_app_opt_m(m, &c, &vo(&xs))
    }
    #[lean_obj::lean_export("Lean.Meta.mkAppOptM'", boxed)]
    pub fn mk_app_opt_m_prime(
        m: &mut MetaM<'_>,
        f: Expr,
        xs: LArray<lean_types::Option<Expr>>,
    ) -> R {
        super::mk_app_opt_m_prime(m, f, &vo(&xs))
    }
    #[lean_obj::lean_export("Lean.Meta.mkEqNDRec", boxed)]
    pub fn mk_eq_nd_rec(m: &mut MetaM<'_>, motive: Expr, h1: Expr, h2: Expr) -> R {
        super::mk_eq_nd_rec(m, motive, h1, h2)
    }
    #[lean_obj::lean_export("Lean.Meta.mkEqRec", boxed)]
    pub fn mk_eq_rec(m: &mut MetaM<'_>, motive: Expr, h1: Expr, h2: Expr) -> R {
        super::mk_eq_rec(m, motive, h1, h2)
    }
    #[lean_obj::lean_export("Lean.Meta.mkEqMP", boxed)]
    pub fn mk_eq_mp(m: &mut MetaM<'_>, p: Expr, pr: Expr) -> R {
        super::mk_eq_mp(m, p, pr)
    }
    #[lean_obj::lean_export("Lean.Meta.mkEqMPR", boxed)]
    pub fn mk_eq_mpr(m: &mut MetaM<'_>, p: Expr, pr: Expr) -> R {
        super::mk_eq_mpr(m, p, pr)
    }
    #[lean_obj::lean_export("Lean.Meta.mkPure", boxed)]
    pub fn mk_pure(m: &mut MetaM<'_>, mo: Expr, e: Expr) -> R {
        super::mk_pure(m, mo, e)
    }
    #[lean_obj::lean_export("Lean.Meta.mkListLit", boxed)]
    pub fn mk_list_lit(m: &mut MetaM<'_>, t: Expr, xs: List<Expr>) -> R {
        super::mk_list_lit(m, t, &xs.iter().cloned().collect::<Vec<_>>())
    }
    #[lean_obj::lean_export("Lean.Meta.mkArrayLit", boxed)]
    pub fn mk_array_lit(m: &mut MetaM<'_>, t: Expr, xs: List<Expr>) -> R {
        super::mk_array_lit(m, t, &xs.iter().cloned().collect::<Vec<_>>())
    }
    #[lean_obj::lean_export("Lean.Meta.mkNone", boxed)]
    pub fn mk_none(m: &mut MetaM<'_>, t: Expr) -> R {
        super::mk_none(m, t)
    }
    #[lean_obj::lean_export("Lean.Meta.mkSome", boxed)]
    pub fn mk_some(m: &mut MetaM<'_>, t: Expr, x: Expr) -> R {
        super::mk_some(m, t, x)
    }
    #[lean_obj::lean_export("Lean.Meta.mkDecide", boxed)]
    pub fn mk_decide(m: &mut MetaM<'_>, p: Expr) -> R {
        super::mk_decide(m, p)
    }
    #[lean_obj::lean_export("Lean.Meta.mkDecideProof", boxed)]
    pub fn mk_decide_proof(m: &mut MetaM<'_>, p: Expr) -> R {
        super::mk_decide_proof(m, p)
    }
    #[lean_obj::lean_export("Lean.Meta.mkLt", boxed)]
    pub fn mk_lt(m: &mut MetaM<'_>, a: Expr, b: Expr) -> R {
        super::mk_lt(m, a, b)
    }
    #[lean_obj::lean_export("Lean.Meta.mkLe", boxed)]
    pub fn mk_le(m: &mut MetaM<'_>, a: Expr, b: Expr) -> R {
        super::mk_le(m, a, b)
    }
    #[lean_obj::lean_export("Lean.Meta.mkDefault", boxed)]
    pub fn mk_default(m: &mut MetaM<'_>, a: Expr) -> R {
        super::mk_default(m, a)
    }
    #[lean_obj::lean_export("Lean.Meta.mkOfNonempty", boxed)]
    pub fn mk_of_nonempty(m: &mut MetaM<'_>, a: Expr) -> R {
        super::mk_of_nonempty(m, a)
    }
    #[lean_obj::lean_export("Lean.Meta.mkFunExt", boxed)]
    pub fn mk_fun_ext(m: &mut MetaM<'_>, h: Expr) -> R {
        super::mk_fun_ext(m, h)
    }
    #[lean_obj::lean_export("Lean.Meta.mkPropExt", boxed)]
    pub fn mk_prop_ext(m: &mut MetaM<'_>, h: Expr) -> R {
        super::mk_prop_ext(m, h)
    }
    #[lean_obj::lean_export("Lean.Meta.mkLetCongr", boxed)]
    pub fn mk_let_congr(m: &mut MetaM<'_>, h1: Expr, h2: Expr) -> R {
        super::mk_let_congr(m, h1, h2)
    }
    #[lean_obj::lean_export("Lean.Meta.mkLetValCongr", boxed)]
    pub fn mk_let_val_congr(m: &mut MetaM<'_>, b: Expr, h: Expr) -> R {
        super::mk_let_val_congr(m, b, h)
    }
    #[lean_obj::lean_export("Lean.Meta.mkLetBodyCongr", boxed)]
    pub fn mk_let_body_congr(m: &mut MetaM<'_>, a: Expr, h: Expr) -> R {
        super::mk_let_body_congr(m, a, h)
    }
    #[lean_obj::lean_export("Lean.Meta.mkOfEqFalse", boxed)]
    pub fn mk_of_eq_false(m: &mut MetaM<'_>, h: Expr) -> R {
        super::mk_of_eq_false(m, h)
    }
    #[lean_obj::lean_export("Lean.Meta.mkOfEqTrue", boxed)]
    pub fn mk_of_eq_true(m: &mut MetaM<'_>, h: Expr) -> R {
        super::mk_of_eq_true(m, h)
    }
    #[lean_obj::lean_export("Lean.Meta.mkEqTrue", boxed)]
    pub fn mk_eq_true(m: &mut MetaM<'_>, h: Expr) -> R {
        super::mk_eq_true(m, h)
    }
    #[lean_obj::lean_export("Lean.Meta.mkEqFalse", boxed)]
    pub fn mk_eq_false(m: &mut MetaM<'_>, h: Expr) -> R {
        super::mk_eq_false(m, h)
    }
    #[lean_obj::lean_export("Lean.Meta.mkEqFalse'", boxed)]
    pub fn mk_eq_false_prime(m: &mut MetaM<'_>, h: Expr) -> R {
        super::mk_eq_false_prime(m, h)
    }
    #[lean_obj::lean_export("Lean.Meta.mkImpCongr", boxed)]
    pub fn mk_imp_congr(m: &mut MetaM<'_>, h1: Expr, h2: Expr) -> R {
        super::mk_imp_congr(m, h1, h2)
    }
    #[lean_obj::lean_export("Lean.Meta.mkImpCongrCtx", boxed)]
    pub fn mk_imp_congr_ctx(m: &mut MetaM<'_>, h1: Expr, h2: Expr) -> R {
        super::mk_imp_congr_ctx(m, h1, h2)
    }
    #[lean_obj::lean_export("Lean.Meta.mkImpDepCongrCtx", boxed)]
    pub fn mk_imp_dep_congr_ctx(m: &mut MetaM<'_>, h1: Expr, h2: Expr) -> R {
        super::mk_imp_dep_congr_ctx(m, h1, h2)
    }
    #[lean_obj::lean_export("Lean.Meta.mkForallCongr", boxed)]
    pub fn mk_forall_congr(m: &mut MetaM<'_>, h: Expr) -> R {
        super::mk_forall_congr(m, h)
    }
    #[lean_obj::lean_export("Lean.Meta.isMonad?", boxed)]
    pub fn is_monad_q(m: &mut MetaM<'_>, mo: Expr) -> MetaResult<lean_types::Option<Expr>> {
        Ok(lean_types::Option::from_option(super::is_monad_q(m, mo)?))
    }
    #[lean_obj::lean_export("Lean.Meta.mkNumeral", boxed)]
    pub fn mk_numeral(m: &mut MetaM<'_>, t: Expr, n: Nat) -> R {
        super::mk_numeral(m, t, n)
    }
    #[lean_obj::lean_export("Lean.Meta.mkAdd", boxed)]
    pub fn mk_add(m: &mut MetaM<'_>, a: Expr, b: Expr) -> R {
        super::mk_add(m, a, b)
    }
    #[lean_obj::lean_export("Lean.Meta.mkSub", boxed)]
    pub fn mk_sub(m: &mut MetaM<'_>, a: Expr, b: Expr) -> R {
        super::mk_sub(m, a, b)
    }
    #[lean_obj::lean_export("Lean.Meta.mkMul", boxed)]
    pub fn mk_mul(m: &mut MetaM<'_>, a: Expr, b: Expr) -> R {
        super::mk_mul(m, a, b)
    }
    #[lean_obj::lean_export("Lean.Meta.mkLE", boxed)]
    pub fn mk_le_rel(m: &mut MetaM<'_>, a: Expr, b: Expr) -> R {
        super::mk_le_rel(m, a, b)
    }
    #[lean_obj::lean_export("Lean.Meta.mkLT", boxed)]
    pub fn mk_lt_rel(m: &mut MetaM<'_>, a: Expr, b: Expr) -> R {
        super::mk_lt_rel(m, a, b)
    }
    #[lean_obj::lean_export("Lean.Meta.mkIffOfEq", boxed)]
    pub fn mk_iff_of_eq(m: &mut MetaM<'_>, h: Expr) -> R {
        super::mk_iff_of_eq(m, h)
    }
    #[lean_obj::lean_export("Lean.Meta.mkAndIntroN", boxed)]
    pub fn mk_and_intro_n(m: &mut MetaM<'_>, hs: List<Expr>) -> R {
        super::mk_and_intro_n(m, &hs.iter().cloned().collect::<Vec<_>>())
    }
    pub fn mk_expected_type_hint_core(e: Expr, t: Expr, u: Level) -> Expr {
        super::mk_expected_type_hint_core(e, t, u)
    }
    pub fn mk_expected_prop_hint(p: Expr, t: Expr) -> Expr {
        super::mk_expected_prop_hint(p, t)
    }
    pub fn mk_eq_trans_core(
        u: Level,
        a: Expr,
        x: Expr,
        y: Expr,
        z: Expr,
        h1: Expr,
        h2: Expr,
    ) -> Expr {
        super::mk_eq_trans_core(u, a, x, y, z, h1, h2)
    }
    pub fn mk_of_eq_false_core(p: Expr, h: Expr) -> Expr {
        super::mk_of_eq_false_core(p, h)
    }
    pub fn mk_of_eq_true_core(p: Expr, h: Expr) -> Expr {
        super::mk_of_eq_true_core(p, h)
    }
    pub fn mk_eq_true_core(p: Expr, h: Expr) -> Expr {
        super::mk_eq_true_core(p, h)
    }
}
