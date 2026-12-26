//! Lean v4.33.1's `src/Lean/Meta/AppBuilder.lean` (Copyright Microsoft Corporation, Apache 2.0) by its names, for Lean's
//! own code and the ports. They're `slean_meta_arena::app_builder`'s: what asks `Meta` for types and reductions alone takes its
//! steps on Lean's objects, the rest is one question to the engine each. What only a port needs is here: `mkProjection`, the
//! literals of lists, and terms that ask `Meta` nothing.

use crate::core::rt::message::{indent_expr, of_expr, of_list};
use crate::core::rt::views::*;
use crate::m;
use crate::meta::arena::{Before, ask_term as build, recheck_found};
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::form::MetaObjects;
use crate::meta::imports::{self as lean, MetaResult};
use lean_obj::{LArray, Nat};
use slean_leanobj::form::{Kept, Term};
use slean_meta_arena::Throw;
use slean_meta_arena::app_builder::{self as engine, Of};

names! {
    N_ID = "id";
    N_EQ_MPR = "Eq.mpr";
    N_EQ_REFL = "Eq.refl";

    N_LIST_NIL = "List.nil";
    N_LIST_CONS = "List.cons";
    N_LIST_TO_ARRAY = "List.toArray";
    N_OPTION_NONE = "Option.none";
    N_OPTION_SOME = "Option.some";
    N_LT_LT = "LT.lt";
    N_DEFAULT = "Inhabited.default";
    N_OF_NONEMPTY = "Classical.ofNonempty";
    N_FUNEXT = "funext";
    N_PROPEXT = "propext";
    N_EQ_FALSE = "eq_false";
    N_OF_EQ_FALSE = "of_eq_false";
    N_EQ_TRUE = "eq_true";
    N_OF_EQ_TRUE = "of_eq_true";
    N_EQ_FALSE_PRIME = "eq_false'";
    N_IMPLIES_CONGR = "implies_congr";
    N_MONAD = "Monad";
    N_LET_FUN = "letFun";
}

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

fn get_dec_level(m: &mut MetaM<'_>, ty: &Expr) -> MetaResult<Level> {
    crate::meta::dec_level::get_dec_level(m, ty)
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

/// `toMessageData (xs : Array Expr)`: a list `[a, b]`.
pub fn msg_exprs(es: &[Expr]) -> MessageData {
    let mut l = List::nil();
    for e in es.iter().rev() {
        l = List::cons(of_expr(e), l);
    }
    of_list(l)
}

/// `engine::f` of the terms `x…` and `more`, as one question to the engine.
macro_rules! ask {
    ($m:ident, $f:ident, [$($x:ident),+] $(, $more:expr)*) => {
        build($m, &[$(&$x),+], |chk, x| {
            let mut x = x.iter().copied();
            $(let $x = x.next().expect("a term for each");)+
            engine::$f(chk, $($x,)+ $($more),*)
        })
    };
}

/// The same on Lean's objects. Under `SLEAN_DEBUG=recheck` the engine is asked as well.
macro_rules! step {
    ($m:ident, $f:ident, [$($x:ident),+] $(, $more:expr)*) => {{
        let (before, mut kept) = (Before::of($m), Kept::default());
        let e = engine::$f(&mut MetaObjects::new(&mut kept, $m), $(Term(&$x),)+ $($more),*)?;
        if let Some(before) = before {
            let of = (stringify!($f), &[$(&$x),+][..]);
            recheck_found($m, of, e.0, before, |m| ask!(m, $f, [$($x),+] $(, $more)*));
        }
        Ok(e.0.clone())
    }};
}

/// `slean_meta_arena::app_builder`'s functions of the same names, each by `how`.
macro_rules! named {
    ($how:ident: $($(#[$doc:meta])* fn $f:ident($($x:ident),+);)+) => {$(
        $(#[$doc])*
        pub fn $f(m: &mut MetaM<'_>, $($x: Expr),+) -> MetaResult<Expr> {
            $how!(m, $f, [$($x),+])
        }
    )+};
}

named! { step:
    /// `mkId e`.
    #[lean_obj::lean_export("Lean.Meta.mkId", boxed)]
    fn mk_id(e);
    /// `mkExpectedTypeHint e ty`.
    #[lean_obj::lean_export("Lean.Meta.mkExpectedTypeHint", boxed)]
    fn mk_expected_type_hint(e, ty);
    /// `mkEq a b`.
    #[lean_obj::lean_export("Lean.Meta.mkEq", boxed)]
    fn mk_eq(a, b);
    /// `mkHEq a b`.
    #[lean_obj::lean_export("Lean.Meta.mkHEq", boxed)]
    fn mk_heq(a, b);
    /// `mkEqHEq a b`.
    #[lean_obj::lean_export("Lean.Meta.mkEqHEq", boxed)]
    fn mk_eq_heq(a, b);
    /// `mkEqRefl a`.
    #[lean_obj::lean_export("Lean.Meta.mkEqRefl", boxed)]
    fn mk_eq_refl(a);
    /// `mkHEqRefl a`.
    #[lean_obj::lean_export("Lean.Meta.mkHEqRefl", boxed)]
    fn mk_heq_refl(a);
    /// `mkAbsurd e hp hnp`.
    fn mk_absurd(e, hp, hnp);
    /// `mkFalseElim e h`.
    fn mk_false_elim(e, h);
    /// `mkEqSymm h`.
    #[lean_obj::lean_export("Lean.Meta.mkEqSymm", boxed)]
    fn mk_eq_symm(h);
    /// `mkEqTrans h₁ h₂`.
    #[lean_obj::lean_export("Lean.Meta.mkEqTrans", boxed)]
    fn mk_eq_trans(h1, h2);
    /// `mkHEqSymm h`.
    fn mk_heq_symm(h);
    /// `mkHEqTrans h₁ h₂`.
    fn mk_heq_trans(h1, h2);
    /// `mkHEqOfEq h`.
    fn mk_heq_of_eq(h);
    /// `mkCongrArg f h`.
    #[lean_obj::lean_export("Lean.Meta.mkCongrArg", boxed)]
    fn mk_congr_arg(f, h);
    /// `mkCongrFun h a`.
    #[lean_obj::lean_export("Lean.Meta.mkCongrFun", boxed)]
    fn mk_congr_fun(h, a);
    /// `mkCongr h₁ h₂`.
    #[lean_obj::lean_export("Lean.Meta.mkCongr", boxed)]
    fn mk_congr(h1, h2);
    /// `mkEqNDRec motive h₁ h₂`.
    #[lean_obj::lean_export("Lean.Meta.mkEqNDRec", boxed)]
    fn mk_eq_nd_rec(motive, h1, h2);
    /// `mkEqRec motive h₁ h₂`.
    #[lean_obj::lean_export("Lean.Meta.mkEqRec", boxed)]
    fn mk_eq_rec(motive, h1, h2);
    /// `mkEqTrue h`.
    fn mk_eq_true(h);
}

named! { ask:
    /// `mkEqMP h a` (`mkAppM` here).
    #[lean_obj::lean_export("Lean.Meta.mkEqMP", boxed)]
    fn mk_eq_mp(h, a);
    /// `mkNoConfusion target h`.
    #[lean_obj::lean_export("Lean.Meta.mkNoConfusion", boxed)]
    fn mk_no_confusion(target, h);
    /// `mkDecide p`.
    fn mk_decide(p);
    /// `mkDecideProof p`.
    #[lean_obj::lean_export("Lean.Meta.mkDecideProof", boxed)]
    fn mk_decide_proof(p);
    /// `mkOfEqFalse h`.
    fn mk_of_eq_false(h);
    /// `mkOfEqTrue h`.
    #[lean_obj::lean_export("Lean.Meta.mkOfEqTrue", boxed)]
    fn mk_of_eq_true(h);
    /// `mkEqFalse h`.
    fn mk_eq_false(h);
    /// `mkAdd a b`.
    #[lean_obj::lean_export("Lean.Meta.mkAdd", boxed)]
    fn mk_add(a, b);
    /// `mkSub a b`.
    #[lean_obj::lean_export("Lean.Meta.mkSub", boxed)]
    fn mk_sub(a, b);
    /// `mkMul a b`.
    #[lean_obj::lean_export("Lean.Meta.mkMul", boxed)]
    fn mk_mul(a, b);
    /// `mkLE a b`.
    fn mk_le_rel(a, b);
    /// `mkLT a b`.
    fn mk_lt_rel(a, b);
}

/// `mkEqOfHEq h check`.
pub fn mk_eq_of_heq(m: &mut MetaM<'_>, h: Expr, check: bool) -> MetaResult<Expr> {
    step!(m, mk_eq_of_heq, [h], check)
}

/// `mkNumeral ty n`.
#[lean_obj::lean_export("Lean.Meta.mkNumeral", boxed)]
pub fn mk_numeral(m: &mut MetaM<'_>, ty: Expr, n: Nat) -> MetaResult<Expr> {
    let n = crate::data::vocab::expr::mk_raw_nat_lit(n);
    build(m, &[&ty, &n], |chk, x| engine::mk_numeral(chk, x[0], x[1]))
}

/// `mkAndIntroN hs`.
pub fn mk_and_intro_n(m: &mut MetaM<'_>, hs: &[Expr]) -> MetaResult<Expr> {
    let hs: Vec<Term<'_>> = hs.iter().map(Term).collect();
    let e = &mut Kept::default();
    engine::mk_and_intro_n(&mut MetaObjects::new(e, m), &hs).map(|e| e.0.clone())
}

/// `mkAppM c xs`.
pub fn mk_app_m(m: &mut MetaM<'_>, c: &Name, xs: &[Expr]) -> MetaResult<Expr> {
    app_m(m, &mk_const(c, vec![]), true, xs)
}

/// `mkAppM' f xs`.
pub fn mk_app_m_prime(m: &mut MetaM<'_>, f: Expr, xs: &[Expr]) -> MetaResult<Expr> {
    app_m(m, &f, false, xs)
}

/// `mkAppOptM c xs`.
pub fn mk_app_opt_m(m: &mut MetaM<'_>, c: &Name, xs: &[Option<Expr>]) -> MetaResult<Expr> {
    app_opt_m(m, &mk_const(c, vec![]), true, xs)
}

/// `mkAppOptM' f xs`.
pub fn mk_app_opt_m_prime(m: &mut MetaM<'_>, f: Expr, xs: &[Option<Expr>]) -> MetaResult<Expr> {
    app_opt_m(m, &f, false, xs)
}

/// `f` applied to `xs`; `named`: the constant that `f` is, whatever its levels.
fn app_m(m: &mut MetaM<'_>, f: &Expr, named: bool, xs: &[Expr]) -> MetaResult<Expr> {
    let terms: Vec<&Expr> = std::iter::once(f).chain(xs).collect();
    build(m, &terms, |chk, x| {
        engine::mk_app_m_of(chk, Of::new(chk, x[0], named), &x[1..])
    })
}

/// [`app_m`], some of the arguments left open.
fn app_opt_m(m: &mut MetaM<'_>, f: &Expr, named: bool, xs: &[Option<Expr>]) -> MetaResult<Expr> {
    let terms: Vec<&Expr> = std::iter::once(f).chain(xs.iter().flatten()).collect();
    build(m, &terms, |chk, x| {
        let mut given = x[1..].iter().copied();
        let ids: Vec<_> = xs
            .iter()
            .map(|x| x.as_ref().and_then(|_| given.next()))
            .collect();
        engine::mk_app_opt_m_of(chk, Of::new(chk, x[0], named), &ids)
    })
}

/// `mkEqTrans? h₁? h₂?`.
pub fn mk_eq_trans_q(
    m: &mut MetaM<'_>,
    h1: Option<Expr>,
    h2: Option<Expr>,
) -> MetaResult<Option<Expr>> {
    match (h1, h2) {
        (None, h) | (h, None) => Ok(h),
        (Some(h1), Some(h2)) => mk_eq_trans(m, h1, h2).map(Some),
    }
}

/// `mkEqMPR h a`.
pub fn mk_eq_mpr(m: &mut MetaM<'_>, h: Expr, a: Expr) -> MetaResult<Expr> {
    mk_app_m(m, N_EQ_MPR.get(), &[h, a])
}

/// `mkLt a b`.
#[lean_obj::lean_export("Lean.Meta.mkLt", boxed)]
pub fn mk_lt(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<Expr> {
    mk_app_m(m, N_LT_LT.get(), &[a, b])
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
#[lean_obj::lean_export("Lean.Meta.mkPropExt", boxed)]
pub fn mk_prop_ext(m: &mut MetaM<'_>, h: Expr) -> MetaResult<Expr> {
    mk_app_m(m, N_PROPEXT.get(), &[h])
}

/// `mkEqFalse' h`.
pub fn mk_eq_false_prime(m: &mut MetaM<'_>, h: Expr) -> MetaResult<Expr> {
    mk_app_m(m, N_EQ_FALSE_PRIME.get(), &[h])
}

/// `mkImpCongr h₁ h₂`.
#[lean_obj::lean_export("Lean.Meta.mkImpCongr", boxed)]
pub fn mk_imp_congr(m: &mut MetaM<'_>, h1: Expr, h2: Expr) -> MetaResult<Expr> {
    mk_app_m(m, N_IMPLIES_CONGR.get(), &[h1, h2])
}

/// `mkExpectedPropHint proof p`.
#[lean_obj::lean_export("Lean.Meta.mkExpectedPropHint")]
pub fn mk_expected_prop_hint(proof: Expr, p: Expr) -> Expr {
    mk_app_n(mk_const(N_ID.get(), vec![Level::zero()]), &[p, proof])
}

/// `isRefl? e`.
#[lean_obj::lean_export("Lean.Meta.isRefl?", boxed)]
pub fn is_refl_q(e: &Expr) -> lean_types::Option<Expr> {
    let refl = is_app_of_arity(e, N_EQ_REFL.get(), 2);
    lean_types::Option::from_option(refl.then(|| crate::data::vocab::expr::app_arg_bang(e)))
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

/// `mkOfEqTrueCore p h`.
pub fn mk_of_eq_true_core(p: Expr, h: Expr) -> Expr {
    match match_app2(&h, N_EQ_TRUE.get()) {
        Some(h) => h,
        None => mk_app_n(mk_const(N_OF_EQ_TRUE.get(), vec![]), &[p, h]),
    }
}

/// `mkEqTrueCore p h`.
pub fn mk_eq_true_core(p: Expr, h: Expr) -> Expr {
    match match_app2(&h, N_OF_EQ_TRUE.get()) {
        Some(h) => h,
        None => mk_app_n(mk_const(N_EQ_TRUE.get(), vec![]), &[p, h]),
    }
}

/// `mkProjection s fieldName`: the projection function for the field, or a path through the
/// subobject fields (each attempt backtracked with `<|>`).
pub fn mk_projection(m: &mut MetaM<'_>, s: Expr, field_name: &Name) -> MetaResult<Expr> {
    let ty = m.infer_type(s.clone())?;
    let ty = m.whnf(ty)?;
    let no_structure = |m: &mut MetaM<'_>| {
        let ty = Some(("\nhas type", ty.clone()));
        let what = Throw::AppBuilder("mkProjection", ("structure expected", s.clone()), ty);
        crate::meta::arena::throw_meta(m, what)
    };
    let ExprView::Const { decl_name, us } = ty.get_app_fn().view() else {
        return no_structure(m);
    };
    let (struct_name, us) = (decl_name.clone(), us.clone());
    let env = m.env();
    if !crate::env::structure::is_structure(env.clone(), struct_name.clone()) {
        return no_structure(m);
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
    let msg = m!(
        "invalid field name '",
        name_str.as_str(),
        "' for",
        has_type_msg(&s, &ty)
    );
    lean::throw_error_meta(m, exception_msg("mkProjection", msg))
}

/// `hasTypeMsg e type`: `m!"{indentExpr e}\nhas type{indentExpr type}"`.
pub(crate) fn has_type_msg(e: &Expr, ty: &Expr) -> MessageData {
    m!(indent_expr(e), "\nhas type", indent_expr(ty))
}

/// What `throwAppBuilderException op msg` says.
pub(crate) fn exception_msg(op: &str, msg: MessageData) -> MessageData {
    m!("AppBuilder for `", op, "`, ", msg)
}

/// `mkLetFun x v e` (deprecated for `mkLetFVars`): `letFun v (fun x => e)`, where `x` is a free
/// variable or a metavariable that the function abstracts in `e`.
#[lean_obj::lean_export("Lean.Meta.mkLetFun", boxed)]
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
    let u1 = crate::meta::infer_type::get_level(m, &alpha)?;
    let u2 = crate::meta::infer_type::get_level(m, &ety)?;
    Ok(mk_app_n(
        mk_const(N_LET_FUN.get(), vec![u1, u2]),
        &[alpha, beta, v, f],
    ))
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

/// The compiled entries whose arguments the IR has otherwise, and the names that the ports call them by.
pub mod exports {
    use super::*;
    pub use super::{
        mk_absurd, mk_add, mk_congr, mk_congr_arg, mk_congr_fun, mk_decide, mk_decide_proof,
        mk_default, mk_eq, mk_eq_false, mk_eq_false_prime, mk_eq_heq, mk_eq_mp, mk_eq_mpr,
        mk_eq_nd_rec, mk_eq_of_heq, mk_eq_rec, mk_eq_refl, mk_eq_symm, mk_eq_trans, mk_eq_true,
        mk_expected_prop_hint, mk_expected_type_hint, mk_false_elim, mk_fun_ext, mk_heq,
        mk_heq_of_eq, mk_heq_refl, mk_heq_symm, mk_heq_trans, mk_id, mk_imp_congr, mk_lt,
        mk_lt_rel, mk_mul, mk_no_confusion, mk_none, mk_numeral, mk_of_eq_false, mk_of_eq_true,
        mk_of_nonempty, mk_prop_ext, mk_some, mk_sub,
    };
    pub use super::{
        mk_eq_true_core as mk_eq_true_core_e, mk_expected_prop_hint as mk_expected_prop_hint_e,
        mk_of_eq_false_core as mk_of_eq_false_core_e, mk_of_eq_true_core as mk_of_eq_true_core_e,
    };
    type R = MetaResult<Expr>;

    fn given(xs: &LArray<lean_types::Option<Expr>>) -> Vec<Option<Expr>> {
        xs.iter().map(|x| x.get().cloned()).collect()
    }

    #[lean_obj::lean_export("Lean.Meta.mkProjection", boxed)]
    pub fn mk_projection(m: &mut MetaM<'_>, s: Expr, field_name: Name) -> R {
        super::mk_projection(m, s, &field_name)
    }
    #[lean_obj::lean_export("Lean.Meta.mkAppM", boxed)]
    pub fn mk_app_m(m: &mut MetaM<'_>, c: Name, xs: LArray<Expr>) -> R {
        super::mk_app_m(m, &c, &xs.iter().cloned().collect::<Vec<_>>())
    }
    #[lean_obj::lean_export("Lean.Meta.mkAppM'", boxed)]
    pub fn mk_app_m_prime(m: &mut MetaM<'_>, f: Expr, xs: LArray<Expr>) -> R {
        super::mk_app_m_prime(m, f, &xs.iter().cloned().collect::<Vec<_>>())
    }
    #[lean_obj::lean_export("Lean.Meta.mkAppOptM", boxed)]
    pub fn mk_app_opt_m(m: &mut MetaM<'_>, c: Name, xs: LArray<lean_types::Option<Expr>>) -> R {
        super::mk_app_opt_m(m, &c, &given(&xs))
    }
    #[lean_obj::lean_export("Lean.Meta.mkAppOptM'", boxed)]
    pub fn mk_app_opt_m_prime(
        m: &mut MetaM<'_>,
        f: Expr,
        xs: LArray<lean_types::Option<Expr>>,
    ) -> R {
        super::mk_app_opt_m_prime(m, f, &given(&xs))
    }
    #[lean_obj::lean_export("Lean.Meta.mkListLit", boxed)]
    pub fn mk_list_lit(m: &mut MetaM<'_>, t: Expr, xs: List<Expr>) -> R {
        super::mk_list_lit(m, t, &xs.iter().cloned().collect::<Vec<_>>())
    }
    #[lean_obj::lean_export("Lean.Meta.mkArrayLit", boxed)]
    pub fn mk_array_lit(m: &mut MetaM<'_>, t: Expr, xs: List<Expr>) -> R {
        super::mk_array_lit(m, t, &xs.iter().cloned().collect::<Vec<_>>())
    }
    pub fn is_monad_q(m: &mut MetaM<'_>, mo: Expr) -> MetaResult<lean_types::Option<Expr>> {
        Ok(lean_types::Option::from_option(super::is_monad_q(m, mo)?))
    }
    pub fn mk_and_intro_n(m: &mut MetaM<'_>, hs: List<Expr>) -> R {
        super::mk_and_intro_n(m, &hs.iter().cloned().collect::<Vec<_>>())
    }
}
