//! Port of Lean v4.36.0's `src/Lean/Meta/ProdN.lean` and `src/Lean/Meta/PProdN.lean` (Copyright
//! Microsoft Corporation and Lean FRO, Apache 2.0) on SAFETY.md's safe API: building and taking
//! apart nested `Prod`/`PProd`/`And` tuples (structural and well-founded recursion pack their
//! functions and motives with them).

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use crate::meta::transform::Step;
use lean_obj::{LArray, Nat};

type R<T> = MetaResult<T>;

crate::static_name! {
    N_PROD = "Prod";
    N_PROD_MK = "Prod.mk";
    N_PROD_FST = "Prod.fst";
    N_PROD_SND = "Prod.snd";
    N_PUNIT = "PUnit";
    N_PUNIT_UNIT = "PUnit.unit";
    N_PPROD = "PProd";
    N_PPROD_MK = "PProd.mk";
    N_PPROD_FST = "PProd.fst";
    N_PPROD_SND = "PProd.snd";
    N_AND = "And";
    N_AND_INTRO = "And.intro";
    N_AND_LEFT = "And.left";
    N_AND_RIGHT = "And.right";
    N_TRUE = "True";
    N_TRUE_INTRO = "True.intro";
}

fn levels(us: &[Level]) -> List<Level> {
    us.iter()
        .rev()
        .fold(List::nil(), |l, u| List::cons(u.clone(), l))
}

fn konst(n: &Name, us: &[Level]) -> Expr {
    Expr::r#const(n.clone(), levels(us))
}

fn app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, a.clone()))
}

fn get_dec_level(m: &mut MetaM<'_>, ty: &Expr) -> R<Level> {
    crate::meta::dec_level::exports::get_dec_level(m, ty.clone())
}

/// `(mkLevelMax u u').normalize`.
fn max_norm(u: &Level, v: &Level) -> Level {
    crate::data::vocab::level::normalize(&Level::max(u.clone(), v.clone()))
}

/// `mkProdN ts u`.
pub fn mk_prod_n(m: &mut MetaM<'_>, ts: &[Expr], u: &Level) -> R<Expr> {
    let Some((last, rest)) = ts.split_last() else {
        return Ok(konst(N_PUNIT.get(), &[Level::succ(u.clone())]));
    };
    let mut tuple_ty = last.clone();
    let mut u = get_dec_level(m, &tuple_ty)?;
    for ty in rest.iter().rev() {
        let u2 = get_dec_level(m, ty)?;
        tuple_ty = app_n(
            konst(N_PROD.get(), &[u2.clone(), u.clone()]),
            &[ty.clone(), tuple_ty],
        );
        u = max_norm(&u, &u2);
    }
    Ok(tuple_ty)
}

/// `mkProdMkN es u`.
pub fn mk_prod_mk_n(m: &mut MetaM<'_>, es: &[Expr], u: &Level) -> R<(Expr, Expr)> {
    let Some((last, rest)) = es.split_last() else {
        let l = Level::succ(u.clone());
        return Ok((
            konst(N_PUNIT_UNIT.get(), &[l.clone()]),
            konst(N_PUNIT.get(), &[l]),
        ));
    };
    let mut tuple = last.clone();
    let mut tuple_ty = m.infer_type(tuple.clone())?;
    let mut u = get_dec_level(m, &tuple_ty)?;
    for e in rest.iter().rev() {
        let ty = m.infer_type(e.clone())?;
        let u2 = get_dec_level(m, &ty)?;
        tuple = app_n(
            konst(N_PROD_MK.get(), &[u2.clone(), u.clone()]),
            &[ty.clone(), tuple_ty.clone(), e.clone(), tuple],
        );
        tuple_ty = app_n(
            konst(N_PROD.get(), &[u2.clone(), u.clone()]),
            &[ty, tuple_ty],
        );
        u = max_norm(&u, &u2);
    }
    Ok((tuple, tuple_ty))
}

/// `getProdFields tuple tupleTy`.
pub fn get_prod_fields(
    m: &mut MetaM<'_>,
    tuple: &Expr,
    tuple_ty: &Expr,
) -> R<(Expr, Expr, Expr, Expr)> {
    let tuple_ty = crate::meta::offset::instantiate_mvars_if_mvar_app_ref(m, tuple_ty);
    // `let_expr c@Prod fstTy sndTy := tupleTy`.
    let (head, args) = crate::meta::expr_match::safe::spine(&tuple_ty);
    let Some(a) = crate::meta::expr_match::safe::app_of(&head, &args, N_PROD.get(), 2) else {
        let msg = m!(
            "Internal error: Expected Prod, got ",
            tuple.clone(),
            " of type ",
            tuple_ty.clone().into_owned()
        );
        return crate::meta::imports::throw_error_meta(m, msg);
    };
    let us: Vec<Level> = match head.view() {
        ExprView::Const { us, .. } => us.iter().cloned().collect(),
        _ => unreachable!("app_of matched a constant"),
    };
    let (fst_ty, snd_ty) = (a[0].clone(), a[1].clone());
    let fst = app_n(
        konst(N_PROD_FST.get(), &us),
        &[fst_ty.clone(), snd_ty.clone(), tuple.clone()],
    );
    let snd = app_n(
        konst(N_PROD_SND.get(), &us),
        &[fst_ty.clone(), snd_ty.clone(), tuple.clone()],
    );
    Ok((fst, fst_ty, snd, snd_ty))
}

/// `mkPProd e1 e2`.
pub fn mk_pprod(m: &mut MetaM<'_>, e1: &Expr, e2: &Expr) -> R<Expr> {
    let l1 = crate::meta::infer_type::get_level(m, e1)?;
    let l2 = crate::meta::infer_type::get_level(m, e2)?;
    if crate::data::vocab::level::is_always_zero(&l1)
        && crate::data::vocab::level::is_always_zero(&l2)
    {
        Ok(app_n(konst(N_AND.get(), &[]), &[e1.clone(), e2.clone()]))
    } else {
        Ok(app_n(
            konst(N_PPROD.get(), &[l1, l2]),
            &[e1.clone(), e2.clone()],
        ))
    }
}

/// `mkPProdMk e1 e2`.
pub fn mk_pprod_mk(m: &mut MetaM<'_>, e1: &Expr, e2: &Expr) -> R<Expr> {
    let t1 = m.infer_type(e1.clone())?;
    let t2 = m.infer_type(e2.clone())?;
    let l1 = crate::meta::infer_type::get_level(m, &t1)?;
    let l2 = crate::meta::infer_type::get_level(m, &t2)?;
    if crate::data::vocab::level::is_always_zero(&l1)
        && crate::data::vocab::level::is_always_zero(&l2)
    {
        Ok(app_n(
            konst(N_AND_INTRO.get(), &[]),
            &[t1, t2, e1.clone(), e2.clone()],
        ))
    } else {
        Ok(app_n(
            konst(N_PPROD_MK.get(), &[l1, l2]),
            &[t1, t2, e1.clone(), e2.clone()],
        ))
    }
}

fn is2(t: &Expr, n: &Name) -> bool {
    crate::meta::expr_match::safe::app_args(t, n, 2).is_some()
}

/// `panic! msg` at `decl` (Lean/Meta/PProdN.lean `line`:`col`) in a pure function: Lean's
/// message on stderr, then `default`.
fn panic_at<T: lean_obj::Value>(default: T, decl: &str, line: usize, col: usize, msg: &str) -> T {
    let text = format!("PANIC at {decl} Lean.Meta.PProdN:{line}:{col}: {msg}");
    lean_types::externs::init::prelude::panic_core(
        &lean_types::init::prelude::Inhabited::mk(default),
        lean_obj::LString::new(&text),
    )
}

fn default_expr() -> Expr {
    use lean_types::init::prelude::InhabitedApi as _;
    crate::lean_globals::lean::expr::INST_INHABITED_EXPR
        .get()
        .default()
        .clone()
}

/// `toString e` (`Expr.dbgToString`).
fn dbg(e: &Expr) -> String {
    slean_leanobj::print::dbg_to_string(e).as_str().to_string()
}

/// `mkPProdFst t e`.
pub fn mk_pprod_fst(t: &Expr, e: &Expr) -> Expr {
    if is2(t, N_PPROD.get()) {
        Expr::proj(N_PPROD.get().clone(), Nat::small(0), e.clone())
    } else if is2(t, N_AND.get()) {
        Expr::proj(N_AND.get().clone(), Nat::small(0), e.clone())
    } else {
        let msg = format!("mkPProdFst: cannot handle {}\nof type {}", dbg(e), dbg(t));
        panic_at(default_expr(), "Lean.Meta.mkPProdFst", 60, 9, &msg)
    }
}

/// `mkPProdFstM e`.
pub fn mk_pprod_fst_m(m: &mut MetaM<'_>, e: &Expr) -> R<Expr> {
    let t = m.infer_type(e.clone())?;
    let t = m.whnf(t)?;
    Ok(mk_pprod_fst(&t, e))
}

/// `mkTypeSnd t`.
fn mk_type_snd(t: &Expr) -> Expr {
    if let Some(a) = crate::meta::expr_match::safe::app_args(t, N_PPROD.get(), 2) {
        return a[1].clone();
    }
    if let Some(a) = crate::meta::expr_match::safe::app_args(t, N_AND.get(), 2) {
        return a[1].clone();
    }
    let msg = format!("mkTypeSnd: cannot handle type {}", dbg(t));
    panic_at(default_expr(), "Lean.Meta.mkTypeSnd", 70, 9, &msg)
}

/// `mkPProdSnd t e`.
pub fn mk_pprod_snd(t: &Expr, e: &Expr) -> Expr {
    if is2(t, N_PPROD.get()) {
        Expr::proj(N_PPROD.get().clone(), Nat::small(1), e.clone())
    } else if is2(t, N_AND.get()) {
        Expr::proj(N_AND.get().clone(), Nat::small(1), e.clone())
    } else {
        let msg = format!("mkPProdSnd: cannot handle {}\nof type {}", dbg(e), dbg(t));
        panic_at(default_expr(), "Lean.Meta.mkPProdSnd", 77, 9, &msg)
    }
}

/// `mkPProdSndM e`.
pub fn mk_pprod_snd_m(m: &mut MetaM<'_>, e: &Expr) -> R<Expr> {
    let t = m.infer_type(e.clone())?;
    let t = m.whnf(t)?;
    Ok(mk_pprod_snd(&t, e))
}

/// `PProdN.genMk mk xs` (`xs.pop.foldrM mk xs.back!`).
pub fn gen_mk(
    m: &mut MetaM<'_>,
    mk: fn(&mut MetaM<'_>, &Expr, &Expr) -> R<Expr>,
    xs: &[Expr],
) -> R<Expr> {
    let (last, rest) = xs.split_last().expect("PProdN.genMk: an empty array");
    let mut acc = last.clone();
    for x in rest.iter().rev() {
        acc = mk(m, x, &acc)?;
    }
    Ok(acc)
}

/// `PProdN.genMk mk xs` for any `α` and a Lean `mk : α → α → MetaM α`: `assert! !xs.isEmpty`
/// (Lean's message, then the default exception), then `xs.pop.foldrM mk xs.back!`.
pub fn gen_mk_closure(
    m: &mut MetaM<'_>,
    mk: lean_obj::Obj,
    xs: &LArray<lean_obj::Obj>,
) -> R<lean_obj::Obj> {
    use lean_types::init::prelude::InhabitedApi as _;
    let n = xs.len();
    if n == 0 {
        let _: Nat = panic_at(
            Nat::small(0),
            "Lean.Meta.PProdN.genMk",
            90,
            2,
            "assertion violation: !xs.isEmpty\n  ",
        );
        return Err(
            crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
                .get()
                .default()
                .clone(),
        );
    }
    let f = lean_obj::closure::Closure::from_obj(mk);
    let mut acc = xs
        .get(n - 1)
        .cloned()
        .unwrap_or_else(|| lean_obj::Obj::boxed(0));
    for i in (0..n - 1).rev() {
        let x = xs
            .get(i)
            .cloned()
            .unwrap_or_else(|| lean_obj::Obj::boxed(0));
        acc = f
            .call(m, vec![x, acc])
            .map_err(lean_types::lean::exception::Exception::from_obj)?;
    }
    Ok(acc)
}

/// `PProdN.pack lvl xs`.
pub fn pack(m: &mut MetaM<'_>, lvl: &Level, xs: &[Expr]) -> R<Expr> {
    if xs.is_empty() {
        return Ok(if crate::data::vocab::level::is_always_zero(lvl) {
            konst(N_TRUE.get(), &[])
        } else {
            konst(N_PUNIT.get(), &[lvl.clone()])
        });
    }
    gen_mk(m, mk_pprod, xs)
}

/// `PProdN.unpack e n`.
pub fn unpack(e: &Expr, n: usize) -> Vec<Expr> {
    if let ExprView::Const { decl_name, .. } = e.view() {
        if decl_name == N_TRUE.get() || decl_name == N_PUNIT.get() {
            return Vec::new();
        }
    }
    let mut acc = Vec::new();
    let mut e = e.clone();
    let mut remaining = n;
    loop {
        if remaining == 0 {
            return acc;
        }
        // `let .app (.app (.const ``PProd _) a) b := e | return acc.push e`.
        let next = match e.view() {
            ExprView::App { r#fn, arg: b } => match r#fn.view() {
                ExprView::App { r#fn: h, arg: a } => match h.view() {
                    ExprView::Const { decl_name, .. } if decl_name == N_PPROD.get() => {
                        Some((a.clone(), b.clone()))
                    }
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        };
        match next {
            Some((a, b)) => {
                acc.push(a);
                e = b;
                remaining -= 1;
            }
            None => {
                acc.push(e);
                return acc;
            }
        }
    }
}

/// `PProdN.mk lvl xs`.
pub fn mk(m: &mut MetaM<'_>, lvl: &Level, xs: &[Expr]) -> R<Expr> {
    if xs.is_empty() {
        return Ok(if crate::data::vocab::level::is_always_zero(lvl) {
            konst(N_TRUE_INTRO.get(), &[])
        } else {
            konst(N_PUNIT_UNIT.get(), &[lvl.clone()])
        });
    }
    gen_mk(m, mk_pprod_mk, xs)
}

/// `PProdN.proj n i t e`.
pub fn proj(n: usize, i: usize, t: &Expr, e: &Expr) -> Expr {
    if i >= n {
        // A plain string literal in Lean: `{i}` and `{n}` are not interpolated.
        return panic_at(
            default_expr(),
            "Lean.Meta.PProdN.proj",
            124,
            18,
            "PProdN.proj: {i} not less than {n}",
        );
    }
    let mut t = t.clone();
    let mut value = e.clone();
    for _ in 0..i {
        value = mk_pprod_snd(&t, &value);
        t = mk_type_snd(&t);
    }
    if i + 1 < n {
        mk_pprod_fst(&t, &value)
    } else {
        value
    }
}

/// `PProdN.projs n t e`.
pub fn projs(n: usize, t: &Expr, e: &Expr) -> Vec<Expr> {
    (0..n).map(|i| proj(n, i, t, e)).collect()
}

/// `PProdN.projM n i e`.
pub fn proj_m(m: &mut MetaM<'_>, n: usize, i: usize, e: &Expr) -> R<Expr> {
    let mut value = e.clone();
    for _ in 0..i {
        value = mk_pprod_snd_m(m, &value)?;
    }
    if i + 1 < n {
        mk_pprod_fst_m(m, &value)
    } else {
        Ok(value)
    }
}

fn beta_all(es: &[Expr], xs: &[Expr]) -> Vec<Expr> {
    let xs = LArray::from_vec(xs.to_vec());
    es.iter()
        .map(|e| crate::data::vocab::expr2::beta(e.clone(), xs.clone()))
        .collect()
}

fn lambda_fvars(m: &mut MetaM<'_>, xs: &[Expr], b: Expr) -> R<Expr> {
    if xs.is_empty() {
        return Ok(b);
    }
    crate::meta::imports::mk_lambda_fvars(
        m,
        &LArray::from_vec(xs.to_vec()),
        b,
        false,
        true,
        false,
        true,
        BinderInfo::Implicit,
    )
}

/// `PProdN.packLambdas type es`.
pub fn pack_lambdas(m: &mut MetaM<'_>, ty: &Expr, es: &[Expr]) -> R<Expr> {
    if es.len() == 1 {
        return Ok(es[0].clone());
    }
    m.forall_telescope(ty.clone(), false, |m, xs, sort| {
        let lvl = match sort.view() {
            ExprView::Sort { u } => u.clone(),
            _ => panic_at(
                Level::zero(),
                "Lean.Meta.PProdN.packLambdas",
                175,
                4,
                "assertion violation: sort.isSort\n    ",
            ),
        };
        let es2 = beta_all(es, xs);
        let packed = pack(m, &lvl, &es2)?;
        lambda_fvars(m, xs, packed)
    })
}

/// `PProdN.mkLambdas type es`.
pub fn mk_lambdas(m: &mut MetaM<'_>, ty: &Expr, es: &[Expr]) -> R<Expr> {
    if es.len() == 1 {
        return Ok(es[0].clone());
    }
    m.forall_telescope(ty.clone(), false, |m, xs, body| {
        let lvl = crate::meta::infer_type::get_level(m, &body)?;
        let es2 = beta_all(es, xs);
        let packed = mk(m, &lvl, &es2)?;
        lambda_fvars(m, xs, packed)
    })
}

/// `PProdN.stripProjs e`.
pub fn strip_projs(e: &Expr) -> Expr {
    let mut e = e.clone();
    loop {
        let next = match e.view() {
            ExprView::Proj {
                type_name,
                r#struct,
                ..
            } if type_name == N_PPROD.get() || type_name == N_AND.get() => r#struct.clone(),
            _ => return e,
        };
        e = next;
    }
}

/// `PProdN.reduceProjs.reduce e i`.
fn reduce_proj(e: &Expr, i: usize) -> Step {
    if crate::data::vocab::expr::is_app_of_arity(e, N_PPROD_MK.get(), Nat::small(4))
        || crate::data::vocab::expr::is_app_of_arity(e, N_AND_INTRO.get(), Nat::small(2))
    {
        let args = e.get_app_args();
        let n = args.len();
        return if i == 0 {
            Step::Continue(Some(args[n - 2].clone()))
        } else {
            Step::Continue(Some(args[n - 1].clone()))
        };
    }
    Step::Continue(None)
}

/// `PProdN.reduceProjs e`.
pub fn reduce_projs(m: &mut MetaM<'_>, e: &Expr) -> R<Expr> {
    let mut pre = |_: &mut crate::core::rt::core_m::CoreM<'_>, _: &Expr| Ok(Step::Continue(None));
    let mut post = |_: &mut crate::core::rt::core_m::CoreM<'_>, e: &Expr| {
        use crate::meta::expr_match::safe::app_args;
        // A term-level `match_expr` (no instantiation).
        for (n, i) in [
            (N_PPROD_FST.get(), 0),
            (N_AND_LEFT.get(), 0),
            (N_PPROD_SND.get(), 1),
            (N_AND_RIGHT.get(), 1),
        ] {
            if let Some(a) = app_args(e, n, 3) {
                return Ok(reduce_proj(&a[2], i));
            }
        }
        if let ExprView::Proj { idx, r#struct, .. } = e.view() {
            return Ok(reduce_proj(
                r#struct,
                idx.to_u64().unwrap_or(u64::MAX) as usize,
            ));
        }
        Ok(Step::Continue(None))
    };
    crate::meta::transform::core_transform(m.core_mut(), e, &mut pre, &mut post)
}

/// The compiled entries.
pub mod exports {

    /// `PProdN.unpack.go e remaining acc` (PProdN.lean:110): while `remaining` is not 0 and `e` is
    /// `PProd a b`, `a` pushed and `b` continued; a last non-`PProd` `e` is pushed too.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.PProdN.0.Lean.Meta.PProdN.unpack.go",
        boxed,
        red_arg(x0, x1, x2, void),
        red_arg_boxed
    )]
    pub fn unpack_go(
        _m: &mut crate::meta::basic::MetaM<'_>,
        e: Expr,
        remaining: lean_obj::Nat,
        acc: lean_obj::LArray<Expr>,
    ) -> crate::meta::imports::MetaResult<lean_obj::LArray<Expr>> {
        let (mut e, mut remaining, mut acc) = (e, remaining, acc);
        loop {
            if remaining == lean_obj::Nat::small(0) {
                return Ok(acc);
            }
            let next = match e.view() {
                ExprView::App { r#fn, arg: b } => match r#fn.view() {
                    ExprView::App { r#fn: h, arg: a } => match h.view() {
                        ExprView::Const { decl_name, .. } if decl_name == N_PPROD.get() => {
                            Some((a.clone(), b.clone()))
                        }
                        _ => None,
                    },
                    _ => None,
                },
                _ => None,
            };
            match next {
                Some((a, b)) => {
                    acc = acc.push(a);
                    e = b;
                    remaining = remaining.sub(&lean_obj::Nat::small(1));
                }
                None => return Ok(acc.push(e)),
            }
        }
    }

    /// `PProdN.genMk mk xs` (`[Inhabited α]` unused but by the assertion's default).
    #[lean_obj::lean_export("Lean.Meta.PProdN.genMk", erased = [0], boxed, red_arg(x1 borrowed, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn gen_mk(
        m: &mut MetaM<'_>,
        _inst: &lean_types::init::prelude::Inhabited<lean_obj::Obj>,
        mk: lean_obj::Obj,
        xs: LArray<lean_obj::Obj>,
    ) -> R<lean_obj::Obj> {
        super::gen_mk_closure(m, mk, &xs)
    }
    use super::*;
    use lean_types::Prod;

    fn v(a: &LArray<Expr>) -> Vec<Expr> {
        a.iter().cloned().collect()
    }
    fn n(x: &Nat) -> usize {
        x.to_u64().unwrap_or(u64::MAX) as usize
    }

    #[lean_obj::lean_export("Lean.Meta.mkProdN", boxed)]
    pub fn mk_prod_n(m: &mut MetaM<'_>, ts: LArray<Expr>, u: Level) -> R<Expr> {
        super::mk_prod_n(m, &v(&ts), &u)
    }
    #[lean_obj::lean_export("Lean.Meta.mkProdMkN", boxed)]
    pub fn mk_prod_mk_n(m: &mut MetaM<'_>, es: LArray<Expr>, u: Level) -> R<Prod<Expr, Expr>> {
        let (a, b) = super::mk_prod_mk_n(m, &v(&es), &u)?;
        Ok(Prod::new(a, b))
    }
    #[lean_obj::lean_export("Lean.Meta.getProdFields", boxed)]
    pub fn get_prod_fields(
        m: &mut MetaM<'_>,
        tuple: Expr,
        tuple_ty: Expr,
    ) -> R<Prod<Expr, Prod<Expr, Prod<Expr, Expr>>>> {
        let (a, b, c, d) = super::get_prod_fields(m, &tuple, &tuple_ty)?;
        Ok(Prod::new(a, Prod::new(b, Prod::new(c, d))))
    }
    #[lean_obj::lean_export("Lean.Meta.mkPProd", boxed)]
    pub fn mk_pprod(m: &mut MetaM<'_>, e1: Expr, e2: Expr) -> R<Expr> {
        super::mk_pprod(m, &e1, &e2)
    }
    #[lean_obj::lean_export("Lean.Meta.mkPProdMk", boxed)]
    pub fn mk_pprod_mk(m: &mut MetaM<'_>, e1: Expr, e2: Expr) -> R<Expr> {
        super::mk_pprod_mk(m, &e1, &e2)
    }
    /// `t` is borrowed in v4.37's compiled signature (as in `mkPProdSnd`) and owned before.
    #[lean_obj::lean_export("Lean.Meta.mkPProdFst", types(x0 = "lean_types::lean::expr::Expr"))]
    pub fn mk_pprod_fst(t: impl std::borrow::Borrow<Expr>, e: Expr) -> Expr {
        super::mk_pprod_fst(t.borrow(), &e)
    }
    #[lean_obj::lean_export("Lean.Meta.mkPProdFstM", boxed)]
    pub fn mk_pprod_fst_m(m: &mut MetaM<'_>, e: Expr) -> R<Expr> {
        super::mk_pprod_fst_m(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.mkPProdSnd", types(x0 = "lean_types::lean::expr::Expr"))]
    pub fn mk_pprod_snd(t: impl std::borrow::Borrow<Expr>, e: Expr) -> Expr {
        super::mk_pprod_snd(t.borrow(), &e)
    }
    #[lean_obj::lean_export("Lean.Meta.mkPProdSndM", boxed)]
    pub fn mk_pprod_snd_m(m: &mut MetaM<'_>, e: Expr) -> R<Expr> {
        super::mk_pprod_snd_m(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.PProdN.pack", boxed)]
    pub fn pack(m: &mut MetaM<'_>, lvl: Level, xs: LArray<Expr>) -> R<Expr> {
        super::pack(m, &lvl, &v(&xs))
    }
    #[lean_obj::lean_export("Lean.Meta.PProdN.unpack", boxed, red_arg(x0, x1, void), red_arg_boxed)]
    pub fn unpack(m: &mut MetaM<'_>, e: Expr, k: Nat) -> R<LArray<Expr>> {
        let _ = m;
        Ok(LArray::from_vec(super::unpack(&e, n(&k))))
    }
    #[lean_obj::lean_export("Lean.Meta.PProdN.mk", boxed)]
    pub fn mk(m: &mut MetaM<'_>, lvl: Level, xs: LArray<Expr>) -> R<Expr> {
        super::mk(m, &lvl, &v(&xs))
    }
    #[lean_obj::lean_export("Lean.Meta.PProdN.proj", boxed)]
    pub fn proj(k: &Nat, i: &Nat, t: Expr, e: Expr) -> Expr {
        super::proj(n(k), n(i), &t, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.PProdN.projs")]
    pub fn projs(k: Nat, t: Expr, e: Expr) -> LArray<Expr> {
        LArray::from_vec(super::projs(n(&k), &t, &e))
    }
    #[lean_obj::lean_export("Lean.Meta.PProdN.projM", boxed)]
    pub fn proj_m(m: &mut MetaM<'_>, k: &Nat, i: &Nat, e: Expr) -> R<Expr> {
        super::proj_m(m, n(k), n(i), &e)
    }
    #[lean_obj::lean_export("Lean.Meta.PProdN.packLambdas", boxed)]
    pub fn pack_lambdas(m: &mut MetaM<'_>, ty: Expr, es: LArray<Expr>) -> R<Expr> {
        super::pack_lambdas(m, &ty, &v(&es))
    }
    #[lean_obj::lean_export("Lean.Meta.PProdN.mkLambdas", boxed)]
    pub fn mk_lambdas(m: &mut MetaM<'_>, ty: Expr, es: LArray<Expr>) -> R<Expr> {
        super::mk_lambdas(m, &ty, &v(&es))
    }
    #[lean_obj::lean_export("Lean.Meta.PProdN.stripProjs", boxed)]
    pub fn strip_projs(e: &Expr) -> Expr {
        super::strip_projs(e)
    }
    #[lean_obj::lean_export("Lean.Meta.PProdN.reduceProjs", boxed)]
    pub fn reduce_projs(m: &mut MetaM<'_>, e: Expr) -> R<Expr> {
        super::reduce_projs(m, &e)
    }
}
