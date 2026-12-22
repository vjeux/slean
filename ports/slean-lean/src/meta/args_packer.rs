//! Port of Lean v4.37.0's `src/Lean/Meta/ArgsPacker.lean` (Copyright Lean FRO, Apache 2.0) on
//! SAFETY.md's safe API: packing the arguments of (mutually) recursive functions into one
//! `PSigma` of `PSum`s for well-founded recursion, and unpacking, currying and uncurrying them.
//! `ArgsPacker` is a trivial structure, so its value is `varNamess` itself. `curryParam` and
//! `withCurriedDecl` (continuation-passing, generic in their result) stay compiled.

#![forbid(unsafe_code)]

use crate::core::rt::message::MessageData;
use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::{LArray, Nat};

type R<T> = MetaResult<T>;

crate::static_name! {
    N_UNIT = "Unit";
    N_UNIT_UNIT = "Unit.unit";
    N_PSIGMA = "PSigma";
    N_PSIGMA_MK = "PSigma.mk";
    N_PSIGMA_CASES_ON = "PSigma.casesOn";
    N_PSUM = "PSum";
    N_PSUM_INL = "PSum.inl";
    N_PSUM_INR = "PSum.inr";
    N_PSUM_CASES_ON = "PSum.casesOn";
    N_X = "x";
    N__X = "_x";
}

fn konst(n: &Name, us: List<Level>) -> Expr {
    Expr::r#const(n.clone(), us)
}

fn app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, a.clone()))
}

fn const_levels(e: &Expr) -> List<Level> {
    match e.view() {
        ExprView::Const { us, .. } => us.clone(),
        _ => List::nil(),
    }
}

/// `(default : Expr)`.
fn default_expr() -> Expr {
    use lean_types::init::prelude::InhabitedApi as _;
    crate::lean_globals::lean::expr::INST_INHABITED_EXPR
        .get()
        .default()
        .clone()
}

fn binding_body(e: &Expr) -> Expr {
    match e.view() {
        ExprView::ForallE { body, .. } | ExprView::Lam { body, .. } => body.clone(),
        _ => default_expr(),
    }
}

fn binding_domain(e: &Expr) -> Expr {
    match e.view() {
        ExprView::ForallE { binder_type, .. } | ExprView::Lam { binder_type, .. } => {
            binder_type.clone()
        }
        _ => default_expr(),
    }
}

fn binding_name(e: &Expr) -> Name {
    match e.view() {
        ExprView::ForallE { binder_name, .. } | ExprView::Lam { binder_name, .. } => {
            binder_name.clone()
        }
        _ => Name::anonymous(),
    }
}

fn instantiate1(body: &Expr, x: &Expr) -> Expr {
    slean_leanobj::instantiate::instantiate1(body, x)
}

fn beta(f: &Expr, args: &[Expr]) -> Expr {
    crate::data::vocab::expr2::beta(f.clone(), LArray::from_vec(args.to_vec()))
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

fn forall_fvars(m: &mut MetaM<'_>, xs: &[Expr], b: Expr) -> R<Expr> {
    if xs.is_empty() {
        return Ok(b);
    }
    crate::meta::imports::mk_forall_fvars(
        m,
        &LArray::from_vec(xs.to_vec()),
        b,
        false,
        true,
        true,
        BinderInfo::Implicit,
    )
}

fn with_local_decl_d<T>(
    m: &mut MetaM<'_>,
    n: Name,
    ty: Expr,
    k: impl FnOnce(&mut MetaM<'_>, Expr) -> R<T>,
) -> R<T> {
    m.with_local_decl(n, BinderInfo::Default, ty, k)
}

fn forall_bounded_telescope<T>(
    m: &mut MetaM<'_>,
    ty: Expr,
    max: Option<usize>,
    k: impl FnOnce(&mut MetaM<'_>, &[Expr], Expr) -> R<T>,
) -> R<T> {
    m.forall_telescope_reducing_aux(ty, max, false, false, k)
}

fn instantiate_forall(m: &mut MetaM<'_>, ty: Expr, ps: &[Expr]) -> R<Expr> {
    crate::meta::basic_misc::exports::instantiate_forall(m, ty, &LArray::from_vec(ps.to_vec()))
}

fn whnf_d(m: &mut MetaM<'_>, e: Expr) -> R<Expr> {
    crate::meta::imports::whnf_d(m, e)
}

fn whnf_forall(m: &mut MetaM<'_>, e: Expr) -> R<Expr> {
    let e2 = m.whnf(e.clone())?;
    Ok(if e2.is_forall() { e2 } else { e })
}

fn mk_fresh_user_name(m: &mut MetaM<'_>, n: &Name) -> R<Name> {
    crate::env::core_m_ops::mk_fresh_user_name(m.core_mut(), n.clone())
}

fn mk_arrow(m: &mut MetaM<'_>, d: Expr, b: Expr) -> R<Expr> {
    crate::env::core_m_ops::mk_arrow(m.core_mut(), d, b)
}

fn throw<T>(m: &mut MetaM<'_>, msg: MessageData) -> R<T> {
    crate::meta::imports::throw_error_meta(m, msg)
}

/// `panic! msg` in a pure function: Lean's message, then `default`.
fn panic_expr(decl: &str, line: usize, col: usize, msg: &str) -> Expr {
    let text = format!("PANIC at {decl} Lean.Meta.ArgsPacker:{line}:{col}: {msg}");
    let d = default_expr();
    lean_types::externs::init::prelude::panic_core(
        &lean_types::init::prelude::Inhabited::mk(d),
        lean_obj::LString::new(&text),
    )
}

fn is_arrow(e: &Expr) -> bool {
    matches!(e.view(), ExprView::ForallE { body, .. } if !slean_leanobj::loose_bvars::has_loose_bvar_at(body, &Nat::small(0)))
}

/// `ArgsPacker.Unary`.
pub mod unary {
    use super::*;

    /// `Unary.packType xs`.
    pub fn pack_type(m: &mut MetaM<'_>, xs: &[Expr]) -> R<Expr> {
        let Some((last, rest)) = xs.split_last() else {
            return Ok(konst(N_UNIT.get(), List::nil()));
        };
        let mut d = m.infer_type(last.clone())?;
        for x in rest.iter().rev() {
            let xt = m.infer_type(x.clone())?;
            let f = lambda_fvars(m, std::slice::from_ref(x), d)?;
            d = crate::meta::app_builder::mk_app_opt_m(m, N_PSIGMA.get(), &[Some(xt), Some(f)])?;
        }
        Ok(d)
    }

    /// `Unary.pack type args`.
    pub fn pack(ty: &Expr, args: &[Expr]) -> Expr {
        if args.is_empty() {
            return konst(N_UNIT_UNIT.get(), List::nil());
        }
        fn go(i: usize, ty: &Expr, args: &[Expr]) -> Expr {
            if i < args.len() - 1 {
                let arg = &args[i];
                if !crate::data::vocab::expr::is_app_of_arity(ty, N_PSIGMA.get(), Nat::small(2)) {
                    return panic_expr(
                        "Lean.Meta.ArgsPacker.Unary.pack.go",
                        86,
                        6,
                        "assertion violation: type.isAppOfArity ``PSigma 2\n      ",
                    );
                }
                let us = const_levels(ty.get_app_fn());
                let targs = ty.get_app_args();
                let (alpha, b) = (&targs[0], &targs[1]);
                let ty2 = instantiate1(&binding_body(b), arg);
                let rest = go(i + 1, &ty2, args);
                app_n(
                    konst(N_PSIGMA_MK.get(), us),
                    &[alpha.clone(), b.clone(), arg.clone(), rest],
                )
            } else {
                args[i].clone()
            }
        }
        go(0, ty, args)
    }

    /// `Unary.unpack arity e`.
    pub fn unpack(arity: usize, e: &Expr) -> Option<Vec<Expr>> {
        if arity == 0 {
            return Some(Vec::new());
        }
        let mut e = e.clone();
        let mut args = Vec::new();
        while args.len() + 1 < arity {
            if crate::data::vocab::expr::is_app_of_arity(&e, N_PSIGMA_MK.get(), Nat::small(4)) {
                let a = e.get_app_args();
                args.push(a[2].clone());
                e = a[3].clone();
            } else {
                return None;
            }
        }
        args.push(e);
        Some(args)
    }

    /// `mkTupleElems t arity`.
    fn mk_tuple_elems(t: &Expr, arity: usize) -> Vec<Expr> {
        if arity == 0 {
            return Vec::new();
        }
        let mut result = Vec::new();
        let mut t = t.clone();
        for _ in 0..arity - 1 {
            result.push(Expr::proj(N_PSIGMA.get().clone(), Nat::small(0), t.clone()));
            t = Expr::proj(N_PSIGMA.get().clone(), Nat::small(1), t);
        }
        result.push(t);
        result
    }

    /// `Unary.uncurryType varNames type`.
    pub fn uncurry_type(m: &mut MetaM<'_>, var_names: &[Name], ty: &Expr) -> R<Expr> {
        if var_names.is_empty() {
            return mk_arrow(m, konst(N_UNIT.get(), List::nil()), ty.clone());
        }
        forall_bounded_telescope(m, ty.clone(), Some(var_names.len()), |m, xs, _| {
            let d = pack_type(m, xs)?;
            let name = if xs.len() == 1 {
                var_names[0].clone()
            } else {
                N__X.get().clone()
            };
            let n = xs.len();
            with_local_decl_d(m, name, d, |m, tuple| {
                let elems = mk_tuple_elems(&tuple, n);
                let codomain = instantiate_forall(m, ty.clone(), &elems)?;
                forall_fvars(m, &[tuple], codomain)
            })
        })
    }

    /// `casesOn varNames e u codomain alt`.
    fn cases_on(
        m: &mut MetaM<'_>,
        var_names: &[Name],
        e: &Expr,
        u: &Level,
        codomain: &Expr,
        alt: &Expr,
    ) -> R<Expr> {
        match var_names {
            [] => Ok(alt.clone()),
            [_] => Ok(beta(alt, &[e.clone()])),
            [n, mm, ns @ ..] => {
                let t = m.infer_type(e.clone())?;
                // `match_expr t with` (a `do` element).
                let Some(ab) = crate::meta::expr_match::safe::app_args_m(m, &t, N_PSIGMA.get(), 2)
                else {
                    return throw(
                        m,
                        m!("ArgsPacker.Binary.casesOn: Expected PSigma type, got ", t),
                    );
                };
                let (a, b) = (ab[0].clone(), ab[1].clone());
                let us = const_levels(t.get_app_fn());
                let motive = lambda_fvars(m, &[e.clone()], codomain.clone())?;
                let rest: Vec<Name> = std::iter::once(mm.clone())
                    .chain(ns.iter().cloned())
                    .collect();
                let alt2 = with_local_decl_d(m, n.clone(), a.clone(), |m, x| {
                    let bx = beta(&b, &[x.clone()]);
                    with_local_decl_d(m, mm.clone(), bx, |m, y| {
                        let mk = app_n(
                            konst(N_PSIGMA_MK.get(), us.clone()),
                            &[a.clone(), b.clone(), x.clone(), y.clone()],
                        );
                        let codomain2 = beta(&motive, &[mk]);
                        let inner =
                            cases_on(m, &rest, &y, u, &codomain2, &beta(alt, &[x.clone()]))?;
                        lambda_fvars(m, &[x.clone(), y.clone()], inner)
                    })
                })?;
                Ok(app_n(
                    konst(N_PSIGMA_CASES_ON.get(), List::cons(u.clone(), us)),
                    &[a, b, motive, e.clone(), alt2],
                ))
            }
        }
    }

    /// `Unary.uncurry varNames e`.
    pub fn uncurry(m: &mut MetaM<'_>, var_names: &[Name], e: &Expr) -> R<Expr> {
        if var_names.is_empty() {
            return Ok(Expr::lam(
                N_X.get().clone(),
                konst(N_UNIT.get(), List::nil()),
                e.clone(),
                BinderInfo::Default,
            ));
        }
        let ty = m.infer_type(e.clone())?;
        let result_type = uncurry_type(m, var_names, &ty)?;
        forall_bounded_telescope(m, result_type, Some(1), |m, xs, codomain| {
            let x = xs[0].clone();
            let u = crate::meta::infer_type::get_level(m, &codomain)?;
            let value = cases_on(m, var_names, &x, &u, &codomain, e)?;
            lambda_fvars(m, &[x], value)
        })
    }

    /// `curryType varNames type`.
    pub(super) fn curry_type(m: &mut MetaM<'_>, var_names: &[Name], ty: &Expr) -> R<Expr> {
        if !ty.is_forall() {
            return throw(m, m!("curryType: Expected forall type, got ", ty.clone()));
        }
        let packed = binding_domain(ty);
        fn go(
            m: &mut MetaM<'_>,
            ty: &Expr,
            packed: &Expr,
            domain: &Expr,
            args: Vec<Expr>,
            names: &[Name],
        ) -> R<Expr> {
            match names {
                [] => {
                    let packed_arg = pack(packed, &args);
                    instantiate_forall(m, ty.clone(), &[packed_arg])
                }
                [n] => with_local_decl_d(m, n.clone(), domain.clone(), |m, x| {
                    let dummy = konst(N_UNIT.get(), List::nil());
                    let mut args = args.clone();
                    args.push(x.clone());
                    let b = go(m, ty, packed, &dummy, args, &[])?;
                    forall_fvars(m, &[x], b)
                }),
                [n, ns @ ..] => {
                    let Some(ab) =
                        crate::meta::expr_match::safe::app_args_m(m, domain, N_PSIGMA.get(), 2)
                    else {
                        return throw(
                            m,
                            m!("curryType: Expected PSigma type, got ", domain.clone()),
                        );
                    };
                    let (a, b) = (ab[0].clone(), ab[1].clone());
                    with_local_decl_d(m, n.clone(), a, |m, x| {
                        let mut args = args.clone();
                        args.push(x.clone());
                        let r = go(m, ty, packed, &beta(&b, &[x.clone()]), args, ns)?;
                        forall_fvars(m, &[x], r)
                    })
                }
            }
        }
        go(m, ty, &packed, &packed, Vec::new(), var_names)
    }

    /// `curry varNames e`.
    pub(super) fn curry(m: &mut MetaM<'_>, var_names: &[Name], e: &Expr) -> R<Expr> {
        if var_names.is_empty() {
            return Ok(beta(e, &[konst(N_UNIT_UNIT.get(), List::nil())]));
        }
        let t = m.infer_type(e.clone())?;
        let ty = whnf_forall(m, t)?;
        if !ty.is_forall() {
            return throw(m, m!("curryPSigma: expected forall type, got ", ty));
        }
        let packed = binding_domain(&ty);
        fn go(
            m: &mut MetaM<'_>,
            e: &Expr,
            packed: &Expr,
            domain: &Expr,
            args: Vec<Expr>,
            names: &[Name],
        ) -> R<Expr> {
            match names {
                [] => {
                    let packed_arg = pack(packed, &args);
                    Ok(beta(e, &[packed_arg]))
                }
                [n] => with_local_decl_d(m, n.clone(), domain.clone(), |m, x| {
                    let dummy = konst(N_UNIT.get(), List::nil());
                    let mut args = args.clone();
                    args.push(x.clone());
                    let b = go(m, e, packed, &dummy, args, &[])?;
                    lambda_fvars(m, &[x], b)
                }),
                [n, ns @ ..] => {
                    let Some(ab) =
                        crate::meta::expr_match::safe::app_args_m(m, domain, N_PSIGMA.get(), 2)
                    else {
                        return throw(
                            m,
                            m!("curryPSigma: Expected PSigma type, got ", domain.clone()),
                        );
                    };
                    let (a, b) = (ab[0].clone(), ab[1].clone());
                    with_local_decl_d(m, n.clone(), a, |m, x| {
                        let mut args = args.clone();
                        args.push(x.clone());
                        let r = go(m, e, packed, &beta(&b, &[x.clone()]), args, ns)?;
                        lambda_fvars(m, &[x], r)
                    })
                }
            }
        }
        go(m, e, &packed, &packed, Vec::new(), var_names)
    }
}

/// `ArgsPacker.Mutual`.
pub mod mutual {
    use super::*;

    /// `Mutual.packType ds`: the `PSum`s form a balanced binary tree, so the nesting depth is
    /// logarithmic in the number of functions (`t₁ ⊕' t₂ ⊕' t₃` for up to three).
    pub fn pack_type(m: &mut MetaM<'_>, ds: &[Expr]) -> R<Expr> {
        {
            if ds.len() <= 1 {
                return Ok(ds.first().cloned().unwrap_or_else(default_expr));
            }
            let k = num_left(ds.len());
            let l = pack_type(m, &ds[..k])?;
            let r = pack_type(m, &ds[k..])?;
            crate::meta::app_builder::mk_app_m(m, N_PSUM.get(), &[l, r])
        }
    }

    /// `numLeft n` (private): the number of functions in the left subtree of a tree of `n ≥ 2`
    /// functions.
    fn num_left(n: usize) -> usize {
        n / 2
    }

    /// `Mutual.unpackType n type`.
    pub(super) fn unpack_type(m: &mut MetaM<'_>, n: usize, ty: &Expr) -> R<Vec<Expr>> {
        match n {
            0 => Ok(Vec::new()),
            1 => Ok(vec![ty.clone()]),
            _ => {
                let Some(ab) = crate::meta::expr_match::safe::app_args_m(m, ty, N_PSUM.get(), 2)
                else {
                    return throw(
                        m,
                        m!("Mutual.unpackType: Expected PSum type, got ", ty.clone()),
                    );
                };
                {
                    let k = num_left(n);
                    let mut r = unpack_type(m, k, &ab[0])?;
                    r.extend(unpack_type(m, n - k, &ab[1])?);
                    Ok(r)
                }
            }
        }
    }

    /// `Mutual.pack numFuncs domain fidx arg`.
    pub fn pack(
        m: &mut MetaM<'_>,
        num_funcs: usize,
        domain: &Expr,
        fidx: usize,
        arg: &Expr,
    ) -> R<Expr> {
        {
            if num_funcs <= 1 {
                return Ok(arg.clone());
            }
            let t = whnf_d(m, domain.clone())?;
            let f = t.get_app_fn().clone();
            let args = t.get_app_args();
            if args.len() != 2 {
                return Ok(panic_expr(
                    "Lean.Meta.ArgsPacker.Mutual.pack",
                    283,
                    4,
                    "assertion violation: args.size == 2\n    ",
                ));
            }
            let k = num_left(num_funcs);
            if fidx < k {
                let r = pack(m, k, &args[0], fidx, arg)?;
                Ok(app_n(
                    konst(N_PSUM_INL.get(), const_levels(&f)),
                    &[args[0].clone(), args[1].clone(), r],
                ))
            } else {
                let r = pack(m, num_funcs - k, &args[1], fidx - k, arg)?;
                Ok(app_n(
                    konst(N_PSUM_INR.get(), const_levels(&f)),
                    &[args[0].clone(), args[1].clone(), r],
                ))
            }
        }
<<<<<<< branch
||||||| base
        { go(m, num_funcs, fidx, arg, 0, domain) }
=======
        go(m, num_funcs, fidx, arg, 0, domain)
>>>>>>> main
    }

    /// `Mutual.unpack numFuncs expr`.
    pub fn unpack(num_funcs: usize, expr: &Expr) -> Option<(usize, Expr)> {
        {
            if num_funcs <= 1 {
                return Some((0, expr.clone()));
            }
            let k = num_left(num_funcs);
            if crate::data::vocab::expr::is_app_of_arity(expr, N_PSUM_INL.get(), Nat::small(3)) {
                unpack(k, &expr.get_app_args()[2])
            } else if crate::data::vocab::expr::is_app_of_arity(
                expr,
                N_PSUM_INR.get(),
                Nat::small(3),
            ) {
                let (funidx, e) = unpack(num_funcs - k, &expr.get_app_args()[2])?;
                Some((k + funidx, e))
            } else {
                None
            }
        }
    }

    /// `Mutual.mkCodomain types x`.
    pub fn mk_codomain(m: &mut MetaM<'_>, types: &[Expr], x: &Expr) -> R<Expr> {
        let u = forall_bounded_telescope(m, types[0].clone(), Some(1), |m, _, body| {
            crate::meta::infer_type::get_level(m, &body)
        })?;
<<<<<<< branch
        go_balanced(m, &u, types, x)
||||||| base
        fn go(m: &mut MetaM<'_>, types: &[Expr], u: &Level, x: &Expr, i: usize) -> R<Expr> {
            if i < types.len() - 1 {
                let xt = m.infer_type(x.clone())?;
                let x_type = whnf_d(m, xt)?;
                if !crate::data::vocab::expr::is_app_of_arity(&x_type, N_PSUM.get(), Nat::small(2))
                {
                    return Ok(panic_expr(
                        "Lean.Meta.ArgsPacker.Mutual.mkCodomain.go",
                        318,
                        6,
                        "assertion violation: xType.isAppOfArity ``PSum 2\n      ",
                    ));
                }
                let x_args = x_type.get_app_args();
                let us = List::cons(Level::succ(u.clone()), const_levels(x_type.get_app_fn()));
                let cases_on = app_n(konst(N_PSUM_CASES_ON.get(), us), &x_args);
                let motive = lambda_fvars(m, &[x.clone()], Expr::sort(u.clone()))?;
                let cases_on = Expr::app(Expr::app(cases_on, motive), x.clone());
                let n1 = mk_fresh_user_name(m, N__X.get())?;
                let minor1 = with_local_decl_d(m, n1, x_args[0].clone(), |m, x| {
                    let b = instantiate1(&binding_body(&types[i]), &x);
                    lambda_fvars(m, &[x], b)
                })?;
                let n2 = mk_fresh_user_name(m, N__X.get())?;
                let minor2 = with_local_decl_d(m, n2, x_args[1].clone(), |m, x| {
                    let r = go(m, types, u, &x, i + 1)?;
                    lambda_fvars(m, &[x], r)
                })?;
                Ok(Expr::app(Expr::app(cases_on, minor1), minor2))
            } else {
                Ok(instantiate1(&binding_body(&types[i]), x))
            }
        }
        { go(m, types, &u, x, 0) }
=======
        fn go(m: &mut MetaM<'_>, types: &[Expr], u: &Level, x: &Expr, i: usize) -> R<Expr> {
            if i < types.len() - 1 {
                let xt = m.infer_type(x.clone())?;
                let x_type = whnf_d(m, xt)?;
                if !crate::data::vocab::expr::is_app_of_arity(&x_type, N_PSUM.get(), Nat::small(2))
                {
                    return Ok(panic_expr(
                        "Lean.Meta.ArgsPacker.Mutual.mkCodomain.go",
                        318,
                        6,
                        "assertion violation: xType.isAppOfArity ``PSum 2\n      ",
                    ));
                }
                let x_args = x_type.get_app_args();
                let us = List::cons(Level::succ(u.clone()), const_levels(x_type.get_app_fn()));
                let cases_on = app_n(konst(N_PSUM_CASES_ON.get(), us), &x_args);
                let motive = lambda_fvars(m, &[x.clone()], Expr::sort(u.clone()))?;
                let cases_on = Expr::app(Expr::app(cases_on, motive), x.clone());
                let n1 = mk_fresh_user_name(m, N__X.get())?;
                let minor1 = with_local_decl_d(m, n1, x_args[0].clone(), |m, x| {
                    let b = instantiate1(&binding_body(&types[i]), &x);
                    lambda_fvars(m, &[x], b)
                })?;
                let n2 = mk_fresh_user_name(m, N__X.get())?;
                let minor2 = with_local_decl_d(m, n2, x_args[1].clone(), |m, x| {
                    let r = go(m, types, u, &x, i + 1)?;
                    lambda_fvars(m, &[x], r)
                })?;
                Ok(Expr::app(Expr::app(cases_on, minor1), minor2))
            } else {
                Ok(instantiate1(&binding_body(&types[i]), x))
            }
        }
        go(m, types, &u, x, 0)
>>>>>>> main
    }

    /// `mkCodomain.go u types x`: the case splits follow the balanced `PSum` tree.
    fn go_balanced(m: &mut MetaM<'_>, u: &Level, types: &[Expr], x: &Expr) -> R<Expr> {
        if types.len() <= 1 {
            return Ok(instantiate1(&binding_body(&types[0]), x));
        }
        let k = num_left(types.len());
        let xt = m.infer_type(x.clone())?;
        let x_type = whnf_d(m, xt)?;
        if !crate::data::vocab::expr::is_app_of_arity(&x_type, N_PSUM.get(), Nat::small(2)) {
            return Ok(panic_expr(
                "Lean.Meta.ArgsPacker.Mutual.mkCodomain.go",
                330,
                4,
                "assertion violation: xType.isAppOfArity ``PSum 2\n    ",
            ));
        }
        let x_args = x_type.get_app_args();
        let n1 = mk_fresh_user_name(m, N__X.get())?;
        let minor1 = with_local_decl_d(m, n1, x_args[0].clone(), |m, y| {
            let r = go_balanced(m, u, &types[..k], &y)?;
            lambda_fvars(m, &[y], r)
        })?;
        let n2 = mk_fresh_user_name(m, N__X.get())?;
        let minor2 = with_local_decl_d(m, n2, x_args[1].clone(), |m, y| {
            let r = go_balanced(m, u, &types[k..], &y)?;
            lambda_fvars(m, &[y], r)
        })?;
        Ok(mk_cases_on(u, &x_type, x, minor1, minor2))
    }

    /// `mkCodomain.mkCasesOn u xType x minor1 minor2`: the case split on `x : A ⊕' B`
    /// into `minor1 : A → Sort u` and `minor2 : B → Sort u`, omitted when both branches have the
    /// same type, which does not depend on the branch's argument.
    fn mk_cases_on(u: &Level, x_type: &Expr, x: &Expr, minor1: Expr, minor2: Expr) -> Expr {
        let r1 = binding_body(&minor1);
        if r1.loose_bvar_range() == 0
            && slean_leanobj::expr_eq::expr_eqv(&r1, &binding_body(&minor2))
        {
            return r1;
        }
        let motive = Expr::lam(
            N__X.get().clone(),
            x_type.clone(),
            Expr::sort(u.clone()),
            BinderInfo::Default,
        );
        let us = List::cons(Level::succ(u.clone()), const_levels(x_type.get_app_fn()));
        let cases_on = app_n(konst(N_PSUM_CASES_ON.get(), us), &x_type.get_app_args());
        app_n(cases_on, &[motive, x.clone(), minor1, minor2])
    }

    /// `Mutual.uncurryType types`.
    pub fn uncurry_type(m: &mut MetaM<'_>, types: &[Expr]) -> R<Expr> {
        if types.len() == 1 {
            return Ok(types[0].clone());
        }
        let mut ts = Vec::with_capacity(types.len());
        for t in types {
            ts.push(whnf_forall(m, t.clone())?);
        }
        for t in &ts {
            if !t.is_forall() {
                return throw(
                    m,
                    m!("Mutual.uncurryType: Expected forall type, got ", t.clone()),
                );
            }
        }
        let domains: Vec<Expr> = ts.iter().map(binding_domain).collect();
        let domain = pack_type(m, &domains)?;
        let n = mk_fresh_user_name(m, N_X.get())?;
        with_local_decl_d(m, n, domain, |m, x| {
            let codomain = mk_codomain(m, &ts, &x)?;
            forall_fvars(m, &[x], codomain)
        })
    }

    /// `Mutual.uncurryTypeND types`.
    pub fn uncurry_type_nd(m: &mut MetaM<'_>, types: &[Expr]) -> R<Expr> {
        let mut ts = Vec::with_capacity(types.len());
        for t in types {
            ts.push(whnf_forall(m, t.clone())?);
        }
        for t in &ts {
            if !is_arrow(t) {
                return throw(
                    m,
                    m!(
                        "Mutual.uncurryTypeND: Expected non-dependent types, got ",
                        t.clone()
                    ),
                );
            }
        }
        let codomains: Vec<Expr> = ts.iter().map(binding_body).collect();
        let t2 = codomains.last().expect("non-empty").clone();
        for t in &codomains[..codomains.len() - 1] {
            if !m.is_def_eq(t.clone(), t2.clone())? {
                return throw(
                    m,
                    m!(
                        "Mutual.uncurryTypeND: Expected equal codomains, but got ",
                        t.clone(),
                        " and ",
                        t2.clone()
                    ),
                );
            }
        }
        let codomain = codomains[0].clone();
        let domains: Vec<Expr> = ts.iter().map(binding_domain).collect();
        let domain = pack_type(m, &domains)?;
        mk_arrow(m, domain, codomain)
    }

    /// `casesOn x codomain alts` (private): `PSum.casesOn` on `x`, each half of `alts` in a branch
    /// (the balanced `PSum` tree).
    fn cases_on(m: &mut MetaM<'_>, x: &Expr, codomain: &Expr, alts: &[Expr]) -> R<Expr> {
        if alts.is_empty() {
            return throw(m, m!("Mutual.casesOn: no alternatives"));
        }
        if alts.len() == 1 {
            return Ok(beta(&alts[0], &[x.clone()]));
        }
        let t = m.infer_type(x.clone())?;
        let Some(ab) = crate::meta::expr_match::safe::app_args_m(m, &t, N_PSUM.get(), 2) else {
            return throw(m, m!("Mutual.casesOn: Expected PSum type, got ", t));
        };
        let (a, b) = (ab[0].clone(), ab[1].clone());
        let u = crate::meta::infer_type::get_level(m, codomain)?;
        let us = const_levels(t.get_app_fn());
        let motive = lambda_fvars(m, &[x.clone()], codomain.clone())?;
        let mk_alt = |m: &mut MetaM<'_>, ctor: &Name, d: &Expr, alts: &[Expr]| -> R<Expr> {
            if alts.len() == 1 {
                return Ok(alts[0].clone());
            }
            let n = mk_fresh_user_name(m, N__X.get())?;
            with_local_decl_d(m, n, d.clone(), |m, y| {
                let c = app_n(konst(ctor, us.clone()), &[a.clone(), b.clone(), y.clone()]);
                let codomain2 = beta(&motive, &[c]);
                let r = cases_on(m, &y, &codomain2, alts)?;
                lambda_fvars(m, &[y], r)
            })
        };
        let k = num_left(alts.len());
        let alt1 = mk_alt(m, N_PSUM_INL.get(), &a, &alts[..k])?;
        let alt2 = mk_alt(m, N_PSUM_INR.get(), &b, &alts[k..])?;
        Ok(app_n(
            konst(N_PSUM_CASES_ON.get(), List::cons(u, us.clone())),
            &[a.clone(), b.clone(), motive.clone(), x.clone(), alt1, alt2],
        ))
    }

    /// `Mutual.uncurryWithType resultType es`.
    pub fn uncurry_with_type(m: &mut MetaM<'_>, result_type: &Expr, es: &[Expr]) -> R<Expr> {
        forall_bounded_telescope(m, result_type.clone(), Some(1), |m, xs, codomain| {
            let x = xs[0].clone();
            let value = cases_on(m, &x, &codomain, es)?;
            lambda_fvars(m, &[x], value)
        })
    }

    /// `Mutual.uncurry es`.
    pub fn uncurry(m: &mut MetaM<'_>, es: &[Expr]) -> R<Expr> {
        let mut types = Vec::with_capacity(es.len());
        for e in es {
            types.push(m.infer_type(e.clone())?);
        }
        let result_type = uncurry_type(m, &types)?;
        uncurry_with_type(m, &result_type, es)
    }

    /// `Mutual.uncurryND es`.
    pub fn uncurry_nd(m: &mut MetaM<'_>, es: &[Expr]) -> R<Expr> {
        let mut types = Vec::with_capacity(es.len());
        for e in es {
            types.push(m.infer_type(e.clone())?);
        }
        let result_type = uncurry_type_nd(m, &types)?;
        forall_bounded_telescope(m, result_type, Some(1), |m, xs, codomain| {
            let x = xs[0].clone();
            let value = cases_on(m, &x, &codomain, es)?;
            lambda_fvars(m, &[x], value)
        })
    }

    /// `Mutual.curryType n type`.
    pub fn curry_type(m: &mut MetaM<'_>, n: usize, ty: &Expr) -> R<Vec<Expr>> {
        if !ty.is_forall() {
            return throw(m, m!("curryType: Expected forall type, got ", ty.clone()));
        }
        let domain = binding_domain(ty);
        let ds = unpack_type(m, n, &domain)?;
        let mut out = Vec::with_capacity(ds.len());
        for (i, d) in ds.iter().enumerate() {
            let len = ds.len();
            let r = with_local_decl_d(m, N_X.get().clone(), d.clone(), |m, x| {
                let p = pack(m, len, &domain, i, &x)?;
                let t = instantiate_forall(m, ty.clone(), &[p])?;
                forall_fvars(m, &[x], t)
            })?;
            out.push(r);
        }
        Ok(out)
    }
}

/// `argsPacker.varNamess` as Rust vectors.
fn var_namess(p: &LArray<LArray<Name>>) -> Vec<Vec<Name>> {
    p.iter().map(|a| a.iter().cloned().collect()).collect()
}

/// `ArgsPacker.pack argsPacker domain fidx args`.
pub fn pack(
    m: &mut MetaM<'_>,
    vn: &[Vec<Name>],
    domain: &Expr,
    fidx: usize,
    args: &[Expr],
) -> R<Expr> {
    let types = mutual::unpack_type(m, vn.len(), domain)?;
    let ty = types.get(fidx).cloned().unwrap_or_else(|| default_expr());
    let a = unary::pack(&ty, args);
    mutual::pack(m, vn.len(), domain, fidx, &a)
}

/// `ArgsPacker.unpack argsPacker e`.
pub fn unpack(vn: &[Vec<Name>], e: &Expr) -> Option<(usize, Vec<Expr>)> {
    let (funidx, e) = mutual::unpack(vn.len(), e)?;
    let args = unary::unpack(vn.get(funidx).map_or(0, |v| v.len()), &e)?;
    Some((funidx, args))
}

fn zip_unary_uncurry(m: &mut MetaM<'_>, vn: &[Vec<Name>], es: &[Expr]) -> R<Vec<Expr>> {
    let mut out = Vec::new();
    for (names, e) in vn.iter().zip(es) {
        out.push(unary::uncurry(m, names, e)?);
    }
    Ok(out)
}

/// `ArgsPacker.uncurryType argsPacker types`.
pub fn uncurry_type(m: &mut MetaM<'_>, vn: &[Vec<Name>], types: &[Expr]) -> R<Expr> {
    let mut un = Vec::new();
    for (names, t) in vn.iter().zip(types) {
        un.push(unary::uncurry_type(m, names, t)?);
    }
    mutual::uncurry_type(m, &un)
}

/// `ArgsPacker.uncurry argsPacker es`.
pub fn uncurry(m: &mut MetaM<'_>, vn: &[Vec<Name>], es: &[Expr]) -> R<Expr> {
    let un = zip_unary_uncurry(m, vn, es)?;
    mutual::uncurry(m, &un)
}

/// `ArgsPacker.uncurryWithType argsPacker resultType es`.
pub fn uncurry_with_type(
    m: &mut MetaM<'_>,
    vn: &[Vec<Name>],
    result_type: &Expr,
    es: &[Expr],
) -> R<Expr> {
    let un = zip_unary_uncurry(m, vn, es)?;
    mutual::uncurry_with_type(m, result_type, &un)
}

/// `ArgsPacker.uncurryND argsPacker es`.
pub fn uncurry_nd(m: &mut MetaM<'_>, vn: &[Vec<Name>], es: &[Expr]) -> R<Expr> {
    let un = zip_unary_uncurry(m, vn, es)?;
    mutual::uncurry_nd(m, &un)
}

/// `ArgsPacker.curryProj argsPacker e i`.
pub fn curry_proj(m: &mut MetaM<'_>, vn: &[Vec<Name>], e: &Expr, i: usize) -> R<Expr> {
    let n = vn.len();
    let t0 = m.infer_type(e.clone())?;
    let t = m.whnf(t0)?;
    if !t.is_forall() {
        // `panic!` in `MetaM`: the message, then the default action (an exception).
        return crate::meta::imports::panic_meta(
            m,
            "Lean.Meta.ArgsPacker.curryProj",
            "Lean.Meta.ArgsPacker",
            553,
            4,
            "curryProj: expected forall type, got {}",
        );
    }
    let packed = binding_domain(&t);
    let unary_types = mutual::unpack_type(m, n, &packed)?;
    if i >= unary_types.len() {
        return throw(m, m!("curryProj: index out of range"));
    }
    let unary_type = unary_types[i].clone();
    let len = unary_types.len();
    let un = with_local_decl_d(m, binding_name(&t), unary_type, |m, x| {
        let packed_arg = mutual::pack(m, len, &packed, i, &x)?;
        lambda_fvars(m, &[x], beta(e, &[packed_arg]))
    })?;
    unary::curry(m, &vn[i], &un)
}

/// `ArgsPacker.curryType argsPacker t`.
pub fn curry_type(m: &mut MetaM<'_>, vn: &[Vec<Name>], t: &Expr) -> R<Vec<Expr>> {
    let un = mutual::curry_type(m, vn.len(), t)?;
    let mut out = Vec::new();
    for (names, u) in vn.iter().zip(&un) {
        out.push(unary::curry_type(m, names, u)?);
    }
    Ok(out)
}

/// `withCurriedDecl argsPacker name type k` (private): one local declaration per curried motive
/// type of `type`, named `name` (or `name1`, `name2`, … for several functions), then `k`.
fn with_curried_decl<T>(
    m: &mut MetaM<'_>,
    vn: &[Vec<Name>],
    name: &Name,
    ty: &Expr,
    k: impl FnOnce(&mut MetaM<'_>, Vec<Expr>) -> R<T>,
) -> R<T> {
    let ts = curry_type(m, vn, ty)?;
    with_curried_decl_go(m, vn.len(), name, &ts, Vec::new(), k)
}

fn with_curried_decl_go<T>(
    m: &mut MetaM<'_>,
    num_funcs: usize,
    name: &Name,
    ts: &[Expr],
    mut acc: Vec<Expr>,
    k: impl FnOnce(&mut MetaM<'_>, Vec<Expr>) -> R<T>,
) -> R<T> {
    let Some((t, rest)) = ts.split_first() else {
        return k(m, acc);
    };
    let n = if num_funcs == 1 {
        name.clone()
    } else {
        let s = format!(
            "{}{}",
            slean_init::core_data::init::data::to_string::name::name_to_string(name.clone(), true)
                .as_str(),
            acc.len() + 1
        );
        Name::str(Name::anonymous(), lean_obj::LString::new(&s))
    };
    with_local_decl_d(m, n, t.clone(), |m, x| {
        acc.push(x);
        with_curried_decl_go(m, num_funcs, name, rest, acc, k)
    })
}

/// `ArgsPacker.curryParam argsPacker value type k`: for `value : type` with
/// `type = (m : (x : packed) → s[x]) → r[m]`, the curried motives in scope, their packed motive
/// applied to `value` and instantiated in `type`, all given to `k`.
pub fn curry_param(
    m: &mut MetaM<'_>,
    vn: &[Vec<Name>],
    value: Expr,
    ty: Expr,
    k: lean_obj::Obj,
) -> R<lean_obj::Obj> {
    if !ty.is_forall() {
        return throw(m, m!("curryParam: expected forall, got ", ty.clone()));
    }
    let packed_motive_type = binding_domain(&ty);
    if !packed_motive_type.is_forall() {
        return throw(
            m,
            m!(
                "curryParam: unexpected packed motive, not a forall",
                crate::core::rt::message::indent_expr(&packed_motive_type)
            ),
        );
    }
    let name = binding_name(&ty);
    with_curried_decl(m, vn, &name, &packed_motive_type, |m, motives| {
        let motive = uncurry_with_type(m, vn, &packed_motive_type, &motives)?;
        let ty = instantiate_forall(m, ty, std::slice::from_ref(&motive))?;
        let value = Expr::app(value, motive);
        lean_obj::closure::Closure::from_obj(k)
            .call(
                m,
                vec![
                    LArray::from_vec(motives).into_obj(),
                    value.into_obj(),
                    ty.into_obj(),
                ],
            )
            .map_err(lean_types::lean::exception::Exception::from_obj)
    })
}

/// `ArgsPacker.curry argsPacker e`.
pub fn curry(m: &mut MetaM<'_>, vn: &[Vec<Name>], e: &Expr) -> R<Expr> {
    let mut es = Vec::new();
    for i in 0..vn.len() {
        es.push(curry_proj(m, vn, e, i)?);
    }
    crate::meta::prod_n::mk(m, &Level::zero(), &es)
}

/// The compiled entries.
pub mod exports {

    /// `ArgsPacker.curryParam argsPacker value type k`.
    pub fn curry_param(
        m: &mut MetaM<'_>,
        p: ArgsPacker,
        value: Expr,
        ty: Expr,
        k: lean_obj::Obj,
    ) -> R<lean_obj::Obj> {
        super::curry_param(m, &vn(&p), value, ty, k)
    }

    /// `argsPacker.numFuncs`: the number of packed functions.
    pub fn num_funcs(ap: &lean_types::lean::meta::args_packer::basic::ArgsPacker) -> Nat {
        use lean_types::lean::meta::args_packer::basic::ArgsPackerApi as _;
        Nat::small(ap.var_namess().len())
    }
    /// `argsPacker.arities`: each packed function's arity.
    pub fn arities(ap: lean_types::lean::meta::args_packer::basic::ArgsPacker) -> LArray<Nat> {
        use lean_types::lean::meta::args_packer::basic::ArgsPackerApi as _;
        ap.var_namess()
            .iter()
            .map(|ns| Nat::small(ns.len()))
            .collect()
    }
    /// `argsPacker.onlyOneUnary`: one function of one argument.
    pub fn only_one_unary(ap: &lean_types::lean::meta::args_packer::basic::ArgsPacker) -> bool {
        use lean_types::lean::meta::args_packer::basic::ArgsPackerApi as _;
        let v = ap.var_namess();
        v.len() == 1 && v.get(0).is_some_and(|ns| ns.len() == 1)
    }
    use super::*;
    use lean_types::Prod;
    use lean_types::lean::meta::args_packer::basic::ArgsPacker;

    fn v(a: &LArray<Expr>) -> Vec<Expr> {
        a.iter().cloned().collect()
    }
    fn n(x: &Nat) -> usize {
        x.to_u64().unwrap_or(u64::MAX) as usize
    }
    fn vn(p: &ArgsPacker) -> Vec<Vec<Name>> {
        var_namess(p.var_namess())
    }

<<<<<<< branch
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.Unary.packType", boxed)]
    pub fn unary_pack_type(m: &mut MetaM<'_>, xs: LArray<Expr>) -> R<Expr> {
        unary::pack_type(m, &v(&xs))
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.Unary.pack", boxed)]
    pub fn unary_pack(ty: &Expr, args: &LArray<Expr>) -> Expr {
        unary::pack(ty, &v(args))
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.Unary.unpack", boxed)]
    pub fn unary_unpack(arity: &Nat, e: Expr) -> lean_types::Option<LArray<Expr>> {
        lean_types::Option::from_option(unary::unpack(n(arity), &e).map(LArray::from_vec))
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.Unary.uncurryType", boxed)]
    pub fn unary_uncurry_type(m: &mut MetaM<'_>, var_names: LArray<Name>, ty: Expr) -> R<Expr> {
        unary::uncurry_type(m, &names(&var_names), &ty)
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.Unary.uncurry", boxed)]
    pub fn unary_uncurry(m: &mut MetaM<'_>, var_names: LArray<Name>, e: Expr) -> R<Expr> {
        unary::uncurry(m, &names(&var_names), &e)
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.Mutual.packType", boxed)]
    pub fn mutual_pack_type(m: &mut MetaM<'_>, ds: &LArray<Expr>) -> R<Expr> {
        mutual::pack_type(m, &v(ds))
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.Mutual.pack", boxed)]
    pub fn mutual_pack(
        m: &mut MetaM<'_>,
        num_funcs: &Nat,
        domain: Expr,
        fidx: &Nat,
        arg: Expr,
    ) -> R<Expr> {
        mutual::pack(m, n(num_funcs), &domain, n(fidx), &arg)
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.Mutual.unpack")]
    pub fn mutual_unpack(num_funcs: Nat, e: Expr) -> lean_types::Option<Prod<Nat, Expr>> {
        lean_types::Option::from_option(
            mutual::unpack(n(&num_funcs), &e).map(|(i, e)| Prod::new(Nat::small(i), e)),
        )
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.Mutual.mkCodomain", boxed)]
    pub fn mutual_mk_codomain(m: &mut MetaM<'_>, types: LArray<Expr>, x: Expr) -> R<Expr> {
        mutual::mk_codomain(m, &v(&types), &x)
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.Mutual.uncurryType", boxed)]
    pub fn mutual_uncurry_type(m: &mut MetaM<'_>, types: LArray<Expr>) -> R<Expr> {
        mutual::uncurry_type(m, &v(&types))
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.Mutual.uncurryTypeND", boxed)]
    pub fn mutual_uncurry_type_nd(m: &mut MetaM<'_>, types: LArray<Expr>) -> R<Expr> {
        mutual::uncurry_type_nd(m, &v(&types))
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.Mutual.uncurryWithType", boxed)]
    pub fn mutual_uncurry_with_type(
        m: &mut MetaM<'_>,
        result_type: Expr,
        es: LArray<Expr>,
    ) -> R<Expr> {
        mutual::uncurry_with_type(m, &result_type, &v(&es))
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.Mutual.uncurry", boxed)]
    pub fn mutual_uncurry(m: &mut MetaM<'_>, es: LArray<Expr>) -> R<Expr> {
        mutual::uncurry(m, &v(&es))
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.Mutual.uncurryND", boxed)]
    pub fn mutual_uncurry_nd(m: &mut MetaM<'_>, es: LArray<Expr>) -> R<Expr> {
        mutual::uncurry_nd(m, &v(&es))
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.Mutual.curryType", boxed)]
    pub fn mutual_curry_type(m: &mut MetaM<'_>, k: &Nat, ty: Expr) -> R<LArray<Expr>> {
        Ok(LArray::from_vec(mutual::curry_type(m, n(k), &ty)?))
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.pack", boxed)]
||||||| base
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.Unary.packType", boxed)]
    pub fn unary_pack_type(m: &mut MetaM<'_>, xs: LArray<Expr>) -> R<Expr> {
        unary::pack_type(m, &v(&xs))
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.Unary.pack", boxed)]
    pub fn unary_pack(ty: &Expr, args: &LArray<Expr>) -> Expr {
        unary::pack(ty, &v(args))
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.Unary.unpack", boxed)]
    pub fn unary_unpack(arity: &Nat, e: Expr) -> lean_types::Option<LArray<Expr>> {
        lean_types::Option::from_option(unary::unpack(n(arity), &e).map(LArray::from_vec))
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.Unary.uncurryType", boxed)]
    pub fn unary_uncurry_type(m: &mut MetaM<'_>, var_names: LArray<Name>, ty: Expr) -> R<Expr> {
        unary::uncurry_type(m, &names(&var_names), &ty)
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.Unary.uncurry", boxed)]
    pub fn unary_uncurry(m: &mut MetaM<'_>, var_names: LArray<Name>, e: Expr) -> R<Expr> {
        unary::uncurry(m, &names(&var_names), &e)
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.Mutual.packType", boxed)]
    pub fn mutual_pack_type(m: &mut MetaM<'_>, ds: LArray<Expr>) -> R<Expr> {
        mutual::pack_type(m, &v(&ds))
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.Mutual.pack", boxed)]
    pub fn mutual_pack(
        m: &mut MetaM<'_>,
        num_funcs: &Nat,
        domain: Expr,
        fidx: &Nat,
        arg: Expr,
    ) -> R<Expr> {
        mutual::pack(m, n(num_funcs), &domain, n(fidx), &arg)
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.Mutual.unpack", boxed)]
    pub fn mutual_unpack(num_funcs: &Nat, e: Expr) -> lean_types::Option<Prod<Nat, Expr>> {
        lean_types::Option::from_option(
            mutual::unpack(n(num_funcs), &e).map(|(i, e)| Prod::new(Nat::small(i), e)),
        )
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.Mutual.mkCodomain", boxed)]
    pub fn mutual_mk_codomain(m: &mut MetaM<'_>, types: LArray<Expr>, x: Expr) -> R<Expr> {
        mutual::mk_codomain(m, &v(&types), &x)
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.Mutual.uncurryType", boxed)]
    pub fn mutual_uncurry_type(m: &mut MetaM<'_>, types: LArray<Expr>) -> R<Expr> {
        mutual::uncurry_type(m, &v(&types))
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.Mutual.uncurryTypeND", boxed)]
    pub fn mutual_uncurry_type_nd(m: &mut MetaM<'_>, types: LArray<Expr>) -> R<Expr> {
        mutual::uncurry_type_nd(m, &v(&types))
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.Mutual.uncurryWithType", boxed)]
    pub fn mutual_uncurry_with_type(
        m: &mut MetaM<'_>,
        result_type: Expr,
        es: LArray<Expr>,
    ) -> R<Expr> {
        mutual::uncurry_with_type(m, &result_type, &v(&es))
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.Mutual.uncurry", boxed)]
    pub fn mutual_uncurry(m: &mut MetaM<'_>, es: LArray<Expr>) -> R<Expr> {
        mutual::uncurry(m, &v(&es))
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.Mutual.uncurryND", boxed)]
    pub fn mutual_uncurry_nd(m: &mut MetaM<'_>, es: LArray<Expr>) -> R<Expr> {
        mutual::uncurry_nd(m, &v(&es))
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.Mutual.curryType", boxed)]
    pub fn mutual_curry_type(m: &mut MetaM<'_>, k: &Nat, ty: Expr) -> R<LArray<Expr>> {
        Ok(LArray::from_vec(mutual::curry_type(m, n(k), &ty)?))
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.pack", boxed)]
=======
>>>>>>> main
    pub fn pack(
        m: &mut MetaM<'_>,
        p: &ArgsPacker,
        domain: Expr,
        fidx: Nat,
        args: &LArray<Expr>,
    ) -> R<Expr> {
        super::pack(m, &vn(p), &domain, n(&fidx), &v(args))
    }
    pub fn unpack(p: &ArgsPacker, e: Expr) -> lean_types::Option<Prod<Nat, LArray<Expr>>> {
        lean_types::Option::from_option(
            super::unpack(&vn(p), &e).map(|(i, a)| Prod::new(Nat::small(i), LArray::from_vec(a))),
        )
    }
    pub fn uncurry_type(m: &mut MetaM<'_>, p: &ArgsPacker, types: &LArray<Expr>) -> R<Expr> {
        super::uncurry_type(m, &vn(p), &v(types))
    }
    pub fn uncurry(m: &mut MetaM<'_>, p: &ArgsPacker, es: &LArray<Expr>) -> R<Expr> {
        super::uncurry(m, &vn(p), &v(es))
    }
    #[lean_obj::lean_export("Lean.Meta.ArgsPacker.curryProj", boxed)]
    pub fn curry_proj(m: &mut MetaM<'_>, p: &ArgsPacker, e: Expr, i: Nat) -> R<Expr> {
        super::curry_proj(m, &vn(p), &e, n(&i))
    }
    pub fn curry(m: &mut MetaM<'_>, p: &ArgsPacker, e: Expr) -> R<Expr> {
        super::curry(m, &vn(p), &e)
    }
}
