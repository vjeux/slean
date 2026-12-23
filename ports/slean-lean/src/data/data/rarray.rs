//! Lean/Data/RArray.lean: building a balanced `RArray` from a function or an array (`ofFn`,
//! `ofArray`) and `RArray.toExpr`.

use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::data::r_array::{RArray, RArrayApi};

/// `RArray.ofFn.go f lb ub`: a leaf when `lb + 1 = ub`, else split at the midpoint. `lb = ub`
/// (only reachable from `ofFn` with `n = 0`, without a proof of `0 < n`) splits at `mid = lb`
/// forever, as the compiled original does.
fn go(leaf: &dyn Fn(usize) -> Obj, lb: usize, ub: usize) -> RArray<Obj> {
    if lb + 1 == ub {
        RArray::leaf(leaf(lb))
    } else {
        let mid = (lb + ub) / 2;
        RArray::branch(Nat::small(mid), go(leaf, lb, mid), go(leaf, mid, ub))
    }
}
/// [`go`] on bounds past `usize` (the original's `Nat` arithmetic).
fn go_nat(f: &Closure, lb: Nat, ub: Nat) -> RArray<Obj> {
    if lb.add(&Nat::small(1)) == ub {
        RArray::leaf(f.apply1(lb.into_obj()))
    } else {
        let mid = lb.add(&ub).div(&Nat::small(2));
        RArray::branch(mid.clone(), go_nat(f, lb, mid.clone()), go_nat(f, mid, ub))
    }
}
/// `RArray.ofFn f h` (`0 < n`).
#[lean_obj::lean_export("Lean.RArray.ofFn", erased = [0, 3], boxed, red_arg(x1 borrowed, x2), red_arg_boxed)]
pub fn of_fn(n: &Nat, f: Obj) -> RArray<Obj> {
    let f = Closure::from_obj(f);
    match n.to_u64().and_then(|n| usize::try_from(n).ok()) {
        Some(n) => go(&|i| f.clone().into_apply1(Nat::small(i).into_obj()), 0, n),
        None => go_nat(&f, Nat::small(0), n.clone()),
    }
}
/// `RArray.ofArray xs h` (`0 < xs.size`): `ofFn (xs[·]) h`.
#[lean_obj::lean_export("Lean.RArray.ofArray", erased = [0, 2], red_arg(x1))]
pub fn of_array(xs: LArray<Obj>) -> RArray<Obj> {
    go(&|i| xs.get(i).cloned().expect("in bounds"), 0, xs.len())
}

// ----- `RArray.toExpr` -----

fn rarray_name(s: &str) -> lean_types::init::prelude::Name {
    use lean_types::init::prelude::NameApi;
    s.split('.')
        .fold(lean_types::init::prelude::Name::anonymous(), |n, p| {
            lean_types::init::prelude::Name::str(n, lean_obj::LString::new(p))
        })
}

/// `RArray.toExpr ty f a`: `RArray.leaf`/`RArray.branch` at `ty`'s decremented universe, with
/// `f` applied to the leaves.
#[lean_obj::lean_export("Lean.RArray.toExpr", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn to_expr(
    m: &mut lean_types::monad::MetaM<'_>,
    ty: lean_types::lean::expr::Expr,
    f: lean_obj::Obj,
    a: lean_types::init::data::r_array::RArray<lean_obj::Obj>,
) -> Result<lean_types::lean::expr::Expr, lean_types::lean::exception::Exception> {
    use crate::data::vocab::expr::mk_const;
    use lean_types::ListApi;
    let u = crate::meta::dec_level::exports::get_dec_level(m, ty.clone())?;
    let us = || lean_types::List::from_vec(vec![u.clone()]);
    static N_LEAF: lean_obj::LeanLazy<lean_types::init::prelude::Name> =
        lean_obj::LeanLazy::new(|| rarray_name("Lean.RArray.leaf"));
    static N_BRANCH: lean_obj::LeanLazy<lean_types::init::prelude::Name> =
        lean_obj::LeanLazy::new(|| rarray_name("Lean.RArray.branch"));
    let leaf = mk_const(N_LEAF.get().clone(), us());
    let branch = mk_const(N_BRANCH.get().clone(), us());
    let f = lean_obj::closure::Closure::cast_ref(&f);
    Ok(to_expr_go_core(&a, &ty, f, &leaf, &branch))
}

/// `RArray.toExpr.go a` (private): the leaves as `leaf ty (f x)`, the branches as
/// `branch ty p l r`.
fn to_expr_go_core(
    a: &RArray<Obj>,
    ty: &lean_types::lean::expr::Expr,
    f: &Closure,
    leaf: &lean_types::lean::expr::Expr,
    branch: &lean_types::lean::expr::Expr,
) -> lean_types::lean::expr::Expr {
    use crate::data::vocab::expr::{mk_app2, mk_app4, mk_raw_nat_lit};
    use lean_types::init::data::r_array::RArrayView;
    use lean_types::lean::expr::Expr;
    match a.view() {
        RArrayView::Leaf { a0 } => mk_app2(
            leaf.clone(),
            ty.clone(),
            Expr::from_obj(f.apply1(a0.clone())),
        ),
        RArrayView::Branch {
            a0: p,
            a1: l,
            a2: r,
        } => mk_app4(
            branch.clone(),
            ty.clone(),
            mk_raw_nat_lit(Nat::clone(p)),
            to_expr_go_core(l, ty, f, leaf, branch),
            to_expr_go_core(r, ty, f, leaf, branch),
        ),
        _ => unreachable!("RArray has two constructors"),
    }
}

/// The private helpers' compiled entries.
pub mod exports {
    use super::*;

    /// `RArray.ofFn.go f lb ub`: a leaf when `lb + 1 = ub`, else split at the midpoint.
    #[lean_obj::lean_export("_private.Lean.Data.RArray.0.Lean.RArray.ofFn.go", erased = [0, 5, 6], boxed, red_arg(x2, x3, x4 borrowed), red_arg_boxed)]
    pub fn of_fn_go(_n: &Nat, f: Obj, lb: Nat, ub: &Nat) -> RArray<Obj> {
        let f = Closure::from_obj(f);
        let small = |n: &Nat| n.to_u64().map_or(usize::MAX, |n| n as usize);
        go(
            &|i| f.clone().into_apply1(Nat::small(i).into_obj()),
            small(&lb),
            small(ub),
        )
    }

    /// `RArray.toExpr.go ty f leaf branch a` (`MetaM`, pure).
    #[lean_obj::lean_export("_private.Lean.Data.RArray.0.Lean.RArray.toExpr.go", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, void), red_arg_boxed)]
    pub fn to_expr_go(
        _m: &mut lean_types::monad::MetaM<'_>,
        ty: lean_types::lean::expr::Expr,
        f: Obj,
        leaf: lean_types::lean::expr::Expr,
        branch: lean_types::lean::expr::Expr,
        a: RArray<Obj>,
    ) -> Result<lean_types::lean::expr::Expr, lean_types::lean::exception::Exception> {
        Ok(to_expr_go_core(
            &a,
            &ty,
            Closure::cast_ref(&f),
            &leaf,
            &branch,
        ))
    }
}
