//! Lean/Data/RArray.lean: building a balanced `RArray` from a function or an array (`ofFn`,
//! `ofArray`) and `RArray.toExpr`.

use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::data::r_array::{RArray, RArrayApi};

/// `RArray.ofFn.go f lb ub`: a leaf when `lb + 1 = ub`, else split at the midpoint.
fn go(leaf: &dyn Fn(usize) -> Obj, lb: usize, ub: usize) -> RArray<Obj> {
    if lb + 1 == ub {
        RArray::leaf(leaf(lb))
    } else {
        let mid = (lb + ub) / 2;
        RArray::branch(Nat::small(mid), go(leaf, lb, mid), go(leaf, mid, ub))
    }
}
/// `RArray.ofFn f h` (`0 < n`).
pub fn of_fn(n: &Nat, f: Obj) -> RArray<Obj> {
    let f = Closure::from_obj(f);
    match n.to_u64() {
        Some(n) if n > 0 => go(&|i| f.apply1(Nat::small(i).into_obj()), 0, n as usize),
        _ => crate::exports::lean_data_rarray::originals::of_fn(n, f.into_obj()),
    }
}
/// `RArray.ofArray xs h` (`0 < xs.size`).
pub fn of_array(xs: LArray<Obj>) -> RArray<Obj> {
    if xs.is_empty() {
        return crate::exports::lean_data_rarray::originals::of_array(xs.clone());
    }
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
pub fn to_expr(
    m: &mut lean_types::monad::MetaM<'_>,
    ty: lean_types::lean::expr::Expr,
    f: lean_obj::Obj,
    a: lean_types::init::data::r_array::RArray<lean_obj::Obj>,
) -> Result<lean_types::lean::expr::Expr, lean_types::lean::exception::Exception> {
    use crate::vocab::expr::{mk_app2, mk_app4, mk_const, mk_raw_nat_lit};
    use lean_obj::Value;
    use lean_obj::{Nat, Obj};
    use lean_types::ListApi;
    use lean_types::init::data::r_array::{RArray, RArrayView};
    use lean_types::lean::expr::Expr;
    let u = lean_calls::lean::meta::dec_level::get_dec_level(m, ty.clone())?;
    let us = || lean_types::List::from_vec(vec![u.clone()]);
    let leaf = mk_const(rarray_name("Lean.RArray.leaf"), us());
    let branch = mk_const(rarray_name("Lean.RArray.branch"), us());
    let f = lean_obj::closure::Closure::cast_ref(&f);
    // `go a`
    fn go(
        a: &RArray<Obj>,
        ty: &Expr,
        f: &lean_obj::closure::Closure,
        leaf: &Expr,
        branch: &Expr,
    ) -> Expr {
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
                go(l, ty, f, leaf, branch),
                go(r, ty, f, leaf, branch),
            ),
            _ => unreachable!(),
        }
    }
    Ok(go(&a, &ty, f, &leaf, &branch))
}
