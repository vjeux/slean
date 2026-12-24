//! The terms of linear arithmetic's data: `toExpr` of the linear expressions, constraints and polynomials with which
//! `simp +arith` and `grind` prove by reflection (Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/Arith/Nat/Basic.lean` and
//! `Int/Basic.lean`, Copyright Amazon.com, Inc. or its affiliates, Apache 2.0), for both forms of a term. The data has
//! two forms as well, Lean's objects and the engine's: each says what a node of it is ([`Linear`]).

use super::Form;
use slean_base::name;
use slean_base::names::NameLit;

/// A node of a linear expression: `E` its parts, `T` the term of a number or of a variable's index.
#[derive(Clone, Copy, Debug)]
pub enum Linear<E, T> {
    /// A number.
    Num(T),
    /// The variable of an index.
    Var(T),
    /// `-a` (of `Int`).
    Neg(E),
    /// `a + b`
    Add(E, E),
    /// `a - b` (of `Int`).
    Sub(E, E),
    /// `k * a`
    MulL(T, E),
    /// `a * k`
    MulR(E, T),
}

/// The type of linear expressions over a type: the names of its constructors.
pub struct LinearType {
    num: NameLit,
    var: NameLit,
    add: NameLit,
    mul_l: NameLit,
    mul_r: NameLit,
    /// `neg` and `sub`, which those over `Nat` don't have.
    neg_sub: Option<[NameLit; 2]>,
}

/// `Nat.Internal.Linear.Expr`
pub const NAT_LINEAR: LinearType = LinearType {
    num: name!("Nat.Internal.Linear.Expr.num"),
    var: name!("Nat.Internal.Linear.Expr.var"),
    add: name!("Nat.Internal.Linear.Expr.add"),
    mul_l: name!("Nat.Internal.Linear.Expr.mulL"),
    mul_r: name!("Nat.Internal.Linear.Expr.mulR"),
    neg_sub: None,
};

/// `Int.Internal.Linear.Expr`
pub const INT_LINEAR: LinearType = LinearType {
    num: name!("Int.Internal.Linear.Expr.num"),
    var: name!("Int.Internal.Linear.Expr.var"),
    add: name!("Int.Internal.Linear.Expr.add"),
    mul_l: name!("Int.Internal.Linear.Expr.mulL"),
    mul_r: name!("Int.Internal.Linear.Expr.mulR"),
    neg_sub: Some([
        name!("Int.Internal.Linear.Expr.neg"),
        name!("Int.Internal.Linear.Expr.sub"),
    ]),
};

/// `LinearExpr.toExpr e` for `Nat`, `ofLinearExpr e` for `Int`: the expression `e`, whose nodes `view` gives, as a term of
/// the type `ty`.
pub fn linear_expr<F: Form, E: Copy>(
    f: &mut F,
    ty: &LinearType,
    e: E,
    view: &impl Fn(&mut F, E) -> Linear<E, F::Expr>,
) -> F::Expr {
    let node = view(f, e);
    let part = |f: &mut F, a| linear_expr(f, ty, a, view);
    let neg_sub = || ty.neg_sub.expect("an expression over `Int`");
    match node {
        Linear::Num(k) => f.mk_const_apps(ty.num, &[k]),
        Linear::Var(i) => f.mk_const_apps(ty.var, &[i]),
        Linear::Neg(a) => {
            let a = part(f, a);
            let [neg, _] = neg_sub();
            f.mk_const_apps(neg, &[a])
        }
        Linear::Add(a, b) => {
            let args = [part(f, a), part(f, b)];
            f.mk_const_apps(ty.add, &args)
        }
        Linear::Sub(a, b) => {
            let args = [part(f, a), part(f, b)];
            let [_, sub] = neg_sub();
            f.mk_const_apps(sub, &args)
        }
        Linear::MulL(k, a) => {
            let a = part(f, a);
            f.mk_const_apps(ty.mul_l, &[k, a])
        }
        Linear::MulR(a, k) => {
            let a = part(f, a);
            f.mk_const_apps(ty.mul_r, &[a, k])
        }
    }
}

/// `LinearCnstr.toExpr`: `lhs = rhs`, or `lhs ≤ rhs` where it isn't an equation (`eq`), of the terms of both sides.
pub fn nat_linear_cnstr<F: Form>(f: &mut F, eq: bool, lhs: F::Expr, rhs: F::Expr) -> F::Expr {
    let eq = match eq {
        true => name!("Bool.true"),
        false => name!("Bool.false"),
    };
    let eq = f.mk_const_apps(eq, &[]);
    f.mk_const_apps(name!("Nat.Internal.Linear.ExprCnstr.mk"), &[eq, lhs, rhs])
}

/// `Int.ofPoly`: the polynomial of the terms of its monomials' coefficients and variables, in order, and of its constant.
pub fn int_poly<F: Form>(
    f: &mut F,
    monomials: &[(F::Expr, F::Expr)],
    constant: F::Expr,
) -> F::Expr {
    let num = f.mk_const_apps(name!("Int.Internal.Linear.Poly.num"), &[constant]);
    monomials.iter().rfold(num, |rest, &(k, x)| {
        f.mk_const_apps(name!("Int.Internal.Linear.Poly.add"), &[k, x, rest])
    })
}
