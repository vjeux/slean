//! `simpArith` for integers: Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/Arith/Int/Basic.lean`
//! (`ToLinear`, `Poly.toExpr`, `Expr.applyPerm`, the reflected terms and their denotations) and
//! `Arith/Int/Simp.lean` (`simpEq?`, `simpLe?`, `simpRel?`, `simpDvd?`, `simpExpr?`,
//! `Poly.gcdCoeffs'`), over the polynomials of `src/Init/Data/Int/Linear.lean` (`Expr.toPoly'`,
//! `Poly.norm`, `insert`, `addConst`, `div`, `getConst`, `gcdCoeffs`, the `isUnsat`/`isValid`
//! tests: computed here as the kernel evaluates them when it checks the proof), with the instance
//! tests of `src/Lean/Meta/IntInstTesters.lean`. Copyright (c) 2025 Amazon.com, Inc. or its
//! affiliates, Apache 2.0.

use super::*;
use slean_base::name;
use slean_base::names::NameLit;

/// `Int.Internal.Linear.Expr`
#[derive(Clone, PartialEq, Eq, Debug)]
enum IExpr {
    Num(Integer),
    Var(usize),
    Add(Box<IExpr>, Box<IExpr>),
    Sub(Box<IExpr>, Box<IExpr>),
    Neg(Box<IExpr>),
    MulL(Integer, Box<IExpr>),
    MulR(Box<IExpr>, Integer),
}

/// `Int.Internal.Linear.Poly`: `.add k₁ v₁ (… (.num c))` as its monomials in order and its
/// constant.
#[derive(Clone, PartialEq, Eq, Debug)]
struct IPoly {
    mons: Vec<(Integer, usize)>,
    c: Integer,
}

impl IExpr {
    fn bx(self) -> Box<IExpr> {
        Box::new(self)
    }

    /// `Expr.applyPerm perm e`: `.var i` becomes `.var (perm[i]?.getD i)`.
    fn apply_perm(&self, perm: &FxHashMap<usize, usize>) -> IExpr {
        match self {
            IExpr::Num(v) => IExpr::Num(v.clone()),
            IExpr::Var(i) => IExpr::Var(perm.get(i).copied().unwrap_or(*i)),
            IExpr::Neg(a) => IExpr::Neg(a.apply_perm(perm).bx()),
            IExpr::Add(a, b) => IExpr::Add(a.apply_perm(perm).bx(), b.apply_perm(perm).bx()),
            IExpr::Sub(a, b) => IExpr::Sub(a.apply_perm(perm).bx(), b.apply_perm(perm).bx()),
            IExpr::MulL(k, a) => IExpr::MulL(k.clone(), a.apply_perm(perm).bx()),
            IExpr::MulR(a, k) => IExpr::MulR(a.apply_perm(perm).bx(), k.clone()),
        }
    }

    /// `Expr.toPoly' e`: `go 1 e (.num 0)`, where `go coeff e` puts `e`'s monomials (times
    /// `coeff`) in front of a polynomial and adds its constants to the polynomial's.
    fn to_poly(&self) -> IPoly {
        fn go(coeff: &Integer, e: &IExpr, mut p: IPoly) -> IPoly {
            match e {
                IExpr::Num(k) => {
                    if k.is_zero() {
                        p
                    } else {
                        add_const(p, coeff * k)
                    }
                }
                IExpr::Var(v) => {
                    p.mons.insert(0, (coeff.clone(), *v));
                    p
                }
                IExpr::Add(a, b) => {
                    let p = go(coeff, b, p);
                    go(coeff, a, p)
                }
                IExpr::Sub(a, b) => {
                    let p = go(&-coeff, b, p);
                    go(coeff, a, p)
                }
                IExpr::MulL(k, a) | IExpr::MulR(a, k) => {
                    if k.is_zero() {
                        p
                    } else {
                        go(&(coeff * k), a, p)
                    }
                }
                IExpr::Neg(a) => go(&-coeff, a, p),
            }
        }
        let empty = IPoly {
            mons: Vec::new(),
            c: Integer::ZERO,
        };
        go(&Integer::ONE, self, empty)
    }

    /// `Expr.norm e`: `e.toPoly'.norm`.
    fn norm(&self) -> IPoly {
        poly_norm(&self.to_poly())
    }
}

/// `Poly.addConst p k`
fn add_const(mut p: IPoly, k: Integer) -> IPoly {
    p.c = k + &p.c;
    p
}

/// `Poly.insert k v p`: variables in decreasing order, coefficients of one variable fused, a
/// monomial whose coefficient becomes zero dropped.
fn poly_insert(k: Integer, v: usize, p: IPoly) -> IPoly {
    let mut mons = p.mons;
    let mut i = 0;
    loop {
        if i == mons.len() {
            mons.push((k, v));
            break;
        }
        let v2 = mons[i].1;
        if v2 < v {
            mons.insert(i, (k, v));
            break;
        }
        if v == v2 {
            let s = &k + &mons[i].0;
            if s.is_zero() {
                mons.remove(i);
            } else {
                mons[i].0 = s;
            }
            break;
        }
        i += 1;
    }
    IPoly { mons, c: p.c }
}

/// `Poly.norm p`: `.add k v p => (norm p).insert k v`.
fn poly_norm(p: &IPoly) -> IPoly {
    let mut r = IPoly {
        mons: Vec::new(),
        c: p.c.clone(),
    };
    for (k, v) in p.mons.iter().rev() {
        r = poly_insert(k.clone(), *v, r);
    }
    r
}

/// `(a.sub b).norm`
fn sub_norm(a: &IExpr, b: &IExpr) -> IPoly {
    IExpr::Sub(a.clone().bx(), b.clone().bx()).norm()
}

/// `cdiv a b`: `-((-a)/b)`.
fn cdiv(a: &Integer, b: &Integer) -> Integer {
    -(-a.clone()).ediv_emod(b).0
}

/// `Poly.div k p`: the coefficients divided by `k` (`/`), the constant by `cdiv`.
fn poly_div(k: &Integer, p: &IPoly) -> IPoly {
    IPoly {
        mons: p
            .mons
            .iter()
            .map(|(k2, v)| (k2.ediv_emod(k).0, *v))
            .collect(),
        c: cdiv(&p.c, k),
    }
}

/// `Poly.gcdCoeffs p k` (`gcd a b := Int.ofNat (Int.gcd a b)`): `k` without monomials.
fn poly_gcd_coeffs(p: &IPoly, k: &Integer) -> Integer {
    let mut k = k.clone();
    for (k2, _) in &p.mons {
        k = k2.magnitude().gcd(k.magnitude()).into();
    }
    k
}

/// `Poly.gcdCoeffs' p`: `1` without monomials, else the gcd of the coefficients' absolute values,
/// stopping at `1`.
fn poly_gcd_coeffs_prime(p: &IPoly) -> Natural {
    let Some((k0, _)) = p.mons.first() else {
        return Natural::ONE;
    };
    let one = Natural::ONE;
    let mut k = k0.magnitude().clone();
    for (k2, _) in &p.mons[1..] {
        if k == one {
            return k;
        }
        k = k.gcd(k2.magnitude());
    }
    k
}

/// `Poly.toExpr p`: `x` for `1*x`, `k * x` otherwise, added left to right, the constant last
/// unless it is zero.
fn poly_to_iexpr(p: &IPoly) -> IExpr {
    let one = Integer::ONE;
    let mut acc: Option<IExpr> = None;
    for (k, x) in &p.mons {
        let m = if *k == one {
            IExpr::Var(*x)
        } else {
            IExpr::MulL(k.clone(), IExpr::Var(*x).bx())
        };
        acc = Some(match acc {
            None => m,
            Some(e) => IExpr::Add(e.bx(), m.bx()),
        });
    }
    match acc {
        None => IExpr::Num(p.c.clone()),
        Some(e) if p.c.is_zero() => e,
        Some(e) => IExpr::Add(e.bx(), IExpr::Num(p.c.clone()).bx()),
    }
}

// ---------------------------------------------------------------------------------------------
// The terms: `ofLinearExpr`/`ofPoly` (`ToExpr`), `denoteExpr`, `mkIntEq`, `mkIntLE`, `mkIntDvd`,
// `mkIntAdd`, … (Lean/Expr.lean)

/// `ofLinearExpr e`
fn iexpr_to_expr<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: &IExpr) -> ExprId {
    match e {
        IExpr::Num(v) => {
            let f = mk_const(chk, name!("Int.Internal.Linear.Expr.num"), &[]);
            let a = int_to_expr(chk, v);
            chk.st.mk_app(f, a)
        }
        IExpr::Var(i) => {
            let f = mk_const(chk, name!("Int.Internal.Linear.Expr.var"), &[]);
            let a = mk_nat_lit(chk, &Natural::from(*i));
            chk.st.mk_app(f, a)
        }
        IExpr::Neg(a) => {
            let f = mk_const(chk, name!("Int.Internal.Linear.Expr.neg"), &[]);
            let a = iexpr_to_expr(chk, a);
            chk.st.mk_app(f, a)
        }
        IExpr::Add(a, b) | IExpr::Sub(a, b) => {
            let c = if matches!(e, IExpr::Add(..)) {
                name!("Int.Internal.Linear.Expr.add")
            } else {
                name!("Int.Internal.Linear.Expr.sub")
            };
            let f = mk_const(chk, c, &[]);
            let a = iexpr_to_expr(chk, a);
            let b = iexpr_to_expr(chk, b);
            chk.st.mk_apps(f, &[a, b])
        }
        IExpr::MulL(k, a) => {
            let f = mk_const(chk, name!("Int.Internal.Linear.Expr.mulL"), &[]);
            let k = int_to_expr(chk, k);
            let a = iexpr_to_expr(chk, a);
            chk.st.mk_apps(f, &[k, a])
        }
        IExpr::MulR(a, k) => {
            let f = mk_const(chk, name!("Int.Internal.Linear.Expr.mulR"), &[]);
            let a = iexpr_to_expr(chk, a);
            let k = int_to_expr(chk, k);
            chk.st.mk_apps(f, &[a, k])
        }
    }
}

/// `ofPoly p`
fn ipoly_to_expr<C: ArenaCtx>(chk: &mut Checker<'_, C>, p: &IPoly) -> ExprId {
    let num = mk_const(chk, name!("Int.Internal.Linear.Poly.num"), &[]);
    let c = int_to_expr(chk, &p.c);
    let mut acc = chk.st.mk_app(num, c);
    let add = mk_const(chk, name!("Int.Internal.Linear.Poly.add"), &[]);
    for (k, v) in p.mons.iter().rev() {
        let k = int_to_expr(chk, k);
        let v = mk_nat_lit(chk, &Natural::from(*v));
        acc = chk.st.mk_apps(add, &[k, v, acc]);
    }
    acc
}

/// `mkIntAdd`, `mkIntSub`, `mkIntMul`: `HAdd.hAdd Int Int Int (instHAdd Int Int.instAdd) a b`, …
pub(crate) fn mk_int_bin<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    op: &'static str,
    a: ExprId,
    b: ExprId,
) -> ExprId {
    let (f, inst, base) = match op {
        "add" => (name!("HAdd.hAdd"), name!("instHAdd"), name!("Int.instAdd")),
        "sub" => (name!("HSub.hSub"), name!("instHSub"), name!("Int.instSub")),
        _ => (name!("HMul.hMul"), name!("instHMul"), name!("Int.instMul")),
    };
    let z = LevelId::ZERO;
    let int = mk_const(chk, name!("Int"), &[]);
    let ic = mk_const(chk, inst, &[z]);
    let bc = mk_const(chk, base, &[]);
    let i = chk.st.mk_apps(ic, &[int, bc]);
    let fc = mk_const(chk, f, &[z, z, z]);
    chk.st.mk_apps(fc, &[int, int, int, i, a, b])
}

/// `mkIntNeg a`
fn mk_int_neg<C: ArenaCtx>(chk: &mut Checker<'_, C>, a: ExprId) -> ExprId {
    let f = mk_const(chk, name!("Neg.neg"), &[LevelId::ZERO]);
    let int = mk_const(chk, name!("Int"), &[]);
    let i = mk_const(chk, name!("Int.instNegInt"), &[]);
    chk.st.mk_apps(f, &[int, i, a])
}

/// `mkIntEq a b`
fn mk_int_eq<C: ArenaCtx>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> ExprId {
    let one = level_one(chk);
    let f = mk_const(chk, name!("Eq"), &[one]);
    let int = mk_const(chk, name!("Int"), &[]);
    chk.st.mk_apps(f, &[int, a, b])
}

/// `mkIntLE a b`
pub(crate) fn mk_int_le<C: ArenaCtx>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> ExprId {
    let f = mk_const(chk, name!("LE.le"), &[LevelId::ZERO]);
    let int = mk_const(chk, name!("Int"), &[]);
    let i = mk_const(chk, name!("Int.instLEInt"), &[]);
    chk.st.mk_apps(f, &[int, i, a, b])
}

/// `mkIntDvd a b`
fn mk_int_dvd<C: ArenaCtx>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> ExprId {
    let f = mk_const(chk, name!("Dvd.dvd"), &[LevelId::ZERO]);
    let int = mk_const(chk, name!("Int"), &[]);
    let i = mk_const(chk, name!("Int.instDvd"), &[]);
    chk.st.mk_apps(f, &[int, i, a, b])
}

/// `Expr.denoteExpr (atoms[·]!) e`
fn iexpr_denote<C: ArenaCtx>(chk: &mut Checker<'_, C>, atoms: &[ExprId], e: &IExpr) -> ExprId {
    match e {
        IExpr::Num(v) => int_to_expr(chk, v),
        IExpr::Var(x) => atoms[*x],
        IExpr::Neg(a) => {
            let a = iexpr_denote(chk, atoms, a);
            mk_int_neg(chk, a)
        }
        IExpr::Add(a, b) => {
            let a = iexpr_denote(chk, atoms, a);
            let b = iexpr_denote(chk, atoms, b);
            mk_int_bin(chk, "add", a, b)
        }
        IExpr::Sub(a, b) => {
            let a = iexpr_denote(chk, atoms, a);
            let b = iexpr_denote(chk, atoms, b);
            mk_int_bin(chk, "sub", a, b)
        }
        IExpr::MulL(k, a) => {
            let k = int_to_expr(chk, k);
            let a = iexpr_denote(chk, atoms, a);
            mk_int_bin(chk, "mul", k, a)
        }
        IExpr::MulR(a, k) => {
            let a = iexpr_denote(chk, atoms, a);
            let k = int_to_expr(chk, k);
            mk_int_bin(chk, "mul", a, k)
        }
    }
}

/// `Poly.denoteExpr (atoms[·]!) p`: `x` for `1*x`, `k * x` otherwise, added left to right, the
/// constant last unless it is zero.
fn ipoly_denote<C: ArenaCtx>(chk: &mut Checker<'_, C>, atoms: &[ExprId], p: &IPoly) -> ExprId {
    let one = Integer::ONE;
    let mut acc: Option<ExprId> = None;
    for (k, x) in &p.mons {
        let m = if *k == one {
            atoms[*x]
        } else {
            let k = int_to_expr(chk, k);
            mk_int_bin(chk, "mul", k, atoms[*x])
        };
        acc = Some(match acc {
            None => m,
            Some(r) => mk_int_bin(chk, "add", r, m),
        });
    }
    match acc {
        None => int_to_expr(chk, &p.c),
        Some(r) if p.c.is_zero() => r,
        Some(r) => {
            let c = int_to_expr(chk, &p.c);
            mk_int_bin(chk, "add", r, c)
        }
    }
}

// ---------------------------------------------------------------------------------------------
// IntInstTesters.lean, `ToLinear`

/// `DefEq.isInst*Int i`: `Structural.isInst*Int i` (its `let_expr`), else `isDefEqI` with Lean's
/// instance (`Int.mkInstAdd`, …).
fn is_inst_int<C: ArenaCtx>(chk: &mut Checker<'_, C>, which: &'static str, i: ExprId) -> R<bool> {
    let (head, base) = match which {
        "Neg" => (None, name!("Int.instNegInt")),
        "Add" => (None, name!("Int.instAdd")),
        "Sub" => (None, name!("Int.instSub")),
        "Mul" => (None, name!("Int.instMul")),
        "Dvd" => (None, name!("Int.instDvd")),
        "LE" => (None, name!("Int.instLEInt")),
        "LT" => (None, name!("Int.instLTInt")),
        "HAdd" => (Some(name!("instHAdd")), name!("Int.instAdd")),
        "HSub" => (Some(name!("instHSub")), name!("Int.instSub")),
        _ => (Some(name!("instHMul")), name!("Int.instMul")),
    };
    let structural = match head {
        None => is_const_of(chk, i, base, true),
        Some(h) => match match_app(chk, i, h, 2, true) {
            Some(a) => is_const_of(chk, a[1], base, true),
            None => false,
        },
    };
    if structural {
        return Ok(true);
    }
    let b = mk_const(chk, base, &[]);
    let inst = match head {
        None => b,
        Some(h) => {
            let f = mk_const(chk, h, &[LevelId::ZERO]);
            let int = mk_const(chk, name!("Int"), &[]);
            chk.st.mk_apps(f, &[int, b])
        }
    };
    crate::rules::is_def_eq_i(chk, i, inst)
}

/// `ToLinear.toLinearExpr e`
fn to_linear_expr<C: ArenaCtx>(chk: &mut Checker<'_, C>, st: &mut Atoms, e: ExprId) -> R<IExpr> {
    match chk.st.expr_view(e) {
        ExprView::MData(_, x) => to_linear_expr(chk, st, x),
        ExprView::App(..) | ExprView::MVar(_) => to_linear_visit(chk, st, e),
        _ => Ok(IExpr::Var(add_atom(chk, st, e)?)),
    }
}

/// `toLinearExpr.visit e`: its `match_expr`, the first arm whose head matches deciding.
fn to_linear_visit<C: ArenaCtx>(chk: &mut Checker<'_, C>, st: &mut Atoms, e: ExprId) -> R<IExpr> {
    let var = |chk: &mut Checker<'_, C>, st: &mut Atoms| Ok(IExpr::Var(add_atom(chk, st, e)?));
    if match_app(chk, e, name!("OfNat.ofNat"), 3, true).is_some() {
        return match int_from_expr(chk, e)? {
            Some(n) => Ok(IExpr::Num(n)),
            None => var(chk, st),
        };
    }
    if let Some(a) = match_app(chk, e, name!("Int.neg"), 1, true) {
        return Ok(IExpr::Neg(to_linear_expr(chk, st, a[0])?.bx()));
    }
    if let Some(a) = match_app(chk, e, name!("Neg.neg"), 3, true) {
        if is_inst_int(chk, "Neg", a[1])? {
            if let Some(n) = crate::rules::negated_numeral(chk, e)? {
                return Ok(IExpr::Num(n));
            }
            return Ok(IExpr::Neg(to_linear_expr(chk, st, a[2])?.bx()));
        }
        return var(chk, st);
    }
    for (op, prim, plain, het) in [
        (
            "add",
            name!("Int.add"),
            (name!("Add.add"), "Add"),
            (name!("HAdd.hAdd"), "HAdd"),
        ),
        (
            "sub",
            name!("Int.sub"),
            (name!("Sub.sub"), "Sub"),
            (name!("HSub.hSub"), "HSub"),
        ),
        (
            "mul",
            name!("Int.mul"),
            (name!("Mul.mul"), "Mul"),
            (name!("HMul.hMul"), "HMul"),
        ),
    ] {
        let args = if let Some(a) = match_app(chk, e, prim, 2, true) {
            Some((a[0], a[1]))
        } else if let Some(a) = match_app(chk, e, plain.0, 4, true) {
            if !is_inst_int(chk, plain.1, a[1])? {
                return var(chk, st);
            }
            Some((a[2], a[3]))
        } else if let Some(a) = match_app(chk, e, het.0, 6, true) {
            if !is_inst_int(chk, het.1, a[3])? {
                return var(chk, st);
            }
            Some((a[4], a[5]))
        } else {
            None
        };
        let Some((x, y)) = args else {
            continue;
        };
        return match op {
            "add" => {
                let x = to_linear_expr(chk, st, x)?;
                let y = to_linear_expr(chk, st, y)?;
                Ok(IExpr::Add(x.bx(), y.bx()))
            }
            "sub" => {
                let x = to_linear_expr(chk, st, x)?;
                let y = to_linear_expr(chk, st, y)?;
                Ok(IExpr::Sub(x.bx(), y.bx()))
            }
            // `mul a b`: a literal factor on either side, else an atom.
            _ => {
                if let Some(k) = int_from_expr(chk, x)? {
                    return Ok(IExpr::MulL(k, to_linear_expr(chk, st, y)?.bx()));
                }
                if let Some(k) = int_from_expr(chk, y)? {
                    return Ok(IExpr::MulR(to_linear_expr(chk, st, x)?.bx(), k));
                }
                var(chk, st)
            }
        };
    }
    var(chk, st)
}

/// The atoms sorted by the converse of `Expr.lt` when there are two or more (`adapter`; `lt :=
/// false`, as `Poly.norm` sorts variables in decreasing order), and the permutation.
fn sorted_atoms<C: ArithHost>(
    chk: &mut Checker<'_, C>,
    st: Atoms,
) -> R<(Vec<ExprId>, Option<FxHashMap<usize, usize>>)> {
    if st.vars.len() <= 1 {
        return Ok((st.vars, None));
    }
    let (atoms, perm) = sort_exprs(chk, &st.vars, false)?;
    Ok((atoms, Some(perm)))
}

fn permuted(e: IExpr, perm: &Option<FxHashMap<usize, usize>>) -> IExpr {
    match perm {
        Some(p) => e.apply_perm(p),
        None => e,
    }
}

/// `eqCnstr? e`: an `Int` equation whose sides are not a variable and a variable or a numeral.
fn eq_cnstr<C: ArithHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
) -> R<Option<(IExpr, IExpr, Vec<ExprId>)>> {
    let mut st = Atoms::default();
    let Some(a) = match_app(chk, e, name!("Eq"), 3, true) else {
        return Ok(None);
    };
    if !is_const_of(chk, a[0], name!("Int"), true) {
        return Ok(None);
    }
    let l = to_linear_expr(chk, &mut st, a[1])?;
    let r = to_linear_expr(chk, &mut st, a[2])?;
    let trivial = matches!(
        (&l, &r),
        (IExpr::Var(_), IExpr::Var(_))
            | (IExpr::Var(_), IExpr::Num(_))
            | (IExpr::Num(_), IExpr::Var(_))
    );
    if trivial {
        return Ok(None);
    }
    let (atoms, perm) = sorted_atoms(chk, st)?;
    Ok(Some((permuted(l, &perm), permuted(r, &perm), atoms)))
}

/// `leCnstr? e`: `≤`, `<`, `≥`, `>` at `Int`'s instances (or `Int.le`/`Int.lt`) as `lhs ≤ rhs`.
fn le_cnstr<C: ArithHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
) -> R<Option<(IExpr, IExpr, Vec<ExprId>)>> {
    let mut st = Atoms::default();
    let one = || IExpr::Num(Integer::ONE);
    let pair = if let Some(a) = match_app(chk, e, name!("Int.le"), 2, true) {
        let l = to_linear_expr(chk, &mut st, a[0])?;
        let r = to_linear_expr(chk, &mut st, a[1])?;
        (l, r)
    } else if let Some(a) = match_app(chk, e, name!("Int.lt"), 2, true) {
        let l = to_linear_expr(chk, &mut st, a[0])?;
        let r = to_linear_expr(chk, &mut st, a[1])?;
        (IExpr::Add(l.bx(), one().bx()), r)
    } else if let Some(a) = match_app(chk, e, name!("LE.le"), 4, true) {
        if !relation_is_of(chk, a[0], name!("Int")) || !is_inst_int(chk, "LE", a[1])? {
            return Ok(None);
        }
        let l = to_linear_expr(chk, &mut st, a[2])?;
        let r = to_linear_expr(chk, &mut st, a[3])?;
        (l, r)
    } else if let Some(a) = match_app(chk, e, name!("LT.lt"), 4, true) {
        if !relation_is_of(chk, a[0], name!("Int")) || !is_inst_int(chk, "LT", a[1])? {
            return Ok(None);
        }
        let l = to_linear_expr(chk, &mut st, a[2])?;
        let r = to_linear_expr(chk, &mut st, a[3])?;
        (IExpr::Add(l.bx(), one().bx()), r)
    } else if let Some(a) = match_app(chk, e, name!("GE.ge"), 4, true) {
        if !relation_is_of(chk, a[0], name!("Int")) || !is_inst_int(chk, "LE", a[1])? {
            return Ok(None);
        }
        let r = to_linear_expr(chk, &mut st, a[3])?;
        let l = to_linear_expr(chk, &mut st, a[2])?;
        (r, l)
    } else if let Some(a) = match_app(chk, e, name!("GT.gt"), 4, true) {
        if !relation_is_of(chk, a[0], name!("Int")) || !is_inst_int(chk, "LT", a[1])? {
            return Ok(None);
        }
        let r = to_linear_expr(chk, &mut st, a[3])?;
        let l = to_linear_expr(chk, &mut st, a[2])?;
        (IExpr::Add(r.bx(), one().bx()), l)
    } else {
        return Ok(None);
    };
    let (atoms, perm) = sorted_atoms(chk, st)?;
    Ok(Some((
        permuted(pair.0, &perm),
        permuted(pair.1, &perm),
        atoms,
    )))
}

/// `dvdCnstr? e`: `k ∣ b` at `Int`'s instance with a literal `k`.
fn dvd_cnstr<C: ArithHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
) -> R<Option<(Integer, IExpr, Vec<ExprId>)>> {
    let mut st = Atoms::default();
    let Some(a) = match_app(chk, e, name!("Dvd.dvd"), 4, true) else {
        return Ok(None);
    };
    if !relation_is_of(chk, a[0], name!("Int")) || !is_inst_int(chk, "Dvd", a[1])? {
        return Ok(None);
    }
    let Some(k) = int_from_expr(chk, a[2])? else {
        return Ok(None);
    };
    let b = to_linear_expr(chk, &mut st, a[3])?;
    let (atoms, perm) = sorted_atoms(chk, st)?;
    Ok(Some((k, permuted(b, &perm), atoms)))
}

// ---------------------------------------------------------------------------------------------
// Arith/Int/Simp.lean

/// A theorem of `Int.Internal.Linear` applied to the context and `args`, then `eagerReflBoolTrue`.
fn linear_thm<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    thm: NameLit,
    atoms: &[ExprId],
    args: &[ExprId],
) -> ExprId {
    let f = mk_const(chk, thm, &[]);
    let ctx = context_expr_of(chk, atoms, true);
    let refl = eager_refl_bool_true(chk);
    let mut all = Vec::with_capacity(args.len() + 2);
    all.push(ctx);
    all.extend_from_slice(args);
    all.push(refl);
    chk.st.mk_apps(f, &all)
}

/// `(r, mkExpectedPropHint h (mkPropEq e r))`
fn answer<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    r: ExprId,
    h: ExprId,
) -> (ExprId, ExprId) {
    let prop = mk_prop_eq(chk, e, r);
    (r, mk_expected_prop_hint(chk, h, prop))
}

/// `Int.simpEq? e`
pub(super) fn simp_eq<C: ArithHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
) -> R<Option<(ExprId, ExprId)>> {
    let Some((a, b, atoms)) = eq_cnstr(chk, e)? else {
        return Ok(None);
    };
    let da = iexpr_denote(chk, &atoms, &a);
    let db = iexpr_denote(chk, &atoms, &b);
    let e = mk_int_eq(chk, da, db);
    let p = sub_norm(&a, &b);
    let ae = iexpr_to_expr(chk, &a);
    let be = iexpr_to_expr(chk, &b);
    if p.mons.is_empty() && !p.c.is_zero() {
        let r = mk_const(chk, name!("False"), &[]);
        let h = linear_thm(
            chk,
            arith_theorem!("Int.Internal.Linear.eq_eq_false"),
            &atoms,
            &[ae, be],
        );
        return Ok(Some(answer(chk, e, r, h)));
    }
    if p.mons.is_empty() {
        let r = mk_const(chk, name!("True"), &[]);
        let h = linear_thm(
            chk,
            arith_theorem!("Int.Internal.Linear.eq_eq_true"),
            &atoms,
            &[ae, be],
        );
        return Ok(Some(answer(chk, e, r, h)));
    }
    let normal = poly_to_iexpr(&p) == a && b == IExpr::Num(Integer::ZERO);
    if normal && crate::rules::NORMAL_EQ_STAYS {
        return Ok(None);
    }
    let one = Integer::ONE;
    // `.add 1 x (.add (-1) y (.num 0))`
    if p.mons.len() == 2 && p.mons[0].0 == one && p.mons[1].0 == -one.clone() && p.c.is_zero() {
        let (x, y) = (p.mons[0].1, p.mons[1].1);
        let r = mk_int_eq(chk, atoms[x], atoms[y]);
        if crate::defeq::eqv(chk, r, e) {
            return Ok(None);
        }
        let xe = mk_nat_lit(chk, &Natural::from(x));
        let ye = mk_nat_lit(chk, &Natural::from(y));
        let h = linear_thm(
            chk,
            arith_theorem!("Int.Internal.Linear.norm_eq_var"),
            &atoms,
            &[ae, be, xe, ye],
        );
        return Ok(Some(answer(chk, e, r, h)));
    }
    // `.add 1 x (.num k)`
    if p.mons.len() == 1 && p.mons[0].0 == one {
        let x = p.mons[0].1;
        let nk = -p.c.clone();
        let nke = int_to_expr(chk, &nk);
        let r = mk_int_eq(chk, atoms[x], nke);
        if crate::defeq::eqv(chk, r, e) {
            return Ok(None);
        }
        let xe = mk_nat_lit(chk, &Natural::from(x));
        let nke = int_to_expr(chk, &nk);
        let h = linear_thm(
            chk,
            arith_theorem!("Int.Internal.Linear.norm_eq_var_const"),
            &atoms,
            &[ae, be, xe, nke],
        );
        return Ok(Some(answer(chk, e, r, h)));
    }
    if normal {
        return Ok(None);
    }
    let k = poly_gcd_coeffs_prime(&p);
    let zero = int_to_expr(chk, &Integer::ZERO);
    if k == Natural::ONE {
        let dp = ipoly_denote(chk, &atoms, &p);
        let r = mk_int_eq(chk, dp, zero);
        let pe = ipoly_to_expr(chk, &p);
        let h = linear_thm(
            chk,
            arith_theorem!("Int.Internal.Linear.norm_eq"),
            &atoms,
            &[ae, be, pe],
        );
        return Ok(Some(answer(chk, e, r, h)));
    }
    let ki = Integer::from(k);
    if p.c.ediv_emod(&ki).1.is_zero() {
        let p = poly_div(&ki, &p);
        let dp = ipoly_denote(chk, &atoms, &p);
        let r = mk_int_eq(chk, dp, zero);
        let pe = ipoly_to_expr(chk, &p);
        let ke = int_to_expr(chk, &ki);
        let h = linear_thm(
            chk,
            arith_theorem!("Int.Internal.Linear.norm_eq_coeff"),
            &atoms,
            &[ae, be, pe, ke],
        );
        return Ok(Some(answer(chk, e, r, h)));
    }
    let r = mk_const(chk, name!("False"), &[]);
    let ke = int_to_expr(chk, &ki);
    let h = linear_thm(
        chk,
        arith_theorem!("Int.Internal.Linear.eq_eq_false_of_divCoeff"),
        &atoms,
        &[ae, be, ke],
    );
    Ok(Some(answer(chk, e, r, h)))
}

/// `Int.simpLe? e checkIfModified`
fn simp_le<C: ArithHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    check_if_modified: bool,
) -> R<Option<(ExprId, ExprId)>> {
    // `e.isAppOf ``LE.le && checkIfModified`
    let le = name(chk, name!("LE.le"));
    let check = check_if_modified
        && matches!(chk.st.expr_view(chk.st.app_head(e)), ExprView::Const(c, _) if c == le);
    let Some((a, b, atoms)) = le_cnstr(chk, e)? else {
        return Ok(None);
    };
    let da = iexpr_denote(chk, &atoms, &a);
    let db = iexpr_denote(chk, &atoms, &b);
    let e = mk_int_le(chk, da, db);
    let p = sub_norm(&a, &b);
    let ae = iexpr_to_expr(chk, &a);
    let be = iexpr_to_expr(chk, &b);
    if p.mons.is_empty() && p.c > Integer::ZERO {
        let r = mk_const(chk, name!("False"), &[]);
        let h = linear_thm(
            chk,
            arith_theorem!("Int.Internal.Linear.le_eq_false"),
            &atoms,
            &[ae, be],
        );
        return Ok(Some(answer(chk, e, r, h)));
    }
    if p.mons.is_empty() {
        let r = mk_const(chk, name!("True"), &[]);
        let h = linear_thm(
            chk,
            arith_theorem!("Int.Internal.Linear.le_eq_true"),
            &atoms,
            &[ae, be],
        );
        return Ok(Some(answer(chk, e, r, h)));
    }
    if check && poly_to_iexpr(&p) == a && b == IExpr::Num(Integer::ZERO) {
        return Ok(None);
    }
    let k = poly_gcd_coeffs_prime(&p);
    let zero = int_to_expr(chk, &Integer::ZERO);
    if k == Natural::ONE {
        let dp = ipoly_denote(chk, &atoms, &p);
        let r = mk_int_le(chk, dp, zero);
        let pe = ipoly_to_expr(chk, &p);
        let h = linear_thm(
            chk,
            arith_theorem!("Int.Internal.Linear.norm_le"),
            &atoms,
            &[ae, be, pe],
        );
        return Ok(Some(answer(chk, e, r, h)));
    }
    let ki = Integer::from(k);
    let tight = !p.c.ediv_emod(&ki).1.is_zero();
    let p = poly_div(&ki, &p);
    let dp = ipoly_denote(chk, &atoms, &p);
    let r = mk_int_le(chk, dp, zero);
    let pe = ipoly_to_expr(chk, &p);
    let ke = int_to_expr(chk, &ki);
    let thm = if tight {
        arith_theorem!("Int.Internal.Linear.norm_le_coeff_tight")
    } else {
        arith_theorem!("Int.Internal.Linear.norm_le_coeff")
    };
    let h = linear_thm(chk, thm, &atoms, &[ae, be, pe, ke]);
    Ok(Some(answer(chk, e, r, h)))
}

/// `Int.simpRel? e`: a negated `Int` relation turned into a `≤` first (`Int.not_le_eq`, …).
pub(super) fn simp_rel<C: ArithHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
) -> R<Option<(ExprId, ExprId)>> {
    // `e.not?`
    if !is_syntactic_not(chk, e) {
        return simp_le(chk, e, true);
    }
    let ExprView::App(_, arg) = chk.st.expr_view(e) else {
        unreachable!("`Not p`")
    };
    let one = int_to_expr(chk, &Integer::ONE);
    let mut new: Option<(ExprId, ExprId)> = None;
    for (rel, thm) in [
        (name!("LE.le"), name!("Int.not_le_eq")),
        (name!("GE.ge"), name!("Int.not_ge_eq")),
        (name!("LT.lt"), name!("Int.not_lt_eq")),
        (name!("GT.gt"), name!("Int.not_gt_eq")),
    ] {
        let Some(a) = match_app(chk, arg, rel, 4, true) else {
            continue;
        };
        // `let_expr Int ← α | pure ()`
        if !is_const_of(chk, a[0], name!("Int"), true) {
            break;
        }
        let (lhs, rhs) = (a[2], a[3]);
        let e_new = match rel.text() {
            "LE.le" => {
                let s = mk_int_bin(chk, "add", rhs, one);
                mk_int_le(chk, s, lhs)
            }
            "GE.ge" => {
                let s = mk_int_bin(chk, "add", lhs, one);
                mk_int_le(chk, s, rhs)
            }
            "LT.lt" => mk_int_le(chk, rhs, lhs),
            _ => mk_int_le(chk, lhs, rhs),
        };
        let t = mk_const(chk, thm, &[]);
        let h1 = chk.st.mk_apps(t, &[lhs, rhs]);
        new = Some((e_new, h1));
        break;
    }
    let Some((e_new, h1)) = new else {
        return Ok(None);
    };
    let Some((e_new2, h2)) = simp_le(chk, e_new, false)? else {
        return Ok(Some((e_new, h1)));
    };
    let one_l = level_one(chk);
    let trans = mk_const(chk, name!("Eq.trans"), &[one_l]);
    let prop = chk.st.mk_sort(LevelId::ZERO);
    let h = chk.st.mk_apps(trans, &[prop, e, e_new, e_new2, h1, h2]);
    Ok(Some((e_new2, h)))
}

/// `Int.simpDvd? e`
pub(super) fn simp_dvd<C: ArithHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
) -> R<Option<(ExprId, ExprId)>> {
    let Some((d, ex, atoms)) = dvd_cnstr(chk, e)? else {
        return Ok(None);
    };
    if d.is_zero() {
        return Ok(None);
    }
    let de = int_to_expr(chk, &d);
    let dex = iexpr_denote(chk, &atoms, &ex);
    let lhs = mk_int_dvd(chk, de, dex);
    let p = ex.norm();
    let g = poly_gcd_coeffs(&p, &d);
    let exe = iexpr_to_expr(chk, &ex);
    if p.c.ediv_emod(&g).1.is_zero() {
        let p = poly_div(&g, &p);
        let d2 = d.ediv_emod(&g).0;
        if ex == poly_to_iexpr(&p) {
            return Ok(None);
        }
        let d2e = int_to_expr(chk, &d2);
        let dp = ipoly_denote(chk, &atoms, &p);
        let rhs = mk_int_dvd(chk, d2e, dp);
        let pe = ipoly_to_expr(chk, &p);
        let de = int_to_expr(chk, &d);
        let h = if g == Integer::ONE {
            linear_thm(
                chk,
                arith_theorem!("Int.Internal.Linear.norm_dvd"),
                &atoms,
                &[de, exe, pe],
            )
        } else {
            let d2e = int_to_expr(chk, &d2);
            let ge = int_to_expr(chk, &g);
            linear_thm(
                chk,
                arith_theorem!("Int.Internal.Linear.norm_dvd_gcd"),
                &atoms,
                &[de, exe, d2e, pe, ge],
            )
        };
        return Ok(Some(answer(chk, lhs, rhs, h)));
    }
    let rhs = mk_const(chk, name!("False"), &[]);
    let de = int_to_expr(chk, &d);
    let h = linear_thm(
        chk,
        arith_theorem!("Int.Internal.Linear.dvd_eq_false"),
        &atoms,
        &[de, exe],
    );
    Ok(Some(answer(chk, lhs, rhs, h)))
}

/// `Int.simpExpr? lhs`: the term rewritten to its normal polynomial's (`Expr.eq_of_norm_eq`).
pub(super) fn simp_expr<C: ArithHost>(
    chk: &mut Checker<'_, C>,
    lhs: ExprId,
) -> R<Option<(ExprId, ExprId)>> {
    // `toLinearExpr lhs`: the atoms sorted unless there is exactly one.
    let mut st = Atoms::default();
    let e = to_linear_expr(chk, &mut st, lhs)?;
    let (atoms, perm) = sorted_atoms(chk, st)?;
    let e = permuted(e, &perm);
    let p = e.norm();
    let e2 = poly_to_iexpr(&p);
    if e == e2 {
        return Ok(None);
    }
    let ee = iexpr_to_expr(chk, &e);
    let pe = ipoly_to_expr(chk, &p);
    let h = linear_thm(
        chk,
        arith_theorem!("Int.Internal.Linear.Expr.eq_of_norm_eq"),
        &atoms,
        &[ee, pe],
    );
    let l = iexpr_denote(chk, &atoms, &e);
    let r = ipoly_denote(chk, &atoms, &p);
    let ty = mk_int_eq(chk, l, r);
    Ok(Some((r, mk_expected_prop_hint(chk, h, ty))))
}
