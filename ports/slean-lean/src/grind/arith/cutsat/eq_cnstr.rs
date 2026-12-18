//! Port of Lean v4.34.1's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/EqCnstr.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): cutsat's equalities (eliminated eagerly,
//! substituted into every stored constraint), disequalities, the nonlinear terms an
//! elimination linearizes, the core's equalities and disequalities, and the internalization of
//! `Int`, `Nat` and `ToInt` terms.
//!
//! Safe code over lean-types handles and lean-containers;
//! entries from export!.

use super::le_cnstr::{self, is_neg_eq};
use super::nat::{is_nat_term, mk_nat_var, nat_to_int};
use super::norm::to_linear_expr;
use super::to_int::{
    ToIntM, get_to_int_id_q, get_to_int_term_type_q, is_to_int_term, to_int, to_int_q,
};
use super::util::poly_norm_comm_ring_q as norm_comm_ring_q;
use super::util::{
    CUTSAT_EXT, add_occ, at, diseq_is_trivial, diseq_pp, diseq_satisfied, eq_is_trivial, eq_pp,
    eq_satisfied, gcd_coeffs_prime, get, get_var, has_var, idx, inconsistent, is_int_term, modify,
    poly_find_var_to_subst, poly_is_sorted, poly_pp, poly_update_occs, reset_assignment_from,
    var_map,
};
use super::var::{mk_var, to_poly};
use crate::core::rt::message::{indent_expr, of_text};
use crate::grind::handles::{
    Res, config, meta, panic_m, sym, throw_error, trace, with_inc_rec_depth,
};
use crate::m;
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::{Int, Nat, Value};
use lean_types::init::data::int::linear::{Expr as LinExpr, Poly, PolyView};
use lean_types::init::prelude::Name;
use lean_types::lean::data::l_bool::LBool;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::arith::cutsat::to_int_info::ToIntTermInfo;
use lean_types::lean::meta::tactic::grind::arith::cutsat::types::{
    DiseqCnstr, DiseqCnstrProof, DvdCnstr, DvdCnstrProof, EqCnstr, EqCnstrProof, LeCnstr,
    LeCnstrProof, UnsatProof,
};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{LArray, List, Option as LOption, Prod};
use slean_init::arith::init::data::int::linear as poly_ops;
use slean_rt::containers::{
    PersistentArrayExt, PersistentHashMapExt, PersistentHashSetExt, TreeSetExt,
};

name! {
    CLS_SUBST = "grind.debug.lia.subst",
    CLS_ASSERT = "grind.lia.assert",
    CLS_UNSAT = "grind.lia.assert.unsat",
    CLS_TRIVIAL = "grind.lia.assert.trivial",
    CLS_STORE = "grind.lia.assert.store",
    CLS_ELIM_EQ = "grind.debug.lia.elimEq",
    CLS_INTERNALIZE = "grind.debug.lia.internalize",
    CLS_TO_INT = "grind.debug.lia.toInt",
    HADD = "HAdd.hAdd",
    HSUB = "HSub.hSub",
    HMUL = "HMul.hMul",
    HDIV = "HDiv.hDiv",
    HMOD = "HMod.hMod",
    HPOW = "HPow.hPow",
    OF_NAT = "OfNat.ofNat",
    NEG = "Neg.neg",
    NAT_ABS = "Int.natAbs",
    TO_NAT = "Int.toNat",
    NAT_CAST = "NatCast.natCast",
    FIN = "Fin",
    FIN_VAL = "Fin.val",
    FIN_MK = "Fin.mk",
    TO_INT_TO_INT = "Lean.Grind.ToInt.toInt",
    EQ = "Eq",
    NAT = "Nat",
    INT = "Int",
    LE = "LE.le",
    DVD = "Dvd.dvd",
    OF_EQ = "Nat.ToInt.of_eq",
    OF_DISEQ = "Nat.ToInt.of_diseq",
    EMOD_ZERO = "Int.emod_zero",
    EDIV_ZERO = "Int.ediv_zero",
    EMOD_ONE = "Int.emod_one",
    EDIV_ONE = "Int.ediv_one",
    EMOD_MINUS_ONE = "Int.emod_minus_one",
    EDIV_MINUS_ONE = "Int.ediv_minus_one",
    EDIV_EMOD = "Int.Internal.Linear.ediv_emod",
    EMOD_NONNEG = "Int.Internal.Linear.emod_nonneg",
    EMOD_LE = "Int.Internal.Linear.emod_le",
    OF_NAT_NAT_ABS = "Lean.Omega.Int.ofNat_natAbs",
    OF_NAT_TO_NAT = "Nat.ToInt.ofNat_toNat",
    NAT_CAST_SUB = "Int.Internal.Linear.natCast_sub",
}

fn int(n: i64) -> Int {
    Int::from_i64(n)
}

fn konst(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

fn apps(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}

fn eager_refl_bool_true() -> Expr {
    Expr::cast_ref(lean_glue::globals::EAGER_REFL_BOOL_TRUE.get()).clone()
}

fn int_msg(k: &Int) -> lean_types::lean::message::MessageData {
    of_text(&k.to_string())
}

type Bounds = PersistentArray<PersistentArray<LeCnstr>>;
type Diseqs = PersistentArray<PersistentArray<DiseqCnstr>>;
type Dvds = PersistentArray<LOption<DvdCnstr>>;
type ElimEqs = PersistentArray<LOption<EqCnstr>>;
type Occurs = PersistentArray<TreeSet<Nat>>;
type NonlinearOccs = PersistentHashMap<Nat, List<Nat>>;
type NatToIntMap = PersistentHashMap<ExprPtr, Prod<Expr, Expr>>;
type NatDef = PersistentHashMap<ExprPtr, Nat>;
type DivMod = PersistentHashSet<Prod<Expr, Int>>;
type ToIntTermMap = PersistentHashMap<ExprPtr, ToIntTermInfo>;
type ToIntVarMap = PersistentHashMap<ExprPtr, Expr>;

// ----- substitution

/// `Poly.substVar p` (private): `(x, c, p')` with `x` eliminated from `p` by `c`.
fn subst_var(g: &mut GoalM<'_>, p: &Poly) -> Res<Option<(Nat, EqCnstr, Poly)>> {
    let Some(r) = poly_find_var_to_subst(g, p.clone())?.get().cloned() else {
        return Ok(None);
    };
    let (a, rest) = (r.fst().clone(), r.snd().clone());
    let (x, c) = (rest.fst().clone(), rest.snd().clone());
    let b = poly_ops::coeff(c.p(), &x);
    let p2 = poly_ops::combine(
        poly_ops::mul(p.clone(), &b.neg()),
        poly_ops::mul(c.p().clone(), &a),
    );
    trace(g, CLS_SUBST.get(), |g| {
        let pp = poly_pp(g, p.clone())?;
        let v = get_var(g, &x)?;
        let cp = eq_pp(g, c.clone())?;
        let p2p = poly_pp(g, p2.clone())?;
        Ok(m!(
            pp,
            ", ",
            int_msg(&a),
            ", ",
            v,
            ", ",
            cp,
            ", ",
            int_msg(&b),
            ", ",
            p2p
        ))
    })?;
    Ok(Some((x, c, p2)))
}

/// `EqCnstr.norm c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.EqCnstr.norm")]
pub fn eq_norm(c: EqCnstr) -> EqCnstr {
    if poly_is_sorted(c.p()) {
        c
    } else {
        EqCnstr::mk(poly_ops::poly_norm(c.p().clone()), EqCnstrProof::norm(c))
    }
}

/// `DiseqCnstr.norm c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr.norm")]
pub fn diseq_norm(c: DiseqCnstr) -> DiseqCnstr {
    if poly_is_sorted(c.p()) {
        c
    } else {
        DiseqCnstr::mk(poly_ops::poly_norm(c.p().clone()), DiseqCnstrProof::norm(c))
    }
}

/// `DiseqCnstr.applyEq a x c₁ b c₂`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr.applyEq", boxed, red_arg(x0 borrowed, x1, x2, x3 borrowed, x4, x5 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, x14 borrowed, void), red_arg_boxed)]
pub fn diseq_apply_eq(
    g: &mut GoalM<'_>,
    a: &Int,
    x: Nat,
    c1: EqCnstr,
    b: &Int,
    c2: DiseqCnstr,
) -> Res<DiseqCnstr> {
    let p = poly_ops::combine(
        poly_ops::mul(c1.p().clone(), b),
        poly_ops::mul(c2.p().clone(), &a.neg()),
    );
    trace(g, CLS_SUBST.get(), |g| {
        let v = get_var(g, &x)?;
        let p1 = eq_pp(g, c1.clone())?;
        let p2 = diseq_pp(g, c2.clone())?;
        Ok(m!(v, ", ", p1, ", ", p2))
    })?;
    Ok(DiseqCnstr::mk(p, DiseqCnstrProof::subst(x, c1, c2)))
}

/// `DiseqCnstr.applySubsts c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr.applySubsts", owned_slots = [8], boxed)]
pub fn diseq_apply_substs(g: &mut GoalM<'_>, c: DiseqCnstr) -> Res<DiseqCnstr> {
    with_inc_rec_depth(g, |g| {
        let Some((x, c1, p)) = subst_var(g, c.p())? else {
            return Ok(c);
        };
        trace(g, CLS_SUBST.get(), |g| {
            let v = get_var(g, &x)?;
            let cp = diseq_pp(g, c.clone())?;
            let c1p = eq_pp(g, c1.clone())?;
            Ok(m!(v, ", ", cp, ", ", c1p))
        })?;
        diseq_apply_substs(g, DiseqCnstr::mk(p, DiseqCnstrProof::subst(x, c1, c)))
    })
}

/// `DiseqCnstr.findLe c` (private): a bound refined by `c` (`p ≤ 0 → p ≠ 0 → p + 1 ≤ 0`).
fn diseq_find_le(g: &mut GoalM<'_>, c: &DiseqCnstr) -> Res<bool> {
    let PolyView::Add { v: x, .. } = c.p().view() else {
        super::util::diseq_throw_unexpected(g, c.clone())?;
        return Ok(false);
    };
    let s = get(g)?;
    for at_lower in [true, false] {
        let cs = if at_lower {
            at(Bounds::cast_ref(s.lowers()), idx(x))
        } else {
            at(Bounds::cast_ref(s.uppers()), idx(x))
        };
        let found = cs.foldl(None, |found, c2: &LeCnstr| {
            found.or_else(|| {
                (lean_types::derive::beq(c.p(), c2.p()) || is_neg_eq(c.p(), c2.p()))
                    .then(|| c2.clone())
            })
        });
        if let Some(c2) = found {
            le_cnstr::erase(g, c2.clone())?;
            let p = poly_ops::add_const(c2.p().clone(), &int(1));
            le_cnstr::assert(g, LeCnstr::mk(p, LeCnstrProof::of_le_diseq(c2, c.clone())))?;
            return Ok(true);
        }
    }
    Ok(false)
}

/// `a.modify x (·.push c)` / `a.set x v` of an array of arrays.
fn push_at<T: Value>(
    a: PersistentArray<PersistentArray<T>>,
    x: &Nat,
    c: T,
) -> PersistentArray<PersistentArray<T>> {
    let cs = at(&a, idx(x)).push(c);
    crate::data::data::persistent_array::set(a, x, cs)
}

/// `DiseqCnstr.assert c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr.assert", boxed)]
pub fn diseq_assert(g: &mut GoalM<'_>, c: DiseqCnstr) -> Res<()> {
    if inconsistent(g)? {
        return Ok(());
    }
    trace(g, CLS_ASSERT.get(), |g| diseq_pp(g, c.clone()))?;
    let c = diseq_apply_substs(g, diseq_norm(c))?;
    if poly_ops::is_unsat_diseq(c.p()) {
        trace(g, CLS_UNSAT.get(), |g| diseq_pp(g, c.clone()))?;
        crate::grind::arith::cutsat::proof::set_inconsistent_safe(g, UnsatProof::diseq(c))?;
        return Ok(());
    }
    if diseq_is_trivial(&c) {
        trace(g, CLS_TRIVIAL.get(), |g| diseq_pp(g, c.clone()))?;
        return Ok(());
    }
    let k = poly_ops::gcd_coeffs(c.p(), poly_ops::get_const(c.p()));
    let c = if k == int(1) {
        c
    } else {
        DiseqCnstr::mk(
            poly_ops::div(&k, c.p().clone()),
            DiseqCnstrProof::div_coeffs(c),
        )
    };
    if diseq_find_le(g, &c)? {
        return Ok(());
    }
    let PolyView::Add { v: x, .. } = c.p().view() else {
        super::util::diseq_throw_unexpected(g, c.clone())?;
        return Ok(());
    };
    let x = x.clone();
    poly_update_occs(g, c.p().clone())?;
    trace(g, CLS_STORE.get(), |g| diseq_pp(g, c.clone()))?;
    let c2 = c.clone();
    modify(g, |s| {
        let d = push_at(Diseqs::from_obj(s.diseqs().clone()), &x, c2);
        s.with_diseqs(d.into_obj())
    });
    if diseq_satisfied(g, c)? == LBool::False {
        reset_assignment_from(g, x)?;
    }
    Ok(())
}

/// `Poly.pickVarToElim? p`: the monomial with the smallest absolute coefficient (a unit one
/// stops the search).
#[lean_obj::lean_export("Int.Internal.Linear.Poly.pickVarToElim?")]
pub fn pick_var_to_elim_q(p: Poly) -> LOption<Prod<Int, Nat>> {
    match pick_var(&p) {
        Some((k, x)) => LOption::some(Prod::new(k, x)),
        None => LOption::none(),
    }
}

fn pick_var(p: &Poly) -> Option<(Int, Nat)> {
    let PolyView::Add { k, v: x, p } = p.view() else {
        return None;
    };
    let (mut k, mut x, mut p) = (k.clone(), x.clone(), p);
    loop {
        if k == int(1) || k == int(-1) {
            return Some((k, x));
        }
        match p.view() {
            PolyView::Num { .. } => return Some((k, x)),
            PolyView::Add {
                k: k2,
                v: x2,
                p: rest,
            } => {
                if k2.nat_abs() < k.nat_abs() {
                    k = k2.clone();
                    x = x2.clone();
                }
                p = rest;
            }
        }
    }
}

/// `EqCnstr.applySubsts c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.EqCnstr.applySubsts", owned_slots = [8], boxed)]
pub fn eq_apply_substs(g: &mut GoalM<'_>, c: EqCnstr) -> Res<EqCnstr> {
    with_inc_rec_depth(g, |g| {
        let Some((x, c1, p)) = subst_var(g, c.p())? else {
            return Ok(c);
        };
        trace(g, CLS_SUBST.get(), |g| {
            let v = get_var(g, &x)?;
            let cp = eq_pp(g, c.clone())?;
            let c1p = eq_pp(g, c1.clone())?;
            Ok(m!(v, ", ", cp, ", ", c1p))
        })?;
        eq_apply_substs(g, EqCnstr::mk(p, EqCnstrProof::subst(x, c1, c)))
    })
}

// ----- substituting an elimination into the stored constraints

/// `updateDvdCnstr a x c y` (private).
fn update_dvd_cnstr(g: &mut GoalM<'_>, a: &Int, x: &Nat, c: &EqCnstr, y: &Nat) -> Res<()> {
    let Some(c2) = at(Dvds::cast_ref(get(g)?.dvds()), idx(y)).get().cloned() else {
        return Ok(());
    };
    let b = poly_ops::coeff(c2.p(), x);
    if b == int(0) {
        return Ok(());
    }
    let y2 = y.clone();
    modify(g, |s| {
        let d = crate::data::data::persistent_array::set(
            Dvds::from_obj(s.dvds().clone()),
            &y2,
            LOption::none(),
        );
        s.with_dvds(d.into_obj())
    });
    let c2 = super::dvd_cnstr::apply_eq(g, a, x, c, &b, &c2)?;
    super::dvd_cnstr::assert(g, c2)
}

/// `split cs (·.p.coeff x)`: the constraints without `x`, and the others with `x`'s coefficient.
fn split_by_coeff<T: Value>(
    cs: &PersistentArray<T>,
    p: impl Fn(&T) -> Poly,
    x: &Nat,
) -> (PersistentArray<T>, Vec<(Int, T)>) {
    cs.foldl(
        (PersistentArray::empty(), Vec::new()),
        |(kept, mut todo), c| {
            let b = poly_ops::coeff(&p(c), x);
            if b == int(0) {
                (kept.push(c.clone()), todo)
            } else {
                todo.push((b, c.clone()));
                (kept, todo)
            }
        },
    )
}

/// `updateLeCnstrs a x c₁ todo` (private).
fn update_le_cnstrs(
    g: &mut GoalM<'_>,
    a: &Int,
    x: &Nat,
    c1: &EqCnstr,
    todo: Vec<(Int, LeCnstr)>,
) -> Res<()> {
    for (b, c2) in todo {
        let c2 = le_cnstr::apply_eq(g, a, x.clone(), c1.clone(), &b, c2)?;
        le_cnstr::assert(g, c2)?;
        if inconsistent(g)? {
            return Ok(());
        }
    }
    Ok(())
}

/// `updateLowers a x c y` / `updateUppers a x c y` (private).
fn update_bounds(
    g: &mut GoalM<'_>,
    a: &Int,
    x: &Nat,
    c: &EqCnstr,
    y: &Nat,
    lowers: bool,
) -> Res<()> {
    if inconsistent(g)? {
        return Ok(());
    }
    let s = get(g)?;
    let cs = if lowers {
        at(Bounds::cast_ref(s.lowers()), idx(y))
    } else {
        at(Bounds::cast_ref(s.uppers()), idx(y))
    };
    drop(s);
    let (kept, todo) = split_by_coeff(&cs, |c: &LeCnstr| c.p().clone(), x);
    let y2 = y.clone();
    modify(g, |s| {
        if lowers {
            let b = crate::data::data::persistent_array::set(
                Bounds::from_obj(s.lowers().clone()),
                &y2,
                kept,
            );
            s.with_lowers(b.into_obj())
        } else {
            let b = crate::data::data::persistent_array::set(
                Bounds::from_obj(s.uppers().clone()),
                &y2,
                kept,
            );
            s.with_uppers(b.into_obj())
        }
    });
    update_le_cnstrs(g, a, x, c, todo)
}

/// `updateDiseqs a x c y` (private).
fn update_diseqs(g: &mut GoalM<'_>, a: &Int, x: &Nat, c: &EqCnstr, y: &Nat) -> Res<()> {
    if inconsistent(g)? {
        return Ok(());
    }
    let cs = at(Diseqs::cast_ref(get(g)?.diseqs()), idx(y));
    let (kept, todo) = split_by_coeff(&cs, |c: &DiseqCnstr| c.p().clone(), x);
    let y2 = y.clone();
    modify(g, |s| {
        let d = crate::data::data::persistent_array::set(
            Diseqs::from_obj(s.diseqs().clone()),
            &y2,
            kept,
        );
        s.with_diseqs(d.into_obj())
    });
    for (b, c2) in todo {
        let c2 = diseq_apply_eq(g, a, x.clone(), c.clone(), &b, c2)?;
        diseq_assert(g, c2)?;
        if inconsistent(g)? {
            return Ok(());
        }
    }
    Ok(())
}

/// `isVarEqConst? y` (private): `(k, c)` when `y` was eliminated by `c : a*y + b = 0` with
/// `a ∣ b` (`y = k`).
fn is_var_eq_const(g: &mut GoalM<'_>, y: &Nat) -> Res<Option<(Int, EqCnstr)>> {
    let Some(c) = at(super::util::elim_eqs(&get(g)?), idx(y)).get().cloned() else {
        return Ok(None);
    };
    let PolyView::Add { k: k1, p, .. } = c.p().view() else {
        return Ok(None);
    };
    let PolyView::Num { k: k2 } = p.view() else {
        return Ok(None);
    };
    if k2.emod(k1) != int(0) {
        return Ok(None);
    }
    Ok(Some((k2.neg().ediv(k1), c)))
}

/// `isExprEqConst? e` (private).
fn is_expr_eq_const(g: &mut GoalM<'_>, e: &Expr) -> Res<Option<(Int, EqCnstr)>> {
    let Some(x) = var_map(&get(g)?).find(&ExprPtr::mk(e.clone())).cloned() else {
        return Ok(None);
    };
    is_var_eq_const(g, &x)
}

/// `PropagateMul.State`.
struct MulState {
    a: Option<Expr>,
    k: Int,
    cs: Vec<Prod<Expr, Prod<Int, EqCnstr>>>,
    n: usize,
}

/// `propagateNonlinearMul x` (private): `x`'s product linearized when at most one factor is
/// unknown.
fn propagate_nonlinear_mul(g: &mut GoalM<'_>, x: &Nat) -> Res<bool> {
    let e = get_var(g, x)?;
    let mut st = MulState {
        a: None,
        k: int(1),
        cs: Vec::new(),
        n: 0,
    };
    mul_go(g, &e, &mut st)?;
    let MulState { a, k, cs, n } = st;
    let cs = LArray::from_vec(cs);
    if k == int(0) || n == 0 {
        let p = Poly::add(int(1), x.clone(), Poly::num(k.neg()));
        eq_assert(g, EqCnstr::mk(p, EqCnstrProof::mul(LOption::none(), cs)))?;
        return Ok(true);
    }
    if n > 1 {
        return Ok(false);
    }
    let Some(a) = a else {
        return panic_m(
            "PANIC at _private.Lean.Meta.Tactic.Grind.Arith.Cutsat.EqCnstr.0.Lean.Meta.Grind.Arith.Cutsat.propagateNonlinearMul Lean.Meta.Tactic.Grind.Arith.Cutsat.EqCnstr:204:23: unreachable code has been reached",
        );
    };
    let y = mk_var(g, a.clone())?;
    let p = Poly::add(int(1), x.clone(), Poly::add(k.neg(), y, Poly::num(int(0))));
    eq_assert(g, EqCnstr::mk(p, EqCnstrProof::mul(LOption::some(a), cs)))?;
    Ok(true)
}

fn mul_go_var(g: &mut GoalM<'_>, e: &Expr, st: &mut MulState) -> Res<()> {
    if let Some((k2, c)) = is_expr_eq_const(g, e)? {
        st.k = st.k.mul(&k2);
        st.cs.push(Prod::new(e.clone(), Prod::new(k2, c)));
    } else if st.n == 0 {
        st.a = Some(e.clone());
        st.n = 1;
    } else {
        st.n += 1;
    }
    Ok(())
}

fn mul_go(g: &mut GoalM<'_>, e: &Expr, st: &mut MulState) -> Res<()> {
    let (head, args) = spine(e);
    let Some([_, _, _, i, a, b]) = app_of(&head, &args, HMUL.get(), 6) else {
        return mul_go_var(g, e, st);
    };
    if crate::meta::inst_testers::exports::int_s_is_inst_h_mul_int(meta(g), i.clone())? {
        mul_go(g, a, st)?;
        mul_go(g, b, st)
    } else {
        mul_go_var(g, e, st)
    }
}

/// `propagateNonlinearDiv x` / `propagateNonlinearMod x` (private): `a / k` and `a % k` once the
/// divisor is known to be the constant `k`.
fn propagate_nonlinear_div_mod(g: &mut GoalM<'_>, x: &Nat, div: bool) -> Res<bool> {
    let e = get_var(g, x)?;
    let (head, args) = spine(&e);
    let op = if div { HDIV.get() } else { HMOD.get() };
    let Some([_, _, _, i, a, b]) = app_of(&head, &args, op, 6) else {
        return Ok(false);
    };
    let ok = if div {
        crate::meta::inst_testers::exports::int_s_is_inst_h_div_int(meta(g), i.clone())?
    } else {
        crate::meta::inst_testers::exports::int_s_is_inst_h_mod_int(meta(g), i.clone())?
    };
    if !ok {
        return Ok(false);
    }
    let Some((k, c)) = is_expr_eq_const(g, b)? else {
        return Ok(false);
    };
    let proof = |y: LOption<Nat>, c: EqCnstr| {
        if div {
            EqCnstrProof::div(k.clone(), y, c)
        } else {
            EqCnstrProof::r#mod(k.clone(), y, c)
        }
    };
    let c2 = if let Some(av) =
        crate::meta::lit_values::exports::get_int_value_q(meta(g), a.clone())?
            .get()
            .cloned()
    {
        let v = if div { av.ediv(&k) } else { av.emod(&k) };
        EqCnstr::mk(
            Poly::add(int(1), x.clone(), Poly::num(v.neg())),
            proof(LOption::none(), c),
        )
    } else {
        let t = if div {
            crate::data::vocab::expr3::mk_int_div(
                a.clone(),
                crate::data::vocab::expr3::mk_int_lit(&k),
            )
        } else {
            crate::data::vocab::expr3::mk_int_mod(
                a.clone(),
                crate::data::vocab::expr3::mk_int_lit(&k),
            )
        };
        let t = crate::sym::sym_m::share_common(sym(g), t)?;
        let generation = crate::grind::goal_types::get_generation(g, &e)?;
        crate::grind::internalize::internalize_impl(g, t.clone(), generation, LOption::none())?;
        let y = mk_var(g, t)?;
        let p = Poly::add(
            int(1),
            x.clone(),
            Poly::add(int(-1), y.clone(), Poly::num(int(0))),
        );
        EqCnstr::mk(p, proof(LOption::some(y), c))
    };
    eq_assert(g, c2)?;
    Ok(true)
}

/// `checkExp k` (`Grind.Arith.checkExp`, `OptionT GrindM Unit` run): false (after reporting) when
/// `k` exceeds the exponent threshold.
fn check_exp(g: &mut GoalM<'_>, k: &Nat) -> Res<bool> {
    Ok(crate::grind::arith::eval_num::check_exp(crate::grind::handles::grind(g), k)?.is_some())
}

/// `propagateNonlinearPow x` (private): `a ^ b` once both are known constants.
fn propagate_nonlinear_pow(g: &mut GoalM<'_>, x: &Nat) -> Res<bool> {
    let e = get_var(g, x)?;
    let (head, args) = spine(&e);
    let Some([_, _, _, i, a, b]) = app_of(&head, &args, HPOW.get(), 6) else {
        return Ok(false);
    };
    if !crate::meta::inst_testers::exports::int_s_is_inst_h_pow_int(meta(g), i.clone())? {
        return Ok(false);
    }
    let (ka, ca) = if let Some(ka) =
        crate::meta::lit_values::exports::get_int_value_q(meta(g), a.clone())?
            .get()
            .cloned()
    {
        (ka, LOption::none())
    } else if let Some((ka, ca)) = is_expr_eq_const(g, a)? {
        (ka, LOption::some(ca))
    } else {
        return Ok(false);
    };
    let (kb, cb) = if let Some(kb) = crate::meta::lit_values::exports::get_nat_value_q(meta(g), b)?
        .get()
        .cloned()
    {
        (kb, LOption::none())
    } else {
        let b2 = mk_nat_var(g, b.clone())?.fst().clone();
        match is_expr_eq_const(g, &b2)? {
            Some((kb, cb)) => (kb.to_nat(), LOption::some(cb)),
            None => return Ok(false),
        }
    };
    if !check_exp(g, &kb)? {
        return Ok(false);
    }
    let pow = int_pow(&ka, &kb);
    let p = Poly::add(int(1), x.clone(), Poly::num(pow.neg()));
    eq_assert(g, EqCnstr::mk(p, EqCnstrProof::pow(ka, ca, kb, cb)))?;
    Ok(true)
}

/// `ka ^ kb` on `Int` (`Int.pow`, by repeated multiplication as `Monoid.npow`).
fn int_pow(a: &Int, n: &Nat) -> Int {
    let n = n.to_u64().expect("checkExp bounds the exponent");
    let mut r = int(1);
    for _ in 0..n {
        r = r.mul(a);
    }
    r
}

/// `propagateNonlinearTerm y x` (`propagateNonlinearTermImpl`, exported as
/// `lean_cutsat_propagate_nonlinear`): `x`'s nonlinear term linearized now that `y` is a
/// constant.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.propagateNonlinearTermImpl", symbol = "lean_cutsat_propagate_nonlinear", owned_slots = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], boxed)]
pub fn propagate_nonlinear_term(g: &mut GoalM<'_>, y: Nat, x: Nat) -> Res<bool> {
    if is_var_eq_const(g, &y)?.is_none() {
        return Ok(false);
    }
    let e = get_var(g, &x)?;
    let (head, args) = spine(&e);
    if app_of(&head, &args, HMUL.get(), 6).is_some() {
        propagate_nonlinear_mul(g, &x)
    } else if app_of(&head, &args, HDIV.get(), 6).is_some() {
        propagate_nonlinear_div_mod(g, &x, true)
    } else if app_of(&head, &args, HMOD.get(), 6).is_some() {
        propagate_nonlinear_div_mod(g, &x, false)
    } else if app_of(&head, &args, HPOW.get(), 6).is_some() {
        propagate_nonlinear_pow(g, &x)
    } else {
        Ok(false)
    }
}

/// `propagateNonlinearTerms y`: the nonlinear occurrences of `y` that stay nonlinear.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.propagateNonlinearTerms", boxed)]
pub fn propagate_nonlinear_terms(g: &mut GoalM<'_>, y: Nat) -> Res<()> {
    let Some(occs) = NonlinearOccs::cast_ref(get(g)?.nonlinear_occs())
        .find(&y)
        .cloned()
    else {
        return Ok(());
    };
    let mut kept = Vec::new();
    for x in occs.iter() {
        if !propagate_nonlinear_term(g, y.clone(), x.clone())? {
            kept.push(x.clone());
        }
    }
    let kept = List::from_vec(kept);
    modify(g, |s| {
        let m = NonlinearOccs::from_obj(s.nonlinear_occs().clone()).insert(y, kept);
        s.with_nonlinear_occs(m.into_obj())
    });
    Ok(())
}

/// `updateElimEqs a x c y` (private): `x` substituted in `y`'s elimination equation.
fn update_elim_eqs(g: &mut GoalM<'_>, a: &Int, x: &Nat, c: &EqCnstr, y: &Nat) -> Res<()> {
    if inconsistent(g)? {
        return Ok(());
    }
    if x == y {
        return panic_m(
            "PANIC at _private.Lean.Meta.Tactic.Grind.Arith.Cutsat.EqCnstr.0.Lean.Meta.Grind.Arith.Cutsat.updateElimEqs Lean.Meta.Tactic.Grind.Arith.Cutsat.EqCnstr:297:2: assertion violation: x != y\n  ",
        );
    }
    let Some(c2) = at(super::util::elim_eqs(&get(g)?), idx(y)).get().cloned() else {
        return Ok(());
    };
    let b = poly_ops::coeff(c2.p(), x);
    if b == int(0) {
        return Ok(());
    }
    let p = poly_ops::combine(
        poly_ops::mul(c2.p().clone(), a),
        poly_ops::mul(c.p().clone(), &b.neg()),
    );
    let c2 = EqCnstr::mk(p, EqCnstrProof::subst(x.clone(), c2, c.clone()));
    trace(g, CLS_ELIM_EQ.get(), |g| {
        let v = get_var(g, y)?;
        let cp = eq_pp(g, c2.clone())?;
        Ok(m!("updated: ", v, ", ", cp))
    })?;
    let y2 = y.clone();
    modify(g, |s| {
        let e = crate::data::data::persistent_array::set(
            ElimEqs::from_obj(s.elim_eqs().clone()),
            &y2,
            LOption::some(c2),
        );
        s.with_elim_eqs(e.into_obj())
    });
    propagate_nonlinear_terms(g, y.clone())
}

/// `updateOccsAt k x c y` (private).
fn update_occs_at(g: &mut GoalM<'_>, k: &Int, x: &Nat, c: &EqCnstr, y: &Nat) -> Res<()> {
    update_dvd_cnstr(g, k, x, c, y)?;
    update_bounds(g, k, x, c, y, true)?;
    update_bounds(g, k, x, c, y, false)?;
    update_diseqs(g, k, x, c, y)
}

/// `updateOccs k x c` (private): `x`'s elimination applied wherever `x` occurs.
fn update_occs(g: &mut GoalM<'_>, k: &Int, x: &Nat, c: &EqCnstr) -> Res<()> {
    let ys = at(Occurs::cast_ref(get(g)?.occurs()), idx(x));
    let x2 = x.clone();
    modify(g, |s| {
        let o = crate::data::data::persistent_array::set(
            Occurs::from_obj(s.occurs().clone()),
            &x2,
            TreeSet::empty(),
        );
        s.with_occurs(o.into_obj())
    });
    update_occs_at(g, k, x, c, x)?;
    let ys: Vec<Nat> = ys.foldl(Vec::new(), |mut v, y| {
        v.push(y.clone());
        v
    });
    for y in ys {
        update_occs_at(g, k, x, c, &y)?;
        update_elim_eqs(g, k, x, c, &y)?;
    }
    Ok(())
}

/// `Poly.updateOccsForElimEq p x`: `x` added to the occurrences of `p`'s other variables.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.updateOccsForElimEq", boxed, red_arg(x0, x1, x2 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn update_occs_for_elim_eq(g: &mut GoalM<'_>, p: Poly, x: Nat) -> Res<()> {
    let mut q = &p;
    while let PolyView::Add { v: y, p: rest, .. } = q.view() {
        if x != *y {
            add_occ(g, y.clone(), x.clone())?;
        }
        q = rest;
    }
    Ok(())
}

/// `EqCnstr.assert c` (`assertImpl`, exported as `lean_grind_cutsat_assert_eq`).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.EqCnstr.assertImpl", symbol = "lean_grind_cutsat_assert_eq", owned_slots = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], boxed)]
pub fn eq_assert(g: &mut GoalM<'_>, c: EqCnstr) -> Res<()> {
    if inconsistent(g)? {
        return Ok(());
    }
    trace(g, CLS_ASSERT.get(), |g| eq_pp(g, c.clone()))?;
    let c = eq_apply_substs(g, eq_norm(c))?;
    if poly_ops::is_unsat_eq(c.p()) {
        trace(g, CLS_UNSAT.get(), |g| eq_pp(g, c.clone()))?;
        crate::grind::arith::cutsat::proof::set_inconsistent_safe(g, UnsatProof::eq(c))?;
        return Ok(());
    }
    if eq_is_trivial(&c) {
        trace(g, CLS_TRIVIAL.get(), |g| eq_pp(g, c.clone()))?;
        return Ok(());
    }
    let k = gcd_coeffs_prime(c.p()).to_int();
    if poly_ops::get_const(c.p()).emod(&k) > int(0) {
        crate::grind::arith::cutsat::proof::set_inconsistent_safe(g, UnsatProof::eq(c))?;
        return Ok(());
    }
    let c = if k == int(1) {
        c
    } else {
        EqCnstr::mk(
            poly_ops::div(&k, c.p().clone()),
            EqCnstrProof::div_coeffs(c),
        )
    };
    let Some((k, x)) = pick_var(c.p()) else {
        super::util::eq_throw_unexpected(g, c.clone())?;
        return Ok(());
    };
    trace(g, CLS_SUBST.get(), |g| {
        let v = get_var(g, &x)?;
        let cp = eq_pp(g, c.clone())?;
        Ok(m!(">> ", v, ", ", cp))
    })?;
    trace(g, CLS_STORE.get(), |g| eq_pp(g, c.clone()))?;
    trace(g, CLS_ELIM_EQ.get(), |g| {
        let v = get_var(g, &x)?;
        let cp = eq_pp(g, c.clone())?;
        Ok(m!(v, ", ", cp))
    })?;
    if eq_satisfied(g, c.clone())? == LBool::False {
        reset_assignment_from(g, x.clone())?;
    }
    let (x2, c2) = (x.clone(), c.clone());
    modify(g, |s| {
        let e = crate::data::data::persistent_array::set(
            ElimEqs::from_obj(s.elim_eqs().clone()),
            &x2,
            LOption::some(c2),
        );
        let stack = List::cons(x2, s.elim_stack().clone());
        s.with_elim_eqs(e.into_obj()).with_elim_stack(stack)
    });
    update_occs(g, &k, &x, &c)?;
    update_occs_for_elim_eq(g, c.p().clone(), x.clone())?;
    if inconsistent(g)? {
        return Ok(());
    }
    if k.nat_abs() != Nat::small(1) {
        let p = poly_ops::insert(k.neg(), x.clone(), c.p().clone());
        let d = k.nat_abs().to_int();
        super::dvd_cnstr::assert(g, DvdCnstr::mk(d, p, DvdCnstrProof::of_eq(x.clone(), c)))?;
    }
    if inconsistent(g)? {
        return Ok(());
    }
    propagate_nonlinear_terms(g, x)
}

// ----- the core's equalities and disequalities

/// `exprAsPoly a` (private): a numeral or an existing variable as a polynomial.
fn expr_as_poly(g: &mut GoalM<'_>, a: &Expr) -> Res<Poly> {
    if let Some(k) = crate::meta::lit_values::exports::get_int_value_q(meta(g), a.clone())?
        .get()
        .cloned()
    {
        return Ok(Poly::num(k));
    }
    if let Some(var) = var_map(&get(g)?).find(&ExprPtr::mk(a.clone())).cloned() {
        return Ok(Poly::add(int(1), var, Poly::num(int(0))));
    }
    throw_error(
        g,
        m!(
            "internal `grind` error, expression is not relevant to cutsat",
            indent_expr(a)
        ),
    )
}

/// `EqCnstr.assertCore c` (private).
fn eq_assert_core(g: &mut GoalM<'_>, c: EqCnstr) -> Res<()> {
    match norm_comm_ring_q(g, c.p().clone())?.get().cloned() {
        Some(r) => {
            let (re, rest) = (r.fst().clone(), r.snd().clone());
            let (rp, p) = (rest.fst().clone(), rest.snd().clone());
            eq_assert(g, EqCnstr::mk(p, EqCnstrProof::comm_ring_norm(c, re, rp)))
        }
        None => eq_assert(g, c),
    }
}

/// `processNewIntEq a b` (private).
fn process_new_int_eq(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<()> {
    let p1 = expr_as_poly(g, &a)?;
    let p2 = expr_as_poly(g, &b)?;
    let p = poly_ops::combine(p1.clone(), poly_ops::mul(p2.clone(), &int(-1)));
    eq_assert_core(g, EqCnstr::mk(p, EqCnstrProof::core(a, b, p1, p2)))
}

/// `natToIntExt a` (private): `natToInt a`, reusing an existing translation.
fn nat_to_int_ext(g: &mut GoalM<'_>, a: &Expr) -> Res<(Expr, Expr)> {
    if let Some(p) = NatToIntMap::cast_ref(get(g)?.nat_to_int_map()).find(&ExprPtr::mk(a.clone())) {
        return Ok((p.fst().clone(), p.snd().clone()));
    }
    let r = nat_to_int(g, a.clone())?;
    Ok((r.fst().clone(), r.snd().clone()))
}

/// The linear constraint of `a = b` / `a ≠ b` on `Nat` (`processNewNatEq` / `processNewNatDiseq`).
fn nat_cnstr(
    g: &mut GoalM<'_>,
    a: &Expr,
    b: &Expr,
    thm: &Name,
) -> Res<(Poly, Expr, LinExpr, LinExpr)> {
    let ga = crate::grind::goal_types::get_generation(g, a)?;
    let gb = crate::grind::goal_types::get_generation(g, b)?;
    let generation = if ga > gb { ga } else { gb };
    let (a2, h1) = nat_to_int_ext(g, a)?;
    let (b2, h2) = nat_to_int_ext(g, b)?;
    let thm = apps(
        konst(thm),
        [a.clone(), b.clone(), a2.clone(), b2.clone(), h1, h2],
    );
    let lhs = to_linear_expr(g, a2, generation.clone())?;
    let rhs = to_linear_expr(g, b2, generation)?;
    let p = poly_ops::expr_norm(&LinExpr::sub(lhs.clone(), rhs.clone()));
    Ok((p, thm, lhs, rhs))
}

/// `processNewNatEq a b` (private).
fn process_new_nat_eq(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<()> {
    let (p, thm, lhs, rhs) = nat_cnstr(g, &a, &b, OF_EQ.get())?;
    eq_assert_core(
        g,
        EqCnstr::mk(p, EqCnstrProof::core_to_int(a, b, thm, lhs, rhs)),
    )
}

/// `processNewToIntEq a b` / `processNewToIntDiseq a b` (private): the constraint of
/// `toInt a = toInt b` / `toInt a ≠ toInt b`.
fn process_new_to_int_eq(m: &mut ToIntM<'_, '_>, a: Expr, b: Expr, diseq: bool) -> Res<()> {
    let ga = crate::grind::goal_types::get_generation(m.g, &a)?;
    let gb = crate::grind::goal_types::get_generation(m.g, &b)?;
    let generation = if ga > gb { ga } else { gb };
    let (a2, h1) = to_int(m, &a)?;
    let (b2, h2) = to_int(m, &b)?;
    let info = m.info()?;
    let of_eq = if diseq { info.of_diseq() } else { info.of_eq() };
    let thm = apps(
        of_eq.clone(),
        [a.clone(), b.clone(), a2.clone(), b2.clone(), h1, h2],
    );
    let lhs = to_linear_expr(m.g, a2, generation.clone())?;
    let rhs = to_linear_expr(m.g, b2, generation)?;
    let p = poly_ops::expr_norm(&LinExpr::sub(lhs.clone(), rhs.clone()));
    if diseq {
        diseq_assert_core(
            m.g,
            DiseqCnstr::mk(p, DiseqCnstrProof::core_to_int(a, b, thm, lhs, rhs)),
        )
    } else {
        eq_assert_core(
            m.g,
            EqCnstr::mk(p, EqCnstrProof::core_to_int(a, b, thm, lhs, rhs)),
        )
    }
}

/// `processNewEq`/`processNewDiseq`'s last case: `a` and `b` translated terms of the same `ToInt`
/// type.
fn process_new_to_int(g: &mut GoalM<'_>, a: Expr, b: Expr, diseq: bool) -> Res<()> {
    let Some(alpha) = get_to_int_term_type_q(g, &a)? else {
        return Ok(());
    };
    let Some(beta) = get_to_int_term_type_q(g, &b)? else {
        return Ok(());
    };
    if !alpha.ptr_eq(&beta) {
        return Ok(());
    }
    super::to_int::run(g, &alpha, |m| process_new_to_int_eq(m, a, b, diseq))
}

/// `processNewEq a b`: an equality from the core between two cutsat terms.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.processNewEq", boxed)]
pub fn process_new_eq(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<()> {
    if !config(g).lia() {
        return Ok(());
    }
    if is_nat_term(g, &a)? && is_nat_term(g, &b)? {
        process_new_nat_eq(g, a, b)
    } else if is_int_term(g, &a)? && is_int_term(g, &b)? {
        process_new_int_eq(g, a, b)
    } else {
        process_new_to_int(g, a, b, false)
    }
}

/// `processNewIntDiseq a b` (private).
fn process_new_int_diseq(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<()> {
    let p1 = expr_as_poly(g, &a)?;
    let c = if matches!(crate::meta::lit_values::exports::get_int_value_q(meta(g), b.clone())?.get(), Some(k) if *k == int(0))
    {
        DiseqCnstr::mk(p1, DiseqCnstrProof::core0(a, b))
    } else {
        let p2 = expr_as_poly(g, &b)?;
        let p = poly_ops::combine(p1.clone(), poly_ops::mul(p2.clone(), &int(-1)));
        DiseqCnstr::mk(p, DiseqCnstrProof::core(a, b, p1, p2))
    };
    diseq_assert(g, c)
}

/// `DiseqCnstr.assertCore c` (private).
fn diseq_assert_core(g: &mut GoalM<'_>, c: DiseqCnstr) -> Res<()> {
    match norm_comm_ring_q(g, c.p().clone())?.get().cloned() {
        Some(r) => {
            let (re, rest) = (r.fst().clone(), r.snd().clone());
            let (rp, p) = (rest.fst().clone(), rest.snd().clone());
            diseq_assert(
                g,
                DiseqCnstr::mk(p, DiseqCnstrProof::comm_ring_norm(c, re, rp)),
            )
        }
        None => diseq_assert(g, c),
    }
}

/// `processNewDiseq a b`: a disequality from the core between two cutsat terms.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.processNewDiseq", boxed)]
pub fn process_new_diseq(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<()> {
    if !config(g).lia() {
        return Ok(());
    }
    if is_nat_term(g, &a)? && is_nat_term(g, &b)? {
        let (p, thm, lhs, rhs) = nat_cnstr(g, &a, &b, OF_DISEQ.get())?;
        diseq_assert_core(
            g,
            DiseqCnstr::mk(p, DiseqCnstrProof::core_to_int(a, b, thm, lhs, rhs)),
        )
    } else if is_int_term(g, &a)? && is_int_term(g, &b)? {
        process_new_int_diseq(g, a, b)
    } else {
        process_new_to_int(g, a, b, true)
    }
}

// ----- internalization

/// `SupportedTermKind` (private).
#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Add,
    Mul,
    Num,
    Div,
    Mod,
    Sub,
    Pow,
    NatAbs,
    ToNat,
    NatCast,
    Neg,
    ToInt,
    FinVal,
    FinMk,
}

/// `getKindAndType? e` (private).
fn get_kind_and_type(g: &mut GoalM<'_>, e: &Expr) -> Res<Option<(Kind, Expr)>> {
    Ok(match kind_and_type(e) {
        Some((Kind::FinMk, n)) => Some((
            Kind::FinMk,
            crate::sym::sym_m::share_common(sym(g), Expr::app(konst(FIN.get()), n))?,
        )),
        r => r,
    })
}

/// `getKindAndType?`'s match (a `Fin.mk n _ _`'s `n` in place of its type `Fin n`).
fn kind_and_type(e: &Expr) -> Option<(Kind, Expr)> {
    let (head, args) = spine(e);
    for (op, k) in [
        (HADD.get(), Kind::Add),
        (HSUB.get(), Kind::Sub),
        (HMUL.get(), Kind::Mul),
        (HDIV.get(), Kind::Div),
        (HMOD.get(), Kind::Mod),
        (HPOW.get(), Kind::Pow),
    ] {
        if let Some([alpha, _, _, _, _, _]) = app_of(&head, &args, op, 6) {
            return Some((k, alpha.clone()));
        }
    }
    if let Some([alpha, _, _]) = app_of(&head, &args, OF_NAT.get(), 3) {
        return Some((Kind::Num, alpha.clone()));
    }
    if let Some([alpha, _, a]) = app_of(&head, &args, NEG.get(), 3) {
        let (h2, a2) = spine(a);
        let k = if app_of(&h2, &a2, OF_NAT.get(), 3).is_some() {
            Kind::Num
        } else {
            Kind::Neg
        };
        return Some((k, alpha.clone()));
    }
    let nat = || konst(NAT.get());
    if app_of(&head, &args, NAT_ABS.get(), 1).is_some() {
        return Some((Kind::NatAbs, nat()));
    }
    if app_of(&head, &args, TO_NAT.get(), 1).is_some() {
        return Some((Kind::ToNat, nat()));
    }
    if let Some([alpha, _, _]) = app_of(&head, &args, NAT_CAST.get(), 3) {
        return Some((Kind::NatCast, alpha.clone()));
    }
    if app_of(&head, &args, FIN_VAL.get(), 2).is_some() {
        return Some((Kind::FinVal, nat()));
    }
    if app_of(&head, &args, TO_INT_TO_INT.get(), 4).is_some() {
        return Some((Kind::ToInt, konst(INT.get())));
    }
    if let Some([n, _, _]) = app_of(&head, &args, FIN_MK.get(), 3) {
        return Some((Kind::FinMk, n.clone()));
    }
    None
}

/// `isForbiddenParent parent? k` (private): terms whose parent already handles them.
fn is_forbidden_parent(parent: Option<&Expr>, k: Kind) -> bool {
    let Some(parent) = parent else {
        return false;
    };
    let mut f = parent;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    let ExprView::Const { decl_name, .. } = f.view() else {
        return false;
    };
    if decl_name == NAT_CAST.get() {
        return true;
    }
    if matches!(
        k,
        Kind::Div
            | Kind::Mod
            | Kind::Sub
            | Kind::Pow
            | Kind::Neg
            | Kind::NatAbs
            | Kind::ToNat
            | Kind::NatCast
            | Kind::ToInt
            | Kind::FinVal
            | Kind::FinMk
    ) {
        return false;
    }
    if decl_name == HADD.get() || decl_name == LE.get() || decl_name == DVD.get() {
        return true;
    }
    match k {
        Kind::Add => false,
        Kind::Mul => decl_name == HMUL.get(),
        Kind::Num => decl_name == HMUL.get() || decl_name == HPOW.get(),
        _ => unreachable!("isForbiddenParent"),
    }
}

/// `internalizeInt e` (private): a cutsat variable `x` for `e`, with `x = toPoly e` asserted
/// unless trivial.
fn internalize_int(g: &mut GoalM<'_>, e: &Expr) -> Res<()> {
    if has_var(g, e)? {
        return Ok(());
    }
    let p = to_poly(g, e.clone())?;
    trace(g, CLS_INTERNALIZE.get(), |g| {
        let pp = poly_pp(g, p.clone())?;
        Ok(m!(
            crate::data::vocab::message_format::aquote(
                crate::data::vocab::message_format::of_expr_port(e.clone())
            ),
            ":= ",
            pp
        ))
    })?;
    let x = mk_var(g, e.clone())?;
    let unit = Poly::add(int(1), x.clone(), Poly::num(int(0)));
    if lean_types::derive::beq(&p, &unit) {
        return Ok(());
    }
    let e2 = to_linear_expr(g, e.clone(), Nat::small(0))?;
    let c = match norm_comm_ring_q(g, p.clone())?.get().cloned() {
        Some(r) => {
            let (re, rest) = (r.fst().clone(), r.snd().clone());
            let (rp, p2) = (rest.fst().clone(), rest.snd().clone());
            let q = Poly::add(int(-1), x, p2.clone());
            EqCnstr::mk(
                q,
                EqCnstrProof::defn_comm_ring(e.clone(), e2, p, re, rp, p2),
            )
        }
        None => EqCnstr::mk(Poly::add(int(-1), x, p), EqCnstrProof::defn(e.clone(), e2)),
    };
    eq_assert(g, c)
}

/// `expandDivMod a b` (private): the facts of `a / b` and `a % b` for a numeral `b`.
fn expand_div_mod(g: &mut GoalM<'_>, a: &Expr, b: &Int) -> Res<()> {
    let key = Prod::new(a.clone(), b.clone());
    if DivMod::cast_ref(get(g)?.div_mod()).contains(&key) {
        return Ok(());
    }
    modify(g, |s| {
        let d = DivMod::from_obj(s.div_mod().clone()).insert(key);
        s.with_div_mod(d.into_obj())
    });
    let b2 = crate::sym::sym_m::share_common(sym(g), crate::data::vocab::expr3::mk_int_lit(b))?;
    if *b == int(0) || *b == int(1) || *b == int(-1) {
        let generation = crate::grind::goal_types::get_generation(g, a)?;
        let internalize = |g: &mut GoalM<'_>, t: Expr| -> Res<Expr> {
            let t = crate::sym::sym_m::share_common(sym(g), t)?;
            crate::grind::internalize::internalize_impl(
                g,
                t.clone(),
                generation.clone(),
                LOption::none(),
            )?;
            Ok(t)
        };
        crate::grind::internalize::internalize_impl(
            g,
            b2.clone(),
            generation.clone(),
            LOption::none(),
        )?;
        let ediv = internalize(
            g,
            crate::data::vocab::expr3::mk_int_div(a.clone(), b2.clone()),
        )?;
        let emod = internalize(
            g,
            crate::data::vocab::expr3::mk_int_mod(a.clone(), b2.clone()),
        )?;
        let thm = |n: &Name| Expr::app(konst(n), a.clone());
        if *b == int(0) {
            crate::grind::goal_types::push_eq(g, emod, a.clone(), thm(EMOD_ZERO.get()))?;
            crate::grind::goal_types::push_eq(g, ediv, b2, thm(EDIV_ZERO.get()))?;
        } else if *b == int(1) {
            let zero = internalize(g, crate::data::vocab::expr3::mk_int_lit(&int(0)))?;
            crate::grind::goal_types::push_eq(g, emod, zero, thm(EMOD_ONE.get()))?;
            crate::grind::goal_types::push_eq(g, ediv, a.clone(), thm(EDIV_ONE.get()))?;
        } else {
            let zero = internalize(g, crate::data::vocab::expr3::mk_int_lit(&int(0)))?;
            let neg_a = internalize(g, crate::data::vocab::expr3::mk_int_neg(a.clone()))?;
            crate::grind::goal_types::push_eq(g, emod, zero, thm(EMOD_MINUS_ONE.get()))?;
            crate::grind::goal_types::push_eq(g, ediv, neg_a, thm(EDIV_MINUS_ONE.get()))?;
        }
    } else {
        let n = int(1).sub(&b.nat_abs().to_int());
        crate::grind::simp::push_new_fact(
            g,
            apps(konst(EDIV_EMOD.get()), [a.clone(), b2.clone()]),
            Nat::small(0),
        )?;
        crate::grind::simp::push_new_fact(
            g,
            apps(
                konst(EMOD_NONNEG.get()),
                [a.clone(), b2.clone(), eager_refl_bool_true()],
            ),
            Nat::small(0),
        )?;
        let n = crate::sym::arith::to_expr::int_to_expr(&n);
        crate::grind::simp::push_new_fact(
            g,
            apps(
                konst(EMOD_LE.get()),
                [a.clone(), b2, n, eager_refl_bool_true()],
            ),
            Nat::small(0),
        )?;
    }
    Ok(())
}

/// `propagateDiv e` / `propagateMod e` (private).
fn propagate_div_mod(g: &mut GoalM<'_>, e: &Expr, div: bool) -> Res<()> {
    let ei = crate::grind::handles::instantiate_mvars(meta(g), e.clone());
    let (head, args) = spine(&ei);
    let op = if div { HDIV.get() } else { HMOD.get() };
    let Some([_, _, _, inst, a, b]) = app_of(&head, &args, op, 6) else {
        return Ok(());
    };
    let ok = if div {
        crate::meta::inst_testers::exports::int_s_is_inst_h_div_int(meta(g), inst.clone())?
    } else {
        crate::meta::inst_testers::exports::int_s_is_inst_h_mod_int(meta(g), inst.clone())?
    };
    if ok {
        match crate::meta::lit_values::exports::get_int_value_q(meta(g), b.clone())?
            .get()
            .cloned()
        {
            Some(b) => expand_div_mod(g, a, &b)?,
            None => {
                mk_var(g, e.clone())?;
            }
        }
    }
    Ok(())
}

/// `internalizeIntTerm e type parent? k` (private).
fn internalize_int_term(
    g: &mut GoalM<'_>,
    e: &Expr,
    ty: &Expr,
    parent: Option<&Expr>,
    k: Kind,
) -> Res<()> {
    if is_forbidden_parent(parent, k) {
        return Ok(());
    }
    trace(g, CLS_INTERNALIZE.get(), |_| {
        Ok(m!(e.clone(), " : ", ty.clone()))
    })?;
    match k {
        Kind::Div => propagate_div_mod(g, e, true),
        Kind::Mod => propagate_div_mod(g, e, false),
        Kind::ToInt => propagate_to_int(g, e),
        _ => internalize_int(g, e),
    }
}

/// `propagateToInt e` (private): for `e = toInt a`, `e = a'` with `a'` the translation of `a`
/// (or, `a` translated already, `a ↦ e` recorded for the model).
fn propagate_to_int(g: &mut GoalM<'_>, e: &Expr) -> Res<()> {
    let (head, args) = spine(e);
    let Some([alpha, _, _, a]) = app_of(&head, &args, TO_INT_TO_INT.get(), 4) else {
        return Ok(());
    };
    let (alpha, a) = (alpha.clone(), a.clone());
    if is_to_int_term(g, &a)? {
        // Save the mapping `a ==> e` for model construction
        let (key, e2) = (ExprPtr::mk(a), e.clone());
        modify(g, |s| {
            let m = ToIntVarMap::from_obj(s.to_int_var_map().clone()).insert(key, e2);
            s.with_to_int_var_map(m.into_obj())
        });
        return Ok(());
    }
    let Some((e_to_int, he)) = to_int_q(g, &a, &alpha)? else {
        return Ok(());
    };
    mk_var(g, e.clone())?;
    if e.ptr_eq(&e_to_int) {
        return Ok(());
    }
    let entry = ToIntTermInfo::mk(e_to_int.clone(), alpha, he.clone());
    let key = ExprPtr::mk(a);
    modify(g, |s| {
        let m = ToIntTermMap::from_obj(s.to_int_term_map().clone()).insert(key, entry);
        s.with_to_int_term_map(m.into_obj())
    });
    let prop = crate::data::vocab::expr3::mk_int_eq(e.clone(), e_to_int);
    crate::grind::simp::push_new_fact(
        g,
        crate::grind::meta_calls::mk_expected_prop_hint(he, prop),
        Nat::small(0),
    )
}

/// `isToIntForbiddenParent parent?` (private): the parent is a term this module internalizes.
fn is_to_int_forbidden_parent(g: &mut GoalM<'_>, parent: Option<&Expr>) -> Res<bool> {
    match parent {
        Some(p) => Ok(get_kind_and_type(g, p)?.is_some()),
        None => Ok(false),
    }
}

/// `internalizeToIntTerm e type` (private): `e`'s translation recorded in `toIntTermMap`.
fn internalize_to_int_term(g: &mut GoalM<'_>, e: &Expr, ty: &Expr) -> Res<()> {
    if is_to_int_term(g, e)? {
        return Ok(()); // already internalized
    }
    if let Some((e_to_int, he)) = to_int_q(g, e, ty)? {
        trace(g, CLS_INTERNALIZE.get(), |_| {
            Ok(m!(e.clone(), " : ", ty.clone()))
        })?;
        trace(g, CLS_TO_INT.get(), |_| {
            Ok(m!(e.clone(), " ==> ", e_to_int.clone()))
        })?;
        let entry = ToIntTermInfo::mk(e_to_int, ty.clone(), he);
        let key = ExprPtr::mk(e.clone());
        modify(g, |s| {
            let m = ToIntTermMap::from_obj(s.to_int_term_map().clone()).insert(key, entry);
            s.with_to_int_term_map(m.into_obj())
        });
        crate::grind::solver_ext::entry_mark_term(
            g,
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(CUTSAT_EXT.get().clone())),
            e.clone(),
        )?;
    }
    Ok(())
}

/// `propagateNatSub e` (private): `↑(a - b)`'s fact for `-` on `Nat`.
fn propagate_nat_sub(g: &mut GoalM<'_>, e: &Expr) -> Res<()> {
    let (head, args) = spine(e);
    let Some([_, _, _, inst, a, b]) = app_of(&head, &args, HSUB.get(), 6) else {
        return Ok(());
    };
    if !crate::meta::inst_testers::exports::nat_s_is_inst_h_sub_nat(meta(g), inst.clone())? {
        return Ok(());
    }
    mk_nat_var(g, a.clone())?;
    mk_nat_var(g, b.clone())?;
    crate::grind::simp::push_new_fact(
        g,
        apps(konst(NAT_CAST_SUB.get()), [a.clone(), b.clone()]),
        Nat::small(0),
    )?;
    Ok(())
}

/// `internalizeNatTerm e type parent? k` (private): `e`'s `Int` image, with `↑e = e'` asserted
/// through a variable for `↑e`.
fn internalize_nat_term(
    g: &mut GoalM<'_>,
    e: &Expr,
    ty: &Expr,
    parent: Option<&Expr>,
    k: Kind,
) -> Res<()> {
    if is_nat_term(g, e)? {
        return Ok(());
    }
    match k {
        Kind::Sub => propagate_nat_sub(g, e)?,
        Kind::NatAbs => propagate_nat_abs(g, e)?,
        Kind::ToNat => propagate_to_nat(g, e)?,
        _ => {}
    }
    if is_forbidden_parent(parent, k) {
        return Ok(());
    }
    let key = ExprPtr::mk(e.clone());
    if NatToIntMap::cast_ref(get(g)?.nat_to_int_map()).contains(&key) {
        return Ok(());
    }
    let eh = nat_to_int(g, e.clone())?;
    trace(g, CLS_INTERNALIZE.get(), |_| {
        Ok(m!(e.clone(), " : ", ty.clone()))
    })?;
    trace(g, CLS_TO_INT.get(), |_| {
        Ok(m!(e.clone(), " ==> ", eh.fst().clone()))
    })?;
    let (key2, eh2) = (key.clone(), eh.clone());
    modify(g, |s| {
        let m = NatToIntMap::from_obj(s.nat_to_int_map().clone()).insert(key2, eh2);
        s.with_nat_to_int_map(m.into_obj())
    });
    crate::grind::solver_ext::entry_mark_term(
        g,
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(CUTSAT_EXT.get().clone())),
        e.clone(),
    )?;
    let (head, args) = spine(eh.fst());
    if let Some([_, _, a]) = app_of(&head, &args, NAT_CAST.get(), 3)
        && lean_glue::instances::lean_expr_eqv(e.obj(), a.obj())
    {
        return Ok(());
    }
    let e2 = to_linear_expr(g, eh.fst().clone(), Nat::small(0))?;
    let p = poly_ops::expr_norm(&e2);
    let nat_cast_e = crate::sym::sym_m::share_common(
        sym(g),
        crate::data::vocab::expr3::mk_int_nat_cast(e.clone()),
    )?;
    let generation = crate::grind::goal_types::get_generation(g, e)?;
    crate::grind::internalize::internalize_impl(
        g,
        nat_cast_e.clone(),
        generation,
        LOption::none(),
    )?;
    let x = mk_var(g, nat_cast_e)?;
    let x2 = x.clone();
    modify(g, |s| {
        let m = NatDef::from_obj(s.nat_def().clone()).insert(key, x2);
        s.with_nat_def(m.into_obj())
    });
    let h = eh.snd().clone();
    let c = match norm_comm_ring_q(g, p.clone())?.get().cloned() {
        Some(r) => {
            let (re, rest) = (r.fst().clone(), r.snd().clone());
            let (rp, p2) = (rest.fst().clone(), rest.snd().clone());
            let q = Poly::add(int(-1), x.clone(), p2.clone());
            EqCnstr::mk(q, EqCnstrProof::defn_nat_comm_ring(h, x, e2, p, re, rp, p2))
        }
        None => EqCnstr::mk(
            Poly::add(int(-1), x.clone(), p),
            EqCnstrProof::defn_nat(h, x, e2),
        ),
    };
    eq_assert(g, c)
}

fn is_const_named(e: &Expr, n: &Name) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

/// `internalize e parent?`: `Int`, `Nat` and `ToInt` terms, and the sides of an equality over a
/// `ToInt` type (a finite type: all its terms must be internalized).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.internalize", boxed)]
pub fn internalize(g: &mut GoalM<'_>, e: Expr, parent_q: LOption<Expr>) -> Res<()> {
    if !config(g).lia() {
        return Ok(());
    }
    let parent = parent_q.get();
    if let Some((k, ty)) = get_kind_and_type(g, &e)? {
        if is_const_named(&ty, INT.get()) {
            internalize_int_term(g, &e, &ty, parent, k)
        } else if is_const_named(&ty, NAT.get()) {
            internalize_nat_term(g, &e, &ty, parent, k)
        } else {
            if is_to_int_forbidden_parent(g, parent)? {
                return Ok(());
            }
            internalize_to_int_term(g, &e, &ty)
        }
    } else {
        // Types implementing `ToInt` have finitely many elements: the terms occurring in
        // equalities are internalized too (no model-based theory combination for them yet).
        let (head, args) = spine(&e);
        let Some([alpha, a, b]) = app_of(&head, &args, EQ.get(), 3) else {
            return Ok(());
        };
        let (alpha, a, b) = (alpha.clone(), a.clone(), b.clone());
        if !crate::grind::goal_types::already_internalized(g, &e)? {
            // Core invokes `Solver.internalize` for top-level equations that are not internalized:
            // this module has handlers for `newEq` and `newDiseq`.
            return Ok(());
        }
        if get_to_int_id_q(g, &alpha)?.is_none() {
            return Ok(());
        }
        internalize_to_int_term(g, &a, &alpha)?;
        internalize_to_int_term(g, &b, &alpha)
    }
}

fn split_result<T: Value>(
    r: (PersistentArray<T>, Vec<(Int, T)>),
) -> lean_types::Prod<lean_obj::Obj, lean_obj::LArray<lean_types::Prod<Int, T>>> {
    use lean_types::ProdApi;
    let todo = lean_obj::LArray::from_vec(
        r.1.into_iter()
            .map(|(b, c)| lean_types::Prod::new(b, c))
            .collect(),
    );
    lean_types::Prod::new(r.0.into_obj(), todo)
}

/// `splitLeCnstrs x cs` (private): `split cs (·.p.coeff x)`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.EqCnstr.0.Lean.Meta.Grind.Arith.Cutsat.splitLeCnstrs",
    boxed
)]
pub fn entry_split_le_cnstrs(
    x: &Nat,
    cs: &lean_obj::Obj,
) -> lean_types::Prod<lean_obj::Obj, lean_obj::LArray<lean_types::Prod<Int, LeCnstr>>> {
    split_result(split_by_coeff(
        PersistentArray::<LeCnstr>::cast_ref(cs),
        |c: &LeCnstr| c.p().clone(),
        x,
    ))
}

/// `splitDiseqs x cs` (private): `split cs (·.p.coeff x)`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.EqCnstr.0.Lean.Meta.Grind.Arith.Cutsat.splitDiseqs",
    boxed
)]
pub fn entry_split_diseqs(
    x: &Nat,
    cs: &lean_obj::Obj,
) -> lean_types::Prod<lean_obj::Obj, lean_obj::LArray<lean_types::Prod<Int, DiseqCnstr>>> {
    split_result(split_by_coeff(
        PersistentArray::<DiseqCnstr>::cast_ref(cs),
        |c: &DiseqCnstr| c.p().clone(),
        x,
    ))
}

/// `propagateNatAbs e` (private): `Int.natAbs a` gives the fact `Lean.Omega.Int.ofNat_natAbs a`.
pub fn propagate_nat_abs(g: &mut GoalM<'_>, e: &Expr) -> Res<()> {
    let (head, args) = spine(e);
    if let Some([a]) = app_of(&head, &args, NAT_ABS.get(), 1) {
        crate::grind::simp::push_new_fact(
            g,
            Expr::app(konst(OF_NAT_NAT_ABS.get()), a.clone()),
            Nat::small(0),
        )?;
    }
    Ok(())
}

/// `propagateToNat e` (private): `Int.toNat a` gives the fact `Nat.ToInt.ofNat_toNat a`.
pub fn propagate_to_nat(g: &mut GoalM<'_>, e: &Expr) -> Res<()> {
    let (head, args) = spine(e);
    if let Some([a]) = app_of(&head, &args, TO_NAT.get(), 1) {
        crate::grind::simp::push_new_fact(
            g,
            Expr::app(konst(OF_NAT_TO_NAT.get()), a.clone()),
            Nat::small(0),
        )?;
    }
    Ok(())
}

/// `propagateNatAbs`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.EqCnstr.0.Lean.Meta.Grind.Arith.Cutsat.propagateNatAbs",
    boxed
)]
pub fn entry_propagate_nat_abs(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    propagate_nat_abs(g, &e)
}

/// `propagateToNat`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.EqCnstr.0.Lean.Meta.Grind.Arith.Cutsat.propagateToNat",
    boxed
)]
pub fn entry_propagate_to_nat(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    propagate_to_nat(g, &e)
}
