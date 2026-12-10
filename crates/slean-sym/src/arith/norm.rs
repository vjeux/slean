//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Arith/Norm.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): the `Sym.Arith` normalizer's `NormM` operations (its
//! instances, the rewrite steps, the certificates) and pure helpers.
//!
//! `normalize?`, `visit` and the other `VisitM m` functions are monad-generic and stay Lean's;
//! they reach these through their `NormM` entries. Safe code over lean-types handles, calling
//! compiled Lean through lean-calls; its C entries are generated (`ports.txt`,
//! `gen/exports.rs`).

use crate::arith::types::{get_arith_state, modify_arith_state};
use crate::sym_m::{lean_panic, share_common};
use lean_containers::PersistentHashMapExt;
use lean_obj::{LArray, Nat, Value};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::arith::norm::{Kind, KindView};
use lean_types::lean::meta::sym::arith::types::{CommRing, CommSemiring, Ring, Semiring};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::monad::{NormM, SymM};
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

/// The `SymM` layer of a `NormM` handle.
pub(crate) fn nsym<'b, 'a>(d: &'b mut NormM<'a>) -> &'b mut SymM<'a> {
    d.inner_mut()
}

/// `getKind`.
pub fn get_kind(d: &mut NormM<'_>) -> Kind {
    d.ctx().kind().clone()
}

/// The `Nat` of an id, as an index.
fn idx(n: &Nat) -> usize {
    n.to_u64().map_or(usize::MAX, |v| v as usize)
}

/// `xs[i]!`: a panic and the default when out of bounds.
fn get_bang<T: Value + Clone>(xs: &LArray<T>, i: &Nat, default: impl FnOnce() -> T) -> T {
    match xs.get(idx(i)) {
        Some(x) => x.clone(),
        None => {
            lean_panic("Error: index out of bounds");
            default()
        }
    }
}

/// `xs.modify i f`.
fn modify_at<T: Value + Clone>(xs: &LArray<T>, i: &Nat, f: impl FnOnce(T) -> T) -> LArray<T> {
    let mut v: Vec<T> = xs.iter().cloned().collect();
    if let Some(x) = v.get_mut(idx(i)) {
        *x = f(x.clone());
    }
    LArray::from_vec(v)
}

/// An internal error of the normalizer (`throwError "internal error: …"`).
fn internal<T>(d: &mut NormM<'_>, what: &str) -> Res<T> {
    let msg = slean_core::m!(format!(
        "internal error: `Sym.Arith` normalizer is not in {what}"
    ));
    crate::sym_m::throw_error(nsym(d), msg)
}

/// `MonadCanon NormM`'s `canonExpr e`: `shareCommon (← Sym.canon e)`.
pub(crate) fn canon_expr(d: &mut NormM<'_>, e: Expr) -> Res<Expr> {
    let e = crate::canon::sym_canon(nsym(d), e)?;
    share_common(nsym(d), e)
}

/// `MonadCanon NormM`'s `synthInstance? e`.
pub(crate) fn synth_instance_q(d: &mut NormM<'_>, e: Expr) -> Res<Option<Expr>> {
    Ok(crate::synth_instance::synth_instance_q(nsym(d), e)?
        .get()
        .cloned())
}

/// `MonadCommRing NormM`'s `getCommRing`.
pub(crate) fn get_comm_ring(d: &mut NormM<'_>) -> Res<CommRing> {
    let k = get_kind(d);
    let KindView::CommRing { id } = k.view() else {
        return internal(d, "a commutative ring");
    };
    let id = id.clone();
    let st = get_arith_state(nsym(d))?;
    Ok(get_bang(st.rings(), &id, || {
        lean_calls::lean::meta::sym::arith::types::INST_INHABITED_COMM_RING_DEFAULT
            .get()
            .clone()
    }))
}

/// `MonadCommRing NormM`'s `modifyCommRing f`.
pub(crate) fn modify_comm_ring(d: &mut NormM<'_>, f: impl FnOnce(CommRing) -> CommRing) -> Res<()> {
    let k = get_kind(d);
    let KindView::CommRing { id } = k.view() else {
        return internal(d, "a commutative ring");
    };
    let id = id.clone();
    modify_arith_state(nsym(d), |s| {
        let v = modify_at(s.rings(), &id, f);
        s.with_rings(v)
    });
    Ok(())
}

/// `MonadCommSemiring NormM`'s `getCommSemiring`.
pub(crate) fn get_comm_semiring(d: &mut NormM<'_>) -> Res<CommSemiring> {
    let k = get_kind(d);
    let KindView::CommSemiring { id } = k.view() else {
        return internal(d, "a commutative semiring");
    };
    let id = id.clone();
    let st = get_arith_state(nsym(d))?;
    Ok(get_bang(st.semirings(), &id, || {
        lean_calls::lean::meta::sym::arith::types::INST_INHABITED_COMM_SEMIRING_DEFAULT
            .get()
            .clone()
    }))
}

/// `MonadCommSemiring NormM`'s `modifyCommSemiring f`.
pub(crate) fn modify_comm_semiring(
    d: &mut NormM<'_>,
    f: impl FnOnce(CommSemiring) -> CommSemiring,
) -> Res<()> {
    let k = get_kind(d);
    let KindView::CommSemiring { id } = k.view() else {
        return internal(d, "a commutative semiring");
    };
    let id = id.clone();
    modify_arith_state(nsym(d), |s| {
        let v = modify_at(s.semirings(), &id, f);
        s.with_semirings(v)
    });
    Ok(())
}

/// `MonadRing NormM`'s `getRing` (both ring kinds).
pub(crate) fn get_ring(d: &mut NormM<'_>) -> Res<Ring> {
    let k = get_kind(d);
    let st = get_arith_state(nsym(d))?;
    match k.view() {
        KindView::CommRing { id } => Ok(get_bang(st.rings(), id, || {
            lean_calls::lean::meta::sym::arith::types::INST_INHABITED_COMM_RING_DEFAULT
                .get()
                .clone()
        })
        .to_ring()
        .clone()),
        KindView::Ring { id } => Ok(get_bang(st.nc_rings(), id, || {
            lean_calls::lean::meta::sym::arith::types::INST_INHABITED_RING_DEFAULT
                .get()
                .clone()
        })),
        _ => internal(d, "a ring"),
    }
}

/// `MonadRing NormM`'s `modifyRing f`.
pub(crate) fn modify_ring(d: &mut NormM<'_>, f: impl FnOnce(Ring) -> Ring) -> Res<()> {
    let k = get_kind(d);
    match k.view() {
        KindView::CommRing { id } => {
            let id = id.clone();
            modify_arith_state(nsym(d), |s| {
                let v = modify_at(s.rings(), &id, |r| {
                    let t = f(r.to_ring().clone());
                    r.with_to_ring(t)
                });
                s.with_rings(v)
            });
            Ok(())
        }
        KindView::Ring { id } => {
            let id = id.clone();
            modify_arith_state(nsym(d), |s| {
                let v = modify_at(s.nc_rings(), &id, f);
                s.with_nc_rings(v)
            });
            Ok(())
        }
        _ => internal(d, "a ring"),
    }
}

/// `MonadSemiring NormM`'s `getSemiring` (both semiring kinds).
pub(crate) fn get_semiring(d: &mut NormM<'_>) -> Res<Semiring> {
    let k = get_kind(d);
    let st = get_arith_state(nsym(d))?;
    match k.view() {
        KindView::CommSemiring { id } => Ok(get_bang(st.semirings(), id, || {
            lean_calls::lean::meta::sym::arith::types::INST_INHABITED_COMM_SEMIRING_DEFAULT
                .get()
                .clone()
        })
        .to_semiring()
        .clone()),
        KindView::Semiring { id } => Ok(get_bang(st.nc_semirings(), id, || {
            lean_calls::lean::meta::sym::arith::types::INST_INHABITED_SEMIRING_DEFAULT
                .get()
                .clone()
        })),
        _ => internal(d, "a semiring"),
    }
}

/// `MonadSemiring NormM`'s `modifySemiring f`.
pub(crate) fn modify_semiring(d: &mut NormM<'_>, f: impl FnOnce(Semiring) -> Semiring) -> Res<()> {
    let k = get_kind(d);
    match k.view() {
        KindView::CommSemiring { id } => {
            let id = id.clone();
            modify_arith_state(nsym(d), |s| {
                let v = modify_at(s.semirings(), &id, |r| {
                    let t = f(r.to_semiring().clone());
                    r.with_to_semiring(t)
                });
                s.with_semirings(v)
            });
            Ok(())
        }
        KindView::Semiring { id } => {
            let id = id.clone();
            modify_arith_state(nsym(d), |s| {
                let v = modify_at(s.nc_semirings(), &id, f);
                s.with_nc_semirings(v)
            });
            Ok(())
        }
        _ => internal(d, "a semiring"),
    }
}

type VarMap = lean_types::lean::data::persistent_hash_map::PersistentHashMap<ExprPtr, Nat>;

/// `MonadMkVar NormM`'s `mkVar e`: the variable of `e`, created on first use.
pub fn mk_var(d: &mut NormM<'_>, e: &Expr) -> Nat {
    let key = ExprPtr::mk(e.clone());
    if let Some(x) = d.with_state(|s| VarMap::cast_ref(s.var_map()).find(&key).cloned()) {
        return x;
    }
    let x = Nat::from_u64(d.with_state(|s| s.vars().len()) as u64);
    let x2 = x.clone();
    d.state().update(|s| {
        let vars = s.vars().clone().push(e.clone());
        let m = VarMap::from_obj(s.var_map().clone()).insert(key, x2);
        s.with_vars(vars).with_var_map(m.into_obj())
    });
    x
}

/// `MonadGetVar NormM`'s `getVar x`.
pub fn get_var(d: &mut NormM<'_>, x: &Nat) -> Expr {
    let vars = d.with_state(|s| s.vars().clone());
    get_bang(&vars, x, || Expr::bvar(Nat::small(0)))
}

/// `kind.isRing`.
pub fn kind_is_ring(k: &Kind) -> bool {
    matches!(k.view(), KindView::CommRing { .. } | KindView::Ring { .. })
}

/// `kind.isComm`.
pub fn kind_is_comm(k: &Kind) -> bool {
    matches!(
        k.view(),
        KindView::CommRing { .. } | KindView::CommSemiring { .. }
    )
}

// ----- Rewrite steps

use crate::arith::denote_expr::{denote_nat_num, denote_num};
use crate::arith::functions::{
    app, cl, get_int_cast_fn, get_inv_fn, get_mul_fn, get_mul_fn_p, get_nat_cast_fn,
    get_nat_cast_fn_p, get_neg_fn, get_pow_fn,
};
use crate::expr_match::safe::{app_of, spine};
use crate::lit_values::{get_int_value, get_nat_value};
use crate::sym_m::share;
use lean_obj::Int;
use lean_types::init::grind::ring::comm_solver::{Mon, Poly, PolyView};
use lean_types::init::prelude::Name;
use lean_types::lean::level::Level;

crate::name! {
    NAT = "Nat",
    INT = "Int",
    EQ = "Eq",
    EQ_REFL = "Eq.refl",
    LIST = "List",
    NAT_CAST = "NatCast.natCast",
    INT_CAST = "IntCast.intCast",
    HMUL = "HMul.hMul",
    HPOW = "HPow.hPow",
    NEG = "Neg.neg",
    INV = "Inv.inv",
    OF_NAT = "OfNat.ofNat",
    SMUL_NAT_EQ_MUL = "Lean.Grind.smul_nat_eq_mul",
    SMUL_INT_EQ_MUL = "Lean.Grind.smul_int_eq_mul",
    NAT_CAST_EQ_OF_NAT = "Lean.Grind.Semiring.natCast_eq_ofNat",
    INT_CAST_NONPOS = "Lean.Grind.Ring.intCast_eq_ofNat_of_nonpos",
    INT_CAST_NONNEG = "Lean.Grind.Ring.intCast_eq_ofNat_of_nonneg",
    DIV_EQ_MUL_INV = "Lean.Grind.Field.div_eq_mul_inv",
    INV_MUL = "Lean.Grind.Field.inv_mul",
    INV_POW = "Lean.Grind.Field.inv_pow",
    INV_NEG = "Lean.Grind.Field.inv_neg",
    INV_INV = "Lean.Grind.Field.inv_inv",
    INV_ZERO = "Lean.Grind.Field.inv_zero",
    INV_ONE = "Lean.Grind.Field.inv_one",
    DENOTE_VARS = "Lean.Grind.CommRing.InvVars.denoteVars",
    IFF_SYMM = "Iff.symm",
    PROPEXT = "propext",
    MAX_TERMS = "sym.arith.maxTerms",
    MAX_DEGREE = "sym.arith.maxDegree",
}

fn mk_expected_prop_hint(h: Expr, p: Expr) -> Expr {
    lean_calls::lean::meta::app_builder::mk_expected_prop_hint(h, p)
}

/// `mkApp3 (mkConst ``Eq [u.succ]) type a b`.
fn mk_eq(u: &Level, ty: &Expr, a: &Expr, b: &Expr) -> Expr {
    app(cl(EQ.get(), &[&Level::succ(u.clone())]), &[ty, a, b])
}

/// `e.appFn!`.
fn app_fn(e: &Expr) -> Expr {
    match e.view() {
        lean_types::lean::expr::ExprView::App { r#fn, .. } => r#fn.clone(),
        _ => {
            lean_panic("PANIC at Lean.Expr.appFn! Lean.Expr:931:14: application expected");
            Expr::bvar(Nat::small(0))
        }
    }
}

/// `type.isConstOf n`.
fn is_const_of(e: &Expr, n: &Name) -> bool {
    matches!(e.view(), lean_types::lean::expr::ExprView::Const { decl_name, .. } if decl_name == n)
}

/// `Option.get!` of an instance field.
fn get_inst(o: &LOption<Expr>) -> Expr {
    match o.get() {
        Some(e) => e.clone(),
        None => {
            lean_panic("PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none");
            Expr::bvar(Nat::small(0))
        }
    }
}

use lean_types::Option as LOption;

/// `getArithType? e`: the carrier type of a supported operator application or numeral cast.
pub fn get_arith_type_q(e: &Expr) -> Option<Expr> {
    let (f, args) = spine(e);
    let lean_types::lean::expr::ExprView::Const { decl_name, .. } = f.view() else {
        return None;
    };
    let n = name_str(decl_name)?;
    let k = args.len();
    match (n.as_str(), k) {
        ("HAdd.hAdd" | "HSub.hSub" | "HMul.hMul" | "HDiv.hDiv", 6) => Some(args[0].clone()),
        ("HPow.hPow", 6) => is_const_of(&args[1], NAT.get()).then(|| args[0].clone()),
        ("HSMul.hSMul", 6) => (is_const_of(&args[0], NAT.get())
            || is_const_of(&args[0], INT.get()))
        .then(|| args[1].clone()),
        ("Neg.neg" | "Inv.inv", 3) => Some(args[0].clone()),
        ("NatCast.natCast", 3) => get_nat_value(&args[2]).map(|_| args[0].clone()),
        ("IntCast.intCast", 3) => get_int_value(&args[2]).map(|_| args[0].clone()),
        _ => None,
    }
}

/// The dotted string of a name of string components.
pub(crate) fn name_str(n: &Name) -> Option<String> {
    use lean_types::init::prelude::NameView;
    let mut parts = Vec::new();
    let mut cur = n.clone();
    loop {
        let next = match cur.view() {
            NameView::Anonymous => break,
            NameView::Str { pre, str } => {
                parts.push(str.as_str().to_string());
                pre.clone()
            }
            NameView::Num { .. } => return None,
        };
        cur = next;
    }
    parts.reverse();
    Some(parts.join("."))
}

/// `isFieldKind kind` (private).
pub fn is_field_kind(s: &mut SymM<'_>, kind: &Kind) -> Res<bool> {
    let KindView::CommRing { id } = kind.view() else {
        return Ok(false);
    };
    let st = get_arith_state(s)?;
    let ring = get_bang(st.rings(), id, || {
        lean_calls::lean::meta::sym::arith::types::INST_INHABITED_COMM_RING_DEFAULT
            .get()
            .clone()
    });
    Ok(ring.field_inst_q().get().is_some())
}

/// `mkSMulStep kind isNat e₁ k a` (private): `k • a ↦ ↑k * a`.
pub fn mk_smul_step(
    d: &mut NormM<'_>,
    kind: &Kind,
    is_nat: bool,
    e1: &Expr,
    k: &Expr,
    a: &Expr,
) -> Res<(Expr, Expr)> {
    let (ty, u, cast_fn, mul_fn, thm) = if kind_is_ring(kind) {
        let ring = get_ring(d)?;
        if is_nat {
            let c = get_nat_cast_fn(d)?;
            let m = get_mul_fn(d)?;
            let thm = app(
                cl(SMUL_NAT_EQ_MUL.get(), &[ring.u()]),
                &[ring.r#type(), ring.semiring_inst()],
            );
            (ring.r#type().clone(), ring.u().clone(), c, m, thm)
        } else {
            let c = get_int_cast_fn(d)?;
            let m = get_mul_fn(d)?;
            let thm = app(
                cl(SMUL_INT_EQ_MUL.get(), &[ring.u()]),
                &[ring.r#type(), ring.ring_inst()],
            );
            (ring.r#type().clone(), ring.u().clone(), c, m, thm)
        }
    } else {
        let sr = get_semiring(d)?;
        let c = get_nat_cast_fn_p(d)?;
        let m = get_mul_fn_p(d)?;
        let thm = app(
            cl(SMUL_NAT_EQ_MUL.get(), &[sr.u()]),
            &[sr.r#type(), sr.semiring_inst()],
        );
        (sr.r#type().clone(), sr.u().clone(), c, m, thm)
    };
    let scalar = if is_nat { NAT.get() } else { INT.get() };
    let k2 = if is_const_of(&ty, scalar) {
        k.clone()
    } else {
        Expr::app(cast_fn, k.clone())
    };
    let e2 = share(nsym(d), app(mul_fn, &[&k2, a]))?;
    let h = mk_expected_prop_hint(app(thm, &[k, a]), mk_eq(&u, &ty, e1, &e2));
    Ok((e2, h))
}

/// `mkCastLitStep? kind e` (private): a cast of a numeral rewritten to the numeral.
pub fn mk_cast_lit_step_q(d: &mut NormM<'_>, kind: &Kind, e: &Expr) -> Res<Option<(Expr, Expr)>> {
    let (f, args) = spine(e);
    if let Some([_, _, a]) = app_of(&f, &args, NAT_CAST.get(), 3) {
        let a = a.clone();
        let Some(k) = get_nat_value(&a) else {
            return Ok(None);
        };
        let (ty, u, cast_fn, semiring_inst) = if kind_is_ring(kind) {
            let ring = get_ring(d)?;
            let c = get_nat_cast_fn(d)?;
            (
                ring.r#type().clone(),
                ring.u().clone(),
                c,
                ring.semiring_inst().clone(),
            )
        } else {
            let sr = get_semiring(d)?;
            let c = get_nat_cast_fn_p(d)?;
            (
                sr.r#type().clone(),
                sr.u().clone(),
                c,
                sr.semiring_inst().clone(),
            )
        };
        let fe = canon_expr(d, app_fn(e))?;
        if !crate::expr_ptr::is_same_expr(&cast_fn, &fe) {
            return Ok(None);
        }
        let num = if kind_is_ring(kind) {
            denote_num(d, &Int::of_nat(&k))?
        } else {
            denote_nat_num(d, &k)?
        };
        let e2 = share(nsym(d), num)?;
        let thm = app(
            cl(NAT_CAST_EQ_OF_NAT.get(), &[&u]),
            &[&ty, &semiring_inst, &a],
        );
        return Ok(Some((
            e2.clone(),
            mk_expected_prop_hint(thm, mk_eq(&u, &ty, e, &e2)),
        )));
    }
    if let Some([_, _, a]) = app_of(&f, &args, INT_CAST.get(), 3) {
        let a = a.clone();
        if !kind_is_ring(kind) {
            return Ok(None);
        }
        let Some(k) = get_int_value(&a) else {
            return Ok(None);
        };
        let c = get_int_cast_fn(d)?;
        let fe = canon_expr(d, app_fn(e))?;
        if !crate::expr_ptr::is_same_expr(&c, &fe) {
            return Ok(None);
        }
        let ring = get_ring(d)?;
        let num = denote_num(d, &k)?;
        let e2 = share(nsym(d), num)?;
        let thm_name = if k < Int::from_i64(0) {
            INT_CAST_NONPOS.get()
        } else {
            INT_CAST_NONNEG.get()
        };
        let thm = app(
            cl(thm_name, &[ring.u()]),
            &[
                ring.r#type(),
                ring.ring_inst(),
                &a,
                lean_calls::lean::expr::EAGER_REFL_BOOL_TRUE.get(),
            ],
        );
        return Ok(Some((
            e2.clone(),
            mk_expected_prop_hint(thm, mk_eq(ring.u(), ring.r#type(), e, &e2)),
        )));
    }
    Ok(None)
}

/// `mkFieldStep thm e₁ e₂` (private).
pub fn mk_field_step(d: &mut NormM<'_>, thm: Expr, e1: &Expr, e2: Expr) -> Res<(Expr, Expr)> {
    let ring = get_comm_ring(d)?;
    let e2 = share(nsym(d), e2)?;
    let r = ring.to_ring();
    Ok((
        e2.clone(),
        mk_expected_prop_hint(thm, mk_eq(r.u(), r.r#type(), e1, &e2)),
    ))
}

/// `mkDivStep e a b` (private): `a / b ↦ a * b⁻¹`.
pub fn mk_div_step(d: &mut NormM<'_>, e: &Expr, a: &Expr, b: &Expr) -> Res<(Expr, Expr)> {
    let ring = get_comm_ring(d)?;
    let r = ring.to_ring();
    let thm = app(
        cl(DIV_EQ_MUL_INV.get(), &[r.u()]),
        &[r.r#type(), &get_inst(ring.field_inst_q()), a, b],
    );
    let m = get_mul_fn(d)?;
    let i = get_inv_fn(d)?;
    mk_field_step(d, thm, e, app(m, &[a, &Expr::app(i, b.clone())]))
}

/// `mkInvStep? e x` (private): the field rewrites of `x⁻¹`.
pub fn mk_inv_step_q(d: &mut NormM<'_>, e: &Expr, x: &Expr) -> Res<Option<(Expr, Expr)>> {
    let ring = get_comm_ring(d)?;
    let field_inst = get_inst(ring.field_inst_q());
    let inv_fn = get_inv_fn(d)?;
    let distrib = d.ctx().distrib();
    let u = ring.to_ring().u().clone();
    let ty = ring.to_ring().r#type().clone();
    let thm = |n: &Name| app(cl(n, &[&u]), &[&ty, &field_inst]);
    let (f, args) = spine(x);
    if let Some([_, _, _, _, a, b]) = app_of(&f, &args, HMUL.get(), 6) {
        let (a, b) = (a.clone(), b.clone());
        if !distrib {
            return Ok(None);
        }
        let m = get_mul_fn(d)?;
        let fe = canon_expr(d, app_fn(&app_fn(x)))?;
        if !crate::expr_ptr::is_same_expr(&m, &fe) {
            return Ok(None);
        }
        let m2 = get_mul_fn(d)?;
        let rhs = app(
            m2,
            &[
                &Expr::app(inv_fn.clone(), a.clone()),
                &Expr::app(inv_fn, b.clone()),
            ],
        );
        return Ok(Some(mk_field_step(
            d,
            app(thm(INV_MUL.get()), &[&a, &b]),
            e,
            rhs,
        )?));
    }
    if let Some([_, _, _, _, a, k]) = app_of(&f, &args, HPOW.get(), 6) {
        let (a, k) = (a.clone(), k.clone());
        if !distrib || get_nat_value(&k).is_none() {
            return Ok(None);
        }
        let p = get_pow_fn(d)?;
        let fe = canon_expr(d, app_fn(&app_fn(x)))?;
        if !crate::expr_ptr::is_same_expr(&p, &fe) {
            return Ok(None);
        }
        let p2 = get_pow_fn(d)?;
        let rhs = app(p2, &[&Expr::app(inv_fn, a.clone()), &k]);
        return Ok(Some(mk_field_step(
            d,
            app(thm(INV_POW.get()), &[&a, &k]),
            e,
            rhs,
        )?));
    }
    if let Some([_, _, a]) = app_of(&f, &args, NEG.get(), 3) {
        let a = a.clone();
        let n = get_neg_fn(d)?;
        let fe = canon_expr(d, app_fn(x))?;
        if !crate::expr_ptr::is_same_expr(&n, &fe) {
            return Ok(None);
        }
        let n2 = get_neg_fn(d)?;
        let rhs = Expr::app(n2, Expr::app(inv_fn, a.clone()));
        return Ok(Some(mk_field_step(
            d,
            Expr::app(thm(INV_NEG.get()), a),
            e,
            rhs,
        )?));
    }
    if let Some([_, _, a]) = app_of(&f, &args, INV.get(), 3) {
        let a = a.clone();
        let fe = canon_expr(d, app_fn(x))?;
        if !crate::expr_ptr::is_same_expr(&inv_fn, &fe) {
            return Ok(None);
        }
        return Ok(Some(mk_field_step(
            d,
            Expr::app(thm(INV_INV.get()), a.clone()),
            e,
            a,
        )?));
    }
    if app_of(&f, &args, OF_NAT.get(), 3).is_some() {
        return Ok(match get_nat_value(x).and_then(|n| n.to_u64()) {
            Some(0) => {
                let z = denote_num(d, &Int::from_i64(0))?;
                Some(mk_field_step(d, thm(INV_ZERO.get()), e, z)?)
            }
            Some(1) => {
                let o = denote_num(d, &Int::from_i64(1))?;
                Some(mk_field_step(d, thm(INV_ONE.get()), e, o)?)
            }
            _ => None,
        });
    }
    Ok(None)
}

/// `fieldChar0?` (private): the field and characteristic-zero instances.
pub fn field_char0_q(d: &mut NormM<'_>) -> Res<Option<(Expr, Expr)>> {
    let k = get_kind(d);
    if !matches!(k.view(), KindView::CommRing { .. }) {
        return Ok(None);
    }
    let ring = get_comm_ring(d)?;
    let Some(fi) = ring.field_inst_q().get().cloned() else {
        return Ok(None);
    };
    let Some(ci) = ring.to_ring().char_inst_q().get().cloned() else {
        return Ok(None);
    };
    if !ci.snd().is_zero() {
        return Ok(None);
    }
    Ok(Some((fi, ci.fst().clone())))
}

/// `getInvVars vars` (private): the variables `c⁻¹` for a numeral `c ≥ 1`.
pub fn get_inv_vars(d: &mut NormM<'_>, vars: &[Expr]) -> Res<Vec<(Nat, Nat)>> {
    let inv_fn = get_inv_fn(d)?;
    let mut invs = Vec::new();
    for (x, e) in vars.iter().enumerate() {
        let (f, args) = spine(e);
        let Some([_, _, n]) = app_of(&f, &args, INV.get(), 3) else {
            continue;
        };
        let n = n.clone();
        let fe = canon_expr(d, app_fn(e))?;
        if !crate::expr_ptr::is_same_expr(&inv_fn, &fe) {
            continue;
        }
        let Some(c) = get_nat_value(&n) else {
            continue;
        };
        if !c.is_zero() {
            invs.push((Nat::from_u64(x as u64), c));
        }
    }
    Ok(invs)
}

/// `sharesMonomial p x y` (private): a monomial of `p` contains both `x` and `y`.
pub fn shares_monomial(p: &Poly, x: &Nat, y: &Nat) -> bool {
    let mut cur = p.clone();
    loop {
        let next = match cur.view() {
            PolyView::Num { .. } => return false,
            PolyView::Add { v, p, .. } => {
                if !degree_of(v, x).is_zero() && !degree_of(v, y).is_zero() {
                    return true;
                }
                p.clone()
            }
            PolyView::_Phantom(..) => unreachable!(),
        };
        cur = next;
    }
}

/// `m.degreeOf x`.
fn degree_of(m: &Mon, x: &Nat) -> Nat {
    lean_calls::init::grind::ring::comm_solver::degree_of(m, x)
}

/// `invAtomPairs vars p` (private): the pairs `(y, x)` with `vars[y] = vars[x]⁻¹` sharing a
/// monomial of `p`.
pub fn inv_atom_pairs(d: &mut NormM<'_>, vars: &[Expr], p: &Poly) -> Res<Vec<(Nat, Nat)>> {
    let inv_fn = get_inv_fn(d)?;
    let mut result = Vec::new();
    for (y, e) in vars.iter().enumerate() {
        let (f, args) = spine(e);
        let Some([_, _, n]) = app_of(&f, &args, INV.get(), 3) else {
            continue;
        };
        let n = n.clone();
        let fe = canon_expr(d, app_fn(e))?;
        if !crate::expr_ptr::is_same_expr(&inv_fn, &fe) {
            continue;
        }
        let Some(x) = vars
            .iter()
            .position(|v| crate::expr_ptr::is_same_expr(v, &n))
        else {
            continue;
        };
        let (y, x) = (Nat::from_u64(y as u64), Nat::from_u64(x as u64));
        if !shares_monomial(p, &x, &y) {
            continue;
        }
        result.push((y, x));
    }
    Ok(result)
}

/// `mkInvVarsOk type u ctx invsE` (private).
pub fn mk_inv_vars_ok(ty: &Expr, u: &Level, ctx: &Expr, invs_e: &Expr) -> Expr {
    let us = Level::succ(u.clone());
    app(
        cl(EQ_REFL.get(), &[&us]),
        &[
            &Expr::app(cl(LIST.get(), &[u]), ty.clone()),
            &app(cl(DENOTE_VARS.get(), &[u]), &[ty, ctx, invs_e]),
        ],
    )
}

/// `mkDefEqStep e e'` (private): `e = e'` by `Eq.refl`.
pub fn mk_def_eq_step(
    d: &mut NormM<'_>,
    e: &Expr,
    e2: &Expr,
) -> Res<lean_types::lean::meta::sym::simp::simp_m::Result> {
    let k = get_kind(d);
    let (ty, u) = if kind_is_ring(&k) {
        let r = get_ring(d)?;
        (r.r#type().clone(), r.u().clone())
    } else {
        let s = get_semiring(d)?;
        (s.r#type().clone(), s.u().clone())
    };
    let us = Level::succ(u.clone());
    let h = mk_expected_prop_hint(
        app(cl(EQ_REFL.get(), &[&us]), &[&ty, e2]),
        mk_eq(&u, &ty, e, e2),
    );
    Ok(lean_types::lean::meta::sym::simp::simp_m::Result::step(
        e2.clone(),
        h,
        false,
        false,
    ))
}

/// `polyConfig` (private): the characteristic, the structure's kind and the budget options.
pub fn poly_config(
    d: &mut NormM<'_>,
) -> Res<lean_types::lean::meta::sym::arith::safe_poly::PolyConfig> {
    use slean_core::rt::core_m::CoreOps;
    let kind = get_kind(d);
    let char_q = match kind.view() {
        KindView::CommRing { .. } | KindView::Ring { .. } => {
            let r = get_ring(d)?;
            r.char_inst_q()
                .get()
                .and_then(|p| (!p.snd().is_zero()).then(|| p.snd().clone()))
        }
        _ => None,
    };
    let opts = nsym(d).inner().inner().options();
    let max_terms = slean_core::rt::options::get_nat(&opts, MAX_TERMS.get(), 64);
    let max_degree = slean_core::rt::options::get_nat(&opts, MAX_DEGREE.get(), 64);
    Ok(
        lean_types::lean::meta::sym::arith::safe_poly::PolyConfig::mk(
            LOption::from_option(char_q),
            !kind_is_ring(&kind),
            kind_is_comm(&kind),
            LOption::some(Nat::from_u64(max_terms as u64)),
            LOption::some(Nat::from_u64(max_degree as u64)),
        ),
    )
}

// ----- Helpers of the certificates and the relations

crate::name! {
    RARRAY_LEAF = "Lean.RArray.leaf",
    RARRAY_BRANCH = "Lean.RArray.branch",
    DVD_NORM_UNSAT = "Lean.Grind.CommRing.dvd_norm_unsat_expr",
    DVD_NORM = "Lean.Grind.CommRing.dvd_norm_expr",
}

/// `mkContext type zero vars` (private): the `RArray` of the variables (`zero` for none).
pub fn mk_context(
    m: &mut lean_types::monad::MetaM<'_>,
    ty: &Expr,
    zero: &Expr,
    vars: &[Expr],
) -> Res<Expr> {
    let u = lean_calls::lean::meta::dec_level::get_dec_level(m, ty.clone())?;
    let leaf = cl(RARRAY_LEAF.get(), &[&u]);
    let branch = cl(RARRAY_BRANCH.get(), &[&u]);
    // `RArray.ofFn (vars[·])`, then `RArray.toExpr type id`.
    fn go(leaf: &Expr, branch: &Expr, ty: &Expr, vars: &[Expr], lb: usize, ub: usize) -> Expr {
        if lb + 1 == ub {
            return app(leaf.clone(), &[ty, &vars[lb]]);
        }
        let mid = (lb + ub) / 2;
        let l = go(leaf, branch, ty, vars, lb, mid);
        let r = go(leaf, branch, ty, vars, mid, ub);
        app(
            branch.clone(),
            &[
                ty,
                &lean_calls::lean::expr::mk_raw_nat_lit(Nat::from_u64(mid as u64)),
                &l,
                &r,
            ],
        )
    }
    if vars.is_empty() {
        return Ok(app(leaf, &[ty, zero]));
    }
    Ok(go(&leaf, &branch, ty, vars, 0, vars.len()))
}

/// `splitPoly char? p` (private): the positive and the negated negative monomials, and the
/// constant.
pub fn split_poly(char_q: Option<&Nat>, p: &Poly) -> (Poly, Poly, Int) {
    let neg_q = |k: &Int| -> Option<Int> {
        match char_q {
            None => (k < &Int::from_i64(0)).then(|| k.neg()),
            Some(c) => {
                let ci = Int::of_nat(c);
                (k > &ci.ediv(&Int::from_i64(2))).then(|| ci.sub(k))
            }
        }
    };
    match p.view() {
        PolyView::Num { k } => (
            Poly::num(Int::from_i64(0)),
            Poly::num(Int::from_i64(0)),
            neg_q(k).map(|x| x.neg()).unwrap_or_else(|| k.clone()),
        ),
        PolyView::Add { k, v, p } => {
            let (l, r, c) = split_poly(char_q, p);
            match neg_q(k) {
                Some(k2) => (l, Poly::add(k2, v.clone(), r), c),
                None => (Poly::add(k.clone(), v.clone(), l), r, c),
            }
        }
        PolyView::_Phantom(..) => unreachable!(),
    }
}

/// `commonPart p q` (private): the monomials both have, with the smaller coefficients.
pub fn common_part(p: &Poly, q: &Poly) -> Poly {
    match (p.view(), q.view()) {
        (PolyView::Num { k: a }, PolyView::Num { k: b }) => {
            Poly::num(if a <= b { a.clone() } else { b.clone() })
        }
        (PolyView::Num { .. }, PolyView::Add { p: q2, .. }) => common_part(p, q2),
        (PolyView::Add { p: p2, .. }, PolyView::Num { .. }) => common_part(p2, q),
        (
            PolyView::Add {
                k: k1,
                v: m1,
                p: p2,
            },
            PolyView::Add {
                k: k2,
                v: m2,
                p: q2,
            },
        ) => match lean_calls::init::grind::ring::comm_solver::grevlex(m1, m2) {
            1 => Poly::add(
                if k1 <= k2 { k1.clone() } else { k2.clone() },
                m1.clone(),
                common_part(p2, q2),
            ),
            2 => common_part(p2, q),
            _ => common_part(p, q2),
        },
        _ => unreachable!(),
    }
}

/// `mkIffSymm a b h` (private).
pub fn mk_iff_symm(a: &Expr, b: &Expr, h: &Expr) -> Expr {
    app(cl(IFF_SYMM.get(), &[]), &[a, b, h])
}

/// `mkPropExt a b h` (private).
pub fn mk_prop_ext(a: &Expr, b: &Expr, h: &Expr) -> Expr {
    app(cl(PROPEXT.get(), &[]), &[a, b, h])
}

/// `polyConst p` (private).
pub fn poly_const(p: &Poly) -> Int {
    let mut cur = p.clone();
    loop {
        let next = match cur.view() {
            PolyView::Num { k } => return k.clone(),
            PolyView::Add { p, .. } => p.clone(),
            PolyView::_Phantom(..) => unreachable!(),
        };
        cur = next;
    }
}

/// `gcdMonCoeffs p` (private).
pub fn gcd_mon_coeffs(p: &Poly) -> Nat {
    match p.view() {
        PolyView::Num { .. } => Nat::small(0),
        PolyView::Add { k, p, .. } => k.nat_abs().gcd(&gcd_mon_coeffs(p)),
        PolyView::_Phantom(..) => unreachable!(),
    }
}

/// `divMonCoeffs k p` (private).
pub fn div_mon_coeffs(k: &Nat, p: &Poly) -> Poly {
    match p.view() {
        PolyView::Num { .. } => Poly::num(Int::from_i64(0)),
        PolyView::Add { k: c, v, p } => {
            Poly::add(c.ediv(&Int::of_nat(k)), v.clone(), div_mon_coeffs(k, p))
        }
        PolyView::_Phantom(..) => unreachable!(),
    }
}

/// `modInvGo c r₀ r₁ t₀ t₁` (private): the extended Euclidean algorithm.
fn mod_inv_go(c: &Nat, r0: Int, r1: Int, t0: Int, t1: Int) -> Option<Int> {
    let (mut r0, mut r1, mut t0, mut t1) = (r0, r1, t0, t1);
    let zero = Int::from_i64(0);
    loop {
        if r1 == zero {
            return (r0 == Int::from_i64(1)).then(|| t0.emod(&Int::of_nat(c)));
        }
        let q = r0.ediv(&r1);
        let r2 = r0.sub(&q.mul(&r1));
        let t2 = t0.sub(&q.mul(&t1));
        r0 = r1;
        r1 = r2;
        t0 = t1;
        t1 = t2;
    }
}

/// `modInv? k c` (private): the inverse of `k` modulo `c`.
pub fn mod_inv_q(k: &Int, c: &Nat) -> Option<Int> {
    let ci = Int::of_nat(c);
    mod_inv_go(
        c,
        ci.clone(),
        k.emod(&ci),
        Int::from_i64(0),
        Int::from_i64(1),
    )
}

/// `solvableCoeff? c p` (private).
pub fn solvable_coeff_q(c: &Nat, p: &Poly) -> Option<Int> {
    let PolyView::Add { k: k1, p: rest, .. } = p.view() else {
        return None;
    };
    match rest.view() {
        PolyView::Num { .. } => Some(k1.clone()),
        PolyView::Add {
            k: k2, p: rest2, ..
        } => match rest2.view() {
            PolyView::Num { k } if k == &Int::from_i64(0) => {
                (k1.add(k2) == Int::of_nat(c)).then(|| k1.clone())
            }
            _ => None,
        },
        PolyView::_Phantom(..) => unreachable!(),
    }
}

/// `normalizeDvdCore e₁ dvdFn k x p vars` (private): `k ∣ p` with the coefficients divided by
/// their gcd with `k`, or `False`.
#[allow(clippy::too_many_arguments)]
pub fn normalize_dvd_core(
    d: &mut NormM<'_>,
    e1: &Expr,
    dvd_fn: &Expr,
    k: &Int,
    x: &lean_types::init::grind::ring::comm_solver::Expr,
    p: &Poly,
    vars: &[Expr],
) -> Res<lean_types::lean::meta::sym::arith::norm::CoreResult> {
    use crate::arith::to_expr::{int_to_expr, of_ring_expr};
    use lean_types::lean::meta::sym::arith::norm::CoreResult;
    let ring = get_ring(d)?;
    let g = k.nat_abs().gcd(&gcd_mon_coeffs(p));
    let c = poly_const(p);
    let q = div_mon_coeffs(&g, p);
    let nc = get_nat_cast_fn(d)?;
    let zero = Expr::app(nc, lean_calls::lean::expr::mk_nat_lit(Nat::small(0)));
    let ctx = mk_context(nsym(d).inner_mut(), ring.r#type(), &zero, vars)?;
    let gi = Int::of_nat(&g);
    let eager = lean_calls::lean::expr::EAGER_REFL_BOOL_TRUE.get().clone();
    if c.emod(&gi) != Int::from_i64(0) {
        let h = app(
            cl(DVD_NORM_UNSAT.get(), &[]),
            &[
                &ctx,
                &int_to_expr(k),
                &of_ring_expr(x.clone()),
                &crate::arith::to_expr::of_poly(q),
                &int_to_expr(&gi),
                &int_to_expr(&c),
                &eager,
            ],
        );
        let e2 = crate::sym_m::get_false_expr(nsym(d))?;
        return Ok(CoreResult::step(
            e2.clone(),
            mk_expected_prop_hint(h, lean_calls::lean::expr::mk_prop_eq(e1.clone(), e2)),
        ));
    }
    let k2 = k.ediv(&gi);
    let x2 = crate::arith::poly::poly_to_expr(
        &lean_calls::init::grind::ring::comm_solver::add_const(q.clone(), &c.ediv(&gi)),
    );
    let xe = crate::arith::denote_expr::denote_ring_expr_prime(d, vars, &x2)?;
    let e2 = share(
        nsym(d),
        app(
            dvd_fn.clone(),
            &[&lean_calls::lean::expr::mk_int_lit(&k2), &xe],
        ),
    )?;
    if crate::expr_ptr::is_same_expr(&e2, e1) {
        return Ok(CoreResult::normal());
    }
    let h = app(
        cl(DVD_NORM.get(), &[]),
        &[
            &ctx,
            &int_to_expr(k),
            &of_ring_expr(x.clone()),
            &of_ring_expr(x2),
            &int_to_expr(&k2),
            &crate::arith::to_expr::of_poly(q),
            &int_to_expr(&gi),
            &int_to_expr(&c),
            &eager,
        ],
    );
    Ok(CoreResult::step(
        e2.clone(),
        mk_expected_prop_hint(h, lean_calls::lean::expr::mk_prop_eq(e1.clone(), e2)),
    ))
}

/// `relThmName rel comm char` (private): the lemma of a normalized relation.
pub fn rel_thm_name(rel: u8, comm: bool, char: bool) -> Name {
    let r = match rel {
        0 => "eq",
        1 => "le",
        _ => "lt",
    };
    let c = if char { "C" } else { "" };
    let nc = if comm { "" } else { "_nc" };
    crate::names::make(&format!("Lean.Grind.CommRing.{r}_norm_expr{c}{nc}"))
}

// ----- C entries (the compiled signatures' argument forms)

/// `Kind.isRing k`.
pub fn entry_kind_is_ring(k: &Kind) -> bool {
    kind_is_ring(k)
}

/// `Kind.isComm k`.
pub fn entry_kind_is_comm(k: &Kind) -> bool {
    kind_is_comm(k)
}

/// `getKind`.
pub fn entry_get_kind(d: &mut NormM<'_>) -> Res<Kind> {
    Ok(get_kind(d))
}

/// `getArithType? e`.
pub fn entry_get_arith_type_q(e: Expr) -> LOption<Expr> {
    LOption::from_option(get_arith_type_q(&e))
}

/// `isFieldKind kind`.
pub fn entry_is_field_kind(s: &mut SymM<'_>, kind: &Kind) -> Res<bool> {
    is_field_kind(s, kind)
}

fn pair(p: (Expr, Expr)) -> lean_types::Prod<Expr, Expr> {
    lean_types::Prod::new(p.0, p.1)
}

/// `mkSMulStep kind isNat e₁ k a`.
pub fn entry_mk_smul_step(
    d: &mut NormM<'_>,
    kind: &Kind,
    is_nat: bool,
    e1: Expr,
    k: Expr,
    a: Expr,
) -> Res<lean_types::Prod<Expr, Expr>> {
    Ok(pair(mk_smul_step(d, kind, is_nat, &e1, &k, &a)?))
}

/// `mkCastLitStep? kind e`.
pub fn entry_mk_cast_lit_step_q(
    d: &mut NormM<'_>,
    kind: &Kind,
    e: Expr,
) -> Res<LOption<lean_types::Prod<Expr, Expr>>> {
    Ok(LOption::from_option(
        mk_cast_lit_step_q(d, kind, &e)?.map(pair),
    ))
}

/// `mkFieldStep thm e₁ e₂`.
pub fn entry_mk_field_step(
    d: &mut NormM<'_>,
    thm: Expr,
    e1: Expr,
    e2: Expr,
) -> Res<lean_types::Prod<Expr, Expr>> {
    Ok(pair(mk_field_step(d, thm, &e1, e2)?))
}

/// `mkDivStep e a b`.
pub fn entry_mk_div_step(
    d: &mut NormM<'_>,
    e: Expr,
    a: Expr,
    b: Expr,
) -> Res<lean_types::Prod<Expr, Expr>> {
    Ok(pair(mk_div_step(d, &e, &a, &b)?))
}

/// `mkInvStep? e x`.
pub fn entry_mk_inv_step_q(
    d: &mut NormM<'_>,
    e: Expr,
    x: Expr,
) -> Res<LOption<lean_types::Prod<Expr, Expr>>> {
    Ok(LOption::from_option(mk_inv_step_q(d, &e, &x)?.map(pair)))
}

/// `fieldChar0?`.
pub fn entry_field_char0_q(d: &mut NormM<'_>) -> Res<LOption<lean_types::Prod<Expr, Expr>>> {
    Ok(LOption::from_option(field_char0_q(d)?.map(pair)))
}

fn nat_pairs(v: Vec<(Nat, Nat)>) -> LArray<lean_types::Prod<Nat, Nat>> {
    LArray::from_vec(
        v.into_iter()
            .map(|(a, b)| lean_types::Prod::new(a, b))
            .collect(),
    )
}

/// `getInvVars vars`.
pub fn entry_get_inv_vars(
    d: &mut NormM<'_>,
    vars: LArray<Expr>,
) -> Res<LArray<lean_types::Prod<Nat, Nat>>> {
    let v: Vec<Expr> = vars.iter().cloned().collect();
    Ok(nat_pairs(get_inv_vars(d, &v)?))
}

/// `sharesMonomial p x y`.
pub fn entry_shares_monomial(p: &Poly, x: &Nat, y: &Nat) -> bool {
    shares_monomial(p, x, y)
}

/// `invAtomPairs vars p`.
pub fn entry_inv_atom_pairs(
    d: &mut NormM<'_>,
    vars: LArray<Expr>,
    p: &Poly,
) -> Res<LArray<lean_types::Prod<Nat, Nat>>> {
    let v: Vec<Expr> = vars.iter().cloned().collect();
    Ok(nat_pairs(inv_atom_pairs(d, &v, p)?))
}

/// `mkInvVarsOk type u ctx invsE`.
pub fn entry_mk_inv_vars_ok(ty: Expr, u: Level, ctx: Expr, invs_e: Expr) -> Expr {
    mk_inv_vars_ok(&ty, &u, &ctx, &invs_e)
}

/// `mkContext type zero vars`.
pub fn entry_mk_context(
    m: &mut lean_types::monad::MetaM<'_>,
    ty: Expr,
    zero: Expr,
    vars: LArray<Expr>,
) -> Res<Expr> {
    let v: Vec<Expr> = vars.iter().cloned().collect();
    mk_context(m, &ty, &zero, &v)
}

/// `polyConfig`.
pub fn entry_poly_config(
    d: &mut NormM<'_>,
) -> Res<lean_types::lean::meta::sym::arith::safe_poly::PolyConfig> {
    poly_config(d)
}

/// `mkDefEqStep e e'`.
pub fn entry_mk_def_eq_step(
    d: &mut NormM<'_>,
    e: Expr,
    e2: Expr,
) -> Res<lean_types::lean::meta::sym::simp::simp_m::Result> {
    mk_def_eq_step(d, &e, &e2)
}

/// `splitPoly char? p`.
pub fn entry_split_poly(
    char_q: LOption<Nat>,
    p: Poly,
) -> lean_types::Prod<Poly, lean_types::Prod<Poly, Int>> {
    let (l, r, c) = split_poly(char_q.get(), &p);
    lean_types::Prod::new(l, lean_types::Prod::new(r, c))
}

/// `commonPart p q`.
pub fn entry_common_part(p: Poly, q: Poly) -> Poly {
    common_part(&p, &q)
}

/// `mkIffSymm a b h`.
pub fn entry_mk_iff_symm(a: Expr, b: Expr, h: Expr) -> Expr {
    mk_iff_symm(&a, &b, &h)
}

/// `mkPropExt a b h`.
pub fn entry_mk_prop_ext(a: Expr, b: Expr, h: Expr) -> Expr {
    mk_prop_ext(&a, &b, &h)
}

/// `polyConst p`.
pub fn entry_poly_const(p: &Poly) -> Int {
    poly_const(p)
}

/// `gcdMonCoeffs p`.
pub fn entry_gcd_mon_coeffs(p: &Poly) -> Nat {
    gcd_mon_coeffs(p)
}

/// `divMonCoeffs k p`.
pub fn entry_div_mon_coeffs(k: Nat, p: Poly) -> Poly {
    div_mon_coeffs(&k, &p)
}

/// `modInv? k c`.
pub fn entry_mod_inv_q(k: &Int, c: Nat) -> LOption<Int> {
    LOption::from_option(mod_inv_q(k, &c))
}

/// `solvableCoeff? c p`.
pub fn entry_solvable_coeff_q(c: Nat, p: Poly) -> LOption<Int> {
    LOption::from_option(solvable_coeff_q(&c, &p))
}

/// `relThmName rel comm char`.
pub fn entry_rel_thm_name(
    rel: lean_types::lean::meta::sym::arith::norm::RelKind,
    comm: bool,
    char: bool,
) -> Name {
    rel_thm_name(rel as u8, comm, char)
}

/// `normalizeDvdCore e₁ dvdFn k x p vars`.
#[allow(clippy::too_many_arguments)]
pub fn entry_normalize_dvd_core(
    d: &mut NormM<'_>,
    e1: Expr,
    dvd_fn: Expr,
    k: &Int,
    x: lean_types::init::grind::ring::comm_solver::Expr,
    p: Poly,
    vars: LArray<Expr>,
) -> Res<lean_types::lean::meta::sym::arith::norm::CoreResult> {
    let v: Vec<Expr> = vars.iter().cloned().collect();
    normalize_dvd_core(d, &e1, &dvd_fn, k, &x, &p, &v)
}

// ----- Certificates

crate::name! {
    TRUE_INTRO = "True.intro",
    MUL_INV_CANCEL = "Lean.Grind.Field.mul_inv_cancel",
    INV_ATOMS_OK_CONS = "Lean.Grind.CommRing.InvAtoms.ok_cons",
    PROD = "Prod",
    PROD_MK = "Prod.mk",
    LIST_NIL = "List.nil",
    LIST_CONS = "List.cons",
    EQ_OF_TO_POLY_Q = "Lean.Grind.CommRing.Expr.eq_of_toPolyQ_eq",
    EQ_OF_CANCEL_INVS = "Lean.Grind.CommRing.Expr.eq_of_cancelInvs_eq",
    EQ_OF_TO_POLY_C = "Lean.Grind.CommRing.Expr.eq_of_toPolyC_eq",
    EQ_OF_TO_POLY = "Lean.Grind.CommRing.Expr.eq_of_toPoly_eq",
    EQ_OF_TO_POLY_C_NC = "Lean.Grind.CommRing.Expr.eq_of_toPolyC_nc_eq",
    EQ_OF_TO_POLY_NC = "Lean.Grind.CommRing.Expr.eq_of_toPoly_nc_eq",
    EQ_NORM_S = "Lean.Grind.CommRing.eq_normS",
    EQ_NORM_S_NC = "Lean.Grind.CommRing.eq_normS_nc",
}

type RingExpr = lean_types::init::grind::ring::comm_solver::Expr;
type CoreResult = lean_types::lean::meta::sym::arith::norm::CoreResult;

/// `toExpr (l : List (Nat × Nat))`: `ToExpr`'s list and pair instances over `Nat`.
fn nat_pairs_to_expr(l: &[(Nat, Nat)]) -> Expr {
    let z = Level::zero();
    let nat = cl(NAT.get(), &[]);
    let ty = app(cl(PROD.get(), &[&z, &z]), &[&nat, &nat]);
    let nil = Expr::app(cl(LIST_NIL.get(), &[&z]), ty.clone());
    let cons = Expr::app(cl(LIST_CONS.get(), &[&z]), ty);
    l.iter().rev().fold(nil, |acc, (a, b)| {
        let p = app(
            cl(PROD_MK.get(), &[&z, &z]),
            &[
                &nat,
                &nat,
                &lean_calls::lean::expr::mk_nat_lit(a.clone()),
                &lean_calls::lean::expr::mk_nat_lit(b.clone()),
            ],
        );
        app(cons.clone(), &[&p, &acc])
    })
}

/// A list of pairs as the Lean `List (Var × Var)` (`InvAtoms`) or `List (Var × Nat)`.
fn pair_list(l: &[(Nat, Nat)]) -> lean_types::List<lean_types::Prod<Nat, Nat>> {
    l.iter().rev().fold(lean_types::List::nil(), |acc, (a, b)| {
        lean_types::List::cons(lean_types::Prod::new(a.clone(), b.clone()), acc)
    })
}

/// `invAtomsList ainvs` (private).
pub fn inv_atoms_list(ainvs: &[(Nat, Nat, Expr)]) -> Vec<(Nat, Nat)> {
    ainvs
        .iter()
        .map(|(y, x, _)| (y.clone(), x.clone()))
        .collect()
}

/// `mkInvAtomsOk ring ctx vars ainvs` (private): the proof of `InvAtoms.ok`.
pub fn mk_inv_atoms_ok(
    ring: &CommRing,
    ctx: &Expr,
    vars: &[Expr],
    ainvs: &[(Nat, Nat, Expr)],
) -> Expr {
    let r = ring.to_ring();
    let u = r.u();
    let fi = get_inst(ring.field_inst_q());
    fn go(
        r: &Ring,
        u: &Level,
        fi: &Expr,
        ctx: &Expr,
        vars: &[Expr],
        l: &[(Nat, Nat, Expr)],
    ) -> Expr {
        let Some(((y, x, h), rest)) = l.split_first() else {
            return cl(TRUE_INTRO.get(), &[]);
        };
        let vx = vars.get(idx(x)).cloned().unwrap_or_else(|| {
            lean_panic("Error: index out of bounds");
            Expr::bvar(Nat::small(0))
        });
        let hxy = app(cl(MUL_INV_CANCEL.get(), &[u]), &[r.r#type(), fi, &vx, h]);
        app(
            cl(INV_ATOMS_OK_CONS.get(), &[u]),
            &[
                r.r#type(),
                r.ring_inst(),
                ctx,
                &lean_calls::lean::expr::mk_nat_lit(y.clone()),
                &lean_calls::lean::expr::mk_nat_lit(x.clone()),
                &nat_pairs_to_expr(&inv_atoms_list(rest)),
                &hxy,
                &go(r, u, fi, ctx, vars, rest),
            ],
        )
    }
    go(r, u, &fi, ctx, vars, ainvs)
}

/// `renameMon m f commutative` (private): the variables renamed, sorted when commutative.
fn rename_mon(
    m: &Mon,
    f: &lean_types::lean::meta::tactic::grind::var_rename::VarRename,
    commutative: bool,
) -> Mon {
    use lean_types::init::grind::ring::comm_solver::{MonView, Power};
    let mut pws: Vec<Power> = Vec::new();
    let mut cur = m.clone();
    loop {
        let next = match cur.view() {
            MonView::Unit => break,
            MonView::Mult { p, m } => {
                pws.push(Power::mk(
                    crate::arith::var_rename::rename_var(f, p.x()),
                    p.k().clone(),
                ));
                m.clone()
            }
            MonView::_Phantom(..) => unreachable!(),
        };
        cur = next;
    }
    if commutative {
        qsort(&mut pws, |a, b| a.x() < b.x());
    }
    pws.into_iter()
        .rev()
        .fold(Mon::unit(), |m, pw| Mon::mult(pw, m))
}

/// `renamePoly p f commutative` (private): the variables renamed, the monomials re-sorted.
pub fn rename_poly(
    p: &Poly,
    f: &lean_types::lean::meta::tactic::grind::var_rename::VarRename,
    commutative: bool,
) -> Poly {
    let mut terms: Vec<(Int, Mon)> = Vec::new();
    let mut cur = p.clone();
    let c = loop {
        let next = match cur.view() {
            PolyView::Num { k } => break k.clone(),
            PolyView::Add { k, v, p } => {
                terms.push((k.clone(), rename_mon(v, f, commutative)));
                p.clone()
            }
            PolyView::_Phantom(..) => unreachable!(),
        };
        cur = next;
    };
    qsort(&mut terms, |a, b| {
        lean_calls::init::grind::ring::comm_solver::grevlex(&a.1, &b.1) == 2
    });
    terms
        .into_iter()
        .rev()
        .fold(Poly::num(c), |p, (k, m)| Poly::add(k, m, p))
}

/// `Array.qsort` (Lean's in-place quicksort, `lt` a strict order).
pub(crate) fn qsort<T: Clone>(v: &mut [T], lt: impl Fn(&T, &T) -> bool + Copy) {
    fn sort<T: Clone>(v: &mut [T], lo: usize, hi: usize, lt: impl Fn(&T, &T) -> bool + Copy) {
        // `Array.qsort.sort`: median-of-three pivot, Lomuto partition (`qpartition`).
        if lo >= hi {
            return;
        }
        let mid = lo + (hi - lo) / 2;
        if lt(&v[mid], &v[lo]) {
            v.swap(mid, lo);
        }
        if lt(&v[hi], &v[lo]) {
            v.swap(hi, lo);
        }
        if lt(&v[mid], &v[hi]) {
            v.swap(mid, hi);
        }
        let pivot = v[hi].clone();
        let mut i = lo;
        for j in lo..hi {
            if lt(&v[j], &pivot) {
                v.swap(i, j);
                i += 1;
            }
        }
        v.swap(i, hi);
        if i > lo {
            sort(v, lo, i - 1, lt);
        }
        sort(v, i + 1, hi, lt);
    }
    if v.len() > 1 {
        let n = v.len();
        sort(v, 0, n - 1, lt);
    }
}

/// `compactVars re` (private): the variables of `re`, sorted by `Expr.lt`, renamed `0, 1, …`.
pub fn compact_vars(
    d: &mut NormM<'_>,
    re: &RingExpr,
) -> (
    lean_types::lean::meta::tactic::grind::var_rename::VarRename,
    Vec<Expr>,
) {
    let vars: Vec<Expr> = d.with_state(|s| s.vars().iter().cloned().collect());
    let set = crate::arith::var_rename::expr_collect_vars(re, <lean_types::lean_std::data::hash_set::basic::HashSet<Nat> as lean_containers::HashSetExt<Nat>>::empty());
    let mut used: Vec<Nat> = crate::arith::var_rename::vars_to_array(&set);
    let get = |i: &Nat| {
        vars.get(idx(i))
            .cloned()
            .unwrap_or_else(|| Expr::bvar(Nat::small(0)))
    };
    qsort(&mut used, |i, j| {
        lean_calls::lean::expr::expr_lt(&get(i), &get(j))
    });
    let f = lean_calls::lean::meta::tactic::grind::var_rename::mk_var_rename(&LArray::from_vec(
        used.clone(),
    ));
    let vs = used.iter().map(get).collect();
    (f, vs)
}

crate::name! {
    STD_IS_LINEAR_ORDER = "Std.IsLinearOrder",
    EQ_NORM_UNSAT = "Lean.Grind.CommRing.eq_norm_unsat_expr",
    EQ_NORM_DIV = "Lean.Grind.CommRing.eq_norm_div_expr",
    LE_NORM_TIGHT = "Lean.Grind.CommRing.le_norm_tight_expr",
    EQ_NORM_MUL_C = "Lean.Grind.CommRing.eq_norm_mul_exprC",
    EQ_NORM_A = "Lean.Grind.CommRing.eq_normA_expr",
    LE_NORM_A = "Lean.Grind.CommRing.le_normA_expr",
    LT_NORM_A = "Lean.Grind.CommRing.lt_normA_expr",
    EQ_NORM_Q = "Lean.Grind.CommRing.eq_normQ_expr",
    LE_NORM_Q = "Lean.Grind.CommRing.le_normQ_expr",
    LT_NORM_Q = "Lean.Grind.CommRing.lt_normQ_expr",
    ADD = "Add",
    ADD_RIGHT_CANCEL = "Lean.Grind.AddRightCancel",
    ADD_RIGHT_CANCEL_IFF = "Lean.Grind.AddRightCancel.add_right_cancel_iff",
    INST_HADD = "instHAdd",
    TO_ADD = "Lean.Grind.Semiring.toAdd",
    HADD = "HAdd.hAdd",
    TO_ORDERED_ADD = "Lean.Grind.OrderedRing.toOrderedAdd",
    ADD_LE_LEFT_IFF = "Lean.Grind.OrderedAdd.add_le_left_iff",
    ADD_LT_LEFT_IFF = "Lean.Grind.OrderedAdd.add_lt_left_iff",
    TO_ADD_COMM_MONOID = "Lean.Grind.NatModule.toAddCommMonoid",
    TO_NAT_MODULE = "Lean.Grind.Semiring.toNatModule",
}

/// `mkPolyQExpr q vars invs` (private): the reification of a rational polynomial, its
/// denominator's inverse as a variable.
pub fn mk_poly_q_expr(
    d: &mut NormM<'_>,
    q: &PolyQ,
    mut vars: Vec<Expr>,
    mut invs: Vec<(Nat, Nat)>,
) -> Res<(RingExpr, Vec<Expr>, Vec<(Nat, Nat)>)> {
    use crate::arith::poly::poly_to_expr;
    if q.den() == &Nat::small(1) {
        return Ok((poly_to_expr(q.num()), vars, invs));
    }
    let i = get_inv_fn(d)?;
    let dn = denote_num(d, &Int::of_nat(q.den()))?;
    let inv_d = share(nsym(d), Expr::app(i, dn))?;
    let x = vars
        .iter()
        .position(|v| crate::expr_ptr::is_same_expr(v, &inv_d))
        .unwrap_or(vars.len());
    if x == vars.len() {
        vars.push(inv_d);
    }
    let xn = Nat::from_u64(x as u64);
    if !invs.iter().any(|(y, _)| y == &xn) {
        invs.push((xn.clone(), q.den().clone()));
    }
    let one = Poly::num(Int::from_i64(1));
    let re = if lean_calls::init::grind::ring::comm_solver::inst_b_eq_poly_beq(q.num(), &one) {
        RingExpr::var(xn)
    } else {
        RingExpr::mul(poly_to_expr(q.num()), RingExpr::var(xn))
    };
    Ok((re, vars, invs))
}

/// The characteristic instance and value of a ring, when nonzero.
fn nonzero_char(r: &Ring) -> Option<(Expr, Nat)> {
    r.char_inst_q()
        .get()
        .and_then(|p| (!p.snd().is_zero()).then(|| (p.fst().clone(), p.snd().clone())))
}

/// `mkCertificate e₁ re p vars ainvs` (private): the normal form of `e₁` (reified as `re`, with
/// polynomial `p`) and its proof.
pub fn mk_certificate(
    d: &mut NormM<'_>,
    e1: &Expr,
    re: &RingExpr,
    p: &Poly,
    vars: Vec<Expr>,
    ainvs: &[(Nat, Nat, Expr)],
) -> Res<CoreResult> {
    use crate::arith::poly::poly_to_expr;
    use crate::arith::to_expr::of_ring_expr;
    let kind = get_kind(d);
    let nat0 = || lean_calls::lean::expr::mk_nat_lit(Nat::small(0));
    let (ty, u, inst, char_q, zero) = match kind.view() {
        KindView::CommRing { .. } => {
            let ring = get_comm_ring(d)?;
            let r = ring.to_ring().clone();
            let z = Expr::app(get_nat_cast_fn(d)?, nat0());
            (
                r.r#type().clone(),
                r.u().clone(),
                ring.comm_ring_inst().clone(),
                nonzero_char(&r),
                z,
            )
        }
        KindView::Ring { .. } => {
            let r = get_ring(d)?;
            let z = Expr::app(get_nat_cast_fn(d)?, nat0());
            (
                r.r#type().clone(),
                r.u().clone(),
                r.ring_inst().clone(),
                nonzero_char(&r),
                z,
            )
        }
        KindView::CommSemiring { .. } => {
            let s = get_comm_semiring(d)?;
            let sr = s.to_semiring().clone();
            let z = Expr::app(get_nat_cast_fn_p(d)?, nat0());
            (
                sr.r#type().clone(),
                sr.u().clone(),
                s.comm_semiring_inst().clone(),
                None,
                z,
            )
        }
        _ => {
            let sr = get_semiring(d)?;
            let z = Expr::app(get_nat_cast_fn_p(d)?, nat0());
            (
                sr.r#type().clone(),
                sr.u().clone(),
                sr.semiring_inst().clone(),
                None,
                z,
            )
        }
    };
    let fc = field_char0_q(d)?;
    let invs = if fc.is_some() {
        get_inv_vars(d, &vars)?
    } else {
        Vec::new()
    };
    let ainvs_l = inv_atoms_list(ainvs);
    let (re2, vars, invs) = if !invs.is_empty() {
        let q = to_poly_q(p, &invs, &ainvs_l);
        mk_poly_q_expr(d, &q, vars, invs)?
    } else if !ainvs.is_empty() {
        (poly_to_expr(&cancel_invs(p, &ainvs_l)), vars, invs)
    } else {
        (poly_to_expr(p), vars, invs)
    };
    let den = if kind_is_ring(&kind) {
        crate::arith::denote_expr::denote_ring_expr_prime(d, &vars, &re2)?
    } else {
        crate::arith::denote_expr::denote_semiring_expr_prime(d, &vars, &re2)?
    };
    let e2 = share(nsym(d), den)?;
    if crate::expr_ptr::is_same_expr(&e2, e1) {
        return Ok(CoreResult::normal());
    }
    let ctx = mk_context(nsym(d).inner_mut(), &ty, &zero, &vars)?;
    let hoka = if ainvs.is_empty() {
        cl(TRUE_INTRO.get(), &[])
    } else {
        let ring = get_comm_ring(d)?;
        mk_inv_atoms_ok(&ring, &ctx, &vars, ainvs)
    };
    let ainvs_e = nat_pairs_to_expr(&ainvs_l);
    let eager = lean_calls::lean::expr::EAGER_REFL_BOOL_TRUE.get().clone();
    let (re_e, re2_e) = (of_ring_expr(re.clone()), of_ring_expr(re2));
    let h = if !invs.is_empty() {
        let (field_inst, char_inst) = fc.clone().unwrap_or_else(|| {
            lean_panic("PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none");
            (Expr::bvar(Nat::small(0)), Expr::bvar(Nat::small(0)))
        });
        let invs_e = nat_pairs_to_expr(&invs);
        let thm = app(
            cl(EQ_OF_TO_POLY_Q.get(), &[&u]),
            &[&ty, &field_inst, &char_inst],
        );
        app(
            thm,
            &[
                &ctx,
                &invs_e,
                &mk_inv_vars_ok(&ty, &u, &ctx, &invs_e),
                &ainvs_e,
                &hoka,
                &re_e,
                &re2_e,
                &eager,
            ],
        )
    } else if !ainvs.is_empty() {
        let thm = app(cl(EQ_OF_CANCEL_INVS.get(), &[&u]), &[&ty, &inst]);
        app(thm, &[&ctx, &ainvs_e, &hoka, &re_e, &re2_e, &eager])
    } else {
        let thm = match (kind.view(), &char_q) {
            (KindView::CommRing { .. }, Some((ci, c))) => app(
                cl(EQ_OF_TO_POLY_C.get(), &[&u]),
                &[
                    &ty,
                    &lean_calls::lean::expr::mk_nat_lit(c.clone()),
                    &inst,
                    ci,
                ],
            ),
            (KindView::CommRing { .. }, None) => app(cl(EQ_OF_TO_POLY.get(), &[&u]), &[&ty, &inst]),
            (KindView::Ring { .. }, Some((ci, c))) => app(
                cl(EQ_OF_TO_POLY_C_NC.get(), &[&u]),
                &[
                    &ty,
                    &lean_calls::lean::expr::mk_nat_lit(c.clone()),
                    &inst,
                    ci,
                ],
            ),
            (KindView::Ring { .. }, None) => app(cl(EQ_OF_TO_POLY_NC.get(), &[&u]), &[&ty, &inst]),
            (KindView::CommSemiring { .. }, _) => app(cl(EQ_NORM_S.get(), &[&u]), &[&ty, &inst]),
            _ => app(cl(EQ_NORM_S_NC.get(), &[&u]), &[&ty, &inst]),
        };
        app(thm, &[&ctx, &re_e, &re2_e, &eager])
    };
    Ok(CoreResult::step(
        e2.clone(),
        mk_expected_prop_hint(h, mk_eq(&u, &ty, e1, &e2)),
    ))
}

/// `p.toPolyQ invs ainvs` (compiled `Init.Grind.Ring.FieldSolver`).
fn to_poly_q(p: &Poly, invs: &[(Nat, Nat)], ainvs: &[(Nat, Nat)]) -> PolyQ {
    lean_calls::init::grind::ring::field_solver::poly_to_poly_q(
        p.clone(),
        pair_list(invs),
        pair_list(ainvs),
    )
}

/// `p.cancelInvs ainvs` (compiled `Init.Grind.Ring.FieldSolver`).
fn cancel_invs(p: &Poly, ainvs: &[(Nat, Nat)]) -> Poly {
    lean_calls::init::grind::ring::field_solver::cancel_invs(p.clone(), pair_list(ainvs))
}

type PolyQ = lean_types::init::grind::ring::field_solver::PolyQ;

/// `RingExpr == RingExpr`.
fn rexpr_eq(a: &RingExpr, b: &RingExpr) -> bool {
    lean_calls::init::grind::ring::comm_solver::inst_b_eq_expr_beq(a, b)
}

/// `Option.get!` of an order field.
fn oget(o: &LOption<Expr>) -> Expr {
    get_inst(o)
}

/// `normalizeRelCore rel relFn order? e lhs rhs l r pl pr vars ainvs lhsOnly` (private): the
/// normal form of the relation `e := relFn lhs rhs` and its proof.
#[allow(clippy::too_many_arguments)]
pub fn normalize_rel_core(
    d: &mut NormM<'_>,
    rel: u8,
    rel_fn: &Expr,
    order_q: Option<&lean_types::lean::meta::sym::arith::types::Order>,
    e: &Expr,
    lhs: &Expr,
    rhs: &Expr,
    l: &RingExpr,
    r: &RingExpr,
    pl: &Poly,
    pr: &Poly,
    vars: &[Expr],
    ainvs: &[(Nat, Nat, Expr)],
    lhs_only: bool,
) -> Res<CoreResult> {
    use crate::arith::poly::poly_to_expr;
    use crate::arith::to_expr::{int_to_expr, of_poly, of_ring_expr};
    use lean_calls::init::grind::ring::comm_solver as cs;
    use lean_types::init::grind::ring::comm_solver::ExprView as RV;
    let (eq, le) = (0u8, 1u8);
    let kind = get_kind(d);
    let budget = d.ctx().poly_cfg().clone();
    let eager = lean_calls::lean::expr::EAGER_REFL_BOOL_TRUE.get().clone();
    let prop_eq = |a: &Expr, b: &Expr| lean_calls::lean::expr::mk_prop_eq(a.clone(), b.clone());
    let order = || -> lean_types::lean::meta::sym::arith::types::Order {
        match order_q {
            Some(o) => o.clone(),
            None => {
                lean_panic("PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none");
                lean_calls::lean::meta::sym::arith::types::INST_INHABITED_ORDER_DEFAULT
                    .get()
                    .clone()
            }
        }
    };
    if kind_is_ring(&kind) {
        let ring = get_ring(d)?;
        let u = ring.u().clone();
        let inst = if kind_is_comm(&kind) {
            get_comm_ring(d)?.comm_ring_inst().clone()
        } else {
            ring.ring_inst().clone()
        };
        let char_q = nonzero_char(&ring);
        if lhs_only && rel == eq {
            let simple = matches!(
                (l.view(), r.view()),
                (RV::Var { .. }, RV::Var { .. })
                    | (RV::Var { .. }, RV::Num { .. })
                    | (RV::Num { .. }, RV::Var { .. })
            );
            if simple {
                let sl = if matches!(l.view(), RV::Num { .. }) {
                    canon_expr(d, lhs.clone())?
                } else {
                    lhs.clone()
                };
                let sr = if matches!(r.view(), RV::Num { .. }) {
                    canon_expr(d, rhs.clone())?
                } else {
                    rhs.clone()
                };
                let e2 = share(nsym(d), app(rel_fn.clone(), &[&sl, &sr]))?;
                if crate::expr_ptr::is_same_expr(&e2, e) {
                    return Ok(CoreResult::normal());
                }
                let refl = app(
                    cl(EQ_REFL.get(), &[&Level::succ(Level::zero())]),
                    &[&Expr::sort(Level::zero()), &e2],
                );
                return Ok(CoreResult::step(
                    e2.clone(),
                    mk_expected_prop_hint(refl, prop_eq(e, &e2)),
                ));
            }
        }
        let neg_pr = crate::arith::safe_poly::mul_const(&budget, &Int::from_i64(-1), pr.clone());
        let Some(p) = crate::arith::safe_poly::combine(nsym(d), &budget, pl, &neg_pr)? else {
            return Ok(CoreResult::not_applicable());
        };
        let fc = field_char0_q(d)?;
        let mut invs = if fc.is_some() {
            get_inv_vars(d, vars)?
        } else {
            Vec::new()
        };
        let ainvs_l = inv_atoms_list(ainvs);
        let lin_inst = if invs.is_empty() || rel == eq {
            None
        } else {
            let o = order();
            synth_instance_q(
                d,
                app(
                    cl(STD_IS_LINEAR_ORDER.get(), &[&u]),
                    &[ring.r#type(), o.le_inst()],
                ),
            )?
        };
        if rel != eq && lin_inst.is_none() {
            invs.clear();
        }
        let mut p = if !invs.is_empty() {
            to_poly_q(&p, &invs, &ainvs_l).num().clone()
        } else if !ainvs.is_empty() {
            cancel_invs(&p, &ainvs_l)
        } else {
            p
        };
        let mut tight: Option<(Poly, Int, Int)> = None;
        if is_const_of(ring.r#type(), INT.get())
            && invs.is_empty()
            && ainvs.is_empty()
            && char_q.is_none()
            && rel != 2
        {
            let k = gcd_mon_coeffs(&p);
            if k > Nat::small(1) {
                let c = poly_const(&p);
                let q = div_mon_coeffs(&k, &p);
                let ki = Int::of_nat(&k);
                if rel == eq && c.emod(&ki) != Int::from_i64(0) {
                    let z = Expr::app(
                        get_nat_cast_fn(d)?,
                        lean_calls::lean::expr::mk_nat_lit(Nat::small(0)),
                    );
                    let ctx = mk_context(nsym(d).inner_mut(), ring.r#type(), &z, vars)?;
                    let h = app(
                        cl(EQ_NORM_UNSAT.get(), &[]),
                        &[
                            &ctx,
                            &of_ring_expr(l.clone()),
                            &of_ring_expr(r.clone()),
                            &of_poly(q),
                            &int_to_expr(&ki),
                            &int_to_expr(&c),
                            &eager,
                        ],
                    );
                    let e2 = crate::sym_m::get_false_expr(nsym(d))?;
                    return Ok(CoreResult::step(
                        e2.clone(),
                        mk_expected_prop_hint(h, prop_eq(e, &e2)),
                    ));
                }
                let k2 = if rel == eq {
                    c.ediv(&ki)
                } else {
                    lean_calls::init::data::int::linear::cdiv(&c, &ki)
                };
                p = cs::add_const(q.clone(), &k2);
                tight = Some((q, ki, c));
            }
        }
        let mut scale: Option<(Int, Int)> = None;
        if lhs_only
            && rel == eq
            && kind_is_comm(&kind)
            && ainvs.is_empty()
            && let Some((_, c)) = &char_q
            && let Some(k) = solvable_coeff_q(c, &p)
            && k != Int::from_i64(1)
            && let Some(k2) = mod_inv_q(&k, c)
        {
            p = cs::mul_const_c(&k2, p, c.clone());
            scale = Some((k, k2));
        }
        if lhs_only
            && rel == eq
            && char_q.is_none()
            && rexpr_eq(r, &RingExpr::num(Int::from_i64(0)))
            && rexpr_eq(&poly_to_expr(&p), l)
        {
            return Ok(CoreResult::normal());
        }
        let one = Int::from_i64(1);
        let mono = |m: &Mon| Poly::add(one.clone(), m.clone(), Poly::num(Int::from_i64(0)));
        let (lp, rp) = if lhs_only {
            let mut res = (p.clone(), Poly::num(Int::from_i64(0)));
            if rel == eq {
                if let PolyView::Add {
                    k: k1,
                    v: m1,
                    p: rest,
                } = p.view()
                {
                    match &char_q {
                        None => {
                            if let PolyView::Add {
                                k: k2,
                                v: m2,
                                p: rest2,
                            } = rest.view()
                            {
                                let rest2_zero = matches!(rest2.view(), PolyView::Num { k } if k == &Int::from_i64(0));
                                if rest2_zero && k1 == &one && k2 == &Int::from_i64(-1) {
                                    res = (mono(m1), mono(m2));
                                } else if rest2_zero && k1 == &Int::from_i64(-1) && k2 == &one {
                                    res = (mono(m2), mono(m1));
                                }
                            } else if let PolyView::Num { k } = rest.view()
                                && k1 == &one
                            {
                                res = (mono(m1), Poly::num(k.neg()));
                            }
                        }
                        Some((_, c)) => {
                            if k1 == &one {
                                match rest.view() {
                                    PolyView::Add {
                                        k: k2,
                                        v: m2,
                                        p: rest2,
                                    } if matches!(rest2.view(), PolyView::Num { k } if k == &Int::from_i64(0)) => {
                                        if k2.add(&one) == Int::of_nat(c) {
                                            res = (mono(m1), mono(m2));
                                        }
                                    }
                                    PolyView::Num { k } => {
                                        let ci = Int::of_nat(c);
                                        res = (mono(m1), Poly::num(ci.sub(k).emod(&ci)));
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                }
            }
            res
        } else {
            let (lp, rp, c) = split_poly(char_q.as_ref().map(|(_, c)| c), &p);
            let zero = Int::from_i64(0);
            (
                if c > zero { cs::add_const(lp, &c) } else { lp },
                if c < zero {
                    cs::add_const(rp, &c.neg())
                } else {
                    rp
                },
            )
        };
        let l2 = poly_to_expr(&lp);
        let r2 = poly_to_expr(&rp);
        let dl = crate::arith::denote_expr::denote_ring_expr_prime(d, vars, &l2)?;
        let dr = crate::arith::denote_expr::denote_ring_expr_prime(d, vars, &r2)?;
        let e2 = share(nsym(d), app(rel_fn.clone(), &[&dl, &dr]))?;
        if crate::expr_ptr::is_same_expr(&e2, e) {
            return Ok(CoreResult::normal());
        }
        let z = Expr::app(
            get_nat_cast_fn(d)?,
            lean_calls::lean::expr::mk_nat_lit(Nat::small(0)),
        );
        let ctx = mk_context(nsym(d).inner_mut(), ring.r#type(), &z, vars)?;
        let hoka = if ainvs.is_empty() {
            cl(TRUE_INTRO.get(), &[])
        } else {
            let cr = get_comm_ring(d)?;
            mk_inv_atoms_ok(&cr, &ctx, vars, ainvs)
        };
        let ainvs_e = nat_pairs_to_expr(&ainvs_l);
        let (le_, re_, le2, re2) = (
            of_ring_expr(l.clone()),
            of_ring_expr(r.clone()),
            of_ring_expr(l2),
            of_ring_expr(r2),
        );
        let ty = ring.r#type().clone();
        let h = if let Some((q, k, c)) = tight {
            if rel == eq {
                app(
                    cl(EQ_NORM_DIV.get(), &[]),
                    &[&ctx, &le_, &re_, &le2, &re2, &int_to_expr(&k), &eager],
                )
            } else {
                app(
                    cl(LE_NORM_TIGHT.get(), &[]),
                    &[
                        &ctx,
                        &le_,
                        &re_,
                        &le2,
                        &re2,
                        &of_poly(q),
                        &int_to_expr(&k),
                        &int_to_expr(&c),
                        &eager,
                    ],
                )
            }
        } else if let Some((k, k2)) = scale {
            let (ci, c) = char_q.clone().unwrap_or_else(|| {
                lean_panic("PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none");
                (Expr::bvar(Nat::small(0)), Nat::small(0))
            });
            let h = app(
                cl(EQ_NORM_MUL_C.get(), &[&u]),
                &[&ty, &lean_calls::lean::expr::mk_nat_lit(c), &inst, &ci],
            );
            app(
                h,
                &[
                    &ctx,
                    &le_,
                    &re_,
                    &le2,
                    &re2,
                    &int_to_expr(&k),
                    &int_to_expr(&k2),
                    &eager,
                ],
            )
        } else if invs.is_empty() && ainvs.is_empty() {
            let base = |name: &Name| match &char_q {
                None => app(cl(name, &[&u]), &[&ty, &inst]),
                Some((ci, c)) => app(
                    cl(name, &[&u]),
                    &[
                        &ty,
                        &lean_calls::lean::expr::mk_nat_lit(c.clone()),
                        &inst,
                        ci,
                    ],
                ),
            };
            let b = base(&rel_thm_name(rel, kind_is_comm(&kind), char_q.is_some()));
            let h = if rel == eq {
                b
            } else if rel == le {
                let o = order();
                app(
                    b,
                    &[
                        o.le_inst(),
                        &oget(o.lt_inst_q()),
                        o.is_preorder_inst(),
                        &oget(o.ordered_ring_inst_q()),
                    ],
                )
            } else {
                let o = order();
                app(
                    b,
                    &[
                        o.le_inst(),
                        &oget(o.lt_inst_q()),
                        &oget(o.lawful_order_lt_inst_q()),
                        o.is_preorder_inst(),
                        &oget(o.ordered_ring_inst_q()),
                    ],
                )
            };
            app(h, &[&ctx, &le_, &re_, &le2, &re2, &eager])
        } else if invs.is_empty() {
            let base = |name: &Name| app(cl(name, &[&u]), &[&ty, &inst]);
            let h = if rel == eq {
                base(EQ_NORM_A.get())
            } else if rel == le {
                let o = order();
                app(
                    base(LE_NORM_A.get()),
                    &[
                        o.le_inst(),
                        &oget(o.lt_inst_q()),
                        o.is_preorder_inst(),
                        &oget(o.ordered_ring_inst_q()),
                    ],
                )
            } else {
                let o = order();
                app(
                    base(LT_NORM_A.get()),
                    &[
                        o.le_inst(),
                        &oget(o.lt_inst_q()),
                        &oget(o.lawful_order_lt_inst_q()),
                        o.is_preorder_inst(),
                        &oget(o.ordered_ring_inst_q()),
                    ],
                )
            };
            app(h, &[&ctx, &ainvs_e, &hoka, &le_, &re_, &le2, &re2, &eager])
        } else {
            let (fi, ci) = fc.clone().unwrap_or_else(|| {
                lean_panic("PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none");
                (Expr::bvar(Nat::small(0)), Expr::bvar(Nat::small(0)))
            });
            let base = |name: &Name| app(cl(name, &[&u]), &[&ty, &fi, &ci]);
            let lin = || {
                lin_inst.clone().unwrap_or_else(|| {
                    lean_panic(
                        "PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none",
                    );
                    Expr::bvar(Nat::small(0))
                })
            };
            let h = if rel == eq {
                base(EQ_NORM_Q.get())
            } else {
                let o = order();
                let n = if rel == le {
                    LE_NORM_Q.get()
                } else {
                    LT_NORM_Q.get()
                };
                app(
                    base(n),
                    &[
                        o.le_inst(),
                        &oget(o.lt_inst_q()),
                        &oget(o.lawful_order_lt_inst_q()),
                        &lin(),
                        &oget(o.ordered_ring_inst_q()),
                    ],
                )
            };
            let invs_e = nat_pairs_to_expr(&invs);
            app(
                h,
                &[
                    &ctx,
                    &invs_e,
                    &mk_inv_vars_ok(&ty, &u, &ctx, &invs_e),
                    &ainvs_e,
                    &hoka,
                    &le_,
                    &re_,
                    &le2,
                    &re2,
                    &eager,
                ],
            )
        };
        return Ok(CoreResult::step(
            e2.clone(),
            mk_expected_prop_hint(h, prop_eq(e, &e2)),
        ));
    }
    normalize_rel_core_semiring(d, rel, rel_fn, order_q, e, lhs, rhs, l, r, pl, pr, vars)
}

/// `normalizeRelCore`'s semiring branch: the common part of both sides cancelled, when a
/// cancellation lemma exists.
#[allow(clippy::too_many_arguments)]
fn normalize_rel_core_semiring(
    d: &mut NormM<'_>,
    rel: u8,
    rel_fn: &Expr,
    order_q: Option<&lean_types::lean::meta::sym::arith::types::Order>,
    e: &Expr,
    lhs: &Expr,
    rhs: &Expr,
    l: &RingExpr,
    r: &RingExpr,
    pl: &Poly,
    pr: &Poly,
    vars: &[Expr],
) -> Res<CoreResult> {
    use crate::arith::poly::{poly_is_zero, poly_to_expr};
    use crate::arith::to_expr::of_ring_expr;
    use lean_calls::init::grind::ring::comm_solver as cs;
    use lean_types::lean::meta::sym::simp::simp_m::Result as SResult;
    let kind = get_kind(d);
    let sr = get_semiring(d)?;
    let u = sr.u().clone();
    let ty = sr.r#type().clone();
    let (inst, norm_s) = if kind_is_comm(&kind) {
        (
            get_comm_semiring(d)?.comm_semiring_inst().clone(),
            EQ_NORM_S.get(),
        )
    } else {
        (sr.semiring_inst().clone(), EQ_NORM_S_NC.get())
    };
    let order = || -> lean_types::lean::meta::sym::arith::types::Order {
        match order_q {
            Some(o) => o.clone(),
            None => {
                lean_panic("PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none");
                lean_calls::lean::meta::sym::arith::types::INST_INHABITED_ORDER_DEFAULT
                    .get()
                    .clone()
            }
        }
    };
    // `cancel?`: the lemma `a = b ↔ a + c = b + c` (or its order versions), as a builder.
    enum Cancel {
        Eq(Expr, Expr),
        Le(Expr, Expr, Expr, Expr),
        Lt(Expr, Expr, Expr, Expr),
    }
    let cancel: Option<Cancel> = if rel == 0 {
        match synth_instance_q(d, app(cl(ADD.get(), &[&u]), &[&ty]))? {
            None => None,
            Some(add_inst) => {
                let arc = if kind_is_comm(&kind) {
                    crate::arith::functions::get_add_right_cancel_inst_q(d)?
                } else {
                    synth_instance_q(d, app(cl(ADD_RIGHT_CANCEL.get(), &[&u]), &[&ty, &add_inst]))?
                };
                arc.map(|arc| Cancel::Eq(add_inst, arc))
            }
        }
    } else {
        let o = order();
        let h_add = app(
            cl(INST_HADD.get(), &[&u]),
            &[
                &ty,
                &app(cl(TO_ADD.get(), &[&u]), &[&ty, sr.semiring_inst()]),
            ],
        );
        let add_fn = app(cl(HADD.get(), &[&u, &u, &u]), &[&ty, &ty, &ty, &h_add]);
        let ord_add = app(
            cl(TO_ORDERED_ADD.get(), &[&u]),
            &[
                &ty,
                sr.semiring_inst(),
                o.le_inst(),
                &oget(o.lt_inst_q()),
                o.is_preorder_inst(),
                &oget(o.ordered_ring_inst_q()),
            ],
        );
        if rel == 1 {
            Some(Cancel::Le(h_add, add_fn, ord_add, o.le_fn().clone()))
        } else {
            let acm = app(
                cl(TO_ADD_COMM_MONOID.get(), &[&u]),
                &[
                    &ty,
                    &app(cl(TO_NAT_MODULE.get(), &[&u]), &[&ty, sr.semiring_inst()]),
                ],
            );
            Some(Cancel::Lt(add_fn, ord_add, acm, oget(o.lt_fn_q())))
        }
    };
    let mk_iff = |a: &Expr, b: &Expr, c: &Expr, cancel: &Cancel| -> Expr {
        match cancel {
            Cancel::Eq(add_inst, arc) => app(
                cl(ADD_RIGHT_CANCEL_IFF.get(), &[&u]),
                &[&ty, add_inst, arc, a, b, c],
            ),
            Cancel::Le(h_add, add_fn, ord_add, le_fn) => {
                let o = order();
                let iff = app(
                    cl(ADD_LE_LEFT_IFF.get(), &[&u]),
                    &[
                        &ty,
                        h_add,
                        o.le_inst(),
                        o.is_preorder_inst(),
                        ord_add,
                        a,
                        b,
                        c,
                    ],
                );
                mk_iff_symm(
                    &app(le_fn.clone(), &[a, b]),
                    &app(
                        le_fn.clone(),
                        &[&app(add_fn.clone(), &[a, c]), &app(add_fn.clone(), &[b, c])],
                    ),
                    &iff,
                )
            }
            Cancel::Lt(add_fn, ord_add, acm, lt_fn) => {
                let o = order();
                let iff = app(
                    cl(ADD_LT_LEFT_IFF.get(), &[&u]),
                    &[
                        &ty,
                        o.le_inst(),
                        o.is_preorder_inst(),
                        acm,
                        ord_add,
                        &oget(o.lt_inst_q()),
                        &oget(o.lawful_order_lt_inst_q()),
                        a,
                        b,
                        c,
                    ],
                );
                mk_iff_symm(
                    &app(lt_fn.clone(), &[a, b]),
                    &app(
                        lt_fn.clone(),
                        &[&app(add_fn.clone(), &[a, c]), &app(add_fn.clone(), &[b, c])],
                    ),
                    &iff,
                )
            }
        }
    };
    let c = common_part(pl, pr);
    let has_c = cancel.is_some() && !poly_is_zero(&c);
    let (lp, rp) = if has_c {
        let neg_c = cs::mul_const(&Int::from_i64(-1), c.clone());
        (
            cs::combine(pl.clone(), neg_c.clone()),
            cs::combine(pr.clone(), neg_c),
        )
    } else {
        (pl.clone(), pr.clone())
    };
    let l2 = poly_to_expr(&lp);
    let r2 = poly_to_expr(&rp);
    let dl = crate::arith::denote_expr::denote_semiring_expr_prime(d, vars, &l2)?;
    let el = share(nsym(d), dl)?;
    let dr = crate::arith::denote_expr::denote_semiring_expr_prime(d, vars, &r2)?;
    let er = share(nsym(d), dr)?;
    let e2 = share(nsym(d), app(rel_fn.clone(), &[&el, &er]))?;
    if crate::expr_ptr::is_same_expr(&e2, e) {
        return Ok(CoreResult::normal());
    }
    let z = Expr::app(
        get_nat_cast_fn_p(d)?,
        lean_calls::lean::expr::mk_nat_lit(Nat::small(0)),
    );
    let ctx = mk_context(nsym(d).inner_mut(), &ty, &z, vars)?;
    let eager = lean_calls::lean::expr::EAGER_REFL_BOOL_TRUE.get().clone();
    let mk_term_step = |x: &RingExpr, xc: &RingExpr, ex: &Expr, exc: &Expr| -> Expr {
        mk_expected_prop_hint(
            app(
                cl(norm_s, &[&u]),
                &[
                    &ty,
                    &inst,
                    &ctx,
                    &of_ring_expr(x.clone()),
                    &of_ring_expr(xc.clone()),
                    &eager,
                ],
            ),
            mk_eq(&u, &ty, ex, exc),
        )
    };
    let (lc, rc) = if has_c {
        let ce = poly_to_expr(&c);
        (
            RingExpr::add(l2.clone(), ce.clone()),
            RingExpr::add(r2.clone(), ce),
        )
    } else {
        (l2.clone(), r2.clone())
    };
    let elc = if has_c {
        let x = crate::arith::denote_expr::denote_semiring_expr_prime(d, vars, &lc)?;
        share(nsym(d), x)?
    } else {
        el.clone()
    };
    let erc = if has_c {
        let x = crate::arith::denote_expr::denote_semiring_expr_prime(d, vars, &rc)?;
        share(nsym(d), x)?
    } else {
        er.clone()
    };
    let r1 = if crate::expr_ptr::is_same_expr(lhs, &elc) {
        SResult::rfl(false, false)
    } else {
        SResult::step(elc.clone(), mk_term_step(l, &lc, lhs, &elc), false, false)
    };
    let r2r = if crate::expr_ptr::is_same_expr(rhs, &erc) {
        SResult::rfl(false, false)
    } else {
        SResult::step(erc.clone(), mk_term_step(r, &rc, rhs, &erc), false, false)
    };
    // `mkAppS₂ relFn lhs rhs`, then `congrBin`.
    let fa = crate::alpha_share_builder::mk_app_s(nsym(d), rel_fn.clone(), lhs.clone())?;
    let er_ = crate::alpha_share_builder::mk_app_s(nsym(d), fa.clone(), rhs.clone())?;
    let ra = crate::simp::app::mk_congr_arg(nsym(d), &fa, rel_fn, lhs, &r1)?;
    let rel1 = crate::simp::app::mk_congr(nsym(d), &er_, &fa, rhs, &ra, &r2r)?;
    let ec = crate::simp::result::result_get_result_expr(e, &rel1);
    if !has_c {
        return Ok(match rel1.view() {
            lean_types::lean::meta::sym::simp::simp_m::ResultView::Rfl { .. } => {
                CoreResult::normal()
            }
            lean_types::lean::meta::sym::simp::simp_m::ResultView::Step { proof, .. } => {
                CoreResult::step(e2, proof.clone())
            }
            _ => unreachable!(),
        });
    }
    let Some(cancel) = cancel else {
        let msg = slean_core::m!(
            "internal error: `Sym.Arith` relation normalizer has no cancellation lemma"
        );
        return crate::sym_m::throw_error(nsym(d), msg);
    };
    let dc = crate::arith::denote_expr::denote_semiring_expr_prime(d, vars, &poly_to_expr(&c))?;
    let ecc = share(nsym(d), dc)?;
    let h_cancel = mk_expected_prop_hint(
        mk_prop_ext(&ec, &e2, &mk_iff(&el, &er, &ecc, &cancel)),
        lean_calls::lean::expr::mk_prop_eq(ec.clone(), e2.clone()),
    );
    match rel1.view() {
        lean_types::lean::meta::sym::simp::simp_m::ResultView::Rfl { .. } => {
            Ok(CoreResult::step(e2, h_cancel))
        }
        lean_types::lean::meta::sym::simp::simp_m::ResultView::Step { proof, .. } => {
            let h = crate::simp::result::mk_eq_trans(
                nsym(d),
                e.clone(),
                ec,
                proof.clone(),
                e2.clone(),
                h_cancel,
            )?;
            Ok(CoreResult::step(e2, h))
        }
        _ => unreachable!(),
    }
}

/// The `Array (Var × Var × Expr)` of a Lean array.
fn ainvs_of(
    a: &LArray<lean_types::Prod<Nat, lean_types::Prod<Nat, Expr>>>,
) -> Vec<(Nat, Nat, Expr)> {
    a.iter()
        .map(|p| {
            (
                p.fst().clone(),
                p.snd().fst().clone(),
                p.snd().snd().clone(),
            )
        })
        .collect()
}

/// `invAtomsList ainvs`.
pub fn entry_inv_atoms_list(
    a: LArray<lean_types::Prod<Nat, lean_types::Prod<Nat, Expr>>>,
) -> lean_types::List<lean_types::Prod<Nat, Nat>> {
    pair_list(&inv_atoms_list(&ainvs_of(&a)))
}

/// `mkInvAtomsOk ring ctx vars ainvs`.
pub fn entry_mk_inv_atoms_ok(
    ring: CommRing,
    ctx: Expr,
    vars: &LArray<Expr>,
    a: LArray<lean_types::Prod<Nat, lean_types::Prod<Nat, Expr>>>,
) -> Expr {
    let v: Vec<Expr> = vars.iter().cloned().collect();
    mk_inv_atoms_ok(&ring, &ctx, &v, &ainvs_of(&a))
}

/// `renameMon m f commutative`.
pub fn entry_rename_mon(
    m: Mon,
    f: &lean_types::lean::meta::tactic::grind::var_rename::VarRename,
    comm: bool,
) -> Mon {
    rename_mon(&m, f, comm)
}

/// `renamePoly p f commutative`.
pub fn entry_rename_poly(
    p: Poly,
    f: &lean_types::lean::meta::tactic::grind::var_rename::VarRename,
    comm: bool,
) -> Poly {
    rename_poly(&p, f, comm)
}

/// `compactVars re`.
pub fn entry_compact_vars(
    d: &mut NormM<'_>,
    re: RingExpr,
) -> Res<lean_types::Prod<lean_types::lean::meta::tactic::grind::var_rename::VarRename, LArray<Expr>>>
{
    let (f, v) = compact_vars(d, &re);
    Ok(lean_types::Prod::new(f, LArray::from_vec(v)))
}

/// `mkPolyQExpr q vars invs`.
#[allow(clippy::type_complexity)]
pub fn entry_mk_poly_q_expr(
    d: &mut NormM<'_>,
    q: PolyQ,
    vars: LArray<Expr>,
    invs: LArray<lean_types::Prod<Nat, Nat>>,
) -> Res<
    lean_types::Prod<RingExpr, lean_types::Prod<LArray<Expr>, LArray<lean_types::Prod<Nat, Nat>>>>,
> {
    let v: Vec<Expr> = vars.iter().cloned().collect();
    let i: Vec<(Nat, Nat)> = invs
        .iter()
        .map(|p| (p.fst().clone(), p.snd().clone()))
        .collect();
    let (re, v2, i2) = mk_poly_q_expr(d, &q, v, i)?;
    Ok(lean_types::Prod::new(
        re,
        lean_types::Prod::new(LArray::from_vec(v2), nat_pairs(i2)),
    ))
}

/// `mkCertificate e₁ re p vars ainvs`.
pub fn entry_mk_certificate(
    d: &mut NormM<'_>,
    e1: Expr,
    re: RingExpr,
    p: Poly,
    vars: LArray<Expr>,
    a: LArray<lean_types::Prod<Nat, lean_types::Prod<Nat, Expr>>>,
) -> Res<CoreResult> {
    let v: Vec<Expr> = vars.iter().cloned().collect();
    mk_certificate(d, &e1, &re, &p, v, &ainvs_of(&a))
}

/// `normalizeRelCore rel relFn order? e lhs rhs l r pl pr vars ainvs lhsOnly`.
#[allow(clippy::too_many_arguments)]
pub fn entry_normalize_rel_core(
    d: &mut NormM<'_>,
    rel: lean_types::lean::meta::sym::arith::norm::RelKind,
    rel_fn: Expr,
    order_q: LOption<lean_types::lean::meta::sym::arith::types::Order>,
    e: Expr,
    lhs: Expr,
    rhs: Expr,
    l: RingExpr,
    r: RingExpr,
    pl: Poly,
    pr: Poly,
    vars: LArray<Expr>,
    a: LArray<lean_types::Prod<Nat, lean_types::Prod<Nat, Expr>>>,
    lhs_only: bool,
) -> Res<CoreResult> {
    let v: Vec<Expr> = vars.iter().cloned().collect();
    normalize_rel_core(
        d,
        rel as u8,
        &rel_fn,
        order_q.get(),
        &e,
        &lhs,
        &rhs,
        &l,
        &r,
        &pl,
        &pr,
        &v,
        &ainvs_of(&a),
        lhs_only,
    )
}

// ---------------------------------------------------------------------------------------------
// The visitor's monomorphic helpers (private in Norm.lean). The visitor itself (`visit`,
// `certify`, `normalize?`, generic over the caller's monad) is still compiled, specialized at its
// one caller (`Sym.Simp.simpArith`).

use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultView};

/// `chainResults e e₁ r₁ r₂` (private): `r₁ : e = e₁` chained with `r₂`, a result for `e₁`; the
/// chain is `done` when `r₂` is.
pub fn chain_results(
    s: &mut SymM<'_>,
    e: &Expr,
    e1: Expr,
    r1: &SResult,
    r2: &SResult,
) -> Res<SResult> {
    match r1.view() {
        ResultView::Rfl {
            context_dependent: cd1,
            ..
        } => Ok(match r2.view() {
            ResultView::Rfl {
                done,
                context_dependent: cd2,
            } => SResult::rfl(done, cd1 || cd2),
            ResultView::Step {
                e_prime,
                proof,
                done,
                context_dependent: cd2,
            } => SResult::step(e_prime.clone(), proof.clone(), done, cd1 || cd2),
            ResultView::_Phantom(..) => unreachable!(),
        }),
        ResultView::Step {
            proof: h1,
            context_dependent: cd1,
            ..
        } => crate::simp::result::mk_eq_trans_result(s, e, e1, h1.clone(), r2, cd1),
        ResultView::_Phantom(..) => unreachable!(),
    }
}

/// `isMonomial p` (private): `k` or `k * m`, a polynomial with at most one monomial and no
/// constant.
pub fn is_monomial(p: &Poly) -> bool {
    match p.view() {
        PolyView::Num { .. } => true,
        PolyView::Add { p: rest, .. } => {
            matches!(rest.view(), PolyView::Num { k } if *k == Int::from_i64(0))
        }
        PolyView::_Phantom(..) => unreachable!(),
    }
}

/// `allInvVars invVars m` (private): every variable of `m` is an inverse variable.
pub fn all_inv_vars(inv_vars: &PersistentHashMap<Nat, Nat>, m: &Mon) -> bool {
    use lean_types::init::grind::ring::comm_solver::{MonView, PowerApi};
    let mut m = m.clone();
    loop {
        let next = match m.view() {
            MonView::Unit => return true,
            MonView::Mult { p, m: rest } => {
                if !inv_vars.contains(p.x()) {
                    return false;
                }
                rest.clone()
            }
            MonView::_Phantom(..) => unreachable!(),
        };
        m = next;
    }
}

crate::name! {
    BIT_VEC_OF_NAT = "BitVec.ofNat",
    OF_NAT_OF_NAT_N = "OfNat.ofNat",
}

/// `isInterpreted e` (private): `visit` interprets the head of `e` (an arithmetic operator, a
/// cast of a numeral, or a numeral).
pub fn is_interpreted(e: &Expr) -> bool {
    get_arith_type_q(e).is_some()
        || lean_calls::lean::expr::is_app_of_arity(e, OF_NAT_OF_NAT_N.get(), Nat::small(3))
        || lean_calls::lean::expr::is_app_of_arity(e, BIT_VEC_OF_NAT.get(), Nat::small(2))
}

/// `chainResults e e₁ r₁ r₂` (private).
pub fn entry_chain_results(
    s: &mut SymM<'_>,
    e: Expr,
    e1: Expr,
    r1: SResult,
    r2: SResult,
) -> Res<SResult> {
    chain_results(s, &e, e1, &r1, &r2)
}

/// `isMonomial p` (private).
pub fn entry_is_monomial(p: &Poly) -> bool {
    is_monomial(p)
}

/// `allInvVars invVars m` (private).
pub fn entry_all_inv_vars(inv_vars: &lean_obj::Obj, m: &Mon) -> bool {
    all_inv_vars(PersistentHashMap::<Nat, Nat>::cast_ref(inv_vars), m)
}

/// `isInterpreted e` (private).
pub fn entry_is_interpreted(e: Expr) -> bool {
    is_interpreted(&e)
}
