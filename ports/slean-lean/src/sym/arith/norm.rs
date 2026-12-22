//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Arith/Norm.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): the `Sym.Arith` normalizer's `NormM` operations (its
//! instances, the rewrite steps, the certificates) and pure helpers.
//!
//! `normalize?`, `visit` and the other `VisitM m` functions are monad-generic and stay Lean's;
//! they reach these through their `NormM` entries. Safe code over lean-types handles;
//! its C entries are generated (by its
//! `#[lean_export]` attributes).

use crate::sym::arith::types::{get_arith_state, modify_arith_state};
use crate::sym::sym_m::{lean_panic, share_common};
use lean_obj::{LArray, Nat, Value};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::arith::norm::{Kind, KindView};
use lean_types::lean::meta::sym::arith::types::{CommRing, CommSemiring, Ring, Semiring};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::monad::{NormM, SymM};
use lean_types::prelude::*;
use slean_rt::containers::PersistentHashMapExt;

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
    let msg = crate::m!(format!(
        "internal error: `Sym.Arith` normalizer is not in {what}"
    ));
    crate::sym::sym_m::throw_error(nsym(d), msg)
}

/// `MonadCanon NormM`'s `canonExpr e`: `shareCommon (← Sym.canon e)`.
pub(crate) fn canon_expr(d: &mut NormM<'_>, e: Expr) -> Res<Expr> {
    let e = crate::sym::canon::sym_canon(nsym(d), e)?;
    share_common(nsym(d), e)
}

/// `MonadCanon NormM`'s `synthInstance? e`.
pub(crate) fn synth_instance_q(d: &mut NormM<'_>, e: Expr) -> Res<Option<Expr>> {
    Ok(crate::sym::synth_instance::synth_instance_q(nsym(d), e)?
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
        crate::lean_globals::lean::meta::sym::arith::types::INST_INHABITED_COMM_RING_DEFAULT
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
        crate::lean_globals::lean::meta::sym::arith::types::INST_INHABITED_COMM_SEMIRING_DEFAULT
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
            crate::lean_globals::lean::meta::sym::arith::types::INST_INHABITED_COMM_RING_DEFAULT
                .get()
                .clone()
        })
        .to_ring()
        .clone()),
        KindView::Ring { id } => Ok(get_bang(st.nc_rings(), id, || {
            crate::lean_globals::lean::meta::sym::arith::types::INST_INHABITED_RING_DEFAULT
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
            crate::lean_globals::lean::meta::sym::arith::types::INST_INHABITED_COMM_SEMIRING_DEFAULT
                .get()
                .clone()
        })
        .to_semiring()
        .clone()),
        KindView::Semiring { id } => Ok(get_bang(st.nc_semirings(), id, || {
            crate::lean_globals::lean::meta::sym::arith::types::INST_INHABITED_SEMIRING_DEFAULT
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
        s.update_vars(|vars| vars.push(e.clone()))
            .update_var_map(|m| VarMap::from_obj(m).insert(key, x2).into_obj())
    });
    x
}

/// `MonadGetVar NormM`'s `getVar x`.
pub fn get_var(d: &mut NormM<'_>, x: &Nat) -> Expr {
    let vars = d.with_state(|s| s.vars().clone());
    get_bang(
        &vars,
        x,
        crate::data::vocab::expr_consts::inst_inhabited_expr,
    )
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

use crate::sym::arith::denote_expr::{denote_nat_num, denote_num};
use crate::sym::arith::functions::{
    app, cl, get_int_cast_fn, get_inv_fn, get_mul_fn, get_mul_fn_p, get_nat_cast_fn,
    get_nat_cast_fn_p, get_neg_fn, get_pow_fn,
};
use crate::sym::expr_match::safe::{app_of, spine};
use crate::sym::lit_values::{get_int_value, get_nat_value};
use crate::sym::sym_m::share;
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
    crate::meta::app_builder::exports::mk_expected_prop_hint_e(h, p)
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
        crate::lean_globals::lean::meta::sym::arith::types::INST_INHABITED_COMM_RING_DEFAULT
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
        if !crate::sym::expr_ptr::is_same_expr(&cast_fn, &fe) {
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
        if !crate::sym::expr_ptr::is_same_expr(&c, &fe) {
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
                crate::lean_globals::lean::expr::EAGER_REFL_BOOL_TRUE.get(),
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
        if !crate::sym::expr_ptr::is_same_expr(&m, &fe) {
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
        if !crate::sym::expr_ptr::is_same_expr(&p, &fe) {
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
        if !crate::sym::expr_ptr::is_same_expr(&n, &fe) {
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
        if !crate::sym::expr_ptr::is_same_expr(&inv_fn, &fe) {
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
        if !crate::sym::expr_ptr::is_same_expr(&inv_fn, &fe) {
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
    slean_init::tactics::init::grind::ring::comm_solver::degree_of(m, x)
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
        if !crate::sym::expr_ptr::is_same_expr(&inv_fn, &fe) {
            continue;
        }
        let Some(x) = vars
            .iter()
            .position(|v| crate::sym::expr_ptr::is_same_expr(v, &n))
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
    use crate::core::rt::core_m::CoreOps;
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
    let max_terms = crate::core::rt::options::get_nat(&opts, MAX_TERMS.get(), 64);
    let max_degree = crate::core::rt::options::get_nat(&opts, MAX_DEGREE.get(), 64);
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
    let u = crate::meta::dec_level::exports::get_dec_level(m, ty.clone())?;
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
                &crate::data::vocab::expr::mk_raw_nat_lit(Nat::from_u64(mid as u64)),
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
        ) => match slean_init::tactics::init::grind::ring::comm_solver::grevlex(m1, m2) {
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
    use crate::sym::arith::to_expr::{int_to_expr, of_ring_expr};
    use lean_types::lean::meta::sym::arith::norm::CoreResult;
    let ring = get_ring(d)?;
    let g = k.nat_abs().gcd(&gcd_mon_coeffs(p));
    let c = poly_const(p);
    let q = div_mon_coeffs(&g, p);
    let nc = get_nat_cast_fn(d)?;
    let zero = Expr::app(nc, crate::data::vocab::expr::mk_nat_lit(Nat::small(0)));
    let ctx = mk_context(nsym(d).inner_mut(), ring.r#type(), &zero, vars)?;
    let gi = Int::of_nat(&g);
    let eager = crate::lean_globals::lean::expr::EAGER_REFL_BOOL_TRUE
        .get()
        .clone();
    if c.emod(&gi) != Int::from_i64(0) {
        let h = app(
            cl(DVD_NORM_UNSAT.get(), &[]),
            &[
                &ctx,
                &int_to_expr(k),
                &of_ring_expr(x.clone()),
                &crate::sym::arith::to_expr::of_poly(q),
                &int_to_expr(&gi),
                &int_to_expr(&c),
                &eager,
            ],
        );
        let e2 = crate::sym::sym_m::get_false_expr(nsym(d))?;
        return Ok(CoreResult::step(
            e2.clone(),
            mk_expected_prop_hint(h, crate::data::vocab::expr3::mk_prop_eq(e1.clone(), e2)),
        ));
    }
    let k2 = k.ediv(&gi);
    let x2 = crate::sym::arith::poly::poly_to_expr(
        &slean_init::tactics::init::grind::ring::comm_solver::add_const(q.clone(), &c.ediv(&gi)),
    );
    let xe = crate::sym::arith::denote_expr::denote_ring_expr_prime(d, vars, &x2)?;
    let e2 = share(
        nsym(d),
        app(
            dvd_fn.clone(),
            &[&crate::data::vocab::expr3::mk_int_lit(&k2), &xe],
        ),
    )?;
    if crate::sym::expr_ptr::is_same_expr(&e2, e1) {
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
            &crate::sym::arith::to_expr::of_poly(q),
            &int_to_expr(&gi),
            &int_to_expr(&c),
            &eager,
        ],
    );
    Ok(CoreResult::step(
        e2.clone(),
        mk_expected_prop_hint(h, crate::data::vocab::expr3::mk_prop_eq(e1.clone(), e2)),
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
    crate::sym::names::make(&format!("Lean.Grind.CommRing.{r}_norm_expr{c}{nc}"))
}

// ----- C entries (the compiled signatures' argument forms)

/// `Kind.isRing k`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.Kind.isRing", boxed)]
pub fn entry_kind_is_ring(k: &Kind) -> bool {
    kind_is_ring(k)
}

/// `Kind.isComm k`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.Kind.isComm", boxed)]
pub fn entry_kind_is_comm(k: &Kind) -> bool {
    kind_is_comm(k)
}

/// `getKind`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.getKind", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn entry_get_kind(d: &mut NormM<'_>) -> Res<Kind> {
    Ok(get_kind(d))
}

/// `getArithType? e`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.getArithType?")]
pub fn entry_get_arith_type_q(e: Expr) -> LOption<Expr> {
    LOption::from_option(get_arith_type_q(&e))
}

/// `isFieldKind kind`.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.isFieldKind", boxed, red_arg(x0 borrowed, x2 borrowed, x5 borrowed, void), red_arg_boxed)]
pub fn entry_is_field_kind(s: &mut SymM<'_>, kind: &Kind) -> Res<bool> {
    is_field_kind(s, kind)
}

fn pair(p: (Expr, Expr)) -> lean_types::Prod<Expr, Expr> {
    lean_types::Prod::new(p.0, p.1)
}

/// `mkSMulStep kind isNat e₁ k a`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.mkSMulStep",
    boxed
)]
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
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.mkCastLitStep?",
    boxed
)]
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
#[lean_obj::lean_export("_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.mkFieldStep", boxed, red_arg(x0, x1, x2, x3 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_mk_field_step(
    d: &mut NormM<'_>,
    thm: Expr,
    e1: Expr,
    e2: Expr,
) -> Res<lean_types::Prod<Expr, Expr>> {
    Ok(pair(mk_field_step(d, thm, &e1, e2)?))
}

/// `mkDivStep e a b`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.mkDivStep",
    boxed
)]
pub fn entry_mk_div_step(
    d: &mut NormM<'_>,
    e: Expr,
    a: Expr,
    b: Expr,
) -> Res<lean_types::Prod<Expr, Expr>> {
    Ok(pair(mk_div_step(d, &e, &a, &b)?))
}

/// `mkInvStep? e x`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.mkInvStep?",
    boxed
)]
pub fn entry_mk_inv_step_q(
    d: &mut NormM<'_>,
    e: Expr,
    x: Expr,
) -> Res<LOption<lean_types::Prod<Expr, Expr>>> {
    Ok(LOption::from_option(mk_inv_step_q(d, &e, &x)?.map(pair)))
}

/// `fieldChar0?`.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.fieldChar0?", boxed, red_arg(x0 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.getInvVars",
    boxed
)]
pub fn entry_get_inv_vars(
    d: &mut NormM<'_>,
    vars: LArray<Expr>,
) -> Res<LArray<lean_types::Prod<Nat, Nat>>> {
    let v: Vec<Expr> = vars.iter().cloned().collect();
    Ok(nat_pairs(get_inv_vars(d, &v)?))
}

/// `sharesMonomial p x y`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.sharesMonomial",
    boxed
)]
pub fn entry_shares_monomial(p: &Poly, x: &Nat, y: &Nat) -> bool {
    shares_monomial(p, x, y)
}

/// `invAtomPairs vars p`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.invAtomPairs",
    boxed
)]
pub fn entry_inv_atom_pairs(
    d: &mut NormM<'_>,
    vars: LArray<Expr>,
    p: &Poly,
) -> Res<LArray<lean_types::Prod<Nat, Nat>>> {
    let v: Vec<Expr> = vars.iter().cloned().collect();
    Ok(nat_pairs(inv_atom_pairs(d, &v, p)?))
}

/// `mkInvVarsOk type u ctx invsE`.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.mkInvVarsOk")]
pub fn entry_mk_inv_vars_ok(ty: Expr, u: Level, ctx: Expr, invs_e: Expr) -> Expr {
    mk_inv_vars_ok(&ty, &u, &ctx, &invs_e)
}

/// `mkContext type zero vars`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.mkContext",
    boxed
)]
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
#[lean_obj::lean_export("_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.polyConfig", boxed, red_arg(x0 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn entry_poly_config(
    d: &mut NormM<'_>,
) -> Res<lean_types::lean::meta::sym::arith::safe_poly::PolyConfig> {
    poly_config(d)
}

/// `mkDefEqStep e e'`.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.mkDefEqStep", boxed, red_arg(x0, x1, x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_mk_def_eq_step(
    d: &mut NormM<'_>,
    e: Expr,
    e2: Expr,
) -> Res<lean_types::lean::meta::sym::simp::simp_m::Result> {
    mk_def_eq_step(d, &e, &e2)
}

/// `splitPoly char? p`.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.splitPoly")]
pub fn entry_split_poly(
    char_q: LOption<Nat>,
    p: Poly,
) -> lean_types::Prod<Poly, lean_types::Prod<Poly, Int>> {
    let (l, r, c) = split_poly(char_q.get(), &p);
    lean_types::Prod::new(l, lean_types::Prod::new(r, c))
}

/// `commonPart p q`.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.commonPart")]
pub fn entry_common_part(p: Poly, q: Poly) -> Poly {
    common_part(&p, &q)
}

/// `mkIffSymm a b h`.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.mkIffSymm")]
pub fn entry_mk_iff_symm(a: Expr, b: Expr, h: Expr) -> Expr {
    mk_iff_symm(&a, &b, &h)
}

/// `mkPropExt a b h`.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.mkPropExt")]
pub fn entry_mk_prop_ext(a: Expr, b: Expr, h: Expr) -> Expr {
    mk_prop_ext(&a, &b, &h)
}

/// `polyConst p`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.polyConst",
    boxed
)]
pub fn entry_poly_const(p: &Poly) -> Int {
    poly_const(p)
}

/// `gcdMonCoeffs p`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.gcdMonCoeffs",
    boxed
)]
pub fn entry_gcd_mon_coeffs(p: &Poly) -> Nat {
    gcd_mon_coeffs(p)
}

/// `divMonCoeffs k p`.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.divMonCoeffs")]
pub fn entry_div_mon_coeffs(k: Nat, p: Poly) -> Poly {
    div_mon_coeffs(&k, &p)
}

/// `modInv? k c`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.modInv?",
    boxed
)]
pub fn entry_mod_inv_q(k: &Int, c: Nat) -> LOption<Int> {
    LOption::from_option(mod_inv_q(k, &c))
}

/// `solvableCoeff? c p`.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.solvableCoeff?")]
pub fn entry_solvable_coeff_q(c: Nat, p: Poly) -> LOption<Int> {
    LOption::from_option(solvable_coeff_q(&c, &p))
}

/// `relThmName rel comm char`.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.relThmName", boxed, repr(x0 = u8))]
pub fn entry_rel_thm_name(
    rel: lean_types::lean::meta::sym::arith::norm::RelKind,
    comm: bool,
    char: bool,
) -> Name {
    rel_thm_name(rel as u8, comm, char)
}

/// `normalizeDvdCore e₁ dvdFn k x p vars`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.normalizeDvdCore",
    boxed
)]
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
                &crate::data::vocab::expr::mk_nat_lit(a.clone()),
                &crate::data::vocab::expr::mk_nat_lit(b.clone()),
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
                &crate::data::vocab::expr::mk_nat_lit(y.clone()),
                &crate::data::vocab::expr::mk_nat_lit(x.clone()),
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
                    crate::sym::arith::var_rename::rename_var(f, p.x()),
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
        slean_init::tactics::init::grind::ring::comm_solver::grevlex(&a.1, &b.1) == 2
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
    let set = crate::sym::arith::var_rename::expr_collect_vars(re, <lean_types::lean_std::data::hash_set::basic::HashSet<Nat> as slean_rt::containers::HashSetExt<Nat>>::empty());
    let mut used: Vec<Nat> = crate::sym::arith::var_rename::vars_to_array(&set);
    let get = |i: &Nat| {
        vars.get(idx(i))
            .cloned()
            .unwrap_or_else(crate::data::vocab::expr_consts::inst_inhabited_expr)
    };
    qsort(&mut used, |i, j| {
        slean_leanobj::expr_lt::lt(&get(i), &get(j))
    });
    let f = crate::grind::var_rename::mk_var_rename(&LArray::from_vec(used.clone()));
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
    use crate::sym::arith::poly::poly_to_expr;
    if q.den() == &Nat::small(1) {
        return Ok((poly_to_expr(q.num()), vars, invs));
    }
    let i = get_inv_fn(d)?;
    let dn = denote_num(d, &Int::of_nat(q.den()))?;
    let inv_d = share(nsym(d), Expr::app(i, dn))?;
    let x = vars
        .iter()
        .position(|v| crate::sym::expr_ptr::is_same_expr(v, &inv_d))
        .unwrap_or(vars.len());
    if x == vars.len() {
        vars.push(inv_d);
    }
    let xn = Nat::from_u64(x as u64);
    if !invs.iter().any(|(y, _)| y == &xn) {
        invs.push((xn.clone(), q.den().clone()));
    }
    let one = Poly::num(Int::from_i64(1));
    let re = if ::lean_types::init::grind::ring::comm_solver::lean_grind_comm_ring_inst_beq_poly_beq::<
        crate::data::derive_rt::Rt,
    >(q.num(), &one)
    {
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
    use crate::sym::arith::poly::poly_to_expr;
    use crate::sym::arith::to_expr::of_ring_expr;
    let kind = get_kind(d);
    let nat0 = || crate::data::vocab::expr::mk_nat_lit(Nat::small(0));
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
        crate::sym::arith::denote_expr::denote_ring_expr_prime(d, &vars, &re2)?
    } else {
        crate::sym::arith::denote_expr::denote_semiring_expr_prime(d, &vars, &re2)?
    };
    let e2 = share(nsym(d), den)?;
    if crate::sym::expr_ptr::is_same_expr(&e2, e1) {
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
    let eager = crate::lean_globals::lean::expr::EAGER_REFL_BOOL_TRUE
        .get()
        .clone();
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
                    &crate::data::vocab::expr::mk_nat_lit(c.clone()),
                    &inst,
                    ci,
                ],
            ),
            (KindView::CommRing { .. }, None) => app(cl(EQ_OF_TO_POLY.get(), &[&u]), &[&ty, &inst]),
            (KindView::Ring { .. }, Some((ci, c))) => app(
                cl(EQ_OF_TO_POLY_C_NC.get(), &[&u]),
                &[
                    &ty,
                    &crate::data::vocab::expr::mk_nat_lit(c.clone()),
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
    slean_init::tactics::init::grind::ring::field_solver::poly_to_poly_q(
        p.clone(),
        pair_list(invs),
        pair_list(ainvs),
    )
}

/// `p.cancelInvs ainvs` (compiled `Init.Grind.Ring.FieldSolver`).
fn cancel_invs(p: &Poly, ainvs: &[(Nat, Nat)]) -> Poly {
    slean_init::tactics::init::grind::ring::field_solver::cancel_invs(p.clone(), pair_list(ainvs))
}

type PolyQ = lean_types::init::grind::ring::field_solver::PolyQ;

/// `RingExpr == RingExpr`.
fn rexpr_eq(a: &RingExpr, b: &RingExpr) -> bool {
    ::lean_types::init::grind::ring::comm_solver::lean_grind_comm_ring_inst_beq_expr_beq::<
        crate::data::derive_rt::Rt,
    >(a, b)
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
    use crate::sym::arith::poly::poly_to_expr;
    use crate::sym::arith::to_expr::{int_to_expr, of_poly, of_ring_expr};
    use lean_types::init::grind::ring::comm_solver::ExprView as RV;
    use slean_init::tactics::init::grind::ring::comm_solver as cs;
    let (eq, le) = (0u8, 1u8);
    let kind = get_kind(d);
    let budget = d.ctx().poly_cfg().clone();
    let eager = crate::lean_globals::lean::expr::EAGER_REFL_BOOL_TRUE
        .get()
        .clone();
    let prop_eq = |a: &Expr, b: &Expr| crate::data::vocab::expr3::mk_prop_eq(a.clone(), b.clone());
    let order = || -> lean_types::lean::meta::sym::arith::types::Order {
        match order_q {
            Some(o) => o.clone(),
            None => {
                lean_panic("PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none");
                crate::lean_globals::lean::meta::sym::arith::types::INST_INHABITED_ORDER_DEFAULT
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
                if crate::sym::expr_ptr::is_same_expr(&e2, e) {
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
        let neg_pr =
            crate::sym::arith::safe_poly::mul_const(&budget, &Int::from_i64(-1), pr.clone());
        let Some(p) = crate::sym::arith::safe_poly::combine(nsym(d), &budget, pl, &neg_pr)? else {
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
                        crate::data::vocab::expr::mk_nat_lit(Nat::small(0)),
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
                    let e2 = crate::sym::sym_m::get_false_expr(nsym(d))?;
                    return Ok(CoreResult::step(
                        e2.clone(),
                        mk_expected_prop_hint(h, prop_eq(e, &e2)),
                    ));
                }
                let k2 = if rel == eq {
                    c.ediv(&ki)
                } else {
                    slean_init::arith::init::data::int::linear::cdiv(&c, &ki)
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
        let dl = crate::sym::arith::denote_expr::denote_ring_expr_prime(d, vars, &l2)?;
        let dr = crate::sym::arith::denote_expr::denote_ring_expr_prime(d, vars, &r2)?;
        let e2 = share(nsym(d), app(rel_fn.clone(), &[&dl, &dr]))?;
        if crate::sym::expr_ptr::is_same_expr(&e2, e) {
            return Ok(CoreResult::normal());
        }
        let z = Expr::app(
            get_nat_cast_fn(d)?,
            crate::data::vocab::expr::mk_nat_lit(Nat::small(0)),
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
                &[&ty, &crate::data::vocab::expr::mk_nat_lit(c), &inst, &ci],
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
                        &crate::data::vocab::expr::mk_nat_lit(c.clone()),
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
    use crate::sym::arith::poly::{poly_is_zero, poly_to_expr};
    use crate::sym::arith::to_expr::of_ring_expr;
    use lean_types::lean::meta::sym::simp::simp_m::Result as SResult;
    use slean_init::tactics::init::grind::ring::comm_solver as cs;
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
                crate::lean_globals::lean::meta::sym::arith::types::INST_INHABITED_ORDER_DEFAULT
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
                    crate::sym::arith::functions::get_add_right_cancel_inst_q(d)?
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
    let dl = crate::sym::arith::denote_expr::denote_semiring_expr_prime(d, vars, &l2)?;
    let el = share(nsym(d), dl)?;
    let dr = crate::sym::arith::denote_expr::denote_semiring_expr_prime(d, vars, &r2)?;
    let er = share(nsym(d), dr)?;
    let e2 = share(nsym(d), app(rel_fn.clone(), &[&el, &er]))?;
    if crate::sym::expr_ptr::is_same_expr(&e2, e) {
        return Ok(CoreResult::normal());
    }
    let z = Expr::app(
        get_nat_cast_fn_p(d)?,
        crate::data::vocab::expr::mk_nat_lit(Nat::small(0)),
    );
    let ctx = mk_context(nsym(d).inner_mut(), &ty, &z, vars)?;
    let eager = crate::lean_globals::lean::expr::EAGER_REFL_BOOL_TRUE
        .get()
        .clone();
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
        let x = crate::sym::arith::denote_expr::denote_semiring_expr_prime(d, vars, &lc)?;
        share(nsym(d), x)?
    } else {
        el.clone()
    };
    let erc = if has_c {
        let x = crate::sym::arith::denote_expr::denote_semiring_expr_prime(d, vars, &rc)?;
        share(nsym(d), x)?
    } else {
        er.clone()
    };
    let r1 = if crate::sym::expr_ptr::is_same_expr(lhs, &elc) {
        SResult::rfl(false, false)
    } else {
        SResult::step(elc.clone(), mk_term_step(l, &lc, lhs, &elc), false, false)
    };
    let r2r = if crate::sym::expr_ptr::is_same_expr(rhs, &erc) {
        SResult::rfl(false, false)
    } else {
        SResult::step(erc.clone(), mk_term_step(r, &rc, rhs, &erc), false, false)
    };
    // `mkAppS₂ relFn lhs rhs`, then `congrBin`.
    let fa = crate::sym::alpha_share_builder::mk_app_s(nsym(d), rel_fn.clone(), lhs.clone())?;
    let er_ = crate::sym::alpha_share_builder::mk_app_s(nsym(d), fa.clone(), rhs.clone())?;
    let ra = crate::sym::simp::app::mk_congr_arg(nsym(d), &fa, rel_fn, lhs, &r1)?;
    let rel1 = crate::sym::simp::app::mk_congr(nsym(d), &er_, &fa, rhs, &ra, &r2r)?;
    let ec = crate::sym::simp::result::result_get_result_expr(e, &rel1);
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
        let msg =
            crate::m!("internal error: `Sym.Arith` relation normalizer has no cancellation lemma");
        return crate::sym::sym_m::throw_error(nsym(d), msg);
    };
    let dc =
        crate::sym::arith::denote_expr::denote_semiring_expr_prime(d, vars, &poly_to_expr(&c))?;
    let ecc = share(nsym(d), dc)?;
    let h_cancel = mk_expected_prop_hint(
        mk_prop_ext(&ec, &e2, &mk_iff(&el, &er, &ecc, &cancel)),
        crate::data::vocab::expr3::mk_prop_eq(ec.clone(), e2.clone()),
    );
    match rel1.view() {
        lean_types::lean::meta::sym::simp::simp_m::ResultView::Rfl { .. } => {
            Ok(CoreResult::step(e2, h_cancel))
        }
        lean_types::lean::meta::sym::simp::simp_m::ResultView::Step { proof, .. } => {
            let h = crate::sym::simp::result::mk_eq_trans(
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
#[lean_obj::lean_export("_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.invAtomsList")]
pub fn entry_inv_atoms_list(
    a: LArray<lean_types::Prod<Nat, lean_types::Prod<Nat, Expr>>>,
) -> lean_types::List<lean_types::Prod<Nat, Nat>> {
    pair_list(&inv_atoms_list(&ainvs_of(&a)))
}

/// `mkInvAtomsOk ring ctx vars ainvs`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.mkInvAtomsOk",
    boxed
)]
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
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.renameMon",
    boxed
)]
pub fn entry_rename_mon(
    m: Mon,
    f: &lean_types::lean::meta::tactic::grind::var_rename::VarRename,
    comm: bool,
) -> Mon {
    rename_mon(&m, f, comm)
}

/// `renamePoly p f commutative`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.renamePoly",
    boxed
)]
pub fn entry_rename_poly(
    p: Poly,
    f: &lean_types::lean::meta::tactic::grind::var_rename::VarRename,
    comm: bool,
) -> Poly {
    rename_poly(&p, f, comm)
}

/// `compactVars re`.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.compactVars", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.mkPolyQExpr",
    boxed
)]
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
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.mkCertificate",
    boxed
)]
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
#[lean_obj::lean_export("_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.normalizeRelCore", boxed, repr(x0 = u8))]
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
// The visitor's monomorphic helpers (private in Norm.lean).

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
        } => crate::sym::simp::result::mk_eq_trans_result(s, e, e1, h1.clone(), r2, cd1),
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
        || crate::data::vocab::expr::is_app_of_arity(e, OF_NAT_OF_NAT_N.get(), Nat::small(3))
        || crate::data::vocab::expr::is_app_of_arity(e, BIT_VEC_OF_NAT.get(), Nat::small(2))
}

/// `chainResults e e₁ r₁ r₂` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.chainResults",
    boxed
)]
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
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.isMonomial",
    boxed
)]
pub fn entry_is_monomial(p: &Poly) -> bool {
    is_monomial(p)
}

/// `allInvVars invVars m` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.allInvVars",
    boxed
)]
pub fn entry_all_inv_vars(inv_vars: &lean_obj::Obj, m: &Mon) -> bool {
    all_inv_vars(PersistentHashMap::<Nat, Nat>::cast_ref(inv_vars), m)
}

/// `isInterpreted e` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.isInterpreted",
    boxed
)]
pub fn entry_is_interpreted(e: Expr) -> bool {
    is_interpreted(&e)
}

// ---------------------------------------------------------------------------------------------
// The visitor and the entry points (`visit`, `certify`, `normalizeRel?`, `normalizeTerm?`,
// `normalizeDvd?`, `normalize?`), generic over the caller's monad in Norm.lean and written here at
// their one caller's: `SimpM`, for `Sym.Simp.simpArith`, whose atoms are simplified by `simp`
// and whose side conditions go to its discharger.

use crate::sym::arith::functions::{
    get_add_fn as v_get_add_fn, get_add_fn_p as v_get_add_fn_p, get_div_fn as v_get_div_fn,
    get_int_smul_fn, get_inv_fn as v_get_inv_fn, get_mul_fn as v_get_mul_fn,
    get_mul_fn_p as v_get_mul_fn_p, get_nat_smul_fn, get_nat_smul_fn_p, get_neg_fn as v_get_neg_fn,
    get_pow_fn as v_get_pow_fn, get_pow_fn_p as v_get_pow_fn_p, get_sub_fn as v_get_sub_fn,
};
use crate::sym::arith::var_rename::{expr_rename_vars, rename_var};
use crate::sym::simp::app::{mk_congr, mk_congr_arg};
use crate::sym::simp::result::{mk_eq_trans_result, result_get_result_expr, result_mark_as_done};
use crate::sym::simp::simp_m::result_with_context_dependent;
use lean_obj::monad::{Layer, MonadHandle as _};
use lean_types::init::grind::ring::comm_solver::ExprView as RingExprView;
use lean_types::lean::expr::ExprView;
use lean_types::lean::meta::sym::arith::norm::{
    Context as NormContext, CoreResultView, State as NormState,
};
use lean_types::lean::meta::sym::arith::safe_poly::PolyConfig;
use lean_types::lean::meta::sym::arith::types::{ClassifyResultView, Order};
use lean_types::monad::SimpM;

crate::name! {
    V_HADD = "HAdd.hAdd",
    V_HMUL = "HMul.hMul",
    V_HSUB = "HSub.hSub",
    V_NEG = "Neg.neg",
    V_HPOW = "HPow.hPow",
    V_HSMUL = "HSMul.hSMul",
    V_HDIV = "HDiv.hDiv",
    V_INV = "Inv.inv",
    V_NAT_CAST = "NatCast.natCast",
    V_INT_CAST = "IntCast.intCast",
    V_OF_NAT = "OfNat.ofNat",
    V_NAT = "Nat",
    V_INT = "Int",
    V_NE = "Ne",
    V_EQ = "Eq",
    V_LE = "LE.le",
    V_LT = "LT.lt",
    V_DVD = "Dvd.dvd",
}

/// A visited arithmetic subterm (Norm.lean's private `Node`): `r : e = e₁`, `re` the reification
/// of `e₁`, `p` its polynomial; `kept` for a node kept as an atom with its subterms normalized.
#[derive(Clone)]
struct Node {
    r: SResult,
    re: RingExpr,
    p: Poly,
    kept: bool,
}

/// `e.appFn!` of an application.
fn v_app_fn(e: &Expr) -> Expr {
    match e.view() {
        ExprView::App { r#fn, .. } => r#fn.clone(),
        _ => unreachable!("an application"),
    }
}

/// `e.appArg!` of an application.
fn v_app_arg(e: &Expr) -> Expr {
    match e.view() {
        ExprView::App { arg, .. } => arg.clone(),
        _ => unreachable!("an application"),
    }
}

/// `e = .app (.app f a) b`: `(fa, f, a, b)`.
fn bin_parts(e: &Expr) -> Option<(Expr, Expr, Expr, Expr)> {
    match e.view() {
        ExprView::App { r#fn: fa, arg: b } => match fa.view() {
            ExprView::App { r#fn: f, arg: a } => {
                Some((fa.clone(), f.clone(), a.clone(), b.clone()))
            }
            _ => None,
        },
        _ => None,
    }
}

/// `Poly.ofVar x`: `1 * x + 0`.
fn poly_of_var(x: Nat) -> Poly {
    use lean_types::init::grind::ring::comm_solver::{
        MonApi as _, PolyApi as _, Power, PowerApi as _,
    };
    Poly::add(
        Int::from_i64(1),
        Mon::mult(Power::mk(x, Nat::small(1)), Mon::unit()),
        Poly::num(Int::from_i64(0)),
    )
}

/// `RingExpr.renameVars f e`.
fn re_rename(
    e: &RingExpr,
    f: &lean_types::lean::meta::tactic::grind::var_rename::VarRename,
) -> RingExpr {
    expr_rename_vars(e, f)
}

/// `.rfl` (`Result.rfl` with its defaults).
fn rfl0() -> SResult {
    SResult::rfl(false, false)
}

/// `congrBin e fa f a b ra rb` (private): `e = f a b` rebuilt from the results of `a` and `b`.
fn congr_bin(
    d: &mut SimpM<'_>,
    e: &Expr,
    fa: &Expr,
    f: &Expr,
    a: &Expr,
    b: &Expr,
    ra: &SResult,
    rb: &SResult,
) -> Res<SResult> {
    let r = mk_congr_arg(crate::sym::simp::simp_m::sym(d), fa, f, a, ra)?;
    mk_congr(crate::sym::simp::simp_m::sym(d), e, fa, b, &r, rb)
}

/// `NormM.Context` for `kind` (`{ kind }` and the given fields).
fn norm_context(kind: &Kind, distrib: bool, poly_cfg: PolyConfig, char_zero: bool) -> NormContext {
    NormContext::mk(kind.clone(), distrib, poly_cfg, char_zero)
}

/// `{}` : `PolyConfig`.
fn default_poly_config() -> PolyConfig {
    PolyConfig::mk(
        LOption::none(),
        false,
        true,
        LOption::none(),
        LOption::none(),
    )
}

/// `{}` : `NormM.State`.
fn empty_norm_state() -> NormState {
    use lean_types::lean::meta::sym::expr_ptr::ExprPtr;
    NormState::mk(
        LArray::new(),
        PersistentHashMap::<ExprPtr, Nat>::empty().into_obj(),
        PersistentHashMap::<Nat, Nat>::empty().into_obj(),
        PersistentHashMap::<ExprPtr, LOption<Expr>>::empty().into_obj(),
    )
}

/// `runNormM kind x` (private): a `NormM` computation for `kind` with a fresh state.
fn run_norm_m<R>(
    d: &mut SimpM<'_>,
    kind: &Kind,
    x: impl FnOnce(&mut NormM<'_>) -> Res<R>,
) -> Res<R> {
    let ctx = norm_context(kind, true, default_poly_config(), false);
    let sym = crate::sym::simp::simp_m::sym(d);
    Layer::run(&ctx, empty_norm_state(), sym.reborrow(), |n| {
        let mut n = n.reborrow();
        x(&mut n)
    })
    .0
}

/// The state of a visit: `VisitM`'s `NormM.Context` and `NormM.State`, and `simpArith`'s
/// discharger (the `discharge?` of `Visitor`).
struct Visit<'x> {
    ctx: NormContext,
    st: NormState,
    disch: &'x lean_obj::Obj,
}

impl Visit<'_> {
    /// `liftNorm x` (private): `x` on the visit's context and state.
    fn norm<R>(&mut self, d: &mut SimpM<'_>, x: impl FnOnce(&mut NormM<'_>) -> Res<R>) -> Res<R> {
        let st = self.st.clone();
        let sym = crate::sym::simp::simp_m::sym(d);
        let (r, st) = Layer::run(&self.ctx, st, sym.reborrow(), |n| {
            let mut n = n.reborrow();
            x(&mut n)
        });
        self.st = st;
        r
    }

    /// `runPoly x` (private): `x` with the structure's polynomial configuration.
    fn poly<T>(
        &self,
        d: &mut SimpM<'_>,
        x: impl FnOnce(&mut SymM<'_>, &PolyConfig) -> Res<Option<T>>,
    ) -> Res<Option<T>> {
        let cfg = self.ctx.poly_cfg().clone();
        x(crate::sym::simp::simp_m::sym(d), &cfg)
    }

    /// `v.simpAtom e`: `simp e`.
    fn simp_atom(&self, d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
        crate::sym::simp::simp_m::simp(d, e.clone())
    }

    /// `v.discharge? p`: the discharger's proof of `p`, if it solved it.
    fn discharge(&self, d: &mut SimpM<'_>, p: Expr) -> Res<Option<Expr>> {
        use lean_types::lean::meta::sym::simp::discharger::{DischargeResult, DischargeResultView};
        let r = <lean_obj::closure::Closure as Value>::from_obj(self.disch.clone())
            .call(d, vec![p.into_obj()])
            .map_err(Exception::from_obj)?;
        Ok(match DischargeResult::from_obj(r).view() {
            DischargeResultView::Solved { proof, .. } => Some(proof.clone()),
            _ => None,
        })
    }

    /// `mkAtom e₁ r kept` (private): the node of the atom `e₁`, with `r : e = e₁`; a cast with
    /// another instance becomes the atom with the canonical cast.
    fn mk_atom(&mut self, d: &mut SimpM<'_>, e1: Expr, r: SResult, kept: bool) -> Res<Node> {
        let (e1, r) =
            if crate::data::vocab::expr::is_app_of_arity(&e1, V_NAT_CAST.get(), Nat::small(3))
                || crate::data::vocab::expr::is_app_of_arity(&e1, V_INT_CAST.get(), Nat::small(3))
            {
                self.norm(d, |n| {
                    let fn0 = v_app_fn(&e1);
                    let f = canon_expr(n, fn0.clone())?;
                    if f.ptr_eq(&fn0) {
                        Ok((e1, r))
                    } else {
                        let e2 =
                            crate::sym::alpha_share_builder::mk_app_s(nsym(n), f, v_app_arg(&e1))?;
                        let step = mk_def_eq_step(n, &e1, &e2)?;
                        let r2 = chain_results(nsym(n), &e1, e2.clone(), &r, &step)?;
                        Ok((e2, r2))
                    }
                })?
            } else {
                (e1, r)
            };
        let x = self.norm(d, |n| {
            let x = mk_var(n, &e1);
            if n.ctx().char_zero()
                && let ExprView::App {
                    r#fn: inv_f,
                    arg: c,
                } = e1.view()
            {
                let inv_fn = v_get_inv_fn(n)?;
                let cf = canon_expr(n, inv_f.clone())?;
                if inv_fn.ptr_eq(&cf)
                    && let Some(k) = crate::sym::lit_values::get_nat_value(c)
                    && !k.is_zero()
                {
                    let x2 = x.clone();
                    n.state().update(move |s| {
                        let iv = PersistentHashMap::<Nat, Nat>::from_obj(s.inv_vars().clone())
                            .insert(x2, k);
                        s.with_inv_vars(iv.into_obj())
                    });
                }
            }
            Ok(x)
        })?;
        Ok(Node {
            r,
            re: RingExpr::var(x.clone()),
            p: poly_of_var(x),
            kept,
        })
    }

    /// `isScalar p` (private): a constant, or in a field of characteristic zero a constant times
    /// inverses of numerals.
    fn is_scalar(&self, p: &Poly) -> bool {
        match p.view() {
            PolyView::Num { .. } => true,
            PolyView::Add { v: m, p: rest, .. } if matches!(rest.view(), PolyView::Num { k } if *k == Int::from_i64(0)) => {
                self.ctx.char_zero()
                    && all_inv_vars(
                        PersistentHashMap::<Nat, Nat>::cast_ref(self.st.inv_vars()),
                        m,
                    )
            }
            _ => false,
        }
    }

    /// `expandMul pa pb` (private): with `distrib := false`, a product is expanded only when one
    /// factor is a scalar or both are monomials.
    fn expand_mul(&self, pa: &Poly, pb: &Poly) -> bool {
        self.ctx.distrib()
            || self.is_scalar(pa)
            || self.is_scalar(pb)
            || (is_monomial(pa) && is_monomial(pb))
    }

    /// `opFn ring semiring` (private): the structure's canonical function for the operator.
    fn op_fn(
        &mut self,
        d: &mut SimpM<'_>,
        ring: impl FnOnce(&mut NormM<'_>) -> Res<Expr>,
        semiring: impl FnOnce(&mut NormM<'_>) -> Res<Expr>,
    ) -> Res<Expr> {
        self.norm(d, |n| {
            if kind_is_ring(&get_kind(n)) {
                ring(n)
            } else {
                semiring(n)
            }
        })
    }

    /// `isInst fn pre` (private): `pre` canonicalizes to the structure's function `fn`.
    fn is_inst(&mut self, d: &mut SimpM<'_>, f: &Expr, pre: &Expr) -> Res<bool> {
        let c = self.norm(d, |n| canon_expr(n, pre.clone()))?;
        Ok(f.ptr_eq(&c))
    }

    /// `decideInvAtoms p` (private): the inverse pairs `(y, x, h)` of `p` whose side condition
    /// `vars[x] ≠ 0` is discharged (asked once per `x`); the flag says whether one was asked now.
    fn decide_inv_atoms(
        &mut self,
        d: &mut SimpM<'_>,
        p: &Poly,
    ) -> Res<(Vec<(Nat, Nat, Expr)>, bool)> {
        use lean_types::lean::meta::sym::arith::types::RingApi as _;
        use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
        let is_field = self.norm(d, |n| {
            let k = get_kind(n);
            is_field_kind(nsym(n), &k)
        })?;
        if !is_field {
            return Ok((Vec::new(), false));
        }
        let vars: Vec<Expr> = self.st.vars().iter().cloned().collect();
        let pairs = self.norm(d, |n| inv_atom_pairs(n, &vars, p))?;
        let mut result = Vec::new();
        let mut asked = false;
        for (y, x) in pairs {
            let nx = get_bang(self.st.vars(), &x, || {
                lean_types::lean::expr::Expr::bvar(Nat::small(0))
            });
            let key = ExprPtr::mk(nx.clone());
            let found =
                PersistentHashMap::<ExprPtr, LOption<Expr>>::cast_ref(self.st.inv_side_conds())
                    .find(&key)
                    .cloned();
            let h_q: Option<Expr> = match found {
                Some(h) => h.get().cloned(),
                None => {
                    asked = true;
                    let ring = self.norm(d, |n| get_ring(n))?;
                    let zero = self.norm(d, |n| {
                        crate::sym::arith::denote_expr::denote_num(n, &Int::from_i64(0))
                    })?;
                    let prop = app(
                        cl(
                            V_NE.get(),
                            &[&lean_types::lean::level::Level::succ(ring.u().clone())],
                        ),
                        &[ring.r#type(), &nx, &zero],
                    );
                    let h_q = self.discharge(d, prop)?;
                    let stored = match &h_q {
                        Some(h) => LOption::some(h.clone()),
                        None => LOption::none(),
                    };
                    let isc = PersistentHashMap::<ExprPtr, LOption<Expr>>::from_obj(
                        self.st.inv_side_conds().clone(),
                    )
                    .insert(key, stored);
                    self.st = self.st.clone().with_inv_side_conds(isc.into_obj());
                    h_q
                }
            };
            if let Some(h) = h_q {
                result.push((y, x, h));
            }
        }
        Ok((result, asked))
    }

    /// `certify e₁ n` (private): the proof `e₁ = e'` that the visited node `n` of `e₁` equals its
    /// normal form `e'`, `done`; a plain atom is `.rfl` without `done`.
    fn certify(&mut self, d: &mut SimpM<'_>, e1: &Expr, n: &Node) -> Res<SResult> {
        if matches!(n.re.view(), RingExprView::Var { .. }) {
            return Ok(SResult::rfl(n.kept, false));
        }
        let (ainvs, cd) = self.decide_inv_atoms(d, &n.p)?;
        let r: CoreResult = self.norm(d, |nm| {
            let (f, vars) = compact_vars(nm, &n.re);
            let ainvs: Vec<(Nat, Nat, Expr)> = ainvs
                .iter()
                .map(|(y, x, h)| (rename_var(&f, y), rename_var(&f, x), h.clone()))
                .collect();
            let comm = nm.ctx().poly_cfg().commutative();
            let p = rename_poly(&n.p, &f, comm);
            mk_certificate(nm, e1, &re_rename(&n.re, &f), &p, vars, &ainvs)
        })?;
        Ok(match r.view() {
            CoreResultView::NotApplicable => SResult::rfl(false, cd),
            CoreResultView::Normal => SResult::rfl(true, cd),
            CoreResultView::Step { e_prime, h } => {
                SResult::step(e_prime.clone(), h.clone(), true, cd)
            }
            CoreResultView::_Phantom(..) => unreachable!(),
        })
    }

    /// `normalizeNode e n` (private): `certify` chained with the node's own result.
    fn normalize_node(&mut self, d: &mut SimpM<'_>, e: &Expr, n: &Node) -> Res<SResult> {
        let e1 = result_get_result_expr(e, &n.r);
        let c = self.certify(d, &e1, n)?;
        chain_results(crate::sym::simp::simp_m::sym(d), e, e1, &n.r, &c)
    }

    /// `chainNode e e₂ r₁ n` (private): the node of `e₂`, a term `e` was rewritten to by `r₁`.
    fn chain_node(
        &mut self,
        d: &mut SimpM<'_>,
        e: &Expr,
        e2: Expr,
        r1: &SResult,
        n: Node,
    ) -> Res<Node> {
        let r = chain_results(crate::sym::simp::simp_m::sym(d), e, e2, r1, &n.r)?;
        Ok(Node { r, ..n })
    }

    /// `numNode e₁ r k` (private): the node of the structure's numeral `k` at `e₁`.
    fn num_node(&mut self, e1: &Expr, r: SResult, k: Int) -> Res<Node> {
        let _ = e1;
        let p = crate::sym::arith::safe_poly::num_node(self.ctx.poly_cfg(), &k);
        Ok(Node {
            r,
            re: RingExpr::num(k),
            p,
            kept: false,
        })
    }

    /// The `atom` case of `visit`: `e` simplified by `simpAtom`; its result visited when the
    /// structure interprets it.
    fn visit_atom(&mut self, d: &mut SimpM<'_>, e: &Expr) -> Res<Node> {
        let r = self.simp_atom(d, e)?;
        let e1 = result_get_result_expr(e, &r);
        if !e1.ptr_eq(e) && is_interpreted(&e1) {
            let n = self.visit(d, &e1)?;
            self.chain_node(d, e, e1, &r, n)
        } else {
            self.mk_atom(d, e1, r, false)
        }
    }

    /// The `keep` case of `visit`: a product or power kept as an atom, its factors normalized.
    #[allow(clippy::too_many_arguments)]
    fn keep(
        &mut self,
        d: &mut SimpM<'_>,
        e: &Expr,
        fa: &Expr,
        f: &Expr,
        a: &Expr,
        b: &Expr,
        ra: &SResult,
        rb: &SResult,
    ) -> Res<Node> {
        let r = congr_bin(d, e, fa, f, a, b, ra, rb)?;
        let e1 = result_get_result_expr(e, &r);
        self.mk_atom(d, e1, r, true)
    }

    /// `unexpected`: the issue of an interpreted operator with another instance.
    fn unexpected(&mut self, d: &mut SimpM<'_>, e: &Expr) -> Res<()> {
        let msg = crate::m!(
            "ring term with unexpected instance",
            crate::core::rt::message::indent_expr(e)
        );
        crate::sym::sym_m::report_issue_if_verbose(crate::sym::simp::simp_m::sym(d), msg)
    }

    /// `unexpectedBin`: the issue, then the node kept with its children normalized.
    #[allow(clippy::too_many_arguments)]
    fn unexpected_bin(
        &mut self,
        d: &mut SimpM<'_>,
        e: &Expr,
        fa: &Expr,
        f: &Expr,
        a: &Expr,
        b: &Expr,
        na: &Node,
        nb: &Node,
    ) -> Res<Node> {
        self.unexpected(d, e)?;
        let ra = self.normalize_node(d, a, na)?;
        let rb = self.normalize_node(d, b, nb)?;
        self.keep(d, e, fa, f, a, b, &ra, &rb)
    }

    /// `binNode`: the binary node with the visited children, or over the budget the node kept
    /// with its children normalized.
    #[allow(clippy::too_many_arguments)]
    fn bin_node(
        &mut self,
        d: &mut SimpM<'_>,
        e: &Expr,
        fa: &Expr,
        f: &Expr,
        a: &Expr,
        b: &Expr,
        na: &Node,
        nb: &Node,
        re: RingExpr,
        p: impl FnOnce(&mut SymM<'_>, &PolyConfig) -> Res<Option<Poly>>,
    ) -> Res<Node> {
        match self.poly(d, p)? {
            Some(p) => {
                let r = congr_bin(d, e, fa, f, a, b, &na.r, &nb.r)?;
                Ok(Node {
                    r,
                    re,
                    p,
                    kept: false,
                })
            }
            None => {
                let ra = self.normalize_node(d, a, na)?;
                let rb = self.normalize_node(d, b, nb)?;
                self.keep(d, e, fa, f, a, b, &ra, &rb)
            }
        }
    }

    /// `bin fn mk op`: a binary node, its reification and polynomial built from its children's.
    fn bin(
        &mut self,
        d: &mut SimpM<'_>,
        e: &Expr,
        fn_: &Expr,
        mk: fn(RingExpr, RingExpr) -> RingExpr,
        op: impl FnOnce(&mut SymM<'_>, &PolyConfig, &Poly, &Poly) -> Res<Option<Poly>>,
    ) -> Res<Node> {
        let Some((fa, f, a, b)) = bin_parts(e) else {
            unreachable!("a binary operator application")
        };
        let na = self.visit(d, &a)?;
        let nb = self.visit(d, &b)?;
        if !self.is_inst(d, fn_, &f)? {
            return self.unexpected_bin(d, e, &fa, &f, &a, &b, &na, &nb);
        }
        let re = mk(na.re.clone(), nb.re.clone());
        let (pa, pb) = (na.p.clone(), nb.p.clone());
        self.bin_node(d, e, &fa, &f, &a, &b, &na, &nb, re, move |s, cfg| {
            op(s, cfg, &pa, &pb)
        })
    }

    /// `visit e` (private): the node of `e`, its arithmetic tree traversed bottom-up.
    fn visit(&mut self, d: &mut SimpM<'_>, e: &Expr) -> Res<Node> {
        use crate::sym::arith::safe_poly as sp;
        let kind = self.norm(d, |n| Ok(get_kind(n)))?;
        let is_ring = kind_is_ring(&kind);
        let is_field = self.norm(d, |n| is_field_kind(nsym(n), &kind))?;
        // Metadata is transparent to the kernel: an annotated node is normalized without it.
        if let ExprView::Mdata { expr: b, .. } = e.view() {
            let b = b.clone();
            let n = self.visit(d, &b)?;
            let r = match n.r.view() {
                ResultView::Rfl {
                    context_dependent: cd,
                    ..
                } => {
                    let h = crate::sym::infer_type::mk_eq_refl(
                        crate::sym::simp::simp_m::sym(d),
                        b.clone(),
                    )?;
                    SResult::step(b.clone(), h, false, cd)
                }
                _ => n.r.clone(),
            };
            return Ok(Node { r, ..n });
        }
        let (head, args) = spine_m(d, e);
        let of = |n: &Name, k: usize| crate::sym::expr_match::safe::app_of(&head, &args, n, k);
        if of(V_HADD.get(), 6).is_some() {
            let f = self.op_fn(d, |n| v_get_add_fn(n), |n| v_get_add_fn_p(n))?;
            return self.bin(d, e, &f, RingExpr::add, |s, cfg, pa, pb| {
                sp::combine(s, cfg, pa, pb)
            });
        }
        if of(V_HMUL.get(), 6).is_some() {
            let Some((fa, f, a, b)) = bin_parts(e) else {
                unreachable!("a binary operator application")
            };
            let na = self.visit(d, &a)?;
            let nb = self.visit(d, &b)?;
            let mul_fn = self.op_fn(d, |n| v_get_mul_fn(n), |n| v_get_mul_fn_p(n))?;
            if !self.is_inst(d, &mul_fn, &f)? {
                return self.unexpected_bin(d, e, &fa, &f, &a, &b, &na, &nb);
            }
            if self.expand_mul(&na.p, &nb.p) {
                let re = RingExpr::mul(na.re.clone(), nb.re.clone());
                let (pa, pb) = (na.p.clone(), nb.p.clone());
                return self.bin_node(d, e, &fa, &f, &a, &b, &na, &nb, re, move |s, cfg| {
                    sp::mul(s, cfg, &pa, &pb)
                });
            }
            let ra = self.normalize_node(d, &a, &na)?;
            let rb = self.normalize_node(d, &b, &nb)?;
            return self.keep(d, e, &fa, &f, &a, &b, &ra, &rb);
        }
        if of(V_HSUB.get(), 6).is_some() {
            if !is_ring {
                return self.visit_atom(d, e);
            }
            let f = self.norm(d, |n| v_get_sub_fn(n))?;
            return self.bin(d, e, &f, RingExpr::sub, |s, cfg, pa, pb| {
                let pb = sp::mul_const(cfg, &Int::from_i64(-1), pb.clone());
                sp::combine(s, cfg, pa, &pb)
            });
        }
        if of(V_NEG.get(), 3).is_some() {
            if !is_ring {
                return self.visit_atom(d, e);
            }
            let ExprView::App { r#fn: f, arg: a } = e.view() else {
                unreachable!("an application")
            };
            let (f, a) = (f.clone(), a.clone());
            let na = self.visit(d, &a)?;
            let neg_fn = self.norm(d, |n| v_get_neg_fn(n))?;
            let ok = self.is_inst(d, &neg_fn, &f)?;
            if !ok {
                self.unexpected(d, e)?;
            }
            let p = if ok {
                let pa = na.p.clone();
                self.poly(d, |_, cfg| {
                    Ok(Some(sp::mul_const(cfg, &Int::from_i64(-1), pa)))
                })?
            } else {
                None
            };
            return match p {
                Some(p) => {
                    let r = mk_congr_arg(crate::sym::simp::simp_m::sym(d), e, &f, &a, &na.r)?;
                    Ok(Node {
                        r,
                        re: RingExpr::neg(na.re.clone()),
                        p,
                        kept: false,
                    })
                }
                None => {
                    let ra = self.normalize_node(d, &a, &na)?;
                    let r = mk_congr_arg(crate::sym::simp::simp_m::sym(d), e, &f, &a, &ra)?;
                    let e1 = result_get_result_expr(e, &r);
                    self.mk_atom(d, e1, r, true)
                }
            };
        }
        if let Some([_, _, _, _, _, k]) = of(V_HPOW.get(), 6) {
            // Only literal exponents are interpreted; the exponent is not simplified.
            let Some(kv) = crate::sym::lit_values::get_nat_value(k) else {
                return self.visit_atom(d, e);
            };
            let Some((fa, f, a, k)) = bin_parts(e) else {
                unreachable!("a binary operator application")
            };
            let na = self.visit(d, &a)?;
            let pow_fn = self.op_fn(d, |n| v_get_pow_fn(n), |n| v_get_pow_fn_p(n))?;
            let ok = self.is_inst(d, &pow_fn, &f)?;
            if !ok {
                self.unexpected(d, e)?;
            }
            let expand = ok && (self.ctx.distrib() || is_monomial(&na.p));
            let p = if expand {
                let (re, pa, kv2) = (na.re.clone(), na.p.clone(), kv.clone());
                self.poly(d, move |s, cfg| sp::pow_node(s, cfg, &re, &pa, &kv2))?
            } else {
                None
            };
            return match p {
                Some(p) => {
                    let r = congr_bin(d, e, &fa, &f, &a, &k, &na.r, &rfl0())?;
                    Ok(Node {
                        r,
                        re: RingExpr::pow(na.re.clone(), kv),
                        p,
                        kept: false,
                    })
                }
                None => {
                    let ra = self.normalize_node(d, &a, &na)?;
                    self.keep(d, e, &fa, &f, &a, &k, &ra, &rfl0())
                }
            };
        }
        if let Some([sigma, _, _, _, _, _]) = of(V_HSMUL.get(), 6) {
            let is_nat = matches!(sigma.view(), ExprView::Const { decl_name, .. } if decl_name == V_NAT.get());
            let is_int = matches!(sigma.view(), ExprView::Const { decl_name, .. } if decl_name == V_INT.get());
            if !(is_nat || (is_ring && is_int)) {
                return self.visit_atom(d, e);
            }
            // The instance must be the structure's `nsmul`/`zsmul`; compare the canonicalized prefix.
            let k_ring = kind_is_ring(&kind);
            let f = self.norm(d, |n| match (k_ring, is_nat) {
                (true, true) => get_nat_smul_fn(n),
                (true, false) => get_int_smul_fn(n),
                (false, _) => get_nat_smul_fn_p(n),
            })?;
            if !self.is_inst(d, &f, &v_app_fn(&v_app_fn(e)))? {
                return self.visit_atom(d, e);
            }
            let Some((fk, f, k, a)) = bin_parts(e) else {
                unreachable!("a binary operator application")
            };
            // The scalar is an atom of its own type; `k • a` is then `↑k * a`, visited as such.
            let rk = self.simp_atom(d, &k)?;
            let r1 = congr_bin(d, e, &fk, &f, &k, &a, &rk, &rfl0())?;
            let e1 = result_get_result_expr(e, &r1);
            let kind2 = kind.clone();
            let (e2, h2) = self.norm(d, |n| {
                mk_smul_step(
                    n,
                    &kind2,
                    is_nat,
                    &e1,
                    &v_app_arg(&v_app_fn(&e1)),
                    &v_app_arg(&e1),
                )
            })?;
            let r1 = chain_results(
                crate::sym::simp::simp_m::sym(d),
                e,
                e1,
                &r1,
                &SResult::step(e2.clone(), h2, false, false),
            )?;
            let n = self.visit(d, &e2)?;
            return self.chain_node(d, e, e2, &r1, n);
        }
        if let Some([_, _, _, _, a, b]) = of(V_HDIV.get(), 6) {
            if !is_field {
                return self.visit_atom(d, e);
            }
            let div_fn = self.norm(d, |n| v_get_div_fn(n))?;
            if !self.is_inst(d, &div_fn, &v_app_fn(&v_app_fn(e)))? {
                return self.visit_atom(d, e);
            }
            let (a, b) = (a.clone(), b.clone());
            let (e2, h) = self.norm(d, |n| mk_div_step(n, e, &a, &b))?;
            let n = self.visit(d, &e2)?;
            return self.chain_node(d, e, e2.clone(), &SResult::step(e2, h, false, false), n);
        }
        if of(V_INV.get(), 3).is_some() {
            if !is_field {
                return self.visit_atom(d, e);
            }
            let inv_fn = self.norm(d, |n| v_get_inv_fn(n))?;
            if !self.is_inst(d, &inv_fn, &v_app_fn(e))? {
                return self.visit_atom(d, e);
            }
            // Simplify `x` (a proper subterm), then rewrite `x'⁻¹`.
            let ExprView::App { r#fn: f, arg: x } = e.view() else {
                unreachable!("an application")
            };
            let (f, x) = (f.clone(), x.clone());
            let rx = self.simp_atom(d, &x)?;
            let r = mk_congr_arg(crate::sym::simp::simp_m::sym(d), e, &f, &x, &rx)?;
            let e1 = result_get_result_expr(e, &r);
            let step = self.norm(d, |n| mk_inv_step_q(n, &e1, &v_app_arg(&e1)))?;
            return match step {
                Some((e2, h1)) => {
                    let r = chain_results(
                        crate::sym::simp::simp_m::sym(d),
                        e,
                        e1,
                        &r,
                        &SResult::step(e2.clone(), h1, false, false),
                    )?;
                    let n = self.visit(d, &e2)?;
                    self.chain_node(d, e, e2, &r, n)
                }
                None => self.mk_atom(d, e1, r, false),
            };
        }
        if let Some([_, _, a]) = of(V_NAT_CAST.get(), 3) {
            let Some(k) = crate::sym::lit_values::get_nat_value(a) else {
                return self.visit_atom(d, e);
            };
            // A cast of a numeral becomes the numeral of the carrier; with another cast instance it
            // is an atom that `simpAtom` must not visit.
            let kind2 = kind.clone();
            return match self.norm(d, |n| mk_cast_lit_step_q(n, &kind2, e))? {
                Some((e2, h)) => self.num_node(
                    &e2.clone(),
                    SResult::step(e2, h, false, false),
                    Int::of_nat(&k),
                ),
                None => self.mk_atom(d, e.clone(), rfl0(), false),
            };
        }
        if let Some([_, _, a]) = of(V_INT_CAST.get(), 3) {
            if !is_ring {
                return self.visit_atom(d, e);
            }
            let Some(k) = crate::sym::lit_values::get_int_value(a) else {
                return self.visit_atom(d, e);
            };
            let kind2 = kind.clone();
            return match self.norm(d, |n| mk_cast_lit_step_q(n, &kind2, e))? {
                Some((e2, h)) => self.num_node(&e2.clone(), SResult::step(e2, h, false, false), k),
                None => self.mk_atom(d, e.clone(), rfl0(), false),
            };
        }
        if let Some([_, n, _]) = of(V_OF_NAT.get(), 3) {
            // `Sym.canon` leaves a raw literal here; anything else is an atom.
            return match n.view() {
                ExprView::Lit { a0: val } => match val.view() {
                    lean_types::lean::expr::LiteralView::NatVal { val: k } => {
                        let k = Int::of_nat(&k.clone());
                        self.num_node(e, rfl0(), k)
                    }
                    _ => self.mk_atom(d, e.clone(), rfl0(), false),
                },
                _ => self.mk_atom(d, e.clone(), rfl0(), false),
            };
        }
        if let Some([_, n]) = of(BIT_VEC_OF_NAT.get(), 2) {
            return match n.view() {
                ExprView::Lit { a0: val } => match val.view() {
                    lean_types::lean::expr::LiteralView::NatVal { val: k } => {
                        let k = Int::of_nat(&k.clone());
                        self.num_node(e, rfl0(), k)
                    }
                    _ => self.visit_atom(d, e),
                },
                _ => self.visit_atom(d, e),
            };
        }
        self.visit_atom(d, e)
    }
}

/// `runNorm kind distrib k` (private): the visit `k` for `kind` with a fresh variable array.
fn run_norm<R>(
    d: &mut SimpM<'_>,
    kind: &Kind,
    distrib: bool,
    disch: &lean_obj::Obj,
    k: impl FnOnce(&mut Visit<'_>, &mut SimpM<'_>) -> Res<R>,
) -> Res<R> {
    let (poly_cfg, char_zero) = run_norm_m(d, kind, |n| {
        let cfg = poly_config(n)?;
        let cz = field_char0_q(n)?.is_some();
        Ok((cfg, cz))
    })?;
    let mut v = Visit {
        ctx: norm_context(kind, distrib, poly_cfg, char_zero),
        st: empty_norm_state(),
        disch,
    };
    k(&mut v, d)
}

/// `classifyKind? α` (private): the kind of the structure of `α`, if supported.
fn classify_kind_q(d: &mut SimpM<'_>, alpha: &Expr) -> Res<Option<Kind>> {
    let c = crate::sym::arith::classify::classify_q(crate::sym::simp::simp_m::sym(d), alpha)?;
    Ok(match c.view() {
        ClassifyResultView::CommRing { id } => Some(Kind::comm_ring(id.clone())),
        ClassifyResultView::CommSemiring { id } => Some(Kind::comm_semiring(id.clone())),
        ClassifyResultView::NonCommRing { id } => Some(Kind::ring(id.clone())),
        ClassifyResultView::NonCommSemiring { id } => Some(Kind::semiring(id.clone())),
        _ => None,
    })
}

/// The `RelKind` constructors (`eq`, `le`, `lt`), passed unboxed.
const REL_EQ: u8 = 0;
const REL_LE: u8 = 1;
const REL_LT: u8 = 2;

/// `normalizeRel? v rel α e lhs rhs lhsOnly distrib` (private).
#[allow(clippy::too_many_arguments)]
fn normalize_rel_q(
    d: &mut SimpM<'_>,
    disch: &lean_obj::Obj,
    rel: u8,
    alpha: &Expr,
    e: &Expr,
    lhs: &Expr,
    rhs: &Expr,
    lhs_only: bool,
    distrib: bool,
) -> Res<SResult> {
    let Some(kind) = classify_kind_q(d, alpha)? else {
        return Ok(rfl0());
    };
    let order_q: Option<Order> = if rel == REL_EQ {
        None
    } else {
        let Some(id) =
            crate::sym::arith::classify::classify_order_q(crate::sym::simp::simp_m::sym(d), alpha)?
        else {
            return Ok(rfl0());
        };
        let st = crate::sym::arith::types::get_arith_state(crate::sym::simp::simp_m::sym(d))?;
        use lean_types::lean::meta::sym::arith::types::StateApi as _;
        let o = get_bang(st.orders(), &id, || {
            lean_types::lean::meta::sym::arith::types::Order::from_obj(lean_obj::Obj::boxed(0))
        });
        if o.ordered_ring_inst_q().get().is_none() {
            return Ok(rfl0());
        }
        if rel == REL_LT && o.lawful_order_lt_inst_q().get().is_none() {
            return Ok(rfl0());
        }
        let f = if rel == REL_LE {
            o.le_fn().clone()
        } else {
            o.lt_fn_q().get().cloned().unwrap_or_else(|| {
                lean_panic("PANIC at Option.get! Init.Data.Option.BasicAux:16:14: value is none");
                lean_types::lean::expr::Expr::bvar(Nat::small(0))
            })
        };
        let pre = v_app_fn(&v_app_fn(e));
        let ok = run_norm_m(d, &kind, |n| Ok(f.ptr_eq(&canon_expr(n, pre)?)))?;
        if !ok {
            return Ok(rfl0());
        }
        Some(o)
    };
    run_norm(d, &kind, distrib, disch, |v, d| {
        let nl = v.visit(d, lhs)?;
        let nr = v.visit(d, rhs)?;
        let Some((fa, f, a, b)) = bin_parts(e) else {
            unreachable!("a relation application")
        };
        let r0 = congr_bin(d, e, &fa, &f, &a, &b, &nl.r, &nr.r)?;
        let e1 = result_get_result_expr(e, &r0);
        let lhs1 = v_app_arg(&v_app_fn(&e1));
        let rhs1 = v_app_arg(&e1);
        let rel_fn = match (rel, &order_q) {
            (REL_LE, Some(o)) => o.le_fn().clone(),
            (REL_LT, Some(o)) => o.lt_fn_q().get().cloned().unwrap_or_else(|| {
                lean_panic("PANIC at Option.get! Init.Data.Option.BasicAux:16:14: value is none");
                lean_types::lean::expr::Expr::bvar(Nat::small(0))
            }),
            _ => v_app_fn(&v_app_fn(&e1)),
        };
        // In a field, the inverse pairs are those of `lhs - rhs`.
        let kind2 = kind.clone();
        let is_field = v.norm(d, |n| is_field_kind(nsym(n), &kind2))?;
        let (ainvs, cd) = if is_field {
            let (pl, pr) = (nl.p.clone(), nr.p.clone());
            let pd = v.poly(d, move |s, cfg| {
                let npr = crate::sym::arith::safe_poly::mul_const(cfg, &Int::from_i64(-1), pr);
                crate::sym::arith::safe_poly::combine(s, cfg, &pl, &npr)
            })?;
            match pd {
                Some(pd) => v.decide_inv_atoms(d, &pd)?,
                None => (Vec::new(), false),
            }
        } else {
            (Vec::new(), false)
        };
        let r: CoreResult = v.norm(d, |n| {
            let (f, vars) = compact_vars(n, &RingExpr::add(nl.re.clone(), nr.re.clone()));
            let ainvs: Vec<(Nat, Nat, Expr)> = ainvs
                .iter()
                .map(|(y, x, h)| (rename_var(&f, y), rename_var(&f, x), h.clone()))
                .collect();
            let comm = n.ctx().poly_cfg().commutative();
            normalize_rel_core(
                n,
                rel,
                &rel_fn,
                order_q.as_ref(),
                &e1,
                &lhs1,
                &rhs1,
                &re_rename(&nl.re, &f),
                &re_rename(&nr.re, &f),
                &rename_poly(&nl.p, &f, comm),
                &rename_poly(&nr.p, &f, comm),
                &vars,
                &ainvs,
                lhs_only,
            )
        })?;
        match r.view() {
            CoreResultView::NotApplicable => Ok(if cd {
                result_with_context_dependent(r0)
            } else {
                r0
            }),
            CoreResultView::Normal => {
                let r = result_mark_as_done(r0);
                Ok(if cd {
                    result_with_context_dependent(r)
                } else {
                    r
                })
            }
            CoreResultView::Step { e_prime, h: h2 } => match r0.view() {
                ResultView::Rfl {
                    context_dependent: cd0,
                    ..
                } => Ok(SResult::step(e_prime.clone(), h2.clone(), true, cd0 || cd)),
                ResultView::Step {
                    proof: h1,
                    context_dependent: cd0,
                    ..
                } => mk_eq_trans_result(
                    crate::sym::simp::simp_m::sym(d),
                    e,
                    e1,
                    h1.clone(),
                    &SResult::step(e_prime.clone(), h2.clone(), true, cd),
                    cd0,
                ),
                ResultView::_Phantom(..) => unreachable!(),
            },
            CoreResultView::_Phantom(..) => unreachable!(),
        }
    })
}

/// `normalizeTerm? v e distrib` (private): an arithmetic term in polynomial normal form.
fn normalize_term_q(
    d: &mut SimpM<'_>,
    disch: &lean_obj::Obj,
    e: &Expr,
    distrib: bool,
) -> Res<SResult> {
    let Some(alpha) = get_arith_type_q(e) else {
        return Ok(rfl0());
    };
    let Some(kind) = classify_kind_q(d, &alpha)? else {
        return Ok(rfl0());
    };
    let is_ring = kind_is_ring(&kind);
    let is_field = is_field_kind(crate::sym::simp::simp_m::sym(d), &kind)?;
    // Roots that the structure does not interpret are atoms.
    let (head, args) = spine_m(d, e);
    let of = |n: &Name, k: usize| crate::sym::expr_match::safe::app_of(&head, &args, n, k);
    if let Some([_, _, _, _, _, k]) = of(V_HPOW.get(), 6) {
        if crate::sym::lit_values::get_nat_value(k).is_none() {
            return Ok(rfl0());
        }
    } else if of(V_HSUB.get(), 6).is_some() || of(V_NEG.get(), 3).is_some() {
        if !is_ring {
            return Ok(rfl0());
        }
    } else if of(V_HDIV.get(), 6).is_some() || of(V_INV.get(), 3).is_some() {
        if !is_field {
            return Ok(rfl0());
        }
    } else if of(V_INT_CAST.get(), 3).is_some() && !is_ring {
        return Ok(rfl0());
    }
    run_norm(d, &kind, distrib, disch, |v, d| {
        let n = v.visit(d, e)?;
        v.normalize_node(d, e, &n)
    })
}

/// `normalizeDvd? v e dvdFn arg k distrib` (private): `k ∣ arg` over `Int` divided by the gcd.
fn normalize_dvd_q(
    d: &mut SimpM<'_>,
    disch: &lean_obj::Obj,
    e: &Expr,
    dvd_fn: &Expr,
    arg: &Expr,
    k: &Int,
    distrib: bool,
) -> Res<SResult> {
    let kind = match classify_kind_q(d, &v_app_arg(&v_app_fn(dvd_fn)))? {
        Some(kind) if matches!(kind.view(), KindView::CommRing { .. }) => kind,
        _ => return Ok(rfl0()),
    };
    run_norm(d, &kind, distrib, disch, |v, d| {
        let n = v.visit(d, arg)?;
        let ExprView::App { r#fn: f, arg: a } = e.view() else {
            unreachable!("an application")
        };
        let r0 = mk_congr_arg(crate::sym::simp::simp_m::sym(d), e, f, a, &n.r)?;
        let e1 = result_get_result_expr(e, &r0);
        let r: CoreResult = v.norm(d, |nm| {
            let (f, vars) = compact_vars(nm, &n.re);
            let comm = nm.ctx().poly_cfg().commutative();
            normalize_dvd_core(
                nm,
                &e1,
                dvd_fn,
                k,
                &re_rename(&n.re, &f),
                &rename_poly(&n.p, &f, comm),
                &vars,
            )
        })?;
        match r.view() {
            CoreResultView::NotApplicable => Ok(r0),
            CoreResultView::Normal => Ok(result_mark_as_done(r0)),
            CoreResultView::Step { e_prime, h: h2 } => match r0.view() {
                ResultView::Rfl {
                    context_dependent: cd0,
                    ..
                } => Ok(SResult::step(e_prime.clone(), h2.clone(), true, cd0)),
                ResultView::Step {
                    proof: h1,
                    context_dependent: cd0,
                    ..
                } => mk_eq_trans_result(
                    crate::sym::simp::simp_m::sym(d),
                    e,
                    e1,
                    h1.clone(),
                    &SResult::step(e_prime.clone(), h2.clone(), true, false),
                    cd0,
                ),
                ResultView::_Phantom(..) => unreachable!(),
            },
            CoreResultView::_Phantom(..) => unreachable!(),
        }
    })
}

/// `normalize? e simp discharge? lhsOnly distrib` at `SimpM` (`simpArith`'s instance): `e` (a
/// relation, an `Int` divisibility constraint with a nonzero numeral, or an arithmetic term) in
/// polynomial normal form, its atoms simplified with `simp`, the side conditions `x ≠ 0` proved
/// by the discharger `disch`.
pub fn normalize_q(
    d: &mut SimpM<'_>,
    e: &Expr,
    disch: &lean_obj::Obj,
    lhs_only: bool,
    distrib: bool,
) -> Res<SResult> {
    let (head, args) = spine_m(d, e);
    let of = |n: &Name, k: usize| crate::sym::expr_match::safe::app_of(&head, &args, n, k);
    if let Some([alpha, lhs, rhs]) = of(V_EQ.get(), 3) {
        return normalize_rel_q(d, disch, REL_EQ, alpha, e, lhs, rhs, lhs_only, distrib);
    }
    if let Some([alpha, _, lhs, rhs]) = of(V_LE.get(), 4) {
        return normalize_rel_q(d, disch, REL_LE, alpha, e, lhs, rhs, lhs_only, distrib);
    }
    if let Some([alpha, _, lhs, rhs]) = of(V_LT.get(), 4) {
        return normalize_rel_q(d, disch, REL_LT, alpha, e, lhs, rhs, lhs_only, distrib);
    }
    if let Some([alpha, _, k, arg]) = of(V_DVD.get(), 4) {
        if matches!(alpha.view(), ExprView::Const { decl_name, .. } if decl_name == V_INT.get())
            && let Some(kv) = crate::sym::lit_values::get_int_value(k)
            && kv != Int::from_i64(0)
        {
            return normalize_dvd_q(d, disch, e, &v_app_fn(&v_app_fn(e)), arg, &kv, distrib);
        }
        return normalize_term_q(d, disch, e, distrib);
    }
    normalize_term_q(d, disch, e, distrib)
}

/// What a `match_expr e with` `do` element (`meta := true`, the default) matches on:
/// `instantiateMVarsIfMVarApp e`'s head and arguments.
fn spine_m(d: &mut SimpM<'_>, e: &Expr) -> (Expr, Vec<Expr>) {
    let meta = crate::sym::simp::simp_m::sym(d).inner_mut();
    let e = crate::meta::offset::instantiate_mvars_if_mvar_app(meta, e);
    crate::sym::expr_match::safe::spine(&e)
}

// ---- The lambdas of `NormM`'s instances (src/Lean/Meta/Sym/Arith/Norm.lean), which main's
// generated instance constants reference (their captured dictionaries unused): they run the Rust
// methods above.

/// `instMonadCommRingNormM`'s `getCommRing` continuation (`_lam_0`, after `getKind`).
#[lean_obj::lean_export(
    "Lean.Meta.Sym.Arith.instMonadCommRingNormM._lam_0",
    via = "Lean.Meta.Sym.Arith.NormM",
    boxed
)]
pub fn norm_comm_ring_get(
    d: &mut NormM<'_>,
    _inh: &lean_obj::Obj,
    _monad: lean_obj::Obj,
    _error: lean_obj::Obj,
    _kind: &lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    get_comm_ring(d).map(|r| r.into_obj())
}

/// `instMonadCommRingNormM`'s `modifyCommRing f` (`_lam_2`).
#[lean_obj::lean_export(
    "Lean.Meta.Sym.Arith.instMonadCommRingNormM._lam_2",
    via = "Lean.Meta.Sym.Arith.NormM",
    boxed
)]
pub fn norm_comm_ring_modify(
    d: &mut NormM<'_>,
    _monad: lean_obj::Obj,
    _error: lean_obj::Obj,
    f: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    let f = lean_obj::closure::Closure::from_obj(f);
    modify_comm_ring(d, |r| CommRing::from_obj(f.apply1(r.into_obj())))?;
    Ok(lean_obj::Obj::boxed(0))
}

/// `instMonadCommSemiringNormM`'s `getCommSemiring` continuation (`_lam_0`).
#[lean_obj::lean_export(
    "Lean.Meta.Sym.Arith.instMonadCommSemiringNormM._lam_0",
    via = "Lean.Meta.Sym.Arith.NormM",
    boxed
)]
pub fn norm_comm_semiring_get(
    d: &mut NormM<'_>,
    _inh: &lean_obj::Obj,
    _monad: lean_obj::Obj,
    _error: lean_obj::Obj,
    _kind: &lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    get_comm_semiring(d).map(|r| r.into_obj())
}

/// `instMonadCommSemiringNormM`'s `modifyCommSemiring f` (`_lam_2`).
#[lean_obj::lean_export(
    "Lean.Meta.Sym.Arith.instMonadCommSemiringNormM._lam_2",
    via = "Lean.Meta.Sym.Arith.NormM",
    boxed
)]
pub fn norm_comm_semiring_modify(
    d: &mut NormM<'_>,
    _monad: lean_obj::Obj,
    _error: lean_obj::Obj,
    f: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    let f = lean_obj::closure::Closure::from_obj(f);
    modify_comm_semiring(d, |r| CommSemiring::from_obj(f.apply1(r.into_obj())))?;
    Ok(lean_obj::Obj::boxed(0))
}

/// `instMonadRingNormM`'s `getRing` continuation (`_lam_0`).
#[lean_obj::lean_export(
    "Lean.Meta.Sym.Arith.instMonadRingNormM._lam_0",
    via = "Lean.Meta.Sym.Arith.NormM",
    boxed
)]
pub fn norm_ring_get(
    d: &mut NormM<'_>,
    _inh: &lean_obj::Obj,
    _inh2: &lean_obj::Obj,
    _monad: lean_obj::Obj,
    _error: lean_obj::Obj,
    _kind: &lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    get_ring(d).map(|r| r.into_obj())
}

/// `instMonadRingNormM`'s `modifyRing f` (`_lam_3`).
#[lean_obj::lean_export(
    "Lean.Meta.Sym.Arith.instMonadRingNormM._lam_3",
    via = "Lean.Meta.Sym.Arith.NormM",
    boxed
)]
pub fn norm_ring_modify(
    d: &mut NormM<'_>,
    _monad: lean_obj::Obj,
    _error: lean_obj::Obj,
    f: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    let f = lean_obj::closure::Closure::from_obj(f);
    modify_ring(d, |r| Ring::from_obj(f.apply1(r.into_obj())))?;
    Ok(lean_obj::Obj::boxed(0))
}

/// `instMonadSemiringNormM`'s `getSemiring` continuation (`_lam_0`).
#[lean_obj::lean_export(
    "Lean.Meta.Sym.Arith.instMonadSemiringNormM._lam_0",
    via = "Lean.Meta.Sym.Arith.NormM",
    boxed
)]
pub fn norm_semiring_get(
    d: &mut NormM<'_>,
    _inh: &lean_obj::Obj,
    _inh2: &lean_obj::Obj,
    _monad: lean_obj::Obj,
    _error: lean_obj::Obj,
    _kind: &lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    get_semiring(d).map(|r| r.into_obj())
}

/// `instMonadSemiringNormM`'s `modifySemiring f` (`_lam_3`).
#[lean_obj::lean_export(
    "Lean.Meta.Sym.Arith.instMonadSemiringNormM._lam_3",
    via = "Lean.Meta.Sym.Arith.NormM",
    boxed
)]
pub fn norm_semiring_modify(
    d: &mut NormM<'_>,
    _monad: lean_obj::Obj,
    _error: lean_obj::Obj,
    f: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    let f = lean_obj::closure::Closure::from_obj(f);
    modify_semiring(d, |r| Semiring::from_obj(f.apply1(r.into_obj())))?;
    Ok(lean_obj::Obj::boxed(0))
}

/// `instMonadGetVarNormM`'s `getVar x` (`_lam_0`).
#[lean_obj::lean_export(
    "Lean.Meta.Sym.Arith.instMonadGetVarNormM._lam_0",
    via = "Lean.Meta.Sym.Arith.NormM",
    boxed
)]
pub fn norm_get_var(
    d: &mut NormM<'_>,
    _inh: &lean_obj::Obj,
    x: &lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    Ok(get_var(d, &Nat::from_obj(x.clone())).into_obj())
}

/// `instMonadCanonNormM`'s `canonExpr e` (`_lam_0`): `shareCommon (← Sym.canon e)`.
#[lean_obj::lean_export(
    "Lean.Meta.Sym.Arith.instMonadCanonNormM._lam_0",
    via = "Lean.Meta.Sym.Arith.NormM",
    boxed
)]
pub fn norm_canon_expr(d: &mut NormM<'_>, e: lean_obj::Obj) -> Res<lean_obj::Obj> {
    canon_expr(d, Expr::from_obj(e)).map(|e| e.into_obj())
}

/// `instMonadCanonNormM`'s `synthInstance? e` (`_lam_1`): `Sym.synthInstance? e`.
#[lean_obj::lean_export(
    "Lean.Meta.Sym.Arith.instMonadCanonNormM._lam_1",
    via = "Lean.Meta.Sym.Arith.NormM",
    boxed
)]
pub fn norm_synth_instance_q(d: &mut NormM<'_>, e: lean_obj::Obj) -> Res<lean_obj::Obj> {
    use lean_types::OptionApi as _;
    Ok(match synth_instance_q(d, Expr::from_obj(e))? {
        Some(i) => lean_types::Option::<Expr>::some(i),
        None => lean_types::Option::<Expr>::none(),
    }
    .into_obj())
}

/// `instMonadMkVarNormM`'s `mkVar e` (`_lam_0`; `ExprPtr`'s captured `BEq`/`Hashable` unused).
#[lean_obj::lean_export(
    "Lean.Meta.Sym.Arith.instMonadMkVarNormM._lam_0",
    via = "Lean.Meta.Sym.Arith.NormM",
    boxed
)]
pub fn norm_mk_var(
    d: &mut NormM<'_>,
    _beq: lean_obj::Obj,
    _hashable: lean_obj::Obj,
    e: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    Ok(mk_var(d, &Expr::from_obj(e)).into_obj())
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj};
    lean_obj::import! {
        fn f_l_instmonadeio_redarg() -> lean_obj::Obj = "l_instMonadEIO___redArg";
        fn f_l_lean_instadderrormessagecontextofaddmessagecontextofmonad_redarg(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_instAddErrorMessageContextOfAddMessageContextOfMonad___redArg";
        fn f_l_lean_instmonadquotationofmonadfunctorofmonadlift_redarg(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg";
        fn f_l_readert_instmonad_redarg(a0: lean_obj::Obj) -> lean_obj::Obj = "l_ReaderT_instMonad___redArg";
        fn f_l_statereft_x27_instmonad_redarg(a0: lean_obj::Obj) -> lean_obj::Obj = "l_StateRefT_x27_instMonad___redArg";
        pap fn p_l_lean_core_instmonadcorem_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Core_instMonadCoreM___lam__0___boxed" / 5;
        pap fn p_l_lean_core_instmonadcorem_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Core_instMonadCoreM___lam__1___boxed" / 7;
        pap fn p_l_lean_instaddmessagecontextofmonadlift_redarg_lam_0_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0" / 3;
        pap fn p_l_lean_meta_instmonadmetam_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_instMonadMetaM___lam__0___boxed" / 7;
        pap fn p_l_lean_meta_instmonadmetam_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_instMonadMetaM___lam__1___boxed" / 9;
        pap fn p_l_lean_meta_sym_arith_getkind_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Arith_getKind___boxed" / 9;
        pap fn p_l_lean_meta_sym_arith_instmonadcanonnormm_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Arith_instMonadCanonNormM___lam__0___boxed" / 10;
        pap fn p_l_lean_meta_sym_arith_instmonadcanonnormm_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Arith_instMonadCanonNormM___lam__1___boxed" / 10;
        pap fn p_l_lean_meta_sym_arith_instmonadcommringnormm_lam_0_boxed_3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Arith_instMonadCommRingNormM___lam__0___boxed" / 13;
        pap fn p_l_lean_meta_sym_arith_instmonadcommringnormm_lam_2_boxed_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Arith_instMonadCommRingNormM___lam__2___boxed" / 12;
        pap fn p_l_lean_meta_sym_arith_instmonadcommsemiringnormm_lam_0_boxed_3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Arith_instMonadCommSemiringNormM___lam__0___boxed" / 13;
        pap fn p_l_lean_meta_sym_arith_instmonadcommsemiringnormm_lam_2_boxed_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Arith_instMonadCommSemiringNormM___lam__2___boxed" / 12;
        pap fn p_l_lean_meta_sym_arith_instmonadgetvarnormm_lam_0_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Arith_instMonadGetVarNormM___lam__0___boxed" / 11;
        pap fn p_l_lean_meta_sym_arith_instmonadmkvarnormm_lam_0_boxed_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Arith_instMonadMkVarNormM___lam__0___boxed" / 12;
        pap fn p_l_lean_meta_sym_arith_instmonadringnormm_lam_0_boxed_4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Arith_instMonadRingNormM___lam__0___boxed" / 14;
        pap fn p_l_lean_meta_sym_arith_instmonadringnormm_lam_3_boxed_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Arith_instMonadRingNormM___lam__3___boxed" / 12;
        pap fn p_l_lean_meta_sym_arith_instmonadsemiringnormm_lam_0_boxed_4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Arith_instMonadSemiringNormM___lam__0___boxed" / 14;
        pap fn p_l_lean_meta_sym_arith_instmonadsemiringnormm_lam_3_boxed_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Arith_instMonadSemiringNormM___lam__3___boxed" / 12;
        pap fn p_l_lean_meta_sym_instbeqexprptr_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_instBEqExprPtr___lam__0___boxed" / 2;
        pap fn p_l_lean_meta_sym_insthashableexprptr_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_instHashableExprPtr___lam__0___boxed" / 1;
        pap fn p_l_readert_bind_boxed_7(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj, a5: lean_obj::Obj, a6: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_bind___boxed" / 8;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_1_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__1" / 6;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_3_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__3" / 6;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_4_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__4" / 6;
        pap fn p_l_readert_instfunctorofmonad_redarg_lam_0_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instFunctorOfMonad___redArg___lam__0" / 6;
        pap fn p_l_readert_instfunctorofmonad_redarg_lam_1_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instFunctorOfMonad___redArg___lam__1" / 6;
        pap fn p_l_readert_instmonadexceptof_redarg_lam_0_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed" / 4;
        pap fn p_l_readert_instmonadexceptof_redarg_lam_2_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instMonadExceptOf___redArg___lam__2" / 5;
        pap fn p_l_readert_instmonadfunctor_redarg_lam_0_0() -> lean_obj::closure::Closure = "l_ReaderT_instMonadFunctor___redArg___lam__0" / 4;
        pap fn p_l_readert_instmonadlift_redarg_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_ReaderT_instMonadLift___redArg___lam__0___boxed" / 3;
        pap fn p_l_statereft_x27_instmonadexceptof_redarg_lam_0_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed" / 4;
        pap fn p_l_statereft_x27_instmonadexceptof_redarg_lam_2_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateRefT_x27_instMonadExceptOf___redArg___lam__2" / 5;
        pap fn p_l_statereft_x27_instmonadfunctor_aux_1_boxed_3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateRefT_x27_instMonadFunctor___aux__1___boxed" / 7;
        pap fn p_l_statereft_x27_lift_boxed_3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateRefT_x27_lift___boxed" / 6;
    }
    lean_obj::global! {
        pub static G_L_LEAN_CORE_INSTMONADQUOTATIONCOREM: lean_obj::Obj = "l_Lean_Core_instMonadQuotationCoreM";
        pub static G_L_LEAN_INSTINHABITEDEXPR: lean_obj::Obj = "l_Lean_instInhabitedExpr";
        pub static G_L_LEAN_INSTMONADEXCEPTOFEXCEPTIONCOREM: lean_obj::Obj = "l_Lean_instMonadExceptOfExceptionCoreM";
        pub static G_L_LEAN_META_INSTADDMESSAGECONTEXTMETAM: lean_obj::Obj = "l_Lean_Meta_instAddMessageContextMetaM";
        pub static G_L_LEAN_META_SYM_ARITH_INSTINHABITEDCOMMRING_DEFAULT: lean_obj::Obj = "l_Lean_Meta_Sym_Arith_instInhabitedCommRing_default";
        pub static G_L_LEAN_META_SYM_ARITH_INSTINHABITEDCOMMSEMIRING_DEFAULT: lean_obj::Obj = "l_Lean_Meta_Sym_Arith_instInhabitedCommSemiring_default";
        pub static G_L_LEAN_META_SYM_ARITH_INSTINHABITEDRING_DEFAULT: lean_obj::Obj = "l_Lean_Meta_Sym_Arith_instInhabitedRing_default";
        pub static G_L_LEAN_META_SYM_ARITH_INSTINHABITEDSEMIRING_DEFAULT: lean_obj::Obj = "l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Sym.Arith.instMonadCanonNormM", module = "Lean.Meta.Sym.Arith.Norm")] pub c_l_lean_meta_sym_arith_instmonadcanonnormm "Lean.Meta.Sym.Arith.instMonadCanonNormM" = {
        let v1097_x_1 = obj(p_l_lean_meta_sym_arith_instmonadcanonnormm_lam_1_boxed_0());
        let v1097_x_2 = obj(p_l_lean_meta_sym_arith_instmonadcanonnormm_lam_0_boxed_0());
        ctor(0, [v1097_x_2.clone(), v1097_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Sym.Arith.instMonadCommRingNormM", module = "Lean.Meta.Sym.Arith.Norm")] pub c_l_lean_meta_sym_arith_instmonadcommringnormm "Lean.Meta.Sym.Arith.instMonadCommRingNormM" = {
        let x_1 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_1();
        let x_2 = x_1.ctor().expect("a constructor object").field(0).clone();
        let x_3 = x_2.ctor().expect("a constructor object").field(0).clone();
        let x_4 = x_2.ctor().expect("a constructor object").field(2).clone();
        let x_5 = x_2.ctor().expect("a constructor object").field(3).clone();
        let x_6 = x_2.ctor().expect("a constructor object").field(4).clone();
        let x_7 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_2();
        let x_8 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_3();
        let x_9 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_3.clone()));
        let x_10 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_3.clone()));
        let x_11 = ctor(0, [x_9.clone(), x_10.clone()], 0).finish();
        let x_12 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_6.clone()));
        let x_13 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_5.clone()));
        let x_14 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_4.clone()));
        let x_15 = ctor(0, [x_11.clone(), x_7.clone(), x_14.clone(), x_13.clone(), x_12.clone()], 0).finish();
        let x_16 = ctor(0, [x_15.clone(), x_8.clone()], 0).finish();
        let x_17 = f_l_statereft_x27_instmonad_redarg(x_16.clone());
        let x_18 = x_17.ctor().expect("a constructor object").field(0).clone();
        let _x_19 = boxed(0);
        let x_21 = x_18.ctor().expect("a constructor object").field(0).clone();
        let x_22 = x_18.ctor().expect("a constructor object").field(2).clone();
        let x_23 = x_18.ctor().expect("a constructor object").field(3).clone();
        let x_24 = x_18.ctor().expect("a constructor object").field(4).clone();
        let _x_25 = boxed(0);
        let x_27 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_4();
        let x_28 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_5();
        let x_29 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_21.clone()));
        let x_30 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_21.clone()));
        let x_31 = ctor(0, [x_29.clone(), x_30.clone()], 0).finish();
        let x_32 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_24.clone()));
        let x_33 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_23.clone()));
        let x_34 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_22.clone()));
        let x_54 = ctor(0, [x_31.clone(), x_27.clone(), x_34.clone(), x_33.clone(), x_32.clone()], 0).finish();
        let x_35 = x_54.clone();
        let x_53 = ctor(0, [x_35.clone(), x_28.clone()], 0).finish();
        let x_36 = x_53.clone();
        let x_37 = f_l_statereft_x27_instmonad_redarg(x_36.clone());
        let x_38 = f_l_readert_instmonad_redarg(x_37.clone());
        let x_39 = f_l_statereft_x27_instmonad_redarg(x_38.clone());
        let x_40 = f_l_readert_instmonad_redarg(x_39.clone());
        let x_41 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_25();
        let x_42 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_33();
        let x_43 = x_42.ctor().expect("a constructor object").field(0).clone();
        let x_44 = G_L_LEAN_META_SYM_ARITH_INSTINHABITEDCOMMRING_DEFAULT.get().clone();
        let x_45 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_37();
        let x_46 = f_l_lean_instadderrormessagecontextofaddmessagecontextofmonad_redarg(x_45.clone(), x_40.clone());
        let x_47 = ctor(0, [x_41.clone(), x_43.clone(), x_46.clone()], 0).finish();
        let x_48 = obj(p_l_lean_meta_sym_arith_instmonadcommringnormm_lam_0_boxed_3(x_44.clone(), x_40.clone(), x_47.clone()));
        let x_49 = obj(p_l_lean_meta_sym_arith_instmonadcommringnormm_lam_2_boxed_2(x_40.clone(), x_47.clone()));
        let x_50 = obj(p_l_lean_meta_sym_arith_getkind_boxed_0());
        let x_51 = obj(p_l_readert_bind_boxed_7(boxed(0), boxed(0), x_39.clone(), boxed(0), boxed(0), x_50.clone(), x_48.clone()));
        ctor(0, [x_51.clone(), x_49.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_1 "Lean.Meta.Sym.Arith.instMonadCommRingNormM._closed_1" = {
        let x_1 = f_l_instmonadeio_redarg();
        f_l_statereft_x27_instmonad_redarg(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_10 "Lean.Meta.Sym.Arith.instMonadCommRingNormM._closed_10" = {
        let v1118_x_1 = G_L_LEAN_INSTMONADEXCEPTOFEXCEPTIONCOREM.get().clone();
        let x_1 = obj(p_l_statereft_x27_instmonadexceptof_redarg_lam_2_1(v1118_x_1.clone()));
        let v1117_x_1 = G_L_LEAN_INSTMONADEXCEPTOFEXCEPTIONCOREM.get().clone();
        let x_2 = obj(p_l_statereft_x27_instmonadexceptof_redarg_lam_0_boxed_1(v1117_x_1.clone()));
        ctor(0, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_13 "Lean.Meta.Sym.Arith.instMonadCommRingNormM._closed_13" = {
        let v1100_x_1 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_10();
        let x_1 = obj(p_l_readert_instmonadexceptof_redarg_lam_2_1(v1100_x_1.clone()));
        let v1099_x_1 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_10();
        let x_2 = obj(p_l_readert_instmonadexceptof_redarg_lam_0_boxed_1(v1099_x_1.clone()));
        ctor(0, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_16 "Lean.Meta.Sym.Arith.instMonadCommRingNormM._closed_16" = {
        let v1102_x_1 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_13();
        let x_1 = obj(p_l_statereft_x27_instmonadexceptof_redarg_lam_2_1(v1102_x_1.clone()));
        let v1101_x_1 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_13();
        let x_2 = obj(p_l_statereft_x27_instmonadexceptof_redarg_lam_0_boxed_1(v1101_x_1.clone()));
        ctor(0, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_19 "Lean.Meta.Sym.Arith.instMonadCommRingNormM._closed_19" = {
        let v1104_x_1 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_16();
        let x_1 = obj(p_l_readert_instmonadexceptof_redarg_lam_2_1(v1104_x_1.clone()));
        let v1103_x_1 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_16();
        let x_2 = obj(p_l_readert_instmonadexceptof_redarg_lam_0_boxed_1(v1103_x_1.clone()));
        ctor(0, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_2 "Lean.Meta.Sym.Arith.instMonadCommRingNormM._closed_2" = { obj(p_l_lean_core_instmonadcorem_lam_0_boxed_0()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_22 "Lean.Meta.Sym.Arith.instMonadCommRingNormM._closed_22" = {
        let v1106_x_1 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_19();
        let x_1 = obj(p_l_statereft_x27_instmonadexceptof_redarg_lam_2_1(v1106_x_1.clone()));
        let v1105_x_1 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_19();
        let x_2 = obj(p_l_statereft_x27_instmonadexceptof_redarg_lam_0_boxed_1(v1105_x_1.clone()));
        ctor(0, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_25 "Lean.Meta.Sym.Arith.instMonadCommRingNormM._closed_25" = {
        let v1108_x_1 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_22();
        let x_1 = obj(p_l_readert_instmonadexceptof_redarg_lam_2_1(v1108_x_1.clone()));
        let v1107_x_1 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_22();
        let x_2 = obj(p_l_readert_instmonadexceptof_redarg_lam_0_boxed_1(v1107_x_1.clone()));
        ctor(0, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_26 "Lean.Meta.Sym.Arith.instMonadCommRingNormM._closed_26" = { obj(p_l_readert_instmonadfunctor_redarg_lam_0_0()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_27 "Lean.Meta.Sym.Arith.instMonadCommRingNormM._closed_27" = {
        obj(p_l_statereft_x27_instmonadfunctor_aux_1_boxed_3(boxed(0), boxed(0), boxed(0)))
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_3 "Lean.Meta.Sym.Arith.instMonadCommRingNormM._closed_3" = { obj(p_l_lean_core_instmonadcorem_lam_1_boxed_0()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_33 "Lean.Meta.Sym.Arith.instMonadCommRingNormM._closed_33" = {
        let v1109_x_1 = G_L_LEAN_CORE_INSTMONADQUOTATIONCOREM.get().clone();
        let v1109_x_2 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_7();
        let v1109_x_3 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_27();
        let v1110_x_1 = f_l_lean_instmonadquotationofmonadfunctorofmonadlift_redarg(v1109_x_3.clone(), v1109_x_2.clone(), v1109_x_1.clone());
        let v1110_x_2 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_6();
        let v1110_x_3 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_26();
        let v1111_x_1 = f_l_lean_instmonadquotationofmonadfunctorofmonadlift_redarg(v1110_x_3.clone(), v1110_x_2.clone(), v1110_x_1.clone());
        let v1111_x_2 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_7();
        let v1111_x_3 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_27();
        let v1112_x_1 = f_l_lean_instmonadquotationofmonadfunctorofmonadlift_redarg(v1111_x_3.clone(), v1111_x_2.clone(), v1111_x_1.clone());
        let v1112_x_2 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_6();
        let v1112_x_3 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_26();
        let v1113_x_1 = f_l_lean_instmonadquotationofmonadfunctorofmonadlift_redarg(v1112_x_3.clone(), v1112_x_2.clone(), v1112_x_1.clone());
        let v1113_x_2 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_7();
        let v1113_x_3 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_27();
        let x_1 = f_l_lean_instmonadquotationofmonadfunctorofmonadlift_redarg(v1113_x_3.clone(), v1113_x_2.clone(), v1113_x_1.clone());
        let x_2 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_6();
        let x_3 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_26();
        f_l_lean_instmonadquotationofmonadfunctorofmonadlift_redarg(x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_37 "Lean.Meta.Sym.Arith.instMonadCommRingNormM._closed_37" = {
        let x_1 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_6();
        let v1116_x_1 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_7();
        let v1115_x_1 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_6();
        let v1114_x_1 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_7();
        let v1114_x_2 = G_L_LEAN_META_INSTADDMESSAGECONTEXTMETAM.get().clone();
        let v1115_x_2 = obj(p_l_lean_instaddmessagecontextofmonadlift_redarg_lam_0_2(v1114_x_2.clone(), v1114_x_1.clone()));
        let v1116_x_2 = obj(p_l_lean_instaddmessagecontextofmonadlift_redarg_lam_0_2(v1115_x_2.clone(), v1115_x_1.clone()));
        let x_2 = obj(p_l_lean_instaddmessagecontextofmonadlift_redarg_lam_0_2(v1116_x_2.clone(), v1116_x_1.clone()));
        obj(p_l_lean_instaddmessagecontextofmonadlift_redarg_lam_0_2(x_2.clone(), x_1.clone()))
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_4 "Lean.Meta.Sym.Arith.instMonadCommRingNormM._closed_4" = { obj(p_l_lean_meta_instmonadmetam_lam_0_boxed_0()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_5 "Lean.Meta.Sym.Arith.instMonadCommRingNormM._closed_5" = { obj(p_l_lean_meta_instmonadmetam_lam_1_boxed_0()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_6 "Lean.Meta.Sym.Arith.instMonadCommRingNormM._closed_6" = { obj(p_l_readert_instmonadlift_redarg_lam_0_boxed_0()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_7 "Lean.Meta.Sym.Arith.instMonadCommRingNormM._closed_7" = {
        obj(p_l_statereft_x27_lift_boxed_3(boxed(0), boxed(0), boxed(0)))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Sym.Arith.instMonadCommSemiringNormM", module = "Lean.Meta.Sym.Arith.Norm")] pub c_l_lean_meta_sym_arith_instmonadcommsemiringnormm "Lean.Meta.Sym.Arith.instMonadCommSemiringNormM" = {
        let x_1 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_1();
        let x_2 = x_1.ctor().expect("a constructor object").field(0).clone();
        let x_3 = x_2.ctor().expect("a constructor object").field(0).clone();
        let x_4 = x_2.ctor().expect("a constructor object").field(2).clone();
        let x_5 = x_2.ctor().expect("a constructor object").field(3).clone();
        let x_6 = x_2.ctor().expect("a constructor object").field(4).clone();
        let x_7 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_2();
        let x_8 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_3();
        let x_9 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_3.clone()));
        let x_10 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_3.clone()));
        let x_11 = ctor(0, [x_9.clone(), x_10.clone()], 0).finish();
        let x_12 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_6.clone()));
        let x_13 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_5.clone()));
        let x_14 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_4.clone()));
        let x_15 = ctor(0, [x_11.clone(), x_7.clone(), x_14.clone(), x_13.clone(), x_12.clone()], 0).finish();
        let x_16 = ctor(0, [x_15.clone(), x_8.clone()], 0).finish();
        let x_17 = f_l_statereft_x27_instmonad_redarg(x_16.clone());
        let x_18 = x_17.ctor().expect("a constructor object").field(0).clone();
        let _x_19 = boxed(0);
        let x_21 = x_18.ctor().expect("a constructor object").field(0).clone();
        let x_22 = x_18.ctor().expect("a constructor object").field(2).clone();
        let x_23 = x_18.ctor().expect("a constructor object").field(3).clone();
        let x_24 = x_18.ctor().expect("a constructor object").field(4).clone();
        let _x_25 = boxed(0);
        let x_27 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_4();
        let x_28 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_5();
        let x_29 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_21.clone()));
        let x_30 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_21.clone()));
        let x_31 = ctor(0, [x_29.clone(), x_30.clone()], 0).finish();
        let x_32 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_24.clone()));
        let x_33 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_23.clone()));
        let x_34 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_22.clone()));
        let x_54 = ctor(0, [x_31.clone(), x_27.clone(), x_34.clone(), x_33.clone(), x_32.clone()], 0).finish();
        let x_35 = x_54.clone();
        let x_53 = ctor(0, [x_35.clone(), x_28.clone()], 0).finish();
        let x_36 = x_53.clone();
        let x_37 = f_l_statereft_x27_instmonad_redarg(x_36.clone());
        let x_38 = f_l_readert_instmonad_redarg(x_37.clone());
        let x_39 = f_l_statereft_x27_instmonad_redarg(x_38.clone());
        let x_40 = f_l_readert_instmonad_redarg(x_39.clone());
        let x_41 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_25();
        let x_42 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_33();
        let x_43 = x_42.ctor().expect("a constructor object").field(0).clone();
        let x_44 = G_L_LEAN_META_SYM_ARITH_INSTINHABITEDCOMMSEMIRING_DEFAULT.get().clone();
        let x_45 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_37();
        let x_46 = f_l_lean_instadderrormessagecontextofaddmessagecontextofmonad_redarg(x_45.clone(), x_40.clone());
        let x_47 = ctor(0, [x_41.clone(), x_43.clone(), x_46.clone()], 0).finish();
        let x_48 = obj(p_l_lean_meta_sym_arith_instmonadcommsemiringnormm_lam_0_boxed_3(x_44.clone(), x_40.clone(), x_47.clone()));
        let x_49 = obj(p_l_lean_meta_sym_arith_instmonadcommsemiringnormm_lam_2_boxed_2(x_40.clone(), x_47.clone()));
        let x_50 = obj(p_l_lean_meta_sym_arith_getkind_boxed_0());
        let x_51 = obj(p_l_readert_bind_boxed_7(boxed(0), boxed(0), x_39.clone(), boxed(0), boxed(0), x_50.clone(), x_48.clone()));
        ctor(0, [x_51.clone(), x_49.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Sym.Arith.instMonadGetVarNormM", module = "Lean.Meta.Sym.Arith.Norm")] pub c_l_lean_meta_sym_arith_instmonadgetvarnormm "Lean.Meta.Sym.Arith.instMonadGetVarNormM" = {
        let v1119_x_1 = G_L_LEAN_INSTINHABITEDEXPR.get().clone();
        obj(p_l_lean_meta_sym_arith_instmonadgetvarnormm_lam_0_boxed_1(v1119_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Sym.Arith.instMonadMkVarNormM", module = "Lean.Meta.Sym.Arith.Norm")] pub c_l_lean_meta_sym_arith_instmonadmkvarnormm "Lean.Meta.Sym.Arith.instMonadMkVarNormM" = {
        let v1122_x_1 = obj(p_l_lean_meta_sym_insthashableexprptr_lam_0_boxed_0());
        let v1122_x_2 = obj(p_l_lean_meta_sym_instbeqexprptr_lam_0_boxed_0());
        obj(p_l_lean_meta_sym_arith_instmonadmkvarnormm_lam_0_boxed_2(v1122_x_2.clone(), v1122_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Sym.Arith.instMonadRingNormM", module = "Lean.Meta.Sym.Arith.Norm")] pub c_l_lean_meta_sym_arith_instmonadringnormm "Lean.Meta.Sym.Arith.instMonadRingNormM" = {
        let x_1 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_1();
        let x_2 = x_1.ctor().expect("a constructor object").field(0).clone();
        let x_3 = x_2.ctor().expect("a constructor object").field(0).clone();
        let x_4 = x_2.ctor().expect("a constructor object").field(2).clone();
        let x_5 = x_2.ctor().expect("a constructor object").field(3).clone();
        let x_6 = x_2.ctor().expect("a constructor object").field(4).clone();
        let x_7 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_2();
        let x_8 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_3();
        let x_9 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_3.clone()));
        let x_10 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_3.clone()));
        let x_11 = ctor(0, [x_9.clone(), x_10.clone()], 0).finish();
        let x_12 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_6.clone()));
        let x_13 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_5.clone()));
        let x_14 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_4.clone()));
        let x_15 = ctor(0, [x_11.clone(), x_7.clone(), x_14.clone(), x_13.clone(), x_12.clone()], 0).finish();
        let x_16 = ctor(0, [x_15.clone(), x_8.clone()], 0).finish();
        let x_17 = f_l_statereft_x27_instmonad_redarg(x_16.clone());
        let x_18 = x_17.ctor().expect("a constructor object").field(0).clone();
        let _x_19 = boxed(0);
        let x_21 = x_18.ctor().expect("a constructor object").field(0).clone();
        let x_22 = x_18.ctor().expect("a constructor object").field(2).clone();
        let x_23 = x_18.ctor().expect("a constructor object").field(3).clone();
        let x_24 = x_18.ctor().expect("a constructor object").field(4).clone();
        let _x_25 = boxed(0);
        let x_27 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_4();
        let x_28 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_5();
        let x_29 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_21.clone()));
        let x_30 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_21.clone()));
        let x_31 = ctor(0, [x_29.clone(), x_30.clone()], 0).finish();
        let x_32 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_24.clone()));
        let x_33 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_23.clone()));
        let x_34 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_22.clone()));
        let x_55 = ctor(0, [x_31.clone(), x_27.clone(), x_34.clone(), x_33.clone(), x_32.clone()], 0).finish();
        let x_35 = x_55.clone();
        let x_54 = ctor(0, [x_35.clone(), x_28.clone()], 0).finish();
        let x_36 = x_54.clone();
        let x_37 = f_l_statereft_x27_instmonad_redarg(x_36.clone());
        let x_38 = f_l_readert_instmonad_redarg(x_37.clone());
        let x_39 = f_l_statereft_x27_instmonad_redarg(x_38.clone());
        let x_40 = f_l_readert_instmonad_redarg(x_39.clone());
        let x_41 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_25();
        let x_42 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_33();
        let x_43 = x_42.ctor().expect("a constructor object").field(0).clone();
        let x_44 = G_L_LEAN_META_SYM_ARITH_INSTINHABITEDCOMMRING_DEFAULT.get().clone();
        let x_45 = G_L_LEAN_META_SYM_ARITH_INSTINHABITEDRING_DEFAULT.get().clone();
        let x_46 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_37();
        let x_47 = f_l_lean_instadderrormessagecontextofaddmessagecontextofmonad_redarg(x_46.clone(), x_40.clone());
        let x_48 = ctor(0, [x_41.clone(), x_43.clone(), x_47.clone()], 0).finish();
        let x_49 = obj(p_l_lean_meta_sym_arith_instmonadringnormm_lam_0_boxed_4(x_44.clone(), x_45.clone(), x_40.clone(), x_48.clone()));
        let x_50 = obj(p_l_lean_meta_sym_arith_instmonadringnormm_lam_3_boxed_2(x_40.clone(), x_48.clone()));
        let x_51 = obj(p_l_lean_meta_sym_arith_getkind_boxed_0());
        let x_52 = obj(p_l_readert_bind_boxed_7(boxed(0), boxed(0), x_39.clone(), boxed(0), boxed(0), x_51.clone(), x_49.clone()));
        ctor(0, [x_52.clone(), x_50.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Sym.Arith.instMonadSemiringNormM", module = "Lean.Meta.Sym.Arith.Norm")] pub c_l_lean_meta_sym_arith_instmonadsemiringnormm "Lean.Meta.Sym.Arith.instMonadSemiringNormM" = {
        let x_1 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_1();
        let x_2 = x_1.ctor().expect("a constructor object").field(0).clone();
        let x_3 = x_2.ctor().expect("a constructor object").field(0).clone();
        let x_4 = x_2.ctor().expect("a constructor object").field(2).clone();
        let x_5 = x_2.ctor().expect("a constructor object").field(3).clone();
        let x_6 = x_2.ctor().expect("a constructor object").field(4).clone();
        let x_7 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_2();
        let x_8 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_3();
        let x_9 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_3.clone()));
        let x_10 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_3.clone()));
        let x_11 = ctor(0, [x_9.clone(), x_10.clone()], 0).finish();
        let x_12 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_6.clone()));
        let x_13 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_5.clone()));
        let x_14 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_4.clone()));
        let x_15 = ctor(0, [x_11.clone(), x_7.clone(), x_14.clone(), x_13.clone(), x_12.clone()], 0).finish();
        let x_16 = ctor(0, [x_15.clone(), x_8.clone()], 0).finish();
        let x_17 = f_l_statereft_x27_instmonad_redarg(x_16.clone());
        let x_18 = x_17.ctor().expect("a constructor object").field(0).clone();
        let _x_19 = boxed(0);
        let x_21 = x_18.ctor().expect("a constructor object").field(0).clone();
        let x_22 = x_18.ctor().expect("a constructor object").field(2).clone();
        let x_23 = x_18.ctor().expect("a constructor object").field(3).clone();
        let x_24 = x_18.ctor().expect("a constructor object").field(4).clone();
        let _x_25 = boxed(0);
        let x_27 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_4();
        let x_28 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_5();
        let x_29 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_21.clone()));
        let x_30 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_21.clone()));
        let x_31 = ctor(0, [x_29.clone(), x_30.clone()], 0).finish();
        let x_32 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_24.clone()));
        let x_33 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_23.clone()));
        let x_34 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_22.clone()));
        let x_55 = ctor(0, [x_31.clone(), x_27.clone(), x_34.clone(), x_33.clone(), x_32.clone()], 0).finish();
        let x_35 = x_55.clone();
        let x_54 = ctor(0, [x_35.clone(), x_28.clone()], 0).finish();
        let x_36 = x_54.clone();
        let x_37 = f_l_statereft_x27_instmonad_redarg(x_36.clone());
        let x_38 = f_l_readert_instmonad_redarg(x_37.clone());
        let x_39 = f_l_statereft_x27_instmonad_redarg(x_38.clone());
        let x_40 = f_l_readert_instmonad_redarg(x_39.clone());
        let x_41 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_25();
        let x_42 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_33();
        let x_43 = x_42.ctor().expect("a constructor object").field(0).clone();
        let x_44 = G_L_LEAN_META_SYM_ARITH_INSTINHABITEDCOMMSEMIRING_DEFAULT.get().clone();
        let x_45 = G_L_LEAN_META_SYM_ARITH_INSTINHABITEDSEMIRING_DEFAULT.get().clone();
        let x_46 = c_l_lean_meta_sym_arith_instmonadcommringnormm_closed_37();
        let x_47 = f_l_lean_instadderrormessagecontextofaddmessagecontextofmonad_redarg(x_46.clone(), x_40.clone());
        let x_48 = ctor(0, [x_41.clone(), x_43.clone(), x_47.clone()], 0).finish();
        let x_49 = obj(p_l_lean_meta_sym_arith_instmonadsemiringnormm_lam_0_boxed_4(x_44.clone(), x_45.clone(), x_40.clone(), x_48.clone()));
        let x_50 = obj(p_l_lean_meta_sym_arith_instmonadsemiringnormm_lam_3_boxed_2(x_40.clone(), x_48.clone()));
        let x_51 = obj(p_l_lean_meta_sym_arith_getkind_boxed_0());
        let x_52 = obj(p_l_readert_bind_boxed_7(boxed(0), boxed(0), x_39.clone(), boxed(0), boxed(0), x_51.clone(), x_49.clone()));
        ctor(0, [x_52.clone(), x_50.clone()], 0).finish()
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "norm/derived.rs"]
pub mod derived;
