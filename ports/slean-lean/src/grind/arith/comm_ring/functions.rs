//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/Functions.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the canonical operator functions of the
//! current ring (`getAddFn`, `getMulFn`, …, `getOne`, `getInvFn`), cached in its record, and the
//! instance checks behind them. `SemiringM.lean`'s primed getters (`getAddFn'`, …), generic over
//! `MonadSemiring`, are here too.
//!
//! Generic, as Lean's are, over the monad's instances ([`RingOps`]). Safe code over lean-types
//! handles.

use super::arith_insts::{RingOps, goal_of};
use crate::grind::handles::Res;
use crate::meta::basic::MetaOps;
use crate::name;
use lean_obj::Nat;
use lean_types::Option as LOption;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{
    CommRingApi as _, RingApi as _, SemiringApi as _,
};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

name! {
    HPOW = "HPow",
    HPOW_HPOW = "HPow.hPow",
    NAT = "Nat",
    NPOW = "Lean.Grind.Semiring.npow",
    NAT_CAST = "NatCast",
    NAT_CAST_NAT_CAST = "NatCast.natCast",
    SEMIRING_NAT_CAST = "Lean.Grind.Semiring.natCast",
    INT_CAST = "IntCast",
    INT_CAST_INT_CAST = "IntCast.intCast",
    INT_CAST_DECL = "Int.cast",
    RING_INT_CAST = "Lean.Grind.Ring.intCast",
    INST_HADD = "instHAdd",
    TO_ADD = "Lean.Grind.Semiring.toAdd",
    HADD = "HAdd",
    HADD_HADD = "HAdd.hAdd",
    INST_HMUL = "instHMul",
    TO_MUL = "Lean.Grind.Semiring.toMul",
    HMUL = "HMul",
    HMUL_HMUL = "HMul.hMul",
    INST_HSUB = "instHSub",
    TO_SUB = "Lean.Grind.Ring.toSub",
    HSUB = "HSub",
    HSUB_HSUB = "HSub.hSub",
    TO_NEG = "Lean.Grind.Ring.toNeg",
    NEG = "Neg",
    NEG_NEG = "Neg.neg",
    TO_INV = "Lean.Grind.Field.toInv",
    INV = "Inv",
    INV_INV = "Inv.inv",
    SEMIRING_OF_NAT = "Lean.Grind.Semiring.ofNat",
    OF_NAT_OF_NAT = "OfNat.ofNat",
}

pub(crate) fn cl(n: &Name, us: &[&Level]) -> Expr {
    let l = us.iter().rev().fold(lean_types::List::nil(), |l, u| {
        lean_types::List::cons((*u).clone(), l)
    });
    Expr::r#const(n.clone(), l)
}

pub(crate) fn app(f: Expr, args: &[&Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, (*a).clone()))
}

fn nat_ty() -> Expr {
    cl(NAT.get(), &[])
}

/// `checkInst declName inst inst'`: an error unless the instances are definitionally equal when
/// only reducible definitions and instances are unfolded (`isDefEqI`).
pub fn check_inst(m: &mut MetaM<'_>, decl_name: &Name, inst: &Expr, inst2: &Expr) -> Res<()> {
    let ok = m.with_transparency(
        lean_types::init::meta_types::TransparencyMode::Instances,
        |m| crate::meta::imports::is_expr_def_eq(m, inst.clone(), inst2.clone()),
    )?;
    if !ok {
        use crate::core::rt::message::indent_expr;
        let msg = crate::m!(
            "error while initializing `grind ring` operators:\ninstance for `",
            decl_name.clone(),
            "` ",
            indent_expr(inst),
            "\nis not definitionally equal to the expected one ",
            indent_expr(inst2),
            "\nwhen only reducible definitions and instances are reduced"
        );
        return crate::meta::imports::throw_error_meta(m, msg);
    }
    Ok(())
}

/// `checkInst`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.checkInst", boxed)]
pub fn entry_check_inst(m: &mut MetaM<'_>, decl_name: Name, inst: Expr, inst2: Expr) -> Res<()> {
    check_inst(m, &decl_name, &inst, &inst2)
}

/// `MonadCanon.synthInstance type`: the instance, or an error.
pub(crate) fn synth_instance<'a, A: RingOps<'a>>(d: &mut A, ty: Expr) -> Res<Expr> {
    match d.synth_instance_q(ty.clone())? {
        Some(i) => Ok(i),
        None => {
            let msg = crate::m!(
                "failed to find instance",
                crate::core::rt::message::indent_expr(&ty)
            );
            crate::meta::imports::throw_error_meta(d.meta(), msg)
        }
    }
}

/// `mkUnaryFn type u instDeclName declName expectedInst`.
pub fn mk_unary_fn<'a, A: RingOps<'a>>(
    d: &mut A,
    ty: &Expr,
    u: &Level,
    inst_decl: &Name,
    decl: &Name,
    expected: &Expr,
) -> Res<Expr> {
    let inst = synth_instance(d, app(cl(inst_decl, &[u]), &[ty]))?;
    check_inst(d.meta(), decl, &inst, expected)?;
    d.canon_expr(app(cl(decl, &[u]), &[ty, &inst]))
}

/// `mkBinHomoFn type u instDeclName declName expectedInst`.
pub fn mk_bin_homo_fn<'a, A: RingOps<'a>>(
    d: &mut A,
    ty: &Expr,
    u: &Level,
    inst_decl: &Name,
    decl: &Name,
    expected: &Expr,
) -> Res<Expr> {
    let inst = synth_instance(d, app(cl(inst_decl, &[u, u, u]), &[ty, ty, ty]))?;
    check_inst(d.meta(), decl, &inst, expected)?;
    d.canon_expr(app(cl(decl, &[u, u, u]), &[ty, ty, ty, &inst]))
}

/// `mkPowFn u type semiringInst`.
pub fn mk_pow_fn<'a, A: RingOps<'a>>(
    d: &mut A,
    u: &Level,
    ty: &Expr,
    semiring_inst: &Expr,
) -> Res<Expr> {
    let z = Level::zero();
    let inst = synth_instance(d, app(cl(HPOW.get(), &[u, &z, u]), &[ty, &nat_ty(), ty]))?;
    let inst2 = app(cl(NPOW.get(), &[u]), &[ty, semiring_inst]);
    check_inst(d.meta(), HPOW_HPOW.get(), &inst, &inst2)?;
    d.canon_expr(app(
        cl(HPOW_HPOW.get(), &[u, &z, u]),
        &[ty, &nat_ty(), ty, &inst],
    ))
}

/// `mkNatCastFn u type semiringInst`: the synthesized `NatCast` instance when there is one (it
/// must agree with the semiring's), else the semiring's `natCast`.
pub fn mk_nat_cast_fn<'a, A: RingOps<'a>>(
    d: &mut A,
    u: &Level,
    ty: &Expr,
    semiring_inst: &Expr,
) -> Res<Expr> {
    let inst2 = app(cl(SEMIRING_NAT_CAST.get(), &[u]), &[ty, semiring_inst]);
    let inst = match d.synth_instance_q(app(cl(NAT_CAST.get(), &[u]), &[ty]))? {
        None => inst2,
        Some(i) => {
            check_inst(d.meta(), NAT_CAST_NAT_CAST.get(), &i, &inst2)?;
            i
        }
    };
    d.canon_expr(app(cl(NAT_CAST_NAT_CAST.get(), &[u]), &[ty, &inst]))
}

/// A cached ring function: the cached value, or `mk`'s, stored in the ring's record.
macro_rules! ring_fn {
    ($(#[$doc:meta])* fn $name:ident, $field:ident, $with:ident, |$d:ident, $r:ident| $mk:expr) => {
        $(#[$doc])*
        pub fn $name<'a, A: RingOps<'a>>($d: &mut A) -> Res<Expr> {
            let $r = $d.get_ring()?;
            if let Some(f) = $r.$field().get() {
                return Ok(f.clone());
            }
            let f: Expr = $mk;
            let f2 = f.clone();
            $d.modify_ring(move |s| s.$with(LOption::some(f2)))?;
            Ok(f)
        }
    };
}

ring_fn!(
    /// `getAddFn`.
    fn get_add_fn, add_fn_q, with_add_fn_q, |d, r| {
    let ex = app(
        cl(INST_HADD.get(), &[r.u()]),
        &[
            r.r#type(),
            &app(cl(TO_ADD.get(), &[r.u()]), &[r.r#type(), r.semiring_inst()]),
        ],
    );
    mk_bin_homo_fn(d, r.r#type(), r.u(), HADD.get(), HADD_HADD.get(), &ex)?
});
ring_fn!(
    /// `getSubFn`.
    fn get_sub_fn, sub_fn_q, with_sub_fn_q, |d, r| {
    let ex = app(
        cl(INST_HSUB.get(), &[r.u()]),
        &[
            r.r#type(),
            &app(cl(TO_SUB.get(), &[r.u()]), &[r.r#type(), r.ring_inst()]),
        ],
    );
    mk_bin_homo_fn(d, r.r#type(), r.u(), HSUB.get(), HSUB_HSUB.get(), &ex)?
});
ring_fn!(
    /// `getMulFn`.
    fn get_mul_fn, mul_fn_q, with_mul_fn_q, |d, r| {
    let ex = app(
        cl(INST_HMUL.get(), &[r.u()]),
        &[
            r.r#type(),
            &app(cl(TO_MUL.get(), &[r.u()]), &[r.r#type(), r.semiring_inst()]),
        ],
    );
    mk_bin_homo_fn(d, r.r#type(), r.u(), HMUL.get(), HMUL_HMUL.get(), &ex)?
});
ring_fn!(
    /// `getNegFn`.
    fn get_neg_fn, neg_fn_q, with_neg_fn_q, |d, r| {
    let ex = app(cl(TO_NEG.get(), &[r.u()]), &[r.r#type(), r.ring_inst()]);
    mk_unary_fn(d, r.r#type(), r.u(), NEG.get(), NEG_NEG.get(), &ex)?
});
ring_fn!(
    /// `getPowFn`.
    fn get_pow_fn, pow_fn_q, with_pow_fn_q, |d, r| mk_pow_fn(
    d,
    r.u(),
    r.r#type(),
    r.semiring_inst()
)?);
ring_fn!(
    /// `getIntCastFn`: the synthesized `IntCast` instance when there is one (it must agree with
    /// the ring's), else the ring's `intCast`.
    fn get_int_cast_fn,
    int_cast_fn_q,
    with_int_cast_fn_q,
    |d, r| {
        let inst2 = app(
            cl(RING_INT_CAST.get(), &[r.u()]),
            &[r.r#type(), r.ring_inst()],
        );
        let inst = match d.synth_instance_q(app(cl(INT_CAST.get(), &[r.u()]), &[r.r#type()]))? {
            None => inst2,
            Some(i) => {
                check_inst(d.meta(), INT_CAST_DECL.get(), &i, &inst2)?;
                i
            }
        };
        d.canon_expr(app(
            cl(INT_CAST_INT_CAST.get(), &[r.u()]),
            &[r.r#type(), &inst],
        ))?
    }
);
ring_fn!(
    /// `getNatCastFn`.
    fn get_nat_cast_fn,
    nat_cast_fn_q,
    with_nat_cast_fn_q,
    |d, r| mk_nat_cast_fn(d, r.u(), r.r#type(), r.semiring_inst())?
);

/// `mkOne u type semiringInst` (private): the canonical `OfNat.ofNat 1`.
fn mk_one<'a, A: RingOps<'a>>(d: &mut A, u: &Level, ty: &Expr, semiring_inst: &Expr) -> Res<Expr> {
    let n = crate::data::vocab::expr::mk_raw_nat_lit(Nat::small(1));
    let of_nat_inst = app(cl(SEMIRING_OF_NAT.get(), &[u]), &[ty, semiring_inst, &n]);
    d.canon_expr(app(cl(OF_NAT_OF_NAT.get(), &[u]), &[ty, &n, &of_nat_inst]))
}

/// `getOne`: the ring's `1`, made, recorded and internalized (generation `0`) on first use.
pub fn get_one<'a, A: RingOps<'a>>(d: &mut A) -> Res<Expr> {
    let ring = d.get_ring()?;
    if let Some(one) = ring.one_q().get() {
        return Ok(one.clone());
    }
    let one = mk_one(d, ring.u(), ring.r#type(), ring.semiring_inst())?;
    let o = one.clone();
    d.modify_ring(move |s| s.with_one_q(LOption::some(o)))?;
    crate::grind::internalize::internalize_impl(
        goal_of(d)?,
        one.clone(),
        Nat::small(0),
        LOption::none(),
    )?;
    Ok(one)
}

/// `getInvFn`: the field's `Inv.inv` (an internal error when the ring is not a field).
pub fn get_inv_fn<'a, A: RingOps<'a>>(d: &mut A) -> Res<Expr> {
    let ring = d.get_comm_ring()?;
    let Some(field_inst) = ring.field_inst_q().get().cloned() else {
        let msg = crate::m!(
            "`grind` internal error, type is not a field",
            crate::core::rt::message::indent_expr(ring.to_ring().r#type())
        );
        return crate::meta::imports::throw_error_meta(d.meta(), msg);
    };
    if let Some(f) = ring.inv_fn_q().get() {
        return Ok(f.clone());
    }
    let r = ring.to_ring();
    let ex = app(cl(TO_INV.get(), &[r.u()]), &[r.r#type(), &field_inst]);
    let f = mk_unary_fn(d, r.r#type(), r.u(), INV.get(), INV_INV.get(), &ex)?;
    let f2 = f.clone();
    d.modify_comm_ring(move |s| s.with_inv_fn_q(LOption::some(f2)))?;
    Ok(f)
}

/// A cached semiring function (`SemiringM.lean`'s primed getters).
macro_rules! semiring_fn {
    ($(#[$doc:meta])* fn $name:ident, $field:ident, $with:ident, |$d:ident, $r:ident| $mk:expr) => {
        $(#[$doc])*
        pub fn $name<'a, A: RingOps<'a>>($d: &mut A) -> Res<Expr> {
            let $r = $d.get_semiring()?;
            if let Some(f) = $r.$field().get() {
                return Ok(f.clone());
            }
            let f: Expr = $mk;
            let f2 = f.clone();
            $d.modify_semiring(move |s| s.$with(LOption::some(f2)))?;
            Ok(f)
        }
    };
}

semiring_fn!(
    /// `getAddFn'`.
    fn get_add_fn_p, add_fn_q, with_add_fn_q, |d, r| {
    let ex = app(
        cl(INST_HADD.get(), &[r.u()]),
        &[
            r.r#type(),
            &app(cl(TO_ADD.get(), &[r.u()]), &[r.r#type(), r.semiring_inst()]),
        ],
    );
    mk_bin_homo_fn(d, r.r#type(), r.u(), HADD.get(), HADD_HADD.get(), &ex)?
});
semiring_fn!(
    /// `getMulFn'`.
    fn get_mul_fn_p, mul_fn_q, with_mul_fn_q, |d, r| {
    let ex = app(
        cl(INST_HMUL.get(), &[r.u()]),
        &[
            r.r#type(),
            &app(cl(TO_MUL.get(), &[r.u()]), &[r.r#type(), r.semiring_inst()]),
        ],
    );
    mk_bin_homo_fn(d, r.r#type(), r.u(), HMUL.get(), HMUL_HMUL.get(), &ex)?
});
semiring_fn!(
    /// `getPowFn'`.
    fn get_pow_fn_p, pow_fn_q, with_pow_fn_q, |d, r| mk_pow_fn(
    d,
    r.u(),
    r.r#type(),
    r.semiring_inst()
)?);
semiring_fn!(
    /// `getNatCastFn'`.
    fn get_nat_cast_fn_p,
    nat_cast_fn_q,
    with_nat_cast_fn_q,
    |d, r| mk_nat_cast_fn(d, r.u(), r.r#type(), r.semiring_inst())?
);
