//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Arith/Functions.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): the canonical operator functions of a ring or
//! semiring (`getAddFn`, `getMulFn`, …), cached in its record.
//!
//! Generic, as Lean's are, over the monad's `MonadCanon`/`MonadRing`/`MonadSemiring` instances
//! ([`crate::arith::monad::ArithM`]): the normalizer calls them at `NormM`, grind's ring solver at
//! its own monads. Safe code over lean-types handles, calling compiled Lean through lean-calls.

use crate::arith::monad::ArithM;
use crate::name;
use lean_types::Option as LOption;
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::prelude::*;
use slean_meta::basic::MetaOps;

type Res<T> = Result<T, Exception>;

name! {
    INST_HSMUL = "instHSMul",
    HSMUL = "HSMul",
    HSMUL_HSMUL = "HSMul.hSMul",
    HPOW = "HPow",
    HPOW_HPOW = "HPow.hPow",
    NAT = "Nat",
    INT = "Int",
    NPOW = "Lean.Grind.Semiring.npow",
    NAT_CAST = "NatCast",
    NAT_CAST_NAT_CAST = "NatCast.natCast",
    SEMIRING_NAT_CAST = "Lean.Grind.Semiring.natCast",
    INT_CAST = "IntCast",
    INT_CAST_INT_CAST = "IntCast.intCast",
    INT_CAST_DECL = "Int.cast",
    RING_INT_CAST = "Lean.Grind.Ring.intCast",
    NSMUL = "Lean.Grind.Semiring.nsmul",
    ZSMUL = "Lean.Grind.Ring.zsmul",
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
    INST_HDIV = "instHDiv",
    TO_DIV = "Lean.Grind.Field.toDiv",
    HDIV = "HDiv",
    HDIV_HDIV = "HDiv.hDiv",
    TO_Q = "Lean.Grind.Ring.OfSemiring.toQ",
    ADD = "Add",
    ADD_RIGHT_CANCEL = "Lean.Grind.AddRightCancel",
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

/// `checkInst declName inst inst'` (private): an error unless the instances agree at
/// reducible-and-instances transparency.
fn check_inst<'a, A: ArithM<'a>>(
    d: &mut A,
    decl_name: &Name,
    inst: &Expr,
    inst2: &Expr,
) -> Res<()> {
    let m = d.meta();
    let ok = m.with_transparency(
        lean_types::init::meta_types::TransparencyMode::Instances,
        |m| slean_meta::imports::is_expr_def_eq(m, inst.clone(), inst2.clone()),
    )?;
    if !ok {
        use slean_core::rt::message::indent_expr;
        let msg = slean_core::m!(
            "error while initializing arithmetic operators:\ninstance for `",
            decl_name.clone(),
            "` ",
            indent_expr(inst),
            "\nis not definitionally equal to the expected one ",
            indent_expr(inst2),
            "\nwhen only reducible definitions and instances are reduced"
        );
        return slean_meta::imports::throw_error_meta(d.meta(), msg);
    }
    Ok(())
}

/// `MonadCanon.synthInstance type`: the instance, or an error.
fn synth_instance<'a, A: ArithM<'a>>(d: &mut A, ty: Expr) -> Res<Expr> {
    match d.synth_instance_q(ty.clone())? {
        Some(i) => Ok(i),
        None => {
            let msg = slean_core::m!(
                "failed to find instance",
                slean_core::rt::message::indent_expr(&ty)
            );
            slean_meta::imports::throw_error_meta(d.meta(), msg)
        }
    }
}

fn mk_unary_fn<'a, A: ArithM<'a>>(
    d: &mut A,
    ty: &Expr,
    u: &Level,
    inst_decl: &Name,
    decl: &Name,
    expected: &Expr,
) -> Res<Expr> {
    let inst = synth_instance(d, app(cl(inst_decl, &[u]), &[ty]))?;
    check_inst(d, decl, &inst, expected)?;
    d.canon_expr(app(cl(decl, &[u]), &[ty, &inst]))
}

fn mk_bin_homo_fn<'a, A: ArithM<'a>>(
    d: &mut A,
    ty: &Expr,
    u: &Level,
    inst_decl: &Name,
    decl: &Name,
    expected: &Expr,
) -> Res<Expr> {
    let inst = synth_instance(d, app(cl(inst_decl, &[u, u, u]), &[ty, ty, ty]))?;
    check_inst(d, decl, &inst, expected)?;
    d.canon_expr(app(cl(decl, &[u, u, u]), &[ty, ty, ty, &inst]))
}

fn mk_pow_fn<'a, A: ArithM<'a>>(
    d: &mut A,
    u: &Level,
    ty: &Expr,
    semiring_inst: &Expr,
) -> Res<Expr> {
    let z = Level::zero();
    let inst = synth_instance(d, app(cl(HPOW.get(), &[u, &z, u]), &[ty, &nat_ty(), ty]))?;
    let inst2 = app(cl(NPOW.get(), &[u]), &[ty, semiring_inst]);
    check_inst(d, HPOW_HPOW.get(), &inst, &inst2)?;
    d.canon_expr(app(
        cl(HPOW_HPOW.get(), &[u, &z, u]),
        &[ty, &nat_ty(), ty, &inst],
    ))
}

fn mk_nat_cast_fn<'a, A: ArithM<'a>>(
    d: &mut A,
    u: &Level,
    ty: &Expr,
    semiring_inst: &Expr,
) -> Res<Expr> {
    let inst2 = app(cl(SEMIRING_NAT_CAST.get(), &[u]), &[ty, semiring_inst]);
    let inst = match d.synth_instance_q(app(cl(NAT_CAST.get(), &[u]), &[ty]))? {
        None => inst2,
        Some(i) => {
            check_inst(d, NAT_CAST_NAT_CAST.get(), &i, &inst2)?;
            i
        }
    };
    d.canon_expr(app(cl(NAT_CAST_NAT_CAST.get(), &[u]), &[ty, &inst]))
}

fn mk_smul_fn<'a, A: ArithM<'a>>(
    d: &mut A,
    u: &Level,
    ty: &Expr,
    scalar: &Expr,
    expected_smul: &Expr,
) -> Res<Expr> {
    let z = Level::zero();
    let inst2 = app(cl(INST_HSMUL.get(), &[&z, u]), &[scalar, ty, expected_smul]);
    let inst = match d.synth_instance_q(app(cl(HSMUL.get(), &[&z, u, u]), &[scalar, ty, ty]))? {
        None => inst2,
        Some(i) => {
            check_inst(d, HSMUL_HSMUL.get(), &i, &inst2)?;
            i
        }
    };
    d.canon_expr(app(
        cl(HSMUL_HSMUL.get(), &[&z, u, u]),
        &[scalar, ty, ty, &inst],
    ))
}

/// A cached ring function: the cached value, or `mk`'s, stored with `set`.
macro_rules! ring_fn {
    (fn $name:ident, $field:ident, $with:ident, |$d:ident, $r:ident| $mk:expr) => {
        #[doc = concat!("`", stringify!($name), "` over the monad's `MonadRing`.")]
        pub fn $name<'a, A: ArithM<'a>>($d: &mut A) -> Res<Expr> {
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
    fn get_nat_smul_fn,
    nat_s_mul_fn_q,
    with_nat_s_mul_fn_q,
    |d, r| {
        let e = app(cl(NSMUL.get(), &[r.u()]), &[r.r#type(), r.semiring_inst()]);
        mk_smul_fn(d, r.u(), r.r#type(), &nat_ty(), &e)?
    }
);
ring_fn!(
    fn get_int_smul_fn,
    int_s_mul_fn_q,
    with_int_s_mul_fn_q,
    |d, r| {
        let e = app(cl(ZSMUL.get(), &[r.u()]), &[r.r#type(), r.ring_inst()]);
        mk_smul_fn(d, r.u(), r.r#type(), &cl(INT.get(), &[]), &e)?
    }
);
ring_fn!(fn get_add_fn, add_fn_q, with_add_fn_q, |d, r| {
    let ex = app(
        cl(INST_HADD.get(), &[r.u()]),
        &[
            r.r#type(),
            &app(cl(TO_ADD.get(), &[r.u()]), &[r.r#type(), r.semiring_inst()]),
        ],
    );
    mk_bin_homo_fn(d, r.r#type(), r.u(), HADD.get(), HADD_HADD.get(), &ex)?
});
ring_fn!(fn get_mul_fn, mul_fn_q, with_mul_fn_q, |d, r| {
    let ex = app(
        cl(INST_HMUL.get(), &[r.u()]),
        &[
            r.r#type(),
            &app(cl(TO_MUL.get(), &[r.u()]), &[r.r#type(), r.semiring_inst()]),
        ],
    );
    mk_bin_homo_fn(d, r.r#type(), r.u(), HMUL.get(), HMUL_HMUL.get(), &ex)?
});
ring_fn!(fn get_sub_fn, sub_fn_q, with_sub_fn_q, |d, r| {
    let ex = app(
        cl(INST_HSUB.get(), &[r.u()]),
        &[
            r.r#type(),
            &app(cl(TO_SUB.get(), &[r.u()]), &[r.r#type(), r.ring_inst()]),
        ],
    );
    mk_bin_homo_fn(d, r.r#type(), r.u(), HSUB.get(), HSUB_HSUB.get(), &ex)?
});
ring_fn!(fn get_neg_fn, neg_fn_q, with_neg_fn_q, |d, r| {
    let ex = app(cl(TO_NEG.get(), &[r.u()]), &[r.r#type(), r.ring_inst()]);
    mk_unary_fn(d, r.r#type(), r.u(), NEG.get(), NEG_NEG.get(), &ex)?
});
ring_fn!(fn get_pow_fn, pow_fn_q, with_pow_fn_q, |d, r| mk_pow_fn(
    d,
    r.u(),
    r.r#type(),
    r.semiring_inst()
)?);
ring_fn!(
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
                check_inst(d, INT_CAST_DECL.get(), &i, &inst2)?;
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
    fn get_nat_cast_fn,
    nat_cast_fn_q,
    with_nat_cast_fn_q,
    |d, r| mk_nat_cast_fn(d, r.u(), r.r#type(), r.semiring_inst())?
);

/// The field instance of the commutative ring, or the "not a field" error.
fn field_inst<'a, A: ArithM<'a>>(
    d: &mut A,
    ring: &lean_types::lean::meta::sym::arith::types::CommRing,
) -> Res<Expr> {
    match ring.field_inst_q().get() {
        Some(i) => Ok(i.clone()),
        None => {
            let msg = slean_core::m!(
                "internal error: type is not a field",
                slean_core::rt::message::indent_expr(ring.to_ring().r#type())
            );
            slean_meta::imports::throw_error_meta(d.meta(), msg)
        }
    }
}

/// `getInvFn` over the monad's classes.
pub fn get_inv_fn<'a, A: ArithM<'a>>(d: &mut A) -> Res<Expr> {
    let ring = d.get_comm_ring()?;
    let fi = field_inst(d, &ring)?;
    if let Some(f) = ring.inv_fn_q().get() {
        return Ok(f.clone());
    }
    let r = ring.to_ring();
    let ex = app(cl(TO_INV.get(), &[r.u()]), &[r.r#type(), &fi]);
    let f = mk_unary_fn(d, r.r#type(), r.u(), INV.get(), INV_INV.get(), &ex)?;
    let f2 = f.clone();
    d.modify_comm_ring(move |s| s.with_inv_fn_q(LOption::some(f2)))?;
    Ok(f)
}

/// `getDivFn` over the monad's classes.
pub fn get_div_fn<'a, A: ArithM<'a>>(d: &mut A) -> Res<Expr> {
    let ring = d.get_comm_ring()?;
    let fi = field_inst(d, &ring)?;
    if let Some(f) = ring.div_fn_q().get() {
        return Ok(f.clone());
    }
    let r = ring.to_ring();
    let ex = app(
        cl(INST_HDIV.get(), &[r.u()]),
        &[
            r.r#type(),
            &app(cl(TO_DIV.get(), &[r.u()]), &[r.r#type(), &fi]),
        ],
    );
    let f = mk_bin_homo_fn(d, r.r#type(), r.u(), HDIV.get(), HDIV_HDIV.get(), &ex)?;
    let f2 = f.clone();
    d.modify_comm_ring(move |s| s.with_div_fn_q(LOption::some(f2)))?;
    Ok(f)
}

/// A cached semiring function (the primed getters).
macro_rules! semiring_fn {
    (fn $name:ident, $field:ident, $with:ident, |$d:ident, $r:ident| $mk:expr) => {
        #[doc = concat!("`", stringify!($name), "` (primed) over the monad's `MonadSemiring`.")]
        pub fn $name<'a, A: ArithM<'a>>($d: &mut A) -> Res<Expr> {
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
    fn get_nat_smul_fn_p,
    nat_s_mul_fn_q,
    with_nat_s_mul_fn_q,
    |d, r| {
        let e = app(cl(NSMUL.get(), &[r.u()]), &[r.r#type(), r.semiring_inst()]);
        mk_smul_fn(d, r.u(), r.r#type(), &nat_ty(), &e)?
    }
);
semiring_fn!(fn get_add_fn_p, add_fn_q, with_add_fn_q, |d, r| {
    let ex = app(
        cl(INST_HADD.get(), &[r.u()]),
        &[
            r.r#type(),
            &app(cl(TO_ADD.get(), &[r.u()]), &[r.r#type(), r.semiring_inst()]),
        ],
    );
    mk_bin_homo_fn(d, r.r#type(), r.u(), HADD.get(), HADD_HADD.get(), &ex)?
});
semiring_fn!(fn get_mul_fn_p, mul_fn_q, with_mul_fn_q, |d, r| {
    let ex = app(
        cl(INST_HMUL.get(), &[r.u()]),
        &[
            r.r#type(),
            &app(cl(TO_MUL.get(), &[r.u()]), &[r.r#type(), r.semiring_inst()]),
        ],
    );
    mk_bin_homo_fn(d, r.r#type(), r.u(), HMUL.get(), HMUL_HMUL.get(), &ex)?
});
semiring_fn!(fn get_pow_fn_p, pow_fn_q, with_pow_fn_q, |d, r| mk_pow_fn(
    d,
    r.u(),
    r.r#type(),
    r.semiring_inst()
)?);
semiring_fn!(
    fn get_nat_cast_fn_p,
    nat_cast_fn_q,
    with_nat_cast_fn_q,
    |d, r| mk_nat_cast_fn(d, r.u(), r.r#type(), r.semiring_inst())?
);

/// `getToQFn` over the monad's classes.
pub fn get_to_q_fn<'a, A: ArithM<'a>>(d: &mut A) -> Res<Expr> {
    let s = d.get_comm_semiring()?;
    if let Some(f) = s.to_q_fn_q().get() {
        return Ok(f.clone());
    }
    let sr = s.to_semiring();
    let f = d.canon_expr(app(
        cl(TO_Q.get(), &[sr.u()]),
        &[sr.r#type(), sr.semiring_inst()],
    ))?;
    let f2 = f.clone();
    d.modify_comm_semiring(move |s| s.with_to_q_fn_q(LOption::some(f2)))?;
    Ok(f)
}

/// `getAddRightCancelInst?` over the monad's classes.
pub fn get_add_right_cancel_inst_q<'a, A: ArithM<'a>>(d: &mut A) -> Res<Option<Expr>> {
    let s = d.get_comm_semiring()?;
    if let Some(r) = s.add_right_cancel_inst_q().get() {
        return Ok(r.get().cloned());
    }
    let sr = s.to_semiring();
    let r = match d.synth_instance_q(app(cl(ADD.get(), &[sr.u()]), &[sr.r#type()]))? {
        None => None,
        Some(add_inst) => d.synth_instance_q(app(
            cl(ADD_RIGHT_CANCEL.get(), &[sr.u()]),
            &[sr.r#type(), &add_inst],
        ))?,
    };
    let v = LOption::from_option(r.clone());
    d.modify_comm_semiring(move |s| s.with_add_right_cancel_inst_q(LOption::some(v)))?;
    Ok(r)
}
