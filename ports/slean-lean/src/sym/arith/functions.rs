//! Port of Lean v4.37.0's `src/Lean/Meta/Sym/Arith/Functions.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): the canonical operator functions of a ring or
//! semiring (`getAddFn`, `getMulFn`, …), cached in its record, and the instance checks found
//! to hold between closed imported instances (`checkedInstsExt`).
//!
//! Generic, as Lean's are, over the monad's `MonadCanon`/`MonadRing`/`MonadSemiring` instances
//! ([`crate::sym::arith::monad::ArithM`]): the normalizer calls them at `NormM`, grind's ring solver at
//! its own monads. Safe code over lean-types handles.

use crate::meta::basic::MetaOps;
use crate::sym::arith::monad::ArithM;
use lean_types::Option as LOption;
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

names! {
    INST_HSMUL = "instHSMul";
    HSMUL = "HSMul";
    HSMUL_HSMUL = "HSMul.hSMul";
    HPOW = "HPow";
    HPOW_HPOW = "HPow.hPow";
    NAT = "Nat";
    INT = "Int";
    NPOW = "Lean.Grind.Semiring.npow";
    NAT_CAST = "NatCast";
    NAT_CAST_NAT_CAST = "NatCast.natCast";
    SEMIRING_NAT_CAST = "Lean.Grind.Semiring.natCast";
    INT_CAST = "IntCast";
    INT_CAST_INT_CAST = "IntCast.intCast";
    INT_CAST_DECL = "Int.cast";
    RING_INT_CAST = "Lean.Grind.Ring.intCast";
    NSMUL = "Lean.Grind.Semiring.nsmul";
    ZSMUL = "Lean.Grind.Ring.zsmul";
    INST_HADD = "instHAdd";
    TO_ADD = "Lean.Grind.Semiring.toAdd";
    HADD = "HAdd";
    HADD_HADD = "HAdd.hAdd";
    INST_HMUL = "instHMul";
    TO_MUL = "Lean.Grind.Semiring.toMul";
    HMUL = "HMul";
    HMUL_HMUL = "HMul.hMul";
    INST_HSUB = "instHSub";
    TO_SUB = "Lean.Grind.Ring.toSub";
    HSUB = "HSub";
    HSUB_HSUB = "HSub.hSub";
    TO_NEG = "Lean.Grind.Ring.toNeg";
    NEG = "Neg";
    NEG_NEG = "Neg.neg";
    TO_INV = "Lean.Grind.Field.toInv";
    INV = "Inv";
    INV_INV = "Inv.inv";
    INST_HDIV = "instHDiv";
    TO_DIV = "Lean.Grind.Field.toDiv";
    HDIV = "HDiv";
    HDIV_HDIV = "HDiv.hDiv";
    TO_Q = "Lean.Grind.Ring.OfSemiring.toQ";
    ADD = "Add";
    ADD_RIGHT_CANCEL = "Lean.Grind.AddRightCancel";
    ZPOW = "Lean.Grind.Field.zpow";
    CHECKED_INSTS_EXT_NAME = "Lean.Meta.Sym.Arith.checkedInstsExt";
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

/// `builtin_initialize checkedInstsExt : EnvExtension (Option (IO.Ref (PHashSet (Expr × Expr))))
/// ← registerEnvExtension (some <$> IO.mkRef {})`: its `initFn` (`asyncMode := .mainOnly`, the
/// other defaults spelled out). The pairs of instances `checkInst` found definitionally equal,
/// when both are closed and built from imported constants only; the reference is created with the
/// environment of the imports, so every declaration of a file shares it.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.Functions.0.Lean.Meta.Sym.Arith.initFn._@.Lean.Meta.Sym.Arith.Functions.1189967091._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn() -> Result<
    lean_types::lean::environment::EnvExtension<lean_obj::Obj>,
    lean_types::init::system::io_error::Error,
> {
    use lean_obj::Value as _;
    use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    use slean_rt::containers::phash_set::PersistentHashSetExt as _;
    let empty = PersistentHashSet::<lean_types::Prod<Expr, Expr>>::empty();
    crate::env::environment::register_env_extension(
        crate::compiler_ir::shared(init_fn_mk_initial(empty.into_obj()).into_obj()),
        crate::compiler_ir::shared(LOption::<lean_obj::Obj>::none()),
        AsyncMode::main_only(),
        CHECKED_INSTS_EXT_NAME.get().clone(),
        false,
        false,
    )
}

/// `initFn`'s `some <$> IO.mkRef {}`, the empty set passed in.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.Functions.0.Lean.Meta.Sym.Arith.initFn._lam_0._@.Lean.Meta.Sym.Arith.Functions.1189967091._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn init_fn_lam_0(initial: lean_obj::Obj) -> lean_obj::Obj {
    let r = lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(initial);
    lean_obj::closure::est_out(Ok(LOption::some(r.as_obj().clone()).into_obj()))
}

lean_obj::import! {
    pap fn init_fn_mk_initial(initial: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___lam__0_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2____boxed" / 2;
}

/// `checkedInstsExt.getState env`: the reference, `none` outside an environment of imports.
fn checked_insts(
    env: &lean_types::lean::environment::LeanEnvironment,
) -> Option<lean_obj::monad::LeanRef<lean_obj::Obj>> {
    use lean_obj::Value as _;
    use lean_types::init::prelude::{Inhabited, InhabitedApi as _};
    use lean_types::lean::environment::{EnvExtension, EnvExtensionApi as _};
    let ext = EnvExtension::<lean_obj::Obj>::cast_ref(
        crate::lean_globals::lean::meta::sym::arith::functions::CHECKED_INSTS_EXT
            .get()
            .as_obj(),
    );
    let s = crate::env::environment::get_state_unsafe(
        &Inhabited::mk(LOption::<lean_obj::Obj>::none().into_obj()),
        ext,
        env.clone(),
        &ext.async_mode().clone(),
        Name::anonymous(),
        false,
    );
    let r = LOption::<lean_obj::Obj>::from_obj(s).get().cloned()?;
    lean_obj::monad::LeanRef::<lean_obj::Obj>::new(r)
}

/// `isClosedImported env e` (private): `e` has no free variables, metavariables or universe
/// parameters, and every constant in it is imported.
fn is_closed_imported(env: &lean_types::lean::environment::LeanEnvironment, e: &Expr) -> bool {
    use crate::data::vocab::expr::{has_fvar, has_level_param, has_mvar};
    use lean_obj::Value as _;
    use lean_types::lean::expr::ExprView;
    if has_fvar(e) || has_mvar(e) || has_level_param(e) {
        return false;
    }
    let env = env.clone();
    // consumed by the traversal: never stored or shared across threads
    let p = lean_obj::closure::Closure::from_fn_local(1, move |a| {
        let s = Expr::cast_ref(&a[0]);
        let local = matches!(s.view(), ExprView::Const { decl_name, .. }
            if !crate::env::environment::is_imported_const(&env, decl_name));
        lean_obj::Obj::boxed(local as usize)
    });
    slean_leanobj::for_each::find_expr(::lean_obj::retype_ref(p.as_obj()), e)
        .get()
        .is_none()
}

/// `checkInst declName inst inst'` (private, `MetaM`): an error unless the instances agree at
/// reducible-and-instances transparency; a pair of closed imported instances found to agree is
/// recorded in `checkedInstsExt` and not checked again.
pub(crate) fn check_inst_meta(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: &Name,
    inst: &Expr,
    inst2: &Expr,
) -> Res<()> {
    use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
    use slean_rt::containers::phash_set::PersistentHashSetExt as _;
    let env = m.env();
    let cacheable = is_closed_imported(&env, inst) && is_closed_imported(&env, inst2);
    let checked = if cacheable { checked_insts(&env) } else { None };
    let key = || lean_types::Prod::new(inst.clone(), inst2.clone());
    if let Some(r) = &checked
        && PersistentHashSet::<lean_types::Prod<Expr, Expr>>::from_obj(r.get()).contains(&key())
    {
        return Ok(());
    }
    let ok = m.with_transparency(
        lean_types::init::meta_types::TransparencyMode::Instances,
        |m| crate::meta::imports::is_expr_def_eq(m, inst.clone(), inst2.clone()),
    )?;
    if !ok {
        use crate::core::rt::message::indent_expr;
        let msg = crate::m!(
            "error while initializing arithmetic operators:\ninstance for `",
            decl_name.clone(),
            "` ",
            indent_expr(inst),
            "\nis not definitionally equal to the expected one ",
            indent_expr(inst2),
            "\nwhen only reducible definitions and instances are reduced"
        );
        return crate::meta::imports::throw_error_meta(m, msg);
    }
    if let Some(r) = &checked {
        r.modify(|s| {
            PersistentHashSet::<lean_types::Prod<Expr, Expr>>::from_obj(s)
                .insert(key())
                .into_obj()
        });
    }
    Ok(())
}

/// `checkInst declName inst inst'` lifted to the monad.
fn check_inst<'a, A: ArithM<'a>>(
    d: &mut A,
    decl_name: &Name,
    inst: &Expr,
    inst2: &Expr,
) -> Res<()> {
    check_inst_meta(d.meta(), decl_name, inst, inst2)
}

/// `MonadCanon.synthInstance type`: the instance, or an error.
fn synth_instance<'a, A: ArithM<'a>>(d: &mut A, ty: Expr) -> Res<Expr> {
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

/// `getNatSMulFn` over the monad's `MonadRing`.
pub fn get_nat_smul_fn<'a, A: ArithM<'a>>(d: &mut A) -> Res<Expr> {
    let r = d.get_ring()?;

    if let Some(f) = r.nat_s_mul_fn_q().get() {
        return Ok(f.clone());
    }

    let e = app(cl(NSMUL.get(), &[r.u()]), &[r.r#type(), r.semiring_inst()]);
    let f = mk_smul_fn(d, r.u(), r.r#type(), &nat_ty(), &e)?;

    let f2 = f.clone();
    d.modify_ring(move |s| s.with_nat_s_mul_fn_q(LOption::some(f2)))?;

    Ok(f)
}

/// `getIntSMulFn` over the monad's `MonadRing`.
pub fn get_int_smul_fn<'a, A: ArithM<'a>>(d: &mut A) -> Res<Expr> {
    let r = d.get_ring()?;

    if let Some(f) = r.int_s_mul_fn_q().get() {
        return Ok(f.clone());
    }

    let e = app(cl(ZSMUL.get(), &[r.u()]), &[r.r#type(), r.ring_inst()]);
    let f = mk_smul_fn(d, r.u(), r.r#type(), &cl(INT.get(), &[]), &e)?;

    let f2 = f.clone();
    d.modify_ring(move |s| s.with_int_s_mul_fn_q(LOption::some(f2)))?;

    Ok(f)
}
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
            let msg = crate::m!(
                "internal error: type is not a field",
                crate::core::rt::message::indent_expr(ring.to_ring().r#type())
            );
            crate::meta::imports::throw_error_meta(d.meta(), msg)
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

/// `getZPowFn` over the monad's classes: `HPow.hPow` at `type`, `Int` and `type`, its instance
/// checked against `Field.zpow`.
pub fn get_zpow_fn<'a, A: ArithM<'a>>(d: &mut A) -> Res<Expr> {
    let ring = d.get_comm_ring()?;
    let fi = field_inst(d, &ring)?;
    if let Some(f) = ring.zpow_fn_q().get() {
        return Ok(f.clone());
    }
    let r = ring.to_ring();
    let (u, ty) = (r.u(), r.r#type());
    let z = Level::zero();
    let int = cl(INT.get(), &[]);
    let inst = synth_instance(d, app(cl(HPOW.get(), &[u, &z, u]), &[ty, &int, ty]))?;
    let ex = app(cl(ZPOW.get(), &[u]), &[ty, &fi]);
    check_inst(d, HPOW_HPOW.get(), &inst, &ex)?;
    let f = d.canon_expr(app(
        cl(HPOW_HPOW.get(), &[u, &z, u]),
        &[ty, &int, ty, &inst],
    ))?;
    let f2 = f.clone();
    d.modify_comm_ring(move |s| s.with_zpow_fn_q(LOption::some(f2)))?;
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

/// `getNatSMulFn'` over the monad's `MonadSemiring`.
pub fn get_nat_smul_fn_p<'a, A: ArithM<'a>>(d: &mut A) -> Res<Expr> {
    let r = d.get_semiring()?;

    if let Some(f) = r.nat_s_mul_fn_q().get() {
        return Ok(f.clone());
    }

    let e = app(cl(NSMUL.get(), &[r.u()]), &[r.r#type(), r.semiring_inst()]);
    let f = mk_smul_fn(d, r.u(), r.r#type(), &nat_ty(), &e)?;

    let f2 = f.clone();
    d.modify_semiring(move |s| s.with_nat_s_mul_fn_q(LOption::some(f2)))?;

    Ok(f)
}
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

/// The getters as monad-generic entries (spec 002 DEC-4): compiled callers pass the instance
/// dictionaries (`MonadLiftT MetaM m`, `MonadError m` for the getters that can fail, `Monad m`,
/// `MonadCanon m`, then `MonadRing m`, `MonadCommRing m` or `MonadSemiring m`), and each entry
/// builds the `m Expr` action through them, as the compiled code does: binds whose continuations
/// are closures over Lean captures (spec 003 FR13), `MetaM` steps lifted with `monadLift`.
pub mod dict {
    use super::*;
    use lean_obj::closure::Closure;
    use lean_obj::{LArray, Obj, Value};
    use lean_types::init::prelude::Monad;
    use lean_types::lean::message::MessageData;
    use lean_types::lean::meta::sym::arith::monad_canon::MonadCanon;
    use lean_types::lean::meta::sym::arith::monad_ring::{MonadCommRing, MonadRing};
    use lean_types::lean::meta::sym::arith::monad_semiring::MonadSemiring;
    use lean_types::lean::meta::sym::arith::types::{CommRing, Ring, Semiring};
    use lean_types::monad::MetaFamily;

    /// The dictionaries as one Lean capture: `#[monadLift, MonadError (or 0), Monad, MonadCanon,
    /// the structure's class]`.
    #[derive(Clone)]
    pub(crate) struct D(Obj);

    const LIFT: usize = 0;
    const ERR: usize = 1;
    const MONAD: usize = 2;
    const CANON: usize = 3;
    const CLS: usize = 4;
    const GET_VAR: usize = 5;

    /// A continuation: the dictionaries, its captures, the bound value.
    pub(crate) type K = fn(&D, &[Obj], Obj) -> Obj;

    impl D {
        fn new(lift: Obj, err: Obj, monad: Obj, canon: Obj, cls: Obj) -> D {
            D(LArray::from_vec(vec![lift, err, monad, canon, cls, Obj::boxed(0)]).into_obj())
        }
        /// With `MonadGetVar m` (the denotations).
        pub(crate) fn with_get_var(
            lift: Obj,
            err: Obj,
            monad: Obj,
            canon: Obj,
            cls: Obj,
            get_var: Obj,
        ) -> D {
            D(LArray::from_vec(vec![lift, err, monad, canon, cls, get_var]).into_obj())
        }
        /// `getVar x` (a one-field class: its function).
        pub(crate) fn get_var(&self, x: lean_obj::Nat) -> Obj {
            Closure::cast_ref(&self.at(GET_VAR)).apply1(x.into_obj())
        }
        fn at(&self, i: usize) -> Obj {
            LArray::<Obj>::cast_ref(&self.0)
                .iter()
                .nth(i)
                .cloned()
                .expect("a dictionary")
        }
        fn monad(&self) -> Monad<Obj> {
            Monad::from_obj(self.at(MONAD))
        }
        /// `pure a`.
        pub(crate) fn pure(&self, a: Obj) -> Obj {
            let pure = self.monad().to_applicative().to_pure().pure().clone();
            Closure::from_obj(pure).into_apply2(Obj::boxed(0), a)
        }
        /// `x >>= k`, `k` the continuation over `caps`.
        pub(crate) fn bind(
            &self,
            x: Obj,
            caps: Vec<Obj>,
            k: impl Fn(&D, &[Obj], Obj) -> Obj + Send + Sync + 'static,
        ) -> Obj {
            let mut all = vec![self.0.clone()];
            all.extend(caps);
            let kc = Closure::from_fn_with(all, 1, move |c, mut args| {
                let d = D(c[0].clone());
                k(&d, &c[1..], args.pop().expect("one argument"))
            });
            let bind = self.monad().to_bind().bind().clone();
            Closure::from_obj(bind).into_apply4(Obj::boxed(0), Obj::boxed(0), x, kc.into_obj())
        }
        /// `liftM x` for a `MetaM` action.
        fn lift(&self, x: Obj) -> Obj {
            Closure::cast_ref(&self.at(LIFT)).apply2(Obj::boxed(0), x)
        }
        fn canon(&self) -> MonadCanon<Obj> {
            MonadCanon::from_obj(self.at(CANON))
        }
        /// `canonExpr e`.
        fn canon_expr(&self, e: Expr) -> Obj {
            let f = self.canon().canon_expr().clone();
            Closure::from_obj(f).into_apply1(e.into_obj())
        }
        /// `MonadCanon.synthInstance? ty`.
        pub(crate) fn synth_instance_q(&self, ty: Expr) -> Obj {
            let f = self.canon().synth_instance_q().clone();
            Closure::from_obj(f).into_apply1(ty.into_obj())
        }
        /// `throwError msg` through `MonadError m`.
        pub(crate) fn throw_error(&self, msg: MessageData) -> Obj {
            crate::env::exception::throw_error(
                self.monad(),
                lean_types::lean::exception::MonadError::from_obj(self.at(ERR)),
                msg,
            )
        }
        /// The structure's getter (`getRing`, `getCommRing`, `getSemiring`).
        pub(crate) fn get_struct(&self, kind: Kind) -> Obj {
            let cls = self.at(CLS);
            match kind {
                Kind::Ring => MonadRing::<Obj>::cast_ref(&cls).get_ring().clone(),
                Kind::CommRing => MonadCommRing::<Obj>::cast_ref(&cls).get_comm_ring().clone(),
                Kind::Semiring => MonadSemiring::<Obj>::cast_ref(&cls).get_semiring().clone(),
            }
        }
        /// The structure's modifier applied to `f` (`modifyRing f`, …).
        fn modify_struct(&self, kind: Kind, f: Obj) -> Obj {
            let cls = self.at(CLS);
            let m = match kind {
                Kind::Ring => MonadRing::<Obj>::cast_ref(&cls).modify_ring().clone(),
                Kind::CommRing => MonadCommRing::<Obj>::cast_ref(&cls)
                    .modify_comm_ring()
                    .clone(),
                Kind::Semiring => MonadSemiring::<Obj>::cast_ref(&cls)
                    .modify_semiring()
                    .clone(),
            };
            Closure::from_obj(m).into_apply1(f)
        }
    }

    #[derive(Clone, Copy)]
    pub(crate) enum Kind {
        Ring,
        CommRing,
        Semiring,
    }

    impl Kind {
        fn of(n: usize) -> Kind {
            match n {
                0 => Kind::Ring,
                1 => Kind::CommRing,
                _ => Kind::Semiring,
            }
        }
        fn code(self) -> usize {
            match self {
                Kind::Ring => 0,
                Kind::CommRing => 1,
                Kind::Semiring => 2,
            }
        }
    }

    fn small(o: &Obj) -> usize {
        o.unbox().expect("a small number")
    }

    /// `checkInst decl inst inst'` as a `MetaM Unit` action, lifted.
    fn check_inst_m(d: &D, decl: &Name, inst: &Expr, inst2: &Expr) -> Obj {
        let caps = vec![
            decl.clone().into_obj(),
            inst.clone().into_obj(),
            inst2.clone().into_obj(),
        ];
        let x = Closure::from_monadic_fn_with::<MetaFamily>(caps, 0, |m, caps, _| {
            let (decl, inst, inst2) = (
                Name::cast_ref(&caps[0]),
                Expr::cast_ref(&caps[1]),
                Expr::cast_ref(&caps[2]),
            );
            check_inst_meta(m, decl, inst, inst2)
                .map(|()| Obj::boxed(0))
                .map_err(Value::into_obj)
        });
        d.lift(x.into_obj())
    }

    /// `checkInst declName inst inst'` (private): the entry for compiled callers.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Sym.Arith.Functions.0.Lean.Meta.Sym.Arith.checkInst",
        boxed
    )]
    pub fn entry_check_inst(
        m: &mut lean_types::monad::MetaM<'_>,
        decl_name: Name,
        inst: Expr,
        inst2: Expr,
    ) -> Res<()> {
        check_inst_meta(m, &decl_name, &inst, &inst2)
    }

    /// `canonExpr (mkAppN head (args ++ [inst]))`, `c` the head and the arguments.
    fn canon_app(d: &D, c: &[Obj], inst: Obj) -> Obj {
        let head = Expr::cast_ref(&c[0]).clone();
        let args = LArray::<Expr>::cast_ref(&c[1]).iter();
        let e = args.fold(head, |e, a| Expr::app(e, a.clone()));
        d.canon_expr(Expr::app(e, Expr::from_obj(inst)))
    }

    /// `let inst ← MonadCanon.synthInstance ty; checkInst decl inst expected;
    /// canonExpr (mkAppN head (args ++ [inst]))` (`mkUnaryFn`, `mkBinHomoFn`, `mkPowFn`).
    fn req_inst_canon(
        d: &D,
        ty: Expr,
        decl: &Name,
        expected: Expr,
        head: Expr,
        args: Vec<Expr>,
    ) -> Obj {
        // `MonadCanon.synthInstance ty`
        let found = d.bind(
            d.synth_instance_q(ty.clone()),
            vec![ty.into_obj()],
            |d, c, o| {
                if let Some(inst) = lean_types::Option::<Expr>::from_obj(o).get() {
                    return d.pure(inst.clone().into_obj());
                }
                let ty = crate::core::rt::message::indent_expr(Expr::cast_ref(&c[0]));
                d.throw_error(crate::m!("failed to find instance", ty))
            },
        );
        d.bind(
            found,
            vec![
                decl.clone().into_obj(),
                expected.into_obj(),
                head.into_obj(),
                LArray::from_vec(args).into_obj(),
            ],
            |d, c, inst| {
                let checked = check_inst_m(
                    d,
                    Name::cast_ref(&c[0]),
                    Expr::cast_ref(&inst),
                    Expr::cast_ref(&c[1]),
                );
                d.bind(
                    checked,
                    vec![c[2].clone(), c[3].clone(), inst],
                    |d, c, _| canon_app(d, &c[..2], c[2].clone()),
                )
            },
        )
    }

    /// `let inst ← match (← synthInstance? ty) with | none => pure fallback | some inst =>
    /// checkInst decl inst fallback; pure inst`, then what `next` does with `inst` (its captures `rest`): Lean's `do` binds
    /// each of the two `pure`s to it.
    fn opt_inst(d: &D, ty: Expr, decl: &Name, fallback: Expr, rest: Vec<Obj>, next: K) -> Obj {
        let mut caps = vec![decl.clone().into_obj(), fallback.into_obj()];
        caps.extend(rest);
        let asked = d.synth_instance_q(ty);
        d.bind(asked, caps, move |d, c, o| {
            let rest = c[2..].to_vec();
            let Some(inst) = lean_types::Option::<Expr>::from_obj(o).get().cloned() else {
                return d.bind(d.pure(c[1].clone()), rest, next);
            };
            let checked = check_inst_m(d, Name::cast_ref(&c[0]), &inst, Expr::cast_ref(&c[1]));
            let caps = [vec![inst.into_obj()], rest].concat();
            d.bind(checked, caps, move |d, c, _| {
                d.bind(d.pure(c[0].clone()), c[1..].to_vec(), next)
            })
        })
    }

    /// [`opt_inst`], then `canonExpr (mkAppN head (args ++ [inst]))` (`mkNatCastFn`, `mkSMulFn`).
    fn opt_inst_canon(
        d: &D,
        ty: Expr,
        decl: &Name,
        fallback: Expr,
        head: Expr,
        args: Vec<Expr>,
    ) -> Obj {
        let rest = vec![head.into_obj(), LArray::from_vec(args).into_obj()];
        opt_inst(d, ty, decl, fallback, rest, |d, c, inst| {
            canon_app(d, c, inst)
        })
    }

    /// The cached functions a getter reads, builds and stores, by number.
    #[derive(Clone, Copy)]
    pub(crate) enum F {
        NatSMul,
        IntSMul,
        Add,
        Mul,
        Sub,
        Neg,
        Pow,
        IntCast,
        NatCast,
        Inv,
        Div,
        ZPow,
    }

    impl F {
        fn of(n: usize) -> F {
            [
                F::NatSMul,
                F::IntSMul,
                F::Add,
                F::Mul,
                F::Sub,
                F::Neg,
                F::Pow,
                F::IntCast,
                F::NatCast,
                F::Inv,
                F::Div,
                F::ZPow,
            ][n]
        }
        /// A function of a field: the getter first throws when the commutative ring is not one.
        fn of_field(self) -> bool {
            matches!(self, F::Inv | F::Div | F::ZPow)
        }
        fn code(self) -> usize {
            self as usize
        }
    }

    /// The ring part of the structure (`Ring`, `CommRing.toRing`) or the semiring's fields as a
    /// semiring: `(u, type, semiringInst, ringInst?)`.
    fn parts(kind: Kind, s: &Obj) -> (Level, Expr, Expr, Option<Expr>) {
        use lean_types::lean::meta::sym::arith::types::{RingApi as _, SemiringApi as _};
        match kind {
            Kind::Ring => {
                let r = Ring::cast_ref(s);
                (
                    r.u().clone(),
                    r.r#type().clone(),
                    r.semiring_inst().clone(),
                    Some(r.ring_inst().clone()),
                )
            }
            Kind::CommRing => {
                let r = CommRing::cast_ref(s).to_ring().clone();
                (
                    r.u().clone(),
                    r.r#type().clone(),
                    r.semiring_inst().clone(),
                    Some(r.ring_inst().clone()),
                )
            }
            Kind::Semiring => {
                let r = Semiring::cast_ref(s);
                (
                    r.u().clone(),
                    r.r#type().clone(),
                    r.semiring_inst().clone(),
                    None,
                )
            }
        }
    }

    /// The cached value of `f` in the structure.
    fn cached(kind: Kind, f: F, s: &Obj) -> Option<Expr> {
        use lean_types::lean::meta::sym::arith::types::{RingApi as _, SemiringApi as _};
        let o: lean_types::Option<Expr> = match kind {
            Kind::Ring => {
                let r = Ring::cast_ref(s);
                match f {
                    F::NatSMul => r.nat_s_mul_fn_q().clone(),
                    F::IntSMul => r.int_s_mul_fn_q().clone(),
                    F::Add => r.add_fn_q().clone(),
                    F::Mul => r.mul_fn_q().clone(),
                    F::Sub => r.sub_fn_q().clone(),
                    F::Neg => r.neg_fn_q().clone(),
                    F::Pow => r.pow_fn_q().clone(),
                    F::IntCast => r.int_cast_fn_q().clone(),
                    F::NatCast => r.nat_cast_fn_q().clone(),
                    F::Inv | F::Div | F::ZPow => unreachable!("a field function of a ring"),
                }
            }
            Kind::CommRing => {
                let r = CommRing::cast_ref(s);
                match f {
                    F::Inv => r.inv_fn_q().clone(),
                    F::Div => r.div_fn_q().clone(),
                    F::ZPow => r.zpow_fn_q().clone(),
                    _ => unreachable!("a ring function of a commutative ring"),
                }
            }
            Kind::Semiring => {
                let r = Semiring::cast_ref(s);
                match f {
                    F::NatSMul => r.nat_s_mul_fn_q().clone(),
                    F::Add => r.add_fn_q().clone(),
                    F::Mul => r.mul_fn_q().clone(),
                    F::Pow => r.pow_fn_q().clone(),
                    F::NatCast => r.nat_cast_fn_q().clone(),
                    _ => unreachable!("a ring function of a semiring"),
                }
            }
        };
        o.get().cloned()
    }

    /// `fun s => { s with f? := some e }`.
    fn store(kind: Kind, f: F, e: Expr) -> Obj {
        Closure::from_fn_with(
            vec![e.into_obj(), Obj::boxed(kind.code()), Obj::boxed(f.code())],
            1,
            |c, mut args| {
                use lean_types::lean::meta::sym::arith::types::{RingApi as _, SemiringApi as _};
                let s = args.pop().expect("one argument");
                let e = lean_types::Option::some(Expr::cast_ref(&c[0]).clone());
                let (kind, f) = (Kind::of(small(&c[1])), F::of(small(&c[2])));
                match kind {
                    Kind::Ring => {
                        let r = Ring::from_obj(s);
                        match f {
                            F::NatSMul => r.with_nat_s_mul_fn_q(e),
                            F::IntSMul => r.with_int_s_mul_fn_q(e),
                            F::Add => r.with_add_fn_q(e),
                            F::Mul => r.with_mul_fn_q(e),
                            F::Sub => r.with_sub_fn_q(e),
                            F::Neg => r.with_neg_fn_q(e),
                            F::Pow => r.with_pow_fn_q(e),
                            F::IntCast => r.with_int_cast_fn_q(e),
                            F::NatCast => r.with_nat_cast_fn_q(e),
                            F::Inv | F::Div | F::ZPow => {
                                unreachable!("a field function of a ring")
                            }
                        }
                        .into_obj()
                    }
                    Kind::CommRing => {
                        let r = CommRing::from_obj(s);
                        match f {
                            F::Inv => r.with_inv_fn_q(e),
                            F::Div => r.with_div_fn_q(e),
                            F::ZPow => r.with_zpow_fn_q(e),
                            _ => unreachable!("a ring function of a commutative ring"),
                        }
                        .into_obj()
                    }
                    Kind::Semiring => {
                        let r = Semiring::from_obj(s);
                        match f {
                            F::NatSMul => r.with_nat_s_mul_fn_q(e),
                            F::Add => r.with_add_fn_q(e),
                            F::Mul => r.with_mul_fn_q(e),
                            F::Pow => r.with_pow_fn_q(e),
                            F::NatCast => r.with_nat_cast_fn_q(e),
                            _ => unreachable!("a ring function of a semiring"),
                        }
                        .into_obj()
                    }
                }
            },
        )
        .into_obj()
    }

    /// The action building `f` from the structure (on a cache miss).
    fn build(d: &D, kind: Kind, f: F, s: &Obj) -> Obj {
        let (u, ty, sr, ring_inst) = parts(kind, s);
        let z = Level::zero();
        let bin = |inst_decl: &Name, decl: &Name, expected: Expr| {
            req_inst_canon(
                d,
                app(cl(inst_decl, &[&u, &u, &u]), &[&ty, &ty, &ty]),
                decl,
                expected,
                cl(decl, &[&u, &u, &u]),
                vec![ty.clone(), ty.clone(), ty.clone()],
            )
        };
        let unary = |inst_decl: &Name, decl: &Name, expected: Expr| {
            req_inst_canon(
                d,
                app(cl(inst_decl, &[&u]), &[&ty]),
                decl,
                expected,
                cl(decl, &[&u]),
                vec![ty.clone()],
            )
        };
        let smul = |scalar: Expr, expected_smul: Expr| {
            opt_inst_canon(
                d,
                app(cl(HSMUL.get(), &[&z, &u, &u]), &[&scalar, &ty, &ty]),
                HSMUL_HSMUL.get(),
                app(
                    cl(INST_HSMUL.get(), &[&z, &u]),
                    &[&scalar, &ty, &expected_smul],
                ),
                cl(HSMUL_HSMUL.get(), &[&z, &u, &u]),
                vec![scalar.clone(), ty.clone(), ty.clone()],
            )
        };
        let ri = || ring_inst.clone().expect("a ring");
        match f {
            F::NatSMul => smul(nat_ty(), app(cl(NSMUL.get(), &[&u]), &[&ty, &sr])),
            F::IntSMul => smul(
                cl(INT.get(), &[]),
                app(cl(ZSMUL.get(), &[&u]), &[&ty, &ri()]),
            ),
            F::Add => bin(
                HADD.get(),
                HADD_HADD.get(),
                app(
                    cl(INST_HADD.get(), &[&u]),
                    &[&ty, &app(cl(TO_ADD.get(), &[&u]), &[&ty, &sr])],
                ),
            ),
            F::Mul => bin(
                HMUL.get(),
                HMUL_HMUL.get(),
                app(
                    cl(INST_HMUL.get(), &[&u]),
                    &[&ty, &app(cl(TO_MUL.get(), &[&u]), &[&ty, &sr])],
                ),
            ),
            F::Sub => bin(
                HSUB.get(),
                HSUB_HSUB.get(),
                app(
                    cl(INST_HSUB.get(), &[&u]),
                    &[&ty, &app(cl(TO_SUB.get(), &[&u]), &[&ty, &ri()])],
                ),
            ),
            F::Neg => unary(
                NEG.get(),
                NEG_NEG.get(),
                app(cl(TO_NEG.get(), &[&u]), &[&ty, &ri()]),
            ),
            F::Pow => req_inst_canon(
                d,
                app(cl(HPOW.get(), &[&u, &z, &u]), &[&ty, &nat_ty(), &ty]),
                HPOW_HPOW.get(),
                app(cl(NPOW.get(), &[&u]), &[&ty, &sr]),
                cl(HPOW_HPOW.get(), &[&u, &z, &u]),
                vec![ty.clone(), nat_ty(), ty.clone()],
            ),
            // (its getter has no function of its own for this: [`int_cast`])
            F::IntCast => unreachable!("made in the getter"),
            F::NatCast => opt_inst_canon(
                d,
                app(cl(NAT_CAST.get(), &[&u]), &[&ty]),
                NAT_CAST_NAT_CAST.get(),
                app(cl(SEMIRING_NAT_CAST.get(), &[&u]), &[&ty, &sr]),
                cl(NAT_CAST_NAT_CAST.get(), &[&u]),
                vec![ty.clone()],
            ),
            F::ZPow => {
                let fi = CommRing::cast_ref(s)
                    .field_inst_q()
                    .get()
                    .cloned()
                    .expect("checked before building");
                let int = cl(INT.get(), &[]);
                req_inst_canon(
                    d,
                    app(cl(HPOW.get(), &[&u, &z, &u]), &[&ty, &int, &ty]),
                    HPOW_HPOW.get(),
                    app(cl(ZPOW.get(), &[&u]), &[&ty, &fi]),
                    cl(HPOW_HPOW.get(), &[&u, &z, &u]),
                    vec![ty.clone(), int.clone(), ty.clone()],
                )
            }
            F::Inv | F::Div => {
                let fi = CommRing::cast_ref(s)
                    .field_inst_q()
                    .get()
                    .cloned()
                    .expect("checked before building");
                if matches!(f, F::Inv) {
                    unary(
                        INV.get(),
                        INV_INV.get(),
                        app(cl(TO_INV.get(), &[&u]), &[&ty, &fi]),
                    )
                } else {
                    bin(
                        HDIV.get(),
                        HDIV_HDIV.get(),
                        app(
                            cl(INST_HDIV.get(), &[&u]),
                            &[&ty, &app(cl(TO_DIV.get(), &[&u]), &[&ty, &fi])],
                        ),
                    )
                }
            }
        }
    }

    /// A getter: `let s ← getStruct; if let some fn := s.f? then return fn; let fn ← build s;
    /// modifyStruct fun s => { s with f? := some fn }; return fn` (the field getters first
    /// throw when the commutative ring is not a field).
    pub(crate) fn getter(d: &D, kind: Kind, f: F) -> Obj {
        let x = d.get_struct(kind);
        d.bind(
            x,
            vec![Obj::boxed(kind.code()), Obj::boxed(f.code())],
            |d, c, s| {
                let (kind, f) = (Kind::of(small(&c[0])), F::of(small(&c[1])));
                if f.of_field() && CommRing::cast_ref(&s).field_inst_q().get().is_none() {
                    let msg = crate::m!(
                        "internal error: type is not a field",
                        crate::core::rt::message::indent_expr(
                            CommRing::cast_ref(&s).to_ring().r#type()
                        )
                    );
                    return d.throw_error(msg);
                }
                if let Some(e) = cached(kind, f, &s) {
                    return d.pure(e.into_obj());
                }
                match f {
                    F::IntCast => int_cast(d, &s),
                    _ => keep(d, kind, f, build(d, kind, f, &s)),
                }
            },
        )
    }

    /// `let fn ← x; modifyStruct fun s => { s with f? := some fn }; return fn`.
    fn keep(d: &D, kind: Kind, f: F, x: Obj) -> Obj {
        d.bind(x, Vec::new(), move |d, _, e| {
            let upd = d.modify_struct(kind, store(kind, f, Expr::cast_ref(&e).clone()));
            d.bind(upd, vec![e], |d, c, _| d.pure(c[0].clone()))
        })
    }

    /// `getIntCastFn` for a ring that has none yet.
    fn int_cast(d: &D, s: &Obj) -> Obj {
        let (u, ty, _, ring_inst) = parts(Kind::Ring, s);
        let fallback = app(
            cl(RING_INT_CAST.get(), &[&u]),
            &[&ty, &ring_inst.expect("a ring")],
        );
        let rest = vec![
            cl(INT_CAST_INT_CAST.get(), &[&u]).into_obj(),
            LArray::from_vec(vec![ty.clone()]).into_obj(),
        ];
        let ty = app(cl(INT_CAST.get(), &[&u]), &[&ty]);
        opt_inst(d, ty, INT_CAST_DECL.get(), fallback, rest, |d, c, inst| {
            keep(d, Kind::Ring, F::IntCast, canon_app(d, c, inst))
        })
    }

    macro_rules! entries {
        ($($(#[$name_lean:meta])* fn $name:ident / $(#[$red_lean:meta])* $red:ident($($p:ident),*) => $kind:ident, $f:ident, $cls:ty;)*) => {
            $(
                #[doc = concat!("The `", stringify!($name), "` entry.")]
                $(#[$name_lean])* pub fn $name(
                    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
                    $($p: lean_types::lean::exception::MonadError<Obj>,)*
                    monad: Monad<Obj>,
                    canon: MonadCanon<Obj>,
                    cls: $cls,
                ) -> Obj {
                    #[allow(unused_variables)]
                    let err_v = {
                        let e = Obj::boxed(0);
                        $(let e = $p.into_obj();)*
                        e
                    };
                    let d = D::new(
                        lift.into_obj(),
                        err_v,
                        monad.into_obj(),
                        canon.into_obj(),
                        cls.into_obj(),
                    );
                    getter(&d, Kind::$kind, F::$f)
                }

                #[doc = concat!("The `", stringify!($name), "._redArg` entry: the same over untyped dictionaries.")]
                $(#[$red_lean])* pub fn $red(
                        lift: Obj,
                        $($p: Obj,)*
                        monad: Obj,
                        canon: Obj,
                        cls: Obj,
                    ) -> Obj {
                        #[allow(unused_variables)]
                        let err_v = {
                            let e = Obj::boxed(0);
                            $(let e = $p;)*
                            e
                        };
                        getter(&D::new(lift, err_v, monad, canon, cls), Kind::$kind, F::$f)
                    }
            )*
        };
    }

    entries! {
        #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getNatSMulFn", erased = [0])] fn get_nat_smul_fn / #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getNatSMulFn._redArg")] get_nat_smul_fn_red() => Ring, NatSMul, MonadRing<Obj>;
        #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getIntSMulFn", erased = [0])] fn get_int_smul_fn / #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getIntSMulFn._redArg")] get_int_smul_fn_red() => Ring, IntSMul, MonadRing<Obj>;
        #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getAddFn", erased = [0])] fn get_add_fn / #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getAddFn._redArg")] get_add_fn_red(err) => Ring, Add, MonadRing<Obj>;
        #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getMulFn", erased = [0])] fn get_mul_fn / #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getMulFn._redArg")] get_mul_fn_red(err) => Ring, Mul, MonadRing<Obj>;
        #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getSubFn", erased = [0])] fn get_sub_fn / #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getSubFn._redArg")] get_sub_fn_red(err) => Ring, Sub, MonadRing<Obj>;
        #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getNegFn", erased = [0])] fn get_neg_fn / #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getNegFn._redArg")] get_neg_fn_red(err) => Ring, Neg, MonadRing<Obj>;
        #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getPowFn", erased = [0])] fn get_pow_fn / #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getPowFn._redArg")] get_pow_fn_red(err) => Ring, Pow, MonadRing<Obj>;
        #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getIntCastFn", erased = [0])] fn get_int_cast_fn / #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getIntCastFn._redArg")] get_int_cast_fn_red() => Ring, IntCast, MonadRing<Obj>;
        #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getNatCastFn", erased = [0])] fn get_nat_cast_fn / #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getNatCastFn._redArg")] get_nat_cast_fn_red() => Ring, NatCast, MonadRing<Obj>;
        #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getInvFn", erased = [0])] fn get_inv_fn / #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getInvFn._redArg")] get_inv_fn_red(err) => CommRing, Inv, MonadCommRing<Obj>;
        #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getDivFn", erased = [0])] fn get_div_fn / #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getDivFn._redArg")] get_div_fn_red(err) => CommRing, Div, MonadCommRing<Obj>;
        #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getZPowFn", erased = [0])] fn get_zpow_fn / #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getZPowFn._redArg")] get_zpow_fn_red(err) => CommRing, ZPow, MonadCommRing<Obj>;
        #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getNatSMulFn'", erased = [0])] fn get_nat_smul_fn_p / #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getNatSMulFn'._redArg")] get_nat_smul_fn_p_red() => Semiring, NatSMul, MonadSemiring<Obj>;
        #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getAddFn'", erased = [0])] fn get_add_fn_p / #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getAddFn'._redArg")] get_add_fn_p_red(err) => Semiring, Add, MonadSemiring<Obj>;
        #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getMulFn'", erased = [0])] fn get_mul_fn_p / #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getMulFn'._redArg")] get_mul_fn_p_red(err) => Semiring, Mul, MonadSemiring<Obj>;
        #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getPowFn'", erased = [0])] fn get_pow_fn_p / #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getPowFn'._redArg")] get_pow_fn_p_red(err) => Semiring, Pow, MonadSemiring<Obj>;
        #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getNatCastFn'", erased = [0])] fn get_nat_cast_fn_p / #[lean_obj::lean_export("Lean.Meta.Sym.Arith.getNatCastFn'._redArg")] get_nat_cast_fn_p_red() => Semiring, NatCast, MonadSemiring<Obj>;
    }
}
