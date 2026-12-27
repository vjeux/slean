//! Port of the instances of Lean v4.35.0's `src/Lean/Meta/Sym/Arith/MonadRing.lean`,
//! `MonadSemiring.lean`, `MonadCanon.lean` and `MonadVar.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): the classes' liftings through `MonadLift m n`, and `MonadRing m` /
//! `MonadSemiring m` from the commutative structure's class.
//!
//! The instances are monad-generic, so compiled callers pass the instance dictionaries and these
//! entries build the same dictionary through them (spec 002 DEC-4). A one-field class
//! (`MonadLift`, `Pure`, `Bind`, `MonadGetVar`, `MonadMkVar`) is its function at runtime. The
//! closures' Lean values are captures (spec 003 FR13).
//!
//! Safe code over lean-types handles; entries from export!.

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{
    ApplicativeApi as _, BindApi as _, Monad, MonadApi as _, MonadLift, MonadLiftApi as _,
    PureApi as _,
};
use lean_types::lean::meta::sym::arith::monad_canon::{MonadCanon, MonadCanonApi as _};
use lean_types::lean::meta::sym::arith::monad_ring::{
    MonadCommRing, MonadCommRingApi as _, MonadRing, MonadRingApi as _,
};
use lean_types::lean::meta::sym::arith::monad_semiring::{
    MonadCommSemiring, MonadCommSemiringApi as _, MonadSemiring, MonadSemiringApi as _,
};
use lean_types::lean::meta::sym::arith::monad_var::{
    MonadGetVar, MonadGetVarApi as _, MonadMkVar, MonadMkVarApi as _,
};
use lean_types::lean::meta::sym::arith::types::{
    CommRing, CommRingApi as _, CommSemiring, CommSemiringApi as _, Ring, Semiring,
};

/// `liftM x` through the `MonadLift m n` dictionary (its `monadLift`).
fn lift(inst_lift: &MonadLift<Obj>, x: Obj) -> Obj {
    lift_with(inst_lift.monad_lift(), x)
}

/// `liftM x` through `monadLift` itself.
fn lift_with(monad_lift: &Obj, x: Obj) -> Obj {
    Closure::cast_ref(monad_lift).apply2(Obj::boxed(0), x)
}

/// `fun a => liftM (f a)`: a lifted operation of one argument.
fn lift1(inst_lift: &MonadLift<Obj>, f: Obj) -> Obj {
    Closure::from_fn_with(
        vec![f, inst_lift.monad_lift().clone()],
        1,
        |caps, mut args| {
            let x = Closure::from_obj(caps[0].take()).into_apply1(args[0].take());
            lift_with(&caps[1], x)
        },
    )
    .into_obj()
}

/// `instance [MonadLift m n] [MonadRing m] : MonadRing n`: `getRing := liftM getRing`,
/// `modifyRing f := liftM (modifyRing f)`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.instMonadRingOfMonadLift", erased = [0, 1], red_arg(x2, x3))]
pub fn inst_monad_ring_of_monad_lift(
    inst_lift: MonadLift<Obj>,
    inst: MonadRing<Obj>,
) -> MonadRing<Obj> {
    let get = lift(&inst_lift, inst.get_ring().clone());
    MonadRing::mk(get, lift1(&inst_lift, inst.modify_ring().clone()))
}

/// `instance [MonadLift m n] [MonadCommRing m] : MonadCommRing n`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.instMonadCommRingOfMonadLift", erased = [0, 1], red_arg(x2, x3))]
pub fn inst_monad_comm_ring_of_monad_lift(
    inst_lift: MonadLift<Obj>,
    inst: MonadCommRing<Obj>,
) -> MonadCommRing<Obj> {
    let get = lift(&inst_lift, inst.get_comm_ring().clone());
    MonadCommRing::mk(get, lift1(&inst_lift, inst.modify_comm_ring().clone()))
}

/// `instance [MonadLift m n] [MonadSemiring m] : MonadSemiring n`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.instMonadSemiringOfMonadLift", erased = [0, 1], red_arg(x2, x3))]
pub fn inst_monad_semiring_of_monad_lift(
    inst_lift: MonadLift<Obj>,
    inst: MonadSemiring<Obj>,
) -> MonadSemiring<Obj> {
    let get = lift(&inst_lift, inst.get_semiring().clone());
    MonadSemiring::mk(get, lift1(&inst_lift, inst.modify_semiring().clone()))
}

/// `instance [MonadLift m n] [MonadCommSemiring m] : MonadCommSemiring n`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.instMonadCommSemiringOfMonadLift", erased = [0, 1], red_arg(x2, x3))]
pub fn inst_monad_comm_semiring_of_monad_lift(
    inst_lift: MonadLift<Obj>,
    inst: MonadCommSemiring<Obj>,
) -> MonadCommSemiring<Obj> {
    let get = lift(&inst_lift, inst.get_comm_semiring().clone());
    MonadCommSemiring::mk(get, lift1(&inst_lift, inst.modify_comm_semiring().clone()))
}

/// `instance [MonadLift m n] [MonadCanon m] : MonadCanon n`: `canonExpr e := liftM (canonExpr e)`,
/// `synthInstance? e := liftM (synthInstance? e)`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.instMonadCanonOfMonadLift", erased = [0, 1], red_arg(x2, x3))]
pub fn inst_monad_canon_of_monad_lift(
    inst_lift: MonadLift<Obj>,
    inst: MonadCanon<Obj>,
) -> MonadCanon<Obj> {
    MonadCanon::mk(
        lift1(&inst_lift, inst.canon_expr().clone()),
        lift1(&inst_lift, inst.synth_instance_q().clone()),
    )
}

/// `instance [MonadLift m n] [MonadGetVar m] : MonadGetVar n`: `getVar x := liftM (getVar x)`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.instMonadGetVarOfMonadLift", erased = [0, 1], red_arg(x2, x3))]
pub fn inst_monad_get_var_of_monad_lift(
    inst_lift: MonadLift<Obj>,
    inst: MonadGetVar<Obj>,
) -> MonadGetVar<Obj> {
    MonadGetVar::mk(lift1(&inst_lift, inst.get_var().clone()))
}

/// `instance [MonadLift m n] [MonadMkVar m] : MonadMkVar n`: `mkVar e := liftM (mkVar e)`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.instMonadMkVarOfMonadLift", erased = [0, 1], red_arg(x2, x3))]
pub fn inst_monad_mk_var_of_monad_lift(
    inst_lift: MonadLift<Obj>,
    inst: MonadMkVar<Obj>,
) -> MonadMkVar<Obj> {
    MonadMkVar::mk(lift1(&inst_lift, inst.mk_var().clone()))
}

/// `x >>= fun a => pure (g a)` through the `Monad m` dictionary.
fn map_pure(monad: &Monad<Obj>, x: Obj, g: fn(Obj) -> Obj) -> Obj {
    let pure = monad.to_applicative().to_pure().pure().clone();
    let k = Closure::from_fn_with(vec![pure], 1, move |caps, mut args| {
        Closure::from_obj(caps[0].take()).into_apply2(Obj::boxed(0), g(args[0].take()))
    });
    Closure::cast_ref(monad.to_bind().bind()).apply4(Obj::boxed(0), Obj::boxed(0), x, k.into_obj())
}

/// `instance [Monad m] [MonadCommRing m] : MonadRing m`: `getRing := return (← getCommRing).toRing`,
/// `modifyRing f := modifyCommRing fun s => { s with toRing := f s.toRing }`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.instMonadRingOfMonadOfMonadCommRing", erased = [0], red_arg(x1, x2))]
pub fn inst_monad_ring_of_monad_of_monad_comm_ring(
    monad: Monad<Obj>,
    inst: MonadCommRing<Obj>,
) -> MonadRing<Obj> {
    let get = map_pure(&monad, inst.get_comm_ring().clone(), |c| {
        CommRing::from_obj(c).to_ring().clone().into_obj()
    });
    let modify = Closure::from_fn_with(
        vec![inst.modify_comm_ring().clone()],
        1,
        |caps, mut args| {
            let upd = Closure::from_fn_with(vec![args[0].take()], 1, |caps, mut args| {
                let s = CommRing::from_obj(args[0].take());
                let r =
                    Closure::from_obj(caps[0].take()).into_apply1(s.to_ring().clone().into_obj());
                s.with_to_ring(Ring::from_obj(r)).into_obj()
            });
            Closure::from_obj(caps[0].take()).into_apply1(upd.into_obj())
        },
    );
    MonadRing::mk(get, modify.into_obj())
}

/// `instance [Monad m] [MonadCommSemiring m] : MonadSemiring m`: `getSemiring := return
/// (← getCommSemiring).toSemiring`, `modifySemiring f := modifyCommSemiring fun s => { s with
/// toSemiring := f s.toSemiring }`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.instMonadSemiringOfMonadOfMonadCommSemiring", erased = [0], red_arg(x1, x2))]
pub fn inst_monad_semiring_of_monad_of_monad_comm_semiring(
    monad: Monad<Obj>,
    inst: MonadCommSemiring<Obj>,
) -> MonadSemiring<Obj> {
    let get = map_pure(&monad, inst.get_comm_semiring().clone(), |c| {
        CommSemiring::from_obj(c).to_semiring().clone().into_obj()
    });
    let modify = Closure::from_fn_with(
        vec![inst.modify_comm_semiring().clone()],
        1,
        |caps, mut args| {
            let upd = Closure::from_fn_with(vec![args[0].take()], 1, |caps, mut args| {
                let s = CommSemiring::from_obj(args[0].take());
                let r = Closure::from_obj(caps[0].take())
                    .into_apply1(s.to_semiring().clone().into_obj());
                s.with_to_semiring(Semiring::from_obj(r)).into_obj()
            });
            Closure::from_obj(caps[0].take()).into_apply1(upd.into_obj())
        },
    );
    MonadSemiring::mk(get, modify.into_obj())
}

/// `MonadCanon.synthInstance type` (`MonadCanon.lean`): `synthInstance? type` through the caller's
/// dictionaries, throwing `failed to find instance{indentExpr type}` when it finds none.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.MonadCanon.synthInstance", erased = [0])]
pub fn monad_canon_synth_instance(
    inst_monad: Monad<Obj>,
    inst_err: lean_types::lean::exception::MonadError<Obj>,
    inst_canon: MonadCanon<Obj>,
    ty: lean_types::lean::expr::Expr,
) -> Obj {
    let x = Closure::cast_ref(inst_canon.synth_instance_q()).apply1(ty.clone().into_obj());
    let caps = vec![
        inst_monad.clone().into_obj(),
        inst_err.into_obj(),
        ty.into_obj(),
    ];
    let k = Closure::from_fn_with(caps, 1, |caps, args| {
        let monad = Monad::<Obj>::cast_ref(&caps[0]).clone();
        let r = args.into_iter().next().expect("the bound value");
        use lean_types::OptionApi as _;
        match lean_types::Option::<Obj>::cast_ref(&r).get() {
            Some(inst) => crate::meta::generic::monad_pure(&monad, inst.clone()),
            None => {
                let ty = lean_types::lean::expr::Expr::cast_ref(&caps[2]);
                let msg = crate::m!(
                    "failed to find instance",
                    crate::core::rt::message::indent_expr(ty)
                );
                crate::env::exception::throw_with_context(
                    monad,
                    lean_types::lean::exception::MonadError::from_obj(caps[1].take()),
                    msg,
                )
            }
        }
    });
    crate::meta::generic::monad_bind(&inst_monad, x, k)
}

/// `MonadCanon.synthInstance._redArg`: the same with the dictionaries as raw objects.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.MonadCanon.synthInstance._redArg")]
pub fn monad_canon_synth_instance_red(
    inst_monad: Obj,
    inst_err: Obj,
    inst_canon: Obj,
    ty: Obj,
) -> Obj {
    monad_canon_synth_instance(
        Monad::from_obj(inst_monad),
        lean_types::lean::exception::MonadError::from_obj(inst_err),
        MonadCanon::from_obj(inst_canon),
        lean_types::lean::expr::Expr::from_obj(ty),
    )
}
