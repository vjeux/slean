//! Port of Lean v4.36.0's `src/Init/Grind/Ring/Basic.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): the algebraic classes `grind`'s ring solver works over.

use lean_obj::{Nat, Obj, Value};
use lean_types::init::grind::module::basic::NatModule;
use lean_types::init::grind::ring::basic::Semiring;

/// `Semiring.toNatModule I` (its reduced-arity body): `⟨⟨I.ofNat 0, I.toAdd⟩, I.nsmul⟩`, a
/// `NatModule` (an `AddCommMonoid` with its zero and addition, and the scalar multiplication) made
/// of the semiring's own fields; no closure is built.
pub fn semiring_to_nat_module_red_arg(i: Obj) -> Obj {
    let c = i.ctor().expect("a Semiring instance is a structure");
    let (to_add, of_nat, nsmul) = (c.field(0).clone(), c.field(3).clone(), c.field(4).clone());
    let zero = lean_obj::closure::Closure::from_obj(of_nat).apply1(Nat::small(0).into_obj());
    let monoid = Obj::new_ctor::<2>(0, [zero, to_add], 0).finish();
    Obj::new_ctor::<2>(0, [monoid, nsmul], 0).finish()
}

/// `Semiring.toNatModule I`.
pub fn semiring_to_nat_module(i: Semiring<Obj>) -> NatModule<Obj> {
    NatModule::from_obj(semiring_to_nat_module_red_arg(i.into_obj()))
}
