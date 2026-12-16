//! `Init.Dynamic` (src/Init/Dynamic.lean): values tagged with the name of their type. A
//! `TypeName α` is represented by its name, a `Dynamic` by the pair of the name and the value.

use lean_obj::{Obj, Value};
use lean_types::init::dynamic::{TypeName, TypeNameApi as _};
use lean_types::init::prelude::Name;
use lean_types::{Option, OptionApi as _, Prod, ProdApi as _};

/// `TypeName.mk α typeName` (unsafe): `⟨unsafeCast typeName⟩`.
pub fn type_name_mk(type_name: &Name) -> TypeName<Obj> {
    TypeName::mk(type_name.clone().into_obj())
}

/// `TypeName.typeNameImpl α` (private, `TypeName.typeName`'s implementation): the name the instance
/// holds.
pub fn type_name_type_name_impl(inst: &TypeName<Obj>) -> Name {
    Name::from_obj(inst.data().clone())
}

/// `Dynamic.typeNameImpl any` (private, `Dynamic.typeName`'s implementation): the pair's name.
pub fn dynamic_type_name_impl(any: &Obj) -> Name {
    Prod::<Name, Obj>::cast_ref(any).fst().clone()
}

/// `Dynamic.get?Impl α any` (private, `Dynamic.get?`'s implementation): the value when the pair's
/// name is the instance's.
pub fn get_q_impl(any: &Obj, inst: &TypeName<Obj>) -> Option<Obj> {
    let p = Prod::<Name, Obj>::cast_ref(any);
    if lean_calls::init::prelude::name_beq(p.fst(), Name::cast_ref(inst.data())) {
        Option::some(p.snd().clone())
    } else {
        Option::none()
    }
}

/// `Dynamic.mkImpl obj` (private, `Dynamic.mk`'s implementation): the pair of the instance's name
/// and `obj`.
pub fn mk_impl(inst: TypeName<Obj>, obj: Obj) -> Obj {
    Prod::<Name, Obj>::new(Name::from_obj(inst.into_obj()), obj).into_obj()
}
