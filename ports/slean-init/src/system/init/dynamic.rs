//! `Init.Dynamic` (src/Init/Dynamic.lean): values tagged with the name of their type. A
//! `TypeName α` is represented by its name, a `Dynamic` by the pair of the name and the value.

use lean_obj::{Obj, Reads, Value};
use lean_types::init::dynamic::{TypeName, TypeNameApi as _};
use lean_types::init::prelude::Name;
use lean_types::{Option, OptionApi as _, Prod, ProdApi as _};
use slean_base::name;
use slean_base::names::NameLit;
use std::option::Option::Some;

/// `TypeName.mk α typeName` (unsafe): `⟨unsafeCast typeName⟩`.
#[lean_obj::lean_export("TypeName.mk", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn type_name_mk(type_name: &Name) -> TypeName<Obj> {
    TypeName::mk(type_name.clone().into_obj())
}

/// `TypeName.typeNameImpl α` (private, `TypeName.typeName`'s implementation): the name the instance
/// holds.
#[lean_obj::lean_export("_private.Init.Dynamic.0.TypeName.typeNameImpl", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn type_name_type_name_impl(inst: &TypeName<Obj>) -> Name {
    Name::from_obj(inst.data().clone())
}

/// `Dynamic.typeNameImpl any` (private, `Dynamic.typeName`'s implementation): the pair's name.
#[lean_obj::lean_export("_private.Init.Dynamic.0.Dynamic.typeNameImpl", boxed)]
pub fn dynamic_type_name_impl(any: &Obj) -> Name {
    Prod::<Name, Obj>::cast_ref(any).fst().clone()
}

/// `Dynamic.get?Impl α any` (private, `Dynamic.get?`'s implementation): the value when the pair's
/// name is the instance's.
#[lean_obj::lean_export("_private.Init.Dynamic.0.Dynamic.get?Impl", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
fn get_q_impl_entry(any: &Obj, inst: &TypeName<Obj>) -> Option<Obj> {
    let value = get_q_impl(any, inst);
    if value.get().is_some() {
        tell_of_its_place(Name::cast_ref(inst.data()));
    }
    value
}

/// [`get_q_impl_entry`], for slean's own calls.
pub fn get_q_impl(any: &Obj, inst: &TypeName<Obj>) -> Option<Obj> {
    let p = Prod::<Name, Obj>::cast_ref(any);
    if lean_types::externs::init::prelude::name_beq(p.fst(), Name::cast_ref(inst.data())) {
        Option::some(p.snd().clone())
    } else {
        Option::none()
    }
}

/// spec 043 FR30: Lean's types of which a `Dynamic` is made whose values say by themselves where something stands in the file,
/// with how: an inlay hint by its byte, a suggestion by its range's lines. (What has a syntax, a message or a declaration's
/// range in it tells by that.)
const WITH_A_PLACE: [(NameLit, Reads); 4] = [
    (name!("Lean.Elab.InlayHint"), Reads::Place),
    (name!("Lean.Server.FileWorker.InlayHintState"), Reads::Place),
    (name!("Lean.Meta.Tactic.TryThis.TryThisInfo"), Reads::Line),
    (
        name!("Lean.Server.FileWorker.MemorizedInteractiveDiagnostics"),
        Reads::Line,
    ),
];

/// How a value of the type `name` says by itself where something stands in the file, if it does ([`WITH_A_PLACE`]).
pub fn place_in(name: &Name) -> std::option::Option<Reads> {
    let mut all = WITH_A_PLACE.iter();
    all.find(|(of, _)| lean_types::names::is(name, *of))
        .map(|&(_, place)| place)
}

/// Lean code is given a value of the type `name`.
fn tell_of_its_place(name: &Name) {
    if let Some(place) = place_in(name) {
        lean_obj::reads(place);
    }
}

/// `Dynamic.mkImpl obj` (private, `Dynamic.mk`'s implementation): the pair of the instance's name
/// and `obj`.
#[lean_obj::lean_export("_private.Init.Dynamic.0.Dynamic.mkImpl", erased = [0], red_arg(x1, x2))]
pub fn mk_impl(inst: TypeName<Obj>, obj: Obj) -> Obj {
    Prod::<Name, Obj>::new(Name::from_obj(inst.into_obj()), obj).into_obj()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Init.Dynamic.0.DynamicPointed", module = "Init.Dynamic")] pub c_l_private_init_dynamic_0_dynamicpointed "_private.Init.Dynamic.0.DynamicPointed" = { boxed(0) } }
}
