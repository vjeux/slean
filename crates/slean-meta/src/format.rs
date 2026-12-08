//! `Std.Format` values as Lean's code builds them (`Init/Data/Format/Basic.lean`): constructor
//! layouts and the few helpers the ports need.

use slean_leanobj::compiled::{self as obj, Cell};
use slean_leanobj::obj::ObjRef;
use slean_rt::lean::*;

/// `Format.nil`.
pub fn nil() -> ObjRef {
    obj::boxed(0)
}

/// `Format.line`.
pub fn line() -> ObjRef {
    obj::boxed(1)
}

/// `Format.text s`.
pub fn text(s: ObjRef) -> ObjRef {
    obj::ctor(3, [s], 0)
}

/// `Format.nest n f`, `n` an `Int` (boxed when small).
pub fn nest(n: ObjRef, f: ObjRef) -> ObjRef {
    obj::ctor(4, [n, f], 0)
}

/// `a ++ b` (`Format.append`).
pub fn append(a: ObjRef, b: ObjRef) -> ObjRef {
    obj::ctor(5, [a, b], 0)
}

/// `a ++ b`, built in `cell` when Lean's code reuses one there.
pub fn append_in(cell: Option<Cell>, a: ObjRef, b: ObjRef) -> ObjRef {
    obj::build_ref(cell, 5, [a, b])
}

/// `Format.group f` (`behavior := .allOrNone`).
pub fn group(f: ObjRef) -> ObjRef {
    obj::ctor(6, [f], 1)
}

/// `Format.paren f`: `group (nest "(".length ("(" ++ f ++ ")"))`, given the two texts.
pub fn paren(lparen: ObjRef, f: ObjRef, rparen: ObjRef) -> ObjRef {
    group(nest(obj::boxed(1), append(append(lparen, f), rparen)))
}

unsafe extern "C" {
    fn l_Repr_addAppParen(f: *mut lean_object, prec: *mut lean_object) -> *mut lean_object;
    fn l_Nat_reprFast(n: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Name_reprPrec(n: *mut lean_object, prec: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Name_toString(n: *mut lean_object, escape: u8) -> *mut lean_object;
}

/// `Repr.addAppParen f prec`.
pub fn add_app_paren(f: ObjRef, prec: &ObjRef) -> ObjRef {
    unsafe { ObjRef::from_owned(l_Repr_addAppParen(f.into_raw(), prec.raw())) }
}

/// `Nat.repr n` (`Nat.reprFast`).
pub fn nat_repr(n: ObjRef) -> ObjRef {
    unsafe { ObjRef::from_owned(l_Nat_reprFast(n.into_raw())) }
}

/// `Name.reprPrec n prec` (`prec` a small `Nat`).
pub fn name_repr_prec(n: ObjRef, prec: usize) -> ObjRef {
    unsafe { ObjRef::from_owned(l_Lean_Name_reprPrec(n.into_raw(), lean_box(prec))) }
}

/// `n.toString` (escaped).
pub fn name_to_string(n: ObjRef) -> ObjRef {
    unsafe { ObjRef::from_owned(l_Lean_Name_toString(n.into_raw(), 1)) }
}
