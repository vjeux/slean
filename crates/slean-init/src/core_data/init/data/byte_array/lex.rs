//! Init/Data/ByteArray/Lex.lean (Lean 4, Apache 2.0) (spec 002 FR28): `ByteArray`'s
//! lexicographic order (its bytes compared as `Array UInt8`'s) and the `LinearOrderPackage`
//! lambdas built over it.

use lean_obj::{LByteArray, Obj, Value};
use lean_types::ByteArray;

fn bytes(b: &Obj) -> &[u8] {
    LByteArray::cast_ref(b).as_slice()
}

/// `ByteArray.instDecidableLT a b` (`ByteArray.decidableLT`, `lean_byte_array_dec_lt`):
/// `a.data < b.data`.
#[lean_obj::lean_export("ByteArray.instDecidableLT", boxed)]
pub fn byte_array_inst_decidable_lt(a: &ByteArray, b: &ByteArray) -> bool {
    bytes(a.as_obj()) < bytes(b.as_obj())
}

/// `ByteArray.instDecidableLE a b`: `¬ b < a`.
#[lean_obj::lean_export("ByteArray.instDecidableLE", boxed)]
pub fn byte_array_inst_decidable_le(a: &ByteArray, b: &ByteArray) -> bool {
    !(bytes(b.as_obj()) < bytes(a.as_obj()))
}

/// `instLinearOrderPackage`'s `min a b` (`_lam_0`): `if a ≤ b then a else b`.
#[lean_obj::lean_export("ByteArray.instLinearOrderPackage._lam_0", boxed)]
pub fn byte_array_linear_order_min_lam(a: &Obj, b: &Obj) -> Obj {
    if !(bytes(b) < bytes(a)) {
        a.clone()
    } else {
        b.clone()
    }
}

/// `instLinearOrderPackage`'s `max a b` (`_lam_1`): `if b ≤ a then a else b`.
#[lean_obj::lean_export("ByteArray.instLinearOrderPackage._lam_1", boxed)]
pub fn byte_array_linear_order_max_lam(a: &Obj, b: &Obj) -> Obj {
    if !(bytes(a) < bytes(b)) {
        a.clone()
    } else {
        b.clone()
    }
}
