//! Lean/InternalExceptionId.lean: an internal exception id is its index (one field).

use lean_obj::{LString, Nat, Value};
use lean_types::lean::internal_exception_id::InternalExceptionId;

fn idx(id: &InternalExceptionId) -> &Nat {
    Nat::cast_ref(id.as_obj())
}

/// `InternalExceptionId.toString id`: `internal exception #<idx>`.
pub fn to_string(id: InternalExceptionId) -> LString {
    LString::new(&format!("internal exception #{}", idx(&id)))
}
/// The derived `BEq`: equal indices.
pub fn beq(a: &InternalExceptionId, b: &InternalExceptionId) -> bool {
    idx(a) == idx(b)
}
