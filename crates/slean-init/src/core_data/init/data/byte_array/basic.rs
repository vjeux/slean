//! Init/Data/ByteArray/Basic.lean (Lean 4, Apache 2.0) (spec 002 FR29).

use lean_obj::{LByteArray, Value};
use lean_types::{Boxed, BoxedApi, ByteArray, List, ListApi};

/// `ByteArray.toList bs`: its bytes, in order.
pub fn byte_array_to_list(bs: &ByteArray) -> List<Boxed<u8>> {
    let b = LByteArray::cast_ref(bs.as_obj()).as_slice();
    List::from_vec(b.iter().map(|&b| Boxed::new(b)).collect())
}
