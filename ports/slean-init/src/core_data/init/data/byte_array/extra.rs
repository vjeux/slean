//! Init/Data/ByteArray/Extra.lean (Lean 4, Apache 2.0) (spec 002 FR29).

use lean_obj::{LByteArray, LString, Value};
use lean_types::ByteArray;
use lean_types::prelude::*;

/// `ByteArray.toUInt64LE!`: eight bytes read little-endian; otherwise the `assert!` panic and 0.
#[lean_obj::lean_export("ByteArray.toUInt64LE!", boxed)]
pub fn byte_array_to_uint64_le_bang(bs: &ByteArray) -> u64 {
    let b = LByteArray::cast_ref(bs.as_obj()).as_slice();
    if b.len() != 8 {
        let d = lean_types::Boxed::new(0u64);
        let r = lean_obj::lean_h::panic_fn_borrowed(
            d.as_obj(),
            LString::new(
                "PANIC at ByteArray.toUInt64LE! Init.Data.ByteArray.Extra:21:2: assertion \
                 violation: bs.size == 8\n  ",
            ),
        );
        return lean_types::Boxed::<u64>::from_obj(r).get();
    }
    u64::from_le_bytes(b.try_into().expect("eight bytes"))
}
