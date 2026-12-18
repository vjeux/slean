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

/// This module's closed constants (spec 016).
pub mod lean_consts {
    // `panic (α := UInt64)`'s default, boxed: `instInhabitedUInt64` (`0`), which the module's
    // initializer computes for the `assert!` specialization of `toUInt64LE!`/`toUInt64BE!`.
    lean_obj::lean_const! { #[lean_obj::lean_export("panic._at_.ByteArray.toUInt64LE!.spec_0._boxed_const_1", module = "Init.Data.ByteArray.Extra")] pub c_l_panic_at_bytearray_touint64le_x21_spec_0_boxed_const_1 "panic._at_.ByteArray.toUInt64LE!.spec_0._boxed_const_1" = {
        lean_obj::ffi::IntoBoxed::into_boxed(0u64)
    } }
}
