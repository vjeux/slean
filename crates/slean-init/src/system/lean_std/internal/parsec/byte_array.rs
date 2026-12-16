//! `Std.Internal.Parsec.ByteArray` (src/Std/Internal/Parsec/ByteArray.lean).

use lean_obj::{LByteArray, Nat, Value as _};
use lean_types::init::data::byte_array::basic::{Iterator, IteratorApi as _};

/// `skipWs it` (private): the iterator past the tabs, line feeds, carriage returns and spaces at
/// `it`; `it` itself when there are none.
pub fn skip_ws(it: Iterator) -> Iterator {
    let start = it.idx().to_u64().map_or(usize::MAX, |i| i as usize);
    let array = LByteArray::cast_ref(it.array().as_obj());
    let bytes = array.as_slice();
    let mut i = start;
    while i < bytes.len() && matches!(bytes[i], b'\t' | b'\n' | b'\r' | b' ') {
        i += 1;
    }
    if i == start {
        it
    } else {
        Iterator::mk(it.array().clone(), Nat::from_u64(i as u64))
    }
}
