//! Plain records, read and written in place (spec 003 DEC-4): `#[repr(C)]` structs of integer
//! fields without padding, such as slean-db's database sections, whose every bit pattern is a
//! value and whose bytes are their fields' bytes. The casts between their slices and bytes are
//! here, in the tier-1 core, so that the crates that declare such records ([`plain_record!`]) keep
//! `#![forbid(unsafe_code)]`.

#![allow(unsafe_code)]

/// A plain record: viewed in place from bytes ([`view`]) and as bytes ([`bytes_of`]).
///
/// # Safety
///
/// `Self` is an integer type, or a `#[repr(C)]` struct of fields that are themselves `Plain`,
/// without padding: every bit pattern of its size is a valid value, and its bytes are its
/// fields' bytes. [`plain_record!`] declares such structs, checking the absence of padding when
/// it compiles.
pub unsafe trait Plain: Copy + 'static {}

// SAFETY: integers: every bit pattern is a value, no padding.
unsafe impl Plain for u8 {}
// SAFETY: as above.
unsafe impl Plain for u16 {}
// SAFETY: as above.
unsafe impl Plain for u32 {}
// SAFETY: as above.
unsafe impl Plain for u64 {}
// SAFETY: as above.
unsafe impl Plain for u128 {}
// SAFETY: as above.
unsafe impl Plain for i32 {}
// SAFETY: as above.
unsafe impl Plain for i64 {}
// SAFETY: arrays of plain records: no padding between elements, every bit pattern a value.
unsafe impl<T: Plain, const N: usize> Plain for [T; N] {}

/// The bytes of the records `v`.
pub fn bytes_of<T: Plain>(v: &[T]) -> &[u8] {
    // SAFETY: `T: Plain` has no padding (every byte of its size is initialized), and `u8` has no
    // alignment requirement; the length is the records' size in bytes.
    unsafe { std::slice::from_raw_parts(v.as_ptr().cast::<u8>(), std::mem::size_of_val(v)) }
}

/// `b` as records of `T`, in place: `None` when `b` is not aligned for `T` or not a whole number
/// of them.
pub fn view<T: Plain>(b: &[u8]) -> Option<&[T]> {
    let size = std::mem::size_of::<T>();
    if size == 0
        || !b.len().is_multiple_of(size)
        || !(b.as_ptr() as usize).is_multiple_of(std::mem::align_of::<T>())
    {
        return None;
    }
    // SAFETY: aligned for `T`, in bounds, and every bit pattern of `T: Plain` is a valid value.
    Some(unsafe { std::slice::from_raw_parts(b.as_ptr().cast::<T>(), b.len() / size) })
}

/// Declares plain records ([`Plain`]): each struct `#[repr(C)]`, its fields plain types, and its
/// size checked, when it compiles, to be the sum of its fields' (no padding).
///
/// ```
/// slean_olean::plain_record! {
///     /// A pair.
///     #[derive(Clone, Copy, Debug, Default)]
///     pub struct Pair {
///         pub a: u32,
///         pub b: u32,
///     }
/// }
/// assert_eq!(slean_olean::plain::bytes_of(&[Pair { a: 1, b: 2 }]).len(), 8);
/// ```
#[macro_export]
macro_rules! plain_record {
    ($(
        $(#[$m:meta])*
        pub struct $name:ident {
            $( $(#[$fm:meta])* pub $f:ident : $t:ty ),* $(,)?
        }
    )*) => {$(
        $(#[$m])*
        #[repr(C)]
        pub struct $name {
            $( $(#[$fm])* pub $f: $t ),*
        }
        const _: () = assert!(
            ::std::mem::size_of::<$name>() == 0 $( + ::std::mem::size_of::<$t>() )*,
            "a plain record has no padding"
        );
        const _: fn() = || {
            fn plain<T: $crate::plain::Plain>() {}
            $( plain::<$t>(); )*
        };
        // SAFETY: `#[repr(C)]`, every field `Plain` (checked above), and no padding (its size is
        // its fields' sizes, checked above).
        unsafe impl $crate::plain::Plain for $name {}
    )*};
}

#[cfg(test)]
mod tests {
    use super::*;

    crate::plain_record! {
        #[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
        pub struct Rec {
            pub a: u32,
            pub b: u32,
            pub c: u64,
        }
    }

    /// spec 003 FR2: plain records read back in place from their bytes (the tier-1 cast slean-db
    /// uses instead of its own unsafe code); misaligned or partial bytes are refused.
    #[test]
    fn plain_records_round_trip_in_place() {
        let v = [Rec { a: 1, b: 2, c: 3 }, Rec { a: 4, b: 5, c: 6 }];
        let b = bytes_of(&v).to_vec();
        assert_eq!(b.len(), 32);
        // A copy into a u64-aligned buffer, viewed back.
        let words: Vec<u64> = b
            .chunks_exact(8)
            .map(|c| u64::from_ne_bytes(c.try_into().unwrap()))
            .collect();
        let back = view::<Rec>(bytes_of(&words)).unwrap();
        assert_eq!(back, &v);
        assert!(view::<Rec>(&bytes_of(&words)[..31]).is_none(), "partial");
        assert!(
            view::<Rec>(&bytes_of(&words)[4..20]).is_none(),
            "misaligned"
        );
    }
}
