//! The C entry points of the runtime functions written here (tier-2 glue: `export!`'s `native`
//! form, with argument and result conversions only), under the runtime's own names, so compiled
//! Lean and lean.h's inline functions reach them. Compiled only with slean-rt's `abi` feature,
//! which makes slean the runtime (otherwise these names bind to whichever runtime is linked).

lean_obj::export! {
    native fn lean_string_from_utf8_unchecked(a: lean_obj::LByteArray) -> lean_obj::LString = crate::string::from_utf8_unchecked;
    native fn lean_string_validate_utf8(a: &lean_obj::LByteArray) -> bool = crate::string::validate_utf8_array;
    native fn lean_string_to_utf8(s: lean_obj::LString) -> lean_obj::LByteArray = crate::string::to_utf8;
    native fn lean_string_push_cold(s: lean_obj::LString, c: u32) -> lean_obj::LString = crate::string::push;
    native fn lean_string_append(s: lean_obj::LString, t: &lean_obj::LString) -> lean_obj::LString = crate::string::append;
    native fn lean_string_eq_cold(s: &lean_obj::LString, t: &lean_obj::LString) -> bool = crate::string::eq;
    native fn lean_string_lt(s: &lean_obj::LString, t: &lean_obj::LString) -> bool = crate::string::lt;
    native fn lean_string_compare(s: &lean_obj::LString, t: &lean_obj::LString) -> u8 = crate::string::compare;
    native fn lean_string_hash(s: &lean_obj::LString) -> u64 = crate::string::hash;
    native fn lean_string_of_usize(n: usize) -> lean_obj::LString = crate::string::of_usize;
    native fn lean_string_memcmp(s1: &lean_obj::LString, s2: &lean_obj::LString, lstart: &lean_obj::Nat, rstart: &lean_obj::Nat, len: &lean_obj::Nat) -> bool = crate::string::memcmp;
    native fn lean_string_utf8_get(s: &lean_obj::LString, i: &lean_obj::Nat) -> u32 = crate::string::utf8_get;
    native fn lean_string_utf8_next(s: &lean_obj::LString, i: &lean_obj::Nat) -> lean_obj::Nat = crate::string::utf8_next;
    native fn lean_string_utf8_next_fast_cold(i: usize, c: u8) -> lean_obj::Nat = crate::string::utf8_next_fast_cold_nat;
    native fn lean_string_is_valid_pos(s: &lean_obj::LString, i: &lean_obj::Nat) -> bool = crate::string::is_valid_pos;
    native fn lean_string_utf8_extract(s: &lean_obj::LString, b: &lean_obj::Nat, e: &lean_obj::Nat) -> lean_obj::LString = crate::string::utf8_extract;
    native fn lean_string_utf8_prev(s: &lean_obj::LString, i: &lean_obj::Nat) -> lean_obj::Nat = crate::string::utf8_prev;
    native fn lean_string_utf8_set(s: lean_obj::LString, i: &lean_obj::Nat, c: u32) -> lean_obj::LString = crate::string::utf8_set;
}
