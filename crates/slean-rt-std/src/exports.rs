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
    native fn lean_string_utf8_get_opt(s: &lean_obj::LString, i: &lean_obj::Nat) -> lean_types::Option<lean_types::Boxed<u32>> = crate::string::utf8_get_opt_obj;
    native fn lean_string_mk(cs: lean_types::List<lean_types::Boxed<u32>>) -> lean_obj::LString = crate::string::mk_list;
    native fn lean_string_utf8_extract_fast(s: &lean_obj::LString, b: &lean_obj::Nat, e: &lean_obj::Nat) -> lean_obj::LString = crate::string::utf8_extract_fast_nat;
    native fn lean_slice_hash(s: &lean_types::init::data::string::defs::Slice) -> u64 = crate::string::slice_hash_obj;
    native fn lean_slice_dec_lt(a: &lean_types::init::data::string::defs::Slice, b: &lean_types::init::data::string::defs::Slice) -> bool = crate::string::slice_dec_lt;
    native fn lean_array_mk(l: lean_types::List<lean_obj::Obj>) -> lean_obj::LArray<lean_obj::Obj> = crate::array::array_mk;
    native fn lean_array_to_list(a: lean_obj::LArray<lean_obj::Obj>) -> lean_types::List<lean_obj::Obj> = crate::array::array_to_list;
    native fn lean_mk_array(n: lean_obj::Nat, v: lean_obj::Obj) -> lean_obj::LArray<lean_obj::Obj> = crate::array::mk_array_owned;
    native fn lean_byte_array_mk(a: lean_obj::LArray<lean_obj::Obj>) -> lean_obj::LByteArray = crate::array::byte_array_mk;
    native fn lean_byte_array_data(a: lean_obj::LByteArray) -> lean_obj::LArray<lean_obj::Obj> = crate::array::byte_array_data;
    native fn lean_float_array_mk(a: lean_obj::LArray<lean_types::Boxed<f64>>) -> lean_obj::LFloatArray = crate::array::float_array_mk;
    native fn lean_float_array_data(a: lean_obj::LFloatArray) -> lean_obj::LArray<lean_types::Boxed<f64>> = crate::array::float_array_data;
    native fn lean_byte_array_hash(a: &lean_obj::LByteArray) -> u64 = crate::array::byte_array_hash;
    native fn lean_byte_array_lt(a: &lean_obj::LByteArray, b: &lean_obj::LByteArray) -> bool = crate::array::byte_array_lt;
    native fn lean_byte_array_compare(a: &lean_obj::LByteArray, b: &lean_obj::LByteArray) -> u8 = crate::array::byte_array_compare;
    native fn lean_float_to_string(a: f64) -> lean_obj::LString = crate::float::float_to_string;
    native fn lean_float32_to_string(a: f32) -> lean_obj::LString = crate::float::float32_to_string;
    native fn lean_float_scaleb(a: f64, b: &lean_obj::Int) -> f64 = crate::float::float_scaleb;
    native fn lean_float32_scaleb(a: f32, b: &lean_obj::Int) -> f32 = crate::float::float32_scaleb;
    native fn lean_float_frexp(a: f64) -> lean_types::Prod<lean_types::Boxed<f64>, lean_obj::Int> = crate::float::float_frexp;
    native fn lean_float32_frexp(a: f32) -> lean_types::Prod<lean_types::Boxed<f32>, lean_obj::Int> = crate::float::float32_frexp;
}
