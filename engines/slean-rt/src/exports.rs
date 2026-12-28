//! The C entry points of the runtime functions written here (tier-2 glue: `export!`'s `native`
//! form, with argument and result conversions only), under the runtime's own names, so compiled
//! Lean and lean.h's inline functions reach them. Compiled only with slean-rt's `abi` feature,
//! which makes slean the runtime (otherwise these names bind to whichever runtime is linked).

lean_obj::export! {
    native fn lean_string_to_utf8(s: lean_obj::LString) -> lean_obj::LByteArray = crate::string::to_utf8;
}

// lean.h's `lean_nat_shiftl` is `static inline`, calling `lean_nat_big_shiftl` past the small
// cases; `lean_nat_big_hash` is `Literal.natHash` of a big number (lean.h's `lean_nat_hash`).
lean_obj::export! {
    native fn lean_nat_big_shiftl(a: &lean_obj::Nat, b: &lean_obj::Nat) -> lean_obj::Nat = crate::nat::shiftl;
    native fn lean_nat_big_hash(a: &lean_obj::Nat) -> u64 = crate::nat::big_hash;
    native fn lean_nat_trailing_zeros(a: &lean_obj::Nat) -> lean_obj::Nat = crate::nat::trailing_zeros;
    native fn lean_int_trailing_zeros(a: &lean_obj::Int) -> lean_obj::Nat = crate::bits::int_trailing_zeros;
    native fn lean_nat_extended_gcd(a: &lean_obj::Nat, b: &lean_obj::Nat) -> lean_obj::Obj = crate::nat::extended_gcd;
    native fn lean_string_memcmp_lt(s1: &lean_obj::LString, s2: &lean_obj::LString, lstart: &lean_obj::Nat, rstart: &lean_obj::Nat, len: &lean_obj::Nat) -> bool = crate::string::memcmp_lt;
    native fn lean_string_memcmp_compare(s1: &lean_obj::LString, s2: &lean_obj::LString, lstart: &lean_obj::Nat, rstart: &lean_obj::Nat, len: &lean_obj::Nat) -> u8 = crate::string::memcmp_compare;
    // lean.h's inlines behind `Literal.natHash`, `mixHash32` and `UInt64.mulMod`, as symbols for the
    // code that calls an extern by name (the JIT)
    native fn lean_nat_hash(a: &lean_obj::Nat) -> u64 = crate::nat::big_hash;
    native fn lean_uint32_mix_hash(h: u32, k: u32) -> u32 = slean_rt_core::lean::lean_uint32_mix_hash;
    native fn lean_uint64_mul_mod(a: u64, b: u64, modulus: u64) -> u64 = slean_rt_core::lean::lean_uint64_mul_mod;
}

lean_obj::export! {
    native fn lean_string_from_utf8_unchecked(a: lean_obj::LByteArray) -> lean_obj::LString = crate::string::from_utf8_unchecked;
    native fn lean_string_validate_utf8(a: &lean_obj::LByteArray) -> bool = crate::string::validate_utf8_array;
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
    // `String.extract`'s extern (Lean's name for valid positions): `String.Pos.Raw.extract`'s
    // function, whose checks valid positions pass.
    native fn lean_string_utf8_extract_fast(s: &lean_obj::LString, b: &lean_obj::Nat, e: &lean_obj::Nat) -> lean_obj::LString = crate::string::utf8_extract_fast;
    native fn lean_slice_hash(s: &lean_types::init::data::string::defs::Slice) -> u64 = crate::string::slice_hash_obj;
    // lean.h's inline behind `Expr.data`'s `@[extern]`, as a symbol for the code that calls an extern
    // by name: slean-ir's JIT and AOT code for user Lean code (spec 010 FR25).
    native fn lean_expr_data(e: &lean_obj::Obj) -> u64 = crate::expr_data;
    native fn lean_big_usize_to_nat(n: usize) -> lean_obj::Nat = crate::nat::big_usize_to_nat;
    native fn lean_big_uint64_to_nat(n: u64) -> lean_obj::Nat = crate::nat::big_u64_to_nat;
    native fn lean_nat_big_succ(a: &lean_obj::Nat) -> lean_obj::Nat = crate::nat::big_succ;
    native fn lean_nat_big_add(a: &lean_obj::Nat, b: &lean_obj::Nat) -> lean_obj::Nat = crate::nat::big_add;
    native fn lean_nat_big_sub(a: &lean_obj::Nat, b: &lean_obj::Nat) -> lean_obj::Nat = crate::nat::big_sub;
    native fn lean_nat_big_mul(a: &lean_obj::Nat, b: &lean_obj::Nat) -> lean_obj::Nat = crate::nat::big_mul;
    native fn lean_nat_overflow_mul(a: usize, b: usize) -> lean_obj::Nat = crate::nat::overflow_mul;
    native fn lean_nat_big_div(a: &lean_obj::Nat, b: &lean_obj::Nat) -> lean_obj::Nat = crate::nat::big_div;
    native fn lean_nat_big_div_exact(a: &lean_obj::Nat, b: &lean_obj::Nat) -> lean_obj::Nat = crate::nat::big_div_exact;
    native fn lean_nat_big_mod(a: &lean_obj::Nat, b: &lean_obj::Nat) -> lean_obj::Nat = crate::nat::big_mod;
    native fn lean_nat_big_eq(a: &lean_obj::Nat, b: &lean_obj::Nat) -> bool = crate::nat::big_eq;
    native fn lean_nat_big_le(a: &lean_obj::Nat, b: &lean_obj::Nat) -> bool = crate::nat::big_le;
    native fn lean_nat_big_lt(a: &lean_obj::Nat, b: &lean_obj::Nat) -> bool = crate::nat::big_lt;
    native fn lean_nat_big_land(a: &lean_obj::Nat, b: &lean_obj::Nat) -> lean_obj::Nat = crate::nat::big_land;
    native fn lean_nat_big_lor(a: &lean_obj::Nat, b: &lean_obj::Nat) -> lean_obj::Nat = crate::nat::big_lor;
    native fn lean_nat_big_xor(a: &lean_obj::Nat, b: &lean_obj::Nat) -> lean_obj::Nat = crate::nat::big_xor;
    native fn lean_nat_shiftl(a: &lean_obj::Nat, b: &lean_obj::Nat) -> lean_obj::Nat = crate::nat::shiftl;
    native fn lean_nat_big_shiftr(a: &lean_obj::Nat, b: &lean_obj::Nat) -> lean_obj::Nat = crate::nat::big_shiftr;
    native fn lean_nat_pow(a: &lean_obj::Nat, b: &lean_obj::Nat) -> lean_obj::Nat = crate::nat::pow;
    native fn lean_nat_powmod(b: &lean_obj::Nat, e: &lean_obj::Nat, m: &lean_obj::Nat) -> lean_obj::Nat = crate::nat::powmod;
    native fn lean_nat_gcd(a: &lean_obj::Nat, b: &lean_obj::Nat) -> lean_obj::Nat = crate::nat::gcd;
    native fn lean_nat_log2(a: &lean_obj::Nat) -> lean_obj::Nat = crate::nat::log2;
    native fn slean_nat_test_bit(m: &lean_obj::Nat, n: &lean_obj::Nat) -> bool = crate::nat::test_bit;
    native fn slean_nat_sqrt(n: &lean_obj::Nat) -> lean_obj::Nat = crate::nat::sqrt;
    native fn slean_nat_repr(n: &lean_obj::Nat) -> maybe lean_obj::LString = crate::nat::repr;
    native fn slean_slice_to_nat(s: &lean_types::init::data::string::defs::Slice) -> maybe lean_obj::Nat = crate::nat::slice_to_nat;
    native fn slean_slice_to_nat_opt(s: &lean_types::init::data::string::defs::Slice) -> lean_types::Option<lean_obj::Nat> = crate::nat::slice_to_nat_opt;
    native fn slean_bit_vec_of_nat(w: &lean_obj::Nat, n: &lean_obj::Nat) -> maybe lean_obj::Nat = crate::bits::of_nat;
    native fn slean_bit_vec_add(w: &lean_obj::Nat, x: &lean_obj::Nat, y: &lean_obj::Nat) -> maybe lean_obj::Nat = crate::bits::add;
    native fn slean_bit_vec_sub(w: &lean_obj::Nat, x: &lean_obj::Nat, y: &lean_obj::Nat) -> maybe lean_obj::Nat = crate::bits::sub;
    native fn slean_bit_vec_mul(w: &lean_obj::Nat, x: &lean_obj::Nat, y: &lean_obj::Nat) -> maybe lean_obj::Nat = crate::bits::mul;
    native fn slean_bit_vec_neg(w: &lean_obj::Nat, x: &lean_obj::Nat) -> maybe lean_obj::Nat = crate::bits::neg;
    native fn slean_bit_vec_not(w: &lean_obj::Nat, x: &lean_obj::Nat) -> maybe lean_obj::Nat = crate::bits::not;
    native fn slean_bit_vec_all_ones(w: &lean_obj::Nat) -> maybe lean_obj::Nat = crate::bits::all_ones;
    native fn slean_bit_vec_msb(w: &lean_obj::Nat, x: &lean_obj::Nat) -> bool = crate::bits::msb;
    native fn slean_bit_vec_to_int(w: &lean_obj::Nat, x: &lean_obj::Nat) -> maybe lean_obj::Int = crate::bits::to_int;
    native fn slean_bit_vec_of_int(w: &lean_obj::Nat, i: &lean_obj::Int) -> maybe lean_obj::Nat = crate::bits::of_int;
    native fn slean_bit_vec_slt(w: &lean_obj::Nat, x: &lean_obj::Nat, y: &lean_obj::Nat) -> bool = crate::bits::slt;
    native fn slean_bit_vec_sle(w: &lean_obj::Nat, x: &lean_obj::Nat, y: &lean_obj::Nat) -> bool = crate::bits::sle;
    native fn slean_bit_vec_shift_left(w: &lean_obj::Nat, x: &lean_obj::Nat, s: &lean_obj::Nat) -> maybe lean_obj::Nat = crate::bits::shift_left;
    native fn slean_bit_vec_sshift_right(w: &lean_obj::Nat, x: &lean_obj::Nat, s: &lean_obj::Nat) -> maybe lean_obj::Nat = crate::bits::sshift_right;
    native fn slean_bit_vec_extract(start: &lean_obj::Nat, len: &lean_obj::Nat, x: &lean_obj::Nat) -> maybe lean_obj::Nat = crate::bits::extract;
    native fn slean_bit_vec_append(m: &lean_obj::Nat, x: &lean_obj::Nat, y: &lean_obj::Nat) -> maybe lean_obj::Nat = crate::bits::append;
    native fn slean_bit_vec_sign_extend(w: &lean_obj::Nat, v: &lean_obj::Nat, x: &lean_obj::Nat) -> maybe lean_obj::Nat = crate::bits::sign_extend;
    native fn slean_bit_vec_rotate_left(w: &lean_obj::Nat, x: &lean_obj::Nat, n: &lean_obj::Nat) -> maybe lean_obj::Nat = crate::bits::rotate_left;
    native fn slean_bit_vec_rotate_right(w: &lean_obj::Nat, x: &lean_obj::Nat, n: &lean_obj::Nat) -> maybe lean_obj::Nat = crate::bits::rotate_right;
    native fn slean_bit_vec_reverse(w: &lean_obj::Nat, x: &lean_obj::Nat) -> maybe lean_obj::Nat = crate::bits::reverse;
    native fn slean_bit_vec_clz(w: &lean_obj::Nat, x: &lean_obj::Nat) -> maybe lean_obj::Nat = crate::bits::clz;
    native fn slean_bit_vec_ctz(w: &lean_obj::Nat, x: &lean_obj::Nat) -> maybe lean_obj::Nat = crate::bits::ctz;
    native fn slean_bit_vec_cpop(w: &lean_obj::Nat, x: &lean_obj::Nat) -> maybe lean_obj::Nat = crate::bits::cpop;
    native fn slean_bit_vec_hash(w: &lean_obj::Nat, x: &lean_obj::Nat) -> u64 = crate::bits::hash;
    native fn slean_bit_vec_adc(w: &lean_obj::Nat, x: &lean_obj::Nat, y: &lean_obj::Nat, c: bool) -> maybe lean_types::Prod<lean_types::Boxed<bool>, lean_obj::Nat> = crate::bits::adc;
    native fn slean_nat_to_digits(base: &lean_obj::Nat, n: &lean_obj::Nat) -> maybe lean_types::List<lean_types::Boxed<u32>> = crate::bits::to_digits;
    native fn slean_nat_next_power_of_two(n: &lean_obj::Nat) -> maybe lean_obj::Nat = crate::bits::next_power_of_two;
    native fn slean_int_shift_left(i: &lean_obj::Int, s: &lean_obj::Nat) -> maybe lean_obj::Int = crate::bits::int_shift_left;
    native fn slean_int_shift_right(i: &lean_obj::Int, s: &lean_obj::Nat) -> maybe lean_obj::Int = crate::bits::int_shift_right;
    native fn slean_int_not(i: &lean_obj::Int) -> lean_obj::Int = crate::bits::int_not;
    native fn slean_int_trailing_zeros(i: &lean_obj::Int) -> lean_obj::Nat = crate::bits::int_trailing_zeros;
    native fn slean_int_sign(i: &lean_obj::Int) -> lean_obj::Int = crate::bits::int_sign;
    native fn lean_nat_size_in_bytes(a: &lean_obj::Nat) -> usize = crate::nat::size_in_bytes;
    native fn lean_big_int_to_nat(a: lean_obj::Int) -> lean_obj::Nat = crate::nat::big_int_to_nat_owned;
    native fn lean_big_size_t_to_int(n: usize) -> lean_obj::Int = crate::nat::big_size_t_to_int;
    native fn lean_big_int64_to_int(n: u64) -> lean_obj::Int = crate::nat::big_int64_bits_to_int;
    native fn lean_int_big_neg(a: &lean_obj::Int) -> lean_obj::Int = crate::nat::int_big_neg;
    native fn lean_int_big_add(a: &lean_obj::Int, b: &lean_obj::Int) -> lean_obj::Int = crate::nat::int_big_add;
    native fn lean_int_big_sub(a: &lean_obj::Int, b: &lean_obj::Int) -> lean_obj::Int = crate::nat::int_big_sub;
    native fn lean_int_big_mul(a: &lean_obj::Int, b: &lean_obj::Int) -> lean_obj::Int = crate::nat::int_big_mul;
    native fn lean_int_big_div(a: &lean_obj::Int, b: &lean_obj::Int) -> lean_obj::Int = crate::nat::int_big_div;
    native fn lean_int_big_div_exact(a: &lean_obj::Int, b: &lean_obj::Int) -> lean_obj::Int = crate::nat::int_big_div_exact;
    native fn lean_int_big_mod(a: &lean_obj::Int, b: &lean_obj::Int) -> lean_obj::Int = crate::nat::int_big_mod;
    native fn lean_int_big_ediv(a: &lean_obj::Int, b: &lean_obj::Int) -> lean_obj::Int = crate::nat::int_big_ediv;
    native fn lean_int_big_emod(a: &lean_obj::Int, b: &lean_obj::Int) -> lean_obj::Int = crate::nat::int_big_emod;
    native fn lean_int_big_eq(a: &lean_obj::Int, b: &lean_obj::Int) -> bool = crate::nat::int_big_eq;
    native fn lean_int_big_le(a: &lean_obj::Int, b: &lean_obj::Int) -> bool = crate::nat::int_big_le;
    native fn lean_int_big_lt(a: &lean_obj::Int, b: &lean_obj::Int) -> bool = crate::nat::int_big_lt;
    native fn lean_int_big_nonneg(a: &lean_obj::Int) -> bool = crate::nat::int_big_nonneg;
    native fn lean_uint8_of_big_nat(a: &lean_obj::Nat) -> u8 = crate::nat::uint8_of_big_nat;
    native fn lean_uint16_of_big_nat(a: &lean_obj::Nat) -> u16 = crate::nat::uint16_of_big_nat;
    native fn lean_uint32_of_big_nat(a: &lean_obj::Nat) -> u32 = crate::nat::uint32_of_big_nat;
    native fn lean_uint64_of_big_nat(a: &lean_obj::Nat) -> u64 = crate::nat::uint64_of_big_nat;
    native fn lean_usize_of_big_nat(a: &lean_obj::Nat) -> usize = crate::nat::usize_of_big_nat;
    native fn lean_int8_of_big_int(a: &lean_obj::Int) -> u8 = crate::nat::int8_of_big_int_bits;
    native fn lean_int16_of_big_int(a: &lean_obj::Int) -> u16 = crate::nat::int16_of_big_int_bits;
    native fn lean_int32_of_big_int(a: &lean_obj::Int) -> u32 = crate::nat::int32_of_big_int_bits;
    native fn lean_int64_of_big_int(a: &lean_obj::Int) -> u64 = crate::nat::int64_of_big_int_bits;
    native fn lean_isize_of_big_int(a: &lean_obj::Int) -> usize = crate::nat::isize_of_big_int_bits;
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
