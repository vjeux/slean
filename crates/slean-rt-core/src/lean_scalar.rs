// Included into `lean.rs`: boxing of scalars and the unsigned fixed-width integer operations of
// `lean.h`. (The signed IntN and Float operations follow in a later commit.)

/// # Safety
/// None (a 32-bit value fits a scalar on 64-bit targets).
#[inline(always)]
pub unsafe fn lean_box_uint32(v: u32) -> lean_obj_res {
    lean_box(v as usize)
}
/// # Safety
/// `o` is a boxed `UInt32`.
#[inline(always)]
pub unsafe fn lean_unbox_uint32(o: b_lean_obj_arg) -> u32 {
    lean_unbox(o) as u32
}
/// # Safety
/// The runtime's allocator is set up.
#[inline(always)]
pub unsafe fn lean_box_uint64(v: u64) -> lean_obj_res {
    unsafe {
        let r = lean_alloc_ctor(0, 0, 8);
        lean_ctor_set_uint64(r, 0, v);
        r
    }
}
/// # Safety
/// `o` is a live boxed `UInt64` (a constructor with 8 scalar bytes).
#[inline(always)]
pub unsafe fn lean_unbox_uint64(o: b_lean_obj_arg) -> u64 {
    unsafe { lean_ctor_get_uint64(o, 0) }
}
/// # Safety
/// The runtime's allocator is set up.
#[inline(always)]
pub unsafe fn lean_box_usize(v: usize) -> lean_obj_res {
    unsafe {
        let r = lean_alloc_ctor(0, 0, 8);
        lean_ctor_set_usize(r, 0, v);
        r
    }
}
/// # Safety
/// `o` is a live boxed `USize` (a constructor with one scalar word).
#[inline(always)]
pub unsafe fn lean_unbox_usize(o: b_lean_obj_arg) -> usize {
    unsafe { lean_ctor_get_usize(o, 0) }
}
/// # Safety
/// The runtime's allocator is set up.
#[inline(always)]
pub unsafe fn lean_box_float(v: f64) -> lean_obj_res {
    unsafe {
        let r = lean_alloc_ctor(0, 0, 8);
        lean_ctor_set_float(r, 0, v);
        r
    }
}
/// # Safety
/// `o` is a live boxed `Float` (a constructor with 8 scalar bytes).
#[inline(always)]
pub unsafe fn lean_unbox_float(o: b_lean_obj_arg) -> f64 {
    unsafe { lean_ctor_get_float(o, 0) }
}
/// # Safety
/// The runtime's allocator is set up.
#[inline(always)]
pub unsafe fn lean_box_float32(v: f32) -> lean_obj_res {
    unsafe {
        let r = lean_alloc_ctor(0, 0, 4);
        lean_ctor_set_float32(r, 0, v);
        r
    }
}
/// # Safety
/// `o` is a live boxed `Float32` (a constructor with 4 scalar bytes).
#[inline(always)]
pub unsafe fn lean_unbox_float32(o: b_lean_obj_arg) -> f32 {
    unsafe { lean_ctor_get_float32(o, 0) }
}


macro_rules! uint_ops {
    ($t:ty, $bits:expr, $of_big:ident, $of_nat:ident, $of_nat_mk:ident, $to_nat:ident,
     $add:ident, $sub:ident, $mul:ident, $div:ident, $mod_:ident, $land:ident, $lor:ident, $xor:ident,
     $shl:ident, $shr:ident, $compl:ident, $neg:ident, $log2:ident, $eq:ident, $lt:ident, $le:ident) => {
        /// # Safety
        /// `a` is a live `Nat` (borrowed).
        #[inline(always)]
        pub unsafe fn $of_nat(a: b_lean_obj_arg) -> $t {
            unsafe { if lean_is_scalar(a) { lean_unbox(a) as $t } else { $of_big(a) } }
        }
        /// # Safety
        /// `a` is an owned `Nat`, released here.
        #[inline(always)]
        pub unsafe fn $of_nat_mk(a: lean_obj_arg) -> $t {
            unsafe {
                let r = $of_nat(a);
                lean_dec(a);
                r
            }
        }
        /// # Safety
        /// The runtime's allocator is set up (a big number allocates).
        #[inline(always)]
        pub unsafe fn $to_nat(a: $t) -> lean_obj_res {
            unsafe { lean_usize_to_nat(a as usize) }
        }
        #[inline(always)]
        pub fn $add(a1: $t, a2: $t) -> $t {
            a1.wrapping_add(a2)
        }
        #[inline(always)]
        pub fn $sub(a1: $t, a2: $t) -> $t {
            a1.wrapping_sub(a2)
        }
        #[inline(always)]
        pub fn $mul(a1: $t, a2: $t) -> $t {
            a1.wrapping_mul(a2)
        }
        #[inline(always)]
        pub fn $div(a1: $t, a2: $t) -> $t {
            if a2 == 0 { 0 } else { a1 / a2 }
        }
        #[inline(always)]
        pub fn $mod_(a1: $t, a2: $t) -> $t {
            if a2 == 0 { a1 } else { a1 % a2 }
        }
        #[inline(always)]
        pub fn $land(a: $t, b: $t) -> $t {
            a & b
        }
        #[inline(always)]
        pub fn $lor(a: $t, b: $t) -> $t {
            a | b
        }
        #[inline(always)]
        pub fn $xor(a: $t, b: $t) -> $t {
            a ^ b
        }
        #[inline(always)]
        pub fn $shl(a: $t, b: $t) -> $t {
            a << (b % $bits)
        }
        #[inline(always)]
        pub fn $shr(a: $t, b: $t) -> $t {
            a >> (b % $bits)
        }
        #[inline(always)]
        pub fn $compl(a: $t) -> $t {
            !a
        }
        #[inline(always)]
        pub fn $neg(a: $t) -> $t {
            a.wrapping_neg()
        }
        #[inline(always)]
        pub fn $log2(a: $t) -> $t {
            if a == 0 { 0 } else { (<$t>::BITS - 1 - a.leading_zeros()) as $t }
        }
        #[inline(always)]
        pub fn $eq(a1: $t, a2: $t) -> u8 {
            (a1 == a2) as u8
        }
        #[inline(always)]
        pub fn $lt(a1: $t, a2: $t) -> u8 {
            (a1 < a2) as u8
        }
        #[inline(always)]
        pub fn $le(a1: $t, a2: $t) -> u8 {
            (a1 <= a2) as u8
        }
    };
}
uint_ops!(u8, 8, lean_uint8_of_big_nat, lean_uint8_of_nat, lean_uint8_of_nat_mk, lean_uint8_to_nat,
    lean_uint8_add, lean_uint8_sub, lean_uint8_mul, lean_uint8_div, lean_uint8_mod, lean_uint8_land,
    lean_uint8_lor, lean_uint8_xor, lean_uint8_shift_left, lean_uint8_shift_right, lean_uint8_complement,
    lean_uint8_neg, lean_uint8_log2, lean_uint8_dec_eq, lean_uint8_dec_lt, lean_uint8_dec_le);
uint_ops!(u16, 16, lean_uint16_of_big_nat, lean_uint16_of_nat, lean_uint16_of_nat_mk, lean_uint16_to_nat,
    lean_uint16_add, lean_uint16_sub, lean_uint16_mul, lean_uint16_div, lean_uint16_mod, lean_uint16_land,
    lean_uint16_lor, lean_uint16_xor, lean_uint16_shift_left, lean_uint16_shift_right, lean_uint16_complement,
    lean_uint16_neg, lean_uint16_log2, lean_uint16_dec_eq, lean_uint16_dec_lt, lean_uint16_dec_le);
uint_ops!(u32, 32, lean_uint32_of_big_nat, lean_uint32_of_nat, lean_uint32_of_nat_mk, lean_uint32_to_nat,
    lean_uint32_add, lean_uint32_sub, lean_uint32_mul, lean_uint32_div, lean_uint32_mod, lean_uint32_land,
    lean_uint32_lor, lean_uint32_xor, lean_uint32_shift_left, lean_uint32_shift_right, lean_uint32_complement,
    lean_uint32_neg, lean_uint32_log2, lean_uint32_dec_eq, lean_uint32_dec_lt, lean_uint32_dec_le);
uint_ops!(u64, 64, lean_uint64_of_big_nat, lean_uint64_of_nat, lean_uint64_of_nat_mk, lean_uint64_to_nat_core,
    lean_uint64_add, lean_uint64_sub, lean_uint64_mul, lean_uint64_div, lean_uint64_mod, lean_uint64_land,
    lean_uint64_lor, lean_uint64_xor, lean_uint64_shift_left, lean_uint64_shift_right, lean_uint64_complement,
    lean_uint64_neg, lean_uint64_log2, lean_uint64_dec_eq, lean_uint64_dec_lt, lean_uint64_dec_le);
uint_ops!(usize, 64, lean_usize_of_big_nat, lean_usize_of_nat, lean_usize_of_nat_mk, lean_usize_to_nat_core,
    lean_usize_add, lean_usize_sub, lean_usize_mul, lean_usize_div, lean_usize_mod, lean_usize_land,
    lean_usize_lor, lean_usize_xor, lean_usize_shift_left, lean_usize_shift_right, lean_usize_complement,
    lean_usize_neg, lean_usize_log2, lean_usize_dec_eq, lean_usize_dec_lt, lean_usize_dec_le);
