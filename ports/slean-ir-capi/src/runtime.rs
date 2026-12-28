//! spec 035 FR51: the runtime's functions that slean-ir calls, and that the code which it compiles calls, by their addresses. slean-ir is linked
//! with no runtime (its tests run on stock Lean's); this crate is, so nobody has to look them up in a program that has no names.

use slean_ir::abi::Given;

macro_rules! given {
    ($($name:ident,)*) => {
        // (each has its own type; none is called from here)
        #[allow(clashing_extern_declarations)]
        unsafe extern "C-unwind" {
            $(fn $name();)*
            #[link_name = "_ZN4lean18get_num_heartbeatsEv"]
            fn get_num_heartbeats();
            #[link_name = "_ZN4lean25register_thread_finalizerEPFvPvES0_"]
            fn register_thread_finalizer();
            // (`uint64_t` is `unsigned long long` on macOS and Windows)
            #[cfg_attr(any(target_vendor = "apple", windows), link_name = "_ZN4lean14set_heartbeatsEy")]
            #[cfg_attr(not(any(target_vendor = "apple", windows)), link_name = "_ZN4lean14set_heartbeatsEm")]
            fn set_heartbeats();
        }

        /// The runtime's functions.
        pub(crate) static RUNTIME: &[Given] = &[
            $(Given(stringify!($name), $name as *const ()),)*
            Given("_ZN4lean18get_num_heartbeatsEv", get_num_heartbeats as *const ()),
            Given("_ZN4lean25register_thread_finalizerEPFvPvES0_", register_thread_finalizer as *const ()),
            Given(
                if cfg!(any(target_vendor = "apple", windows)) {
                    "_ZN4lean14set_heartbeatsEy"
                } else {
                    "_ZN4lean14set_heartbeatsEm"
                },
                set_heartbeats as *const (),
            ),
        ];
    };
}

given! {
    lean_add_heartbeats,
    lean_alloc_object,
    lean_alloc_small_object_core,
    lean_apply_1,
    lean_apply_10,
    lean_apply_11,
    lean_apply_12,
    lean_apply_13,
    lean_apply_14,
    lean_apply_15,
    lean_apply_16,
    lean_apply_2,
    lean_apply_3,
    lean_apply_4,
    lean_apply_5,
    lean_apply_6,
    lean_apply_7,
    lean_apply_8,
    lean_apply_9,
    lean_apply_m,
    lean_apply_n,
    lean_array_get_panic,
    lean_array_push,
    lean_array_set_panic,
    lean_big_int64_to_int,
    lean_big_int_to_nat,
    lean_big_size_t_to_int,
    lean_big_uint64_to_nat,
    lean_big_usize_to_nat,
    lean_byte_array_push,
    lean_compacted_region_read,
    lean_copy_byte_array,
    lean_copy_expand_array_nonlinear,
    lean_copy_float_array,
    lean_copy_sarray,
    lean_copy_sarray_nonlinear,
    lean_cstr_to_nat,
    lean_dec_ref_cold,
    lean_float32_of_nat,
    lean_float32_once_cold,
    lean_float_array_push,
    lean_float_of_nat,
    lean_float_once_cold,
    lean_free_object,
    lean_inc_heartbeat,
    lean_inc_ref_huge_n,
    lean_initialize_runtime_module,
    lean_int16_of_big_int,
    lean_int32_of_big_int,
    lean_int64_of_big_int,
    lean_int8_of_big_int,
    lean_int_big_add,
    lean_int_big_div,
    lean_int_big_ediv,
    lean_int_big_emod,
    lean_int_big_eq,
    lean_int_big_le,
    lean_int_big_lt,
    lean_int_big_mod,
    lean_int_big_mul,
    lean_int_big_neg,
    lean_int_big_nonneg,
    lean_int_big_sub,
    lean_internal_panic,
    lean_internal_panic_overflow,
    lean_io_result_show_error,
    lean_isize_of_big_int,
    lean_mark_mt,
    lean_mark_persistent,
    lean_mk_io_user_error,
    lean_mk_string_unchecked,
    lean_nat_big_add,
    lean_nat_big_div,
    lean_nat_big_eq,
    lean_nat_big_land,
    lean_nat_big_le,
    lean_nat_big_lor,
    lean_nat_big_lt,
    lean_nat_big_mod,
    lean_nat_big_mul,
    lean_nat_big_shiftr,
    lean_nat_big_sub,
    lean_nat_big_xor,
    lean_nat_overflow_mul,
    lean_obj_once_cold,
    lean_profileit,
    lean_sarray_ensure_capacity,
    lean_set_panic_messages,
    lean_string_eq_cold,
    lean_string_utf8_get_fast_cold,
    lean_string_utf8_next_fast_cold,
    lean_uint16_of_big_nat,
    lean_uint16_once_cold,
    lean_uint32_of_big_nat,
    lean_uint32_once_cold,
    lean_uint64_of_big_nat,
    lean_uint64_once_cold,
    lean_uint8_of_big_nat,
    lean_uint8_once_cold,
    lean_usize_of_big_nat,
    lean_usize_once_cold,
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 035 FR51: every function of the runtime that slean-ir calls, or code that it compiles, is given.
    #[test]
    fn the_runtime_that_slean_ir_calls_is_given() {
        // (the last is what an object file calls that initializes a module; nothing that runs here does)
        let of_slean_ir = |name: &&&str| name.starts_with("slean_") || **name == "lean_initialize";
        let called = slean_ir::jit::JIT_RUNTIME_IMPORTS
            .iter()
            .filter(|n| !of_slean_ir(n));
        let is_given = |name: &str| RUNTIME.iter().any(|given| given.0 == name);
        for name in called.chain(slean_ir::abi::CALLED) {
            assert!(is_given(name), "{name}");
        }
        // (each by the number of arguments that the code gives a closure: in no list, as the code puts these names together)
        for n in 1..=16 {
            assert!(is_given(&format!("lean_apply_{n}")), "lean_apply_{n}");
        }
    }
}
