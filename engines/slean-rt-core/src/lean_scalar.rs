// Included into `lean.rs`: boxing of scalars and the unsigned fixed-width integer operations of
// `lean.h`. (The signed IntN and Float operations follow in a later commit.)

uint_of_nat! {
    lean_uint8_of_nat, lean_uint8_of_big_nat: u8,
    lean_uint16_of_nat, lean_uint16_of_big_nat: u16,
    lean_uint32_of_nat, lean_uint32_of_big_nat: u32,
}

uint_ops!(u8, 8, lean_uint8_of_nat, lean_uint8_of_nat_mk, lean_uint8_to_nat,
    lean_uint8_add, lean_uint8_sub, lean_uint8_mul, lean_uint8_div, lean_uint8_mod, lean_uint8_land,
    lean_uint8_lor, lean_uint8_xor, lean_uint8_shift_left, lean_uint8_shift_right, lean_uint8_complement,
    lean_uint8_neg, lean_uint8_log2, lean_uint8_dec_eq, lean_uint8_dec_lt, lean_uint8_dec_le);
uint_ops!(u16, 16, lean_uint16_of_nat, lean_uint16_of_nat_mk, lean_uint16_to_nat,
    lean_uint16_add, lean_uint16_sub, lean_uint16_mul, lean_uint16_div, lean_uint16_mod, lean_uint16_land,
    lean_uint16_lor, lean_uint16_xor, lean_uint16_shift_left, lean_uint16_shift_right, lean_uint16_complement,
    lean_uint16_neg, lean_uint16_log2, lean_uint16_dec_eq, lean_uint16_dec_lt, lean_uint16_dec_le);
uint_ops!(u32, 32, lean_uint32_of_nat, lean_uint32_of_nat_mk, lean_uint32_to_nat,
    lean_uint32_add, lean_uint32_sub, lean_uint32_mul, lean_uint32_div, lean_uint32_mod, lean_uint32_land,
    lean_uint32_lor, lean_uint32_xor, lean_uint32_shift_left, lean_uint32_shift_right, lean_uint32_complement,
    lean_uint32_neg, lean_uint32_log2, lean_uint32_dec_eq, lean_uint32_dec_lt, lean_uint32_dec_le);
