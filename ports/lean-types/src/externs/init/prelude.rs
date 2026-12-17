lean_obj::import! {
    /// `ByteArray.mk`
    pub fn byte_array_mk(data0: lean_obj::LArray<lean_types::Boxed<u8>>) -> lean_types::ByteArray = "lean_byte_array_mk";
    /// `Lean.Name.mkNum`
    pub fn mk_num(p0: lean_types::init::prelude::Name, v1: lean_obj::Nat) -> lean_types::init::prelude::Name = "lean_name_mk_numeral";
    /// `String.hash`
    pub fn hash(s0: &lean_obj::LString) -> u64 = "lean_string_hash";
    /// `String.toByteArray`
    pub fn string_to_byte_array(self_0: lean_obj::LString) -> lean_types::ByteArray = "lean_string_to_utf8";
    /// `Lean.Name.mkStr`
    pub fn mk_str(p0: lean_types::init::prelude::Name, s1: lean_obj::LString) -> lean_types::init::prelude::Name = "lean_name_mk_string";
    /// `Lean.Name.beq`
    pub fn name_beq(a0: &lean_types::init::prelude::Name, a1: &lean_types::init::prelude::Name) -> bool = "lean_name_eq";
    /// `ByteArray.data`
    pub fn data(self_0: lean_types::ByteArray) -> lean_obj::LArray<lean_types::Boxed<u8>> = "lean_byte_array_data";
    /// `Nat.pow`
    pub fn pow(m0: &lean_obj::Nat, a1: &lean_obj::Nat) -> lean_obj::Nat = "lean_nat_pow";
    /// `panicCore`
    pub fn panic_core<T0: lean_obj::Value>(inst1: &lean_types::init::prelude::Inhabited<T0>, msg2: lean_obj::LString) -> T0 = "lean_panic_fn_borrowed";
    /// `String.ofByteArray`
    pub fn of_byte_array(to_byte_array0: lean_types::ByteArray) -> lean_obj::LString = "lean_string_from_utf8_unchecked";
}
