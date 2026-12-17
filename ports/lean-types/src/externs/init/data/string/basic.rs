lean_obj::import! {
    /// `ByteArray.validateUTF8`
    pub fn validate_utf8(b0: &lean_types::ByteArray) -> bool = "lean_string_validate_utf8";
    /// `String.Pos.Raw.prev`
    pub fn raw_prev(a0: &lean_obj::LString, a1: &lean_types::init::prelude::PosRaw) -> lean_types::init::prelude::PosRaw = "lean_string_utf8_prev";
    /// `String.Pos.Raw.next`
    pub fn raw_next(s0: &lean_obj::LString, p1: &lean_types::init::prelude::PosRaw) -> lean_types::init::prelude::PosRaw = "lean_string_utf8_next";
}
