lean_obj::import! {
    /// `IO.userError`
    pub fn user_error(s0: lean_obj::LString) -> lean_types::init::system::io_error::Error = "lean_mk_io_user_error";
    /// `IO.Error.toString`
    pub fn to_string(a0: lean_types::init::system::io_error::Error) -> lean_obj::LString = "lean_io_error_to_string";
}
