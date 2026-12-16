//! Multi-version C-ABI compatibility entry trampolines for `slean-elab-decl` (spec 036 FR2, FR4).

#![forbid(unsafe_code)]

slean_version::if_lt_4_36! {
    use lean_obj::LString;
    use lean_types::init::system::io_error::Error as IoErr;
    use lean_types::lean_std::r#async::tcp::Client;

    pub fn idbg_send_msg(client: &Client, msg: &LString) -> core::result::Result<(), IoErr> {
        crate::elab_decl::idbg::send_msg(client, msg.clone())
    }
}
