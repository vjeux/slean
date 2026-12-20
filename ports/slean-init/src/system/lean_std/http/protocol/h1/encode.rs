//! Std/Http/Protocol/H1/Encode.lean (Lean 4, Apache 2.0): the public constants compiled programs read, transcribed from
//! its IR by `cargo xtask const-check --emit` (spec 016, spec 035 FR10).

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::s;
    lean_obj::import! {
        fn f_lean_string_to_utf8(a0: lean_obj::Obj) -> lean_obj::Obj = "lean_string_to_utf8";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Protocol.H1.Encode.contentLengthPrefix", module = "Std.Http.Protocol.H1.Encode")] pub c_l_std_http_protocol_h1_encode_contentlengthprefix "Std.Http.Protocol.H1.Encode.contentLengthPrefix" = {
        let x_1 = c_l_std_http_protocol_h1_encode_contentlengthprefix_closed_1();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_protocol_h1_encode_contentlengthprefix_closed_0 "Std.Http.Protocol.H1.Encode.contentLengthPrefix._closed_0" = {
        let x_1 = s("Content-Length: ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_protocol_h1_encode_contentlengthprefix_closed_1 "Std.Http.Protocol.H1.Encode.contentLengthPrefix._closed_1" = {
        let x_1 = c_l_std_http_protocol_h1_encode_contentlengthprefix_closed_0();
        let x_2 = f_lean_string_to_utf8(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Protocol.H1.Encode.okStatusLine", module = "Std.Http.Protocol.H1.Encode")] pub c_l_std_http_protocol_h1_encode_okstatusline "Std.Http.Protocol.H1.Encode.okStatusLine" = {
        let x_1 = c_l_std_http_protocol_h1_encode_okstatusline_closed_1();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_protocol_h1_encode_okstatusline_closed_0 "Std.Http.Protocol.H1.Encode.okStatusLine._closed_0" = {
        let x_1 = s("HTTP/1.1 200 OK\r\n");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_protocol_h1_encode_okstatusline_closed_1 "Std.Http.Protocol.H1.Encode.okStatusLine._closed_1" = {
        let x_1 = c_l_std_http_protocol_h1_encode_okstatusline_closed_0();
        let x_2 = f_lean_string_to_utf8(x_1.clone());
        x_2
    } }
}
