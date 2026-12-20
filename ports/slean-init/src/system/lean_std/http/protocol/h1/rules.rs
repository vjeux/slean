//! Std/Http/Protocol/H1/Rules.lean (Lean 4, Apache 2.0): the public constants compiled programs read, transcribed from
//! its IR by `cargo xtask const-check --emit` (spec 016, spec 035 FR10).

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, s};
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Protocol.H1.Rules.framingMismatchError", module = "Std.Http.Protocol.H1.Rules")] pub c_l_std_http_protocol_h1_rules_framingmismatcherror "Std.Http.Protocol.H1.Rules.framingMismatchError" = {
        let x_1 = c_l_std_http_protocol_h1_rules_framingmismatcherror_closed_1();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_protocol_h1_rules_framingmismatcherror_closed_0 "Std.Http.Protocol.H1.Rules.framingMismatchError._closed_0" = {
        let x_1 = s("Content-Length or Transfer-Encoding contradicts the body");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_protocol_h1_rules_framingmismatcherror_closed_1 "Std.Http.Protocol.H1.Rules.framingMismatchError._closed_1" = {
        let x_1 = c_l_std_http_protocol_h1_rules_framingmismatcherror_closed_0();
        let x_2 = ctor(13, [x_1.clone()], 0).finish();
        x_2
    } }
}
