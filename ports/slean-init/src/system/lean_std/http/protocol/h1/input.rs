//! Std/Http/Protocol/H1/Input.lean (Lean 4, Apache 2.0): the public constants compiled programs read, transcribed from
//! its IR by `cargo xtask const-check --emit` (spec 016, spec 035 FR10). Its types' derived
//! instances come from lean-types (`derived` in the crate's `lean_ports!`).

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor};
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Http.Protocol.H1.Input.0.Std.Http.Protocol.H1.LineScan.stop", module = "Std.Http.Protocol.H1.Input")] pub c_l_private_std_http_protocol_h1_input_0_std_http_protocol_h1_linescan_stop "_private.Std.Http.Protocol.H1.Input.0.Std.Http.Protocol.H1.LineScan.stop" = {
        let x_1 = c_l_private_std_http_protocol_h1_input_0_std_http_protocol_h1_linescan_stop_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_http_protocol_h1_input_0_std_http_protocol_h1_linescan_stop_closed_0 "_private.Std.Http.Protocol.H1.Input.0.Std.Http.Protocol.H1.LineScan.stop._closed_0" = {
        let x_1 = boxed(0);
        let x_2 = 0u8;
        let x_3 = 0u8;
        let x_4 = ctor(0, [x_1.clone(), x_1.clone()], 2).u8(0, x_3).u8(1, x_2).finish();
        x_4
    } }
}
