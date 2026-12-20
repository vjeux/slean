//! Std/Http/Data/Method.lean (Lean 4, Apache 2.0): the `ToString` and `Encode .v11` instances'
//! compiler-made functions, and the public constants compiled programs read, transcribed from its
//! IR by `cargo xtask const-check --emit` (spec 016, spec 035 FR10). `Method`'s derived `BEq`
//! and `Repr` come from lean-types (`derived` in the crate's `lean_ports!`).

use lean_obj::LString;
use lean_obj::sarray::LByteArray;

/// `toString` of each `Method`, by constructor index (`instance : ToString Method`); compiled
/// code passes a `Method` as its constructor index.
pub const METHOD_NAMES: [&str; 40] = [
    "ACL",
    "BASELINE-CONTROL",
    "BIND",
    "CHECKIN",
    "CHECKOUT",
    "CONNECT",
    "COPY",
    "DELETE",
    "GET",
    "HEAD",
    "LABEL",
    "LINK",
    "LOCK",
    "MERGE",
    "MKACTIVITY",
    "MKCALENDAR",
    "MKCOL",
    "MKREDIRECTREF",
    "MKWORKSPACE",
    "MOVE",
    "OPTIONS",
    "ORDERPATCH",
    "PATCH",
    "POST",
    "PRI",
    "PROPFIND",
    "PROPPATCH",
    "PUT",
    "QUERY",
    "REBIND",
    "REPORT",
    "SEARCH",
    "TRACE",
    "UNBIND",
    "UNCHECKOUT",
    "UNLINK",
    "UNLOCK",
    "UPDATE",
    "UPDATEREDIRECTREF",
    "VERSION-CONTROL",
];

/// `instance : ToString Method`'s `toString` (compiler-made `_lam_0`).
#[lean_obj::lean_export("Std.Http.Method.instToString._lam_0", boxed)]
pub fn method_inst_to_string_lam_0(method: u8) -> LString {
    LString::new(METHOD_NAMES[method as usize])
}

/// `instance : Encode .v11 Method`'s `encode out method := out ++ toString method` (compiler-made
/// `_lam_0`).
#[lean_obj::lean_export("Std.Http.Method.instEncodeV11._lam_0", boxed)]
pub fn method_inst_encode_v11_lam_0(out: LByteArray, method: u8) -> LByteArray {
    METHOD_NAMES[method as usize]
        .bytes()
        .fold(out, |out, b| out.push(b))
}
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, obj};
    lean_obj::import! {
        pap fn p_l_std_http_method_instencodev11_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Http_Method_instEncodeV11___lam__0___boxed" / 2;
        pap fn p_l_std_http_method_insttostring_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Http_Method_instToString___lam__0___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Method.instEncodeV11", module = "Std.Http.Data.Method")] pub c_l_std_http_method_instencodev11 "Std.Http.Method.instEncodeV11" = {
        let x_1 = c_l_std_http_method_instencodev11_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_method_instencodev11_closed_0 "Std.Http.Method.instEncodeV11._closed_0" = {
        let x_1 = obj(p_l_std_http_method_instencodev11_lam_0_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Method.instToString", module = "Std.Http.Data.Method")] pub c_l_std_http_method_insttostring "Std.Http.Method.instToString" = {
        let x_1 = c_l_std_http_method_insttostring_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_method_insttostring_closed_0 "Std.Http.Method.instToString._closed_0" = {
        let x_1 = obj(p_l_std_http_method_insttostring_lam_0_boxed_0());
        x_1
    } }
    #[lean_obj::lean_export("Std.Http.instInhabitedMethod", module = "Std.Http.Data.Method")]
    pub fn c_l_std_http_instinhabitedmethod() -> u8 {
        0u8
    }
    #[lean_obj::lean_export(
        "Std.Http.instInhabitedMethod.default",
        module = "Std.Http.Data.Method"
    )]
    pub fn c_l_std_http_instinhabitedmethod_default() -> u8 {
        0u8
    }
    // `Method.all`: every method, the most commonly used first.
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Method.all", module = "Std.Http.Data.Method")] pub c_l_std_http_method_all "Std.Http.Method.all" = {
        use lean_types::lean_std::http::data::method::Method as M;
        let all = [
            M::Get,
            M::Post,
            M::Head,
            M::Put,
            M::Delete,
            M::Patch,
            M::Options,
            M::Connect,
            M::Trace,
            M::Query,
            M::Acl,
            M::BaselineControl,
            M::Bind,
            M::Checkin,
            M::Checkout,
            M::Copy,
            M::Label,
            M::Link,
            M::Lock,
            M::Merge,
            M::Mkactivity,
            M::Mkcalendar,
            M::Mkcol,
            M::Mkredirectref,
            M::Mkworkspace,
            M::Move,
            M::Orderpatch,
            M::Pri,
            M::Propfind,
            M::Proppatch,
            M::Rebind,
            M::Report,
            M::Search,
            M::Unbind,
            M::Uncheckout,
            M::Unlink,
            M::Unlock,
            M::Update,
            M::Updateredirectref,
            M::VersionControl,
        ];
        obj(lean_obj::LArray::<lean_obj::Obj>::from_vec(all.iter().map(|&m| boxed(m as usize)).collect()))
    } }
}
