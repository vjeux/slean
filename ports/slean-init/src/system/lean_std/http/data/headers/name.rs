//! Std/Http/Data/Headers/Name.lean (Lean 4, Apache 2.0): the `ToString` and `Encode .v11`
//! instances' compiler-made functions, and the public constants compiled programs read,
//! transcribed from its IR by `cargo xtask const-check --emit` (spec 016, spec 035 FR10). A
//! `Header.Name` is its lowercase `value` (its other fields are proofs).

use lean_obj::sarray::LByteArray;
use lean_obj::{Int, LString, Nat};
use lean_types::init::data::format::basic::{FlattenBehavior, Format, FormatApi as _};

/// `instance : ToString Name`'s `toString name := name.toCanonical` (compiler-made `_lam_1`):
/// each `-`-separated part capitalized (`String.capitalize`, ASCII), joined by `-`.
#[lean_obj::lean_export("Std.Http.Header.Name.instToString._lam_1")]
pub fn name_inst_to_string_lam_1(name: LString) -> LString {
    let parts: Vec<String> = name
        .as_str()
        .split('-')
        .map(|part| {
            let mut chars = part.chars();
            match chars.next() {
                Some(c) => c.to_ascii_uppercase().to_string() + chars.as_str(),
                None => String::new(),
            }
        })
        .collect();
    LString::new(&parts.join("-"))
}

/// `instance : Encode .v11 Name`'s `encode out name` (compiler-made `_lam_0`, its `go` inlined):
/// the canonical spelling's bytes, each byte after a `-` (and the first) in ASCII upper case.
#[lean_obj::lean_export("Std.Http.Header.Name.instEncodeV11._lam_0", boxed)]
pub fn name_inst_encode_v11_lam_0(out: LByteArray, name: &LString) -> LByteArray {
    let mut upper = true;
    name.as_str().bytes().fold(out, |out, b| {
        let byte = if upper { b.to_ascii_uppercase() } else { b };
        upper = b == b'-';
        out.push(byte)
    })
}

/// `deriving Repr`'s `instReprName.repr name prec` (its `_redArg` drops `prec`):
/// `{ value := "…", isValidHeaderValue := _, isLowerCase := _ }`, laid out as the derived
/// structure `Repr` lays it out (the proofs as `_`).
#[lean_obj::lean_export("Std.Http.Header.instReprName.repr", boxed, red_arg(x0))]
pub fn inst_repr_name_repr(name: LString, _prec: &Nat) -> Format {
    let text = |s: &str| Format::text(LString::new(s));
    let value = Format::group(
        Format::nest(
            Int::from_i64(9),
            Format::text(crate::core_data::init::data::repr::string_quote(name)),
        ),
        FlattenBehavior::AllOrNone,
    );
    let mut fields = Format::append(
        Format::append(Format::append(Format::nil(), text("value")), text(" := ")),
        value,
    );
    for proof in ["isValidHeaderValue", "isLowerCase"] {
        fields = Format::append(fields, text(","));
        fields = Format::append(fields, Format::line());
        fields = Format::append(fields, text(proof));
        fields = Format::append(fields, text(" := "));
        fields = Format::append(fields, text("_"));
    }
    let body = Format::append(Format::append(text("{ "), fields), text(" }"));
    Format::group(
        Format::nest(Int::from_i64(2), body),
        FlattenBehavior::AllOrNone,
    )
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        pap fn p_l_std_http_header_instreprname_repr_boxed_0() -> lean_obj::closure::Closure = "l_Std_Http_Header_instReprName_repr___boxed" / 2;
        pap fn p_l_std_http_header_name_instencodev11_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Http_Header_Name_instEncodeV11___lam__0___boxed" / 2;
        pap fn p_l_std_http_header_name_insttostring_lam_1_0() -> lean_obj::closure::Closure = "l_Std_Http_Header_Name_instToString___lam__1" / 1;
        pap fn p_l_string_deceq_boxed_0() -> lean_obj::closure::Closure = "l_String_decEq___boxed" / 2;
        pap fn p_l_string_hash_boxed_0() -> lean_obj::closure::Closure = "l_String_hash___boxed" / 1;
    }
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.proxyAuthenticate", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_proxyauthenticate "Std.Http.Header.Name.proxyAuthenticate" = {
        let x_1 = c_l_std_http_header_name_proxyauthenticate_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_proxyauthenticate_closed_0 "Std.Http.Header.Name.proxyAuthenticate._closed_0" = {
        let x_1 = s("proxy-authenticate");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.wwwAuthenticate", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_wwwauthenticate "Std.Http.Header.Name.wwwAuthenticate" = {
        let x_1 = c_l_std_http_header_name_wwwauthenticate_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_wwwauthenticate_closed_0 "Std.Http.Header.Name.wwwAuthenticate._closed_0" = {
        let x_1 = s("www-authenticate");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.isLowerCase._autoParam", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_islowercase_autoparam "Std.Http.Header.Name.isLowerCase._autoParam" = {
        let x_1 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_26();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.isValidHeaderValue._autoParam", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_isvalidheadervalue_autoparam "Std.Http.Header.Name.isValidHeaderValue._autoParam" = {
        let x_1 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_26();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_0 "Std.Http.Header.Name.isValidHeaderValue._autoParam._closed_0" = {
        let x_1 = s("Lean");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_1 "Std.Http.Header.Name.isValidHeaderValue._autoParam._closed_1" = {
        let x_1 = s("Parser");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_10 "Std.Http.Header.Name.isValidHeaderValue._autoParam._closed_10" = {
        let x_1 = s("decide");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_11 "Std.Http.Header.Name.isValidHeaderValue._autoParam._closed_11" = {
        let x_1 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_10();
        let x_2 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_2();
        let x_3 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_1();
        let x_4 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_12 "Std.Http.Header.Name.isValidHeaderValue._autoParam._closed_12" = {
        let x_1 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_10();
        let x_2 = f_l_lean_mkatom(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_13 "Std.Http.Header.Name.isValidHeaderValue._autoParam._closed_13" = {
        let x_1 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_12();
        let x_2 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_14 "Std.Http.Header.Name.isValidHeaderValue._autoParam._closed_14" = {
        let x_1 = s("optConfig");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_15 "Std.Http.Header.Name.isValidHeaderValue._autoParam._closed_15" = {
        let x_1 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_14();
        let x_2 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_2();
        let x_3 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_1();
        let x_4 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_16 "Std.Http.Header.Name.isValidHeaderValue._autoParam._closed_16" = {
        let x_1 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_5();
        let x_2 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_9();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_17 "Std.Http.Header.Name.isValidHeaderValue._autoParam._closed_17" = {
        let x_1 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_16();
        let x_2 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_18 "Std.Http.Header.Name.isValidHeaderValue._autoParam._closed_18" = {
        let x_1 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_17();
        let x_2 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_15();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_19 "Std.Http.Header.Name.isValidHeaderValue._autoParam._closed_19" = {
        let x_1 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_18();
        let x_2 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_13();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_2 "Std.Http.Header.Name.isValidHeaderValue._autoParam._closed_2" = {
        let x_1 = s("Tactic");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_20 "Std.Http.Header.Name.isValidHeaderValue._autoParam._closed_20" = {
        let x_1 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_19();
        let x_2 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_11();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_21 "Std.Http.Header.Name.isValidHeaderValue._autoParam._closed_21" = {
        let x_1 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_20();
        let x_2 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_22 "Std.Http.Header.Name.isValidHeaderValue._autoParam._closed_22" = {
        let x_1 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_21();
        let x_2 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_9();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_23 "Std.Http.Header.Name.isValidHeaderValue._autoParam._closed_23" = {
        let x_1 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_22();
        let x_2 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_24 "Std.Http.Header.Name.isValidHeaderValue._autoParam._closed_24" = {
        let x_1 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_23();
        let x_2 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_7();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_25 "Std.Http.Header.Name.isValidHeaderValue._autoParam._closed_25" = {
        let x_1 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_24();
        let x_2 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_26 "Std.Http.Header.Name.isValidHeaderValue._autoParam._closed_26" = {
        let x_1 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_25();
        let x_2 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_4();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_3 "Std.Http.Header.Name.isValidHeaderValue._autoParam._closed_3" = {
        let x_1 = s("tacticSeq");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_4 "Std.Http.Header.Name.isValidHeaderValue._autoParam._closed_4" = {
        let x_1 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_3();
        let x_2 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_2();
        let x_3 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_1();
        let x_4 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_5 "Std.Http.Header.Name.isValidHeaderValue._autoParam._closed_5" = {
        let x_2 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_6 "Std.Http.Header.Name.isValidHeaderValue._autoParam._closed_6" = {
        let x_1 = s("tacticSeq1Indented");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_7 "Std.Http.Header.Name.isValidHeaderValue._autoParam._closed_7" = {
        let x_1 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_6();
        let x_2 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_2();
        let x_3 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_1();
        let x_4 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_8 "Std.Http.Header.Name.isValidHeaderValue._autoParam._closed_8" = {
        let x_1 = s("null");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_9 "Std.Http.Header.Name.isValidHeaderValue._autoParam._closed_9" = {
        let x_1 = c_l_std_http_header_name_isvalidheadervalue_autoparam_closed_8();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.accept", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_accept "Std.Http.Header.Name.accept" = {
        let x_1 = c_l_std_http_header_name_accept_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_accept_closed_0 "Std.Http.Header.Name.accept._closed_0" = {
        let x_1 = s("accept");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.authorization", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_authorization "Std.Http.Header.Name.authorization" = {
        let x_1 = c_l_std_http_header_name_authorization_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_authorization_closed_0 "Std.Http.Header.Name.authorization._closed_0" = {
        let x_1 = s("authorization");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.connection", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_connection "Std.Http.Header.Name.connection" = {
        let x_1 = c_l_std_http_header_name_connection_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_connection_closed_0 "Std.Http.Header.Name.connection._closed_0" = {
        let x_1 = s("connection");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.contentEncoding", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_contentencoding "Std.Http.Header.Name.contentEncoding" = {
        let x_1 = c_l_std_http_header_name_contentencoding_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_contentencoding_closed_0 "Std.Http.Header.Name.contentEncoding._closed_0" = {
        let x_1 = s("content-encoding");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.contentLanguage", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_contentlanguage "Std.Http.Header.Name.contentLanguage" = {
        let x_1 = c_l_std_http_header_name_contentlanguage_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_contentlanguage_closed_0 "Std.Http.Header.Name.contentLanguage._closed_0" = {
        let x_1 = s("content-language");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.contentLength", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_contentlength "Std.Http.Header.Name.contentLength" = {
        let x_1 = c_l_std_http_header_name_contentlength_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_contentlength_closed_0 "Std.Http.Header.Name.contentLength._closed_0" = {
        let x_1 = s("content-length");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.contentLocation", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_contentlocation "Std.Http.Header.Name.contentLocation" = {
        let x_1 = c_l_std_http_header_name_contentlocation_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_contentlocation_closed_0 "Std.Http.Header.Name.contentLocation._closed_0" = {
        let x_1 = s("content-location");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.contentType", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_contenttype "Std.Http.Header.Name.contentType" = {
        let x_1 = c_l_std_http_header_name_contenttype_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_contenttype_closed_0 "Std.Http.Header.Name.contentType._closed_0" = {
        let x_1 = s("content-type");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.cookie", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_cookie "Std.Http.Header.Name.cookie" = {
        let x_1 = c_l_std_http_header_name_cookie_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_cookie_closed_0 "Std.Http.Header.Name.cookie._closed_0" = {
        let x_1 = s("cookie");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.date", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_date "Std.Http.Header.Name.date" = {
        let x_1 = c_l_std_http_header_name_date_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_date_closed_0 "Std.Http.Header.Name.date._closed_0" = {
        let x_1 = s("date");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.expect", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_expect "Std.Http.Header.Name.expect" = {
        let x_1 = c_l_std_http_header_name_expect_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_expect_closed_0 "Std.Http.Header.Name.expect._closed_0" = {
        let x_1 = s("expect");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.host", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_host "Std.Http.Header.Name.host" = {
        let x_1 = c_l_std_http_header_name_host_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_host_closed_0 "Std.Http.Header.Name.host._closed_0" = {
        let x_1 = s("host");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.ifModifiedSince", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_ifmodifiedsince "Std.Http.Header.Name.ifModifiedSince" = {
        let x_1 = c_l_std_http_header_name_ifmodifiedsince_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_ifmodifiedsince_closed_0 "Std.Http.Header.Name.ifModifiedSince._closed_0" = {
        let x_1 = s("if-modified-since");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.ifNoneMatch", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_ifnonematch "Std.Http.Header.Name.ifNoneMatch" = {
        let x_1 = c_l_std_http_header_name_ifnonematch_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_ifnonematch_closed_0 "Std.Http.Header.Name.ifNoneMatch._closed_0" = {
        let x_1 = s("if-none-match");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.instBEq", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_instbeq "Std.Http.Header.Name.instBEq" = {
        let x_1 = c_l_std_http_header_name_instbeq_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_instbeq_closed_0 "Std.Http.Header.Name.instBEq._closed_0" = {
        let x_1 = obj(p_l_string_deceq_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.instEncodeV11", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_instencodev11 "Std.Http.Header.Name.instEncodeV11" = {
        let x_1 = c_l_std_http_header_name_instencodev11_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_instencodev11_closed_0 "Std.Http.Header.Name.instEncodeV11._closed_0" = {
        let x_1 = obj(p_l_std_http_header_name_instencodev11_lam_0_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.instHashable", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_insthashable "Std.Http.Header.Name.instHashable" = {
        let x_1 = c_l_std_http_header_name_insthashable_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_insthashable_closed_0 "Std.Http.Header.Name.instHashable._closed_0" = {
        let x_1 = obj(p_l_string_hash_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.instInhabited", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_instinhabited "Std.Http.Header.Name.instInhabited" = {
        let x_1 = c_l_std_http_header_instreprname_repr_redarg_closed_12();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.instToString", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_insttostring "Std.Http.Header.Name.instToString" = {
        let x_1 = c_l_std_http_header_name_insttostring_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_insttostring_closed_0 "Std.Http.Header.Name.instToString._closed_0" = {
        let x_1 = obj(p_l_std_http_header_name_insttostring_lam_1_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.keepAlive", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_keepalive "Std.Http.Header.Name.keepAlive" = {
        let x_1 = c_l_std_http_header_name_keepalive_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_keepalive_closed_0 "Std.Http.Header.Name.keepAlive._closed_0" = {
        let x_1 = s("keep-alive");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.lastModified", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_lastmodified "Std.Http.Header.Name.lastModified" = {
        let x_1 = c_l_std_http_header_name_lastmodified_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_lastmodified_closed_0 "Std.Http.Header.Name.lastModified._closed_0" = {
        let x_1 = s("last-modified");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.location", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_location "Std.Http.Header.Name.location" = {
        let x_1 = c_l_std_http_header_name_location_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_location_closed_0 "Std.Http.Header.Name.location._closed_0" = {
        let x_1 = s("location");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.origin", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_origin "Std.Http.Header.Name.origin" = {
        let x_1 = c_l_std_http_header_name_origin_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_origin_closed_0 "Std.Http.Header.Name.origin._closed_0" = {
        let x_1 = s("origin");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.proxyAuthorization", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_proxyauthorization "Std.Http.Header.Name.proxyAuthorization" = {
        let x_1 = c_l_std_http_header_name_proxyauthorization_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_proxyauthorization_closed_0 "Std.Http.Header.Name.proxyAuthorization._closed_0" = {
        let x_1 = s("proxy-authorization");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.referer", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_referer "Std.Http.Header.Name.referer" = {
        let x_1 = c_l_std_http_header_name_referer_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_referer_closed_0 "Std.Http.Header.Name.referer._closed_0" = {
        let x_1 = s("referer");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.server", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_server "Std.Http.Header.Name.server" = {
        let x_1 = c_l_std_http_header_name_server_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_server_closed_0 "Std.Http.Header.Name.server._closed_0" = {
        let x_1 = s("server");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.setCookie", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_setcookie "Std.Http.Header.Name.setCookie" = {
        let x_1 = c_l_std_http_header_name_setcookie_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_setcookie_closed_0 "Std.Http.Header.Name.setCookie._closed_0" = {
        let x_1 = s("set-cookie");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.transferEncoding", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_transferencoding "Std.Http.Header.Name.transferEncoding" = {
        let x_1 = c_l_std_http_header_name_transferencoding_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_transferencoding_closed_0 "Std.Http.Header.Name.transferEncoding._closed_0" = {
        let x_1 = s("transfer-encoding");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.Name.userAgent", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_name_useragent "Std.Http.Header.Name.userAgent" = {
        let x_1 = c_l_std_http_header_name_useragent_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_name_useragent_closed_0 "Std.Http.Header.Name.userAgent._closed_0" = {
        let x_1 = s("user-agent");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Header.instReprName", module = "Std.Http.Data.Headers.Name")] pub c_l_std_http_header_instreprname "Std.Http.Header.instReprName" = {
        let x_1 = c_l_std_http_header_instreprname_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_instreprname_closed_0 "Std.Http.Header.instReprName._closed_0" = {
        let x_1 = obj(p_l_std_http_header_instreprname_repr_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_header_instreprname_repr_redarg_closed_12 "Std.Http.Header.instReprName.repr._redArg._closed_12" = {
        let x_1 = s("_");
        x_1
    } }
}
