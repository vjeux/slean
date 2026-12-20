//! Std/Http/Protocol/H1/Parser.lean (Lean 4, Apache 2.0): the public constants compiled programs read, transcribed from
//! its IR by `cargo xtask const-check --emit` (spec 016, spec 035 FR10).

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use crate::system::lean_std::http::data::method;
    use lean_obj::cst::{boxed, ctor, obj, s};
    use lean_obj::{LArray, Obj, Value as _};
    lean_obj::import! {
        fn f_lean_string_to_utf8(a0: lean_obj::Obj) -> lean_obj::Obj = "lean_string_to_utf8";
    }
    // `methodsByLength := Method.all.foldl (init := Array.replicate maxMethodLength #[])
    //   fun table method => let name := (toString method).toUTF8;
    //     table.modify name.size (·.push (name, method))`
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.methodsByLength", module = "Std.Http.Protocol.H1.Parser")] pub c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_methodsbylength "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.methodsByLength" = {
        let max_method_length = c_l_std_http_protocol_h1_maxmethodlength()
            .unbox()
            .expect("maxMethodLength is a small number");
        let mut table: Vec<Vec<Obj>> = vec![Vec::new(); max_method_length];
        let all = method::lean_consts::c_l_std_http_method_all();
        for method in LArray::<Obj>::cast_ref(&all).iter() {
            let index = method.unbox().expect("a Method is an enumeration");
            let name = method::METHOD_NAMES[index];
            // `Array.modify` leaves an array unchanged at an index past its end.
            if let Some(bucket) = table.get_mut(name.len()) {
                bucket.push(ctor(0, [f_lean_string_to_utf8(s(name)), method.clone()], 0).finish());
            }
        }
        obj(LArray::from_vec(table.into_iter().map(|b| obj(LArray::from_vec(b))).collect()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Protocol.H1.maxChunkSizeDigits", module = "Std.Http.Protocol.H1.Parser")] pub c_l_std_http_protocol_h1_maxchunksizedigits "Std.Http.Protocol.H1.maxChunkSizeDigits" = {
        let x_1 = boxed(16);
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Protocol.H1.maxMethodLength", module = "Std.Http.Protocol.H1.Parser")] pub c_l_std_http_protocol_h1_maxmethodlength "Std.Http.Protocol.H1.maxMethodLength" = {
        let x_1 = boxed(64);
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameAcceptEncoding", module = "Std.Http.Protocol.H1.Parser")] pub c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_nameacceptencoding "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameAcceptEncoding" = {
        let x_1 = c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_nameacceptencoding_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_nameacceptencoding_closed_0 "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameAcceptEncoding._closed_0" = {
        let x_1 = s("accept-encoding");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameAcceptLanguage", module = "Std.Http.Protocol.H1.Parser")] pub c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_nameacceptlanguage "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameAcceptLanguage" = {
        let x_1 = c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_nameacceptlanguage_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_nameacceptlanguage_closed_0 "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameAcceptLanguage._closed_0" = {
        let x_1 = s("accept-language");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameAcceptRanges", module = "Std.Http.Protocol.H1.Parser")] pub c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_nameacceptranges "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameAcceptRanges" = {
        let x_1 = c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_nameacceptranges_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_nameacceptranges_closed_0 "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameAcceptRanges._closed_0" = {
        let x_1 = s("accept-ranges");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameCacheControl", module = "Std.Http.Protocol.H1.Parser")] pub c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namecachecontrol "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameCacheControl" = {
        let x_1 = c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namecachecontrol_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namecachecontrol_closed_0 "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameCacheControl._closed_0" = {
        let x_1 = s("cache-control");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameContentDisposition", module = "Std.Http.Protocol.H1.Parser")] pub c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namecontentdisposition "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameContentDisposition" = {
        let x_1 = c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namecontentdisposition_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namecontentdisposition_closed_0 "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameContentDisposition._closed_0" = {
        let x_1 = s("content-disposition");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameDnt", module = "Std.Http.Protocol.H1.Parser")] pub c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namednt "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameDnt" = {
        let x_1 = c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namednt_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namednt_closed_0 "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameDnt._closed_0" = {
        let x_1 = s("dnt");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameEtag", module = "Std.Http.Protocol.H1.Parser")] pub c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_nameetag "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameEtag" = {
        let x_1 = c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_nameetag_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_nameetag_closed_0 "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameEtag._closed_0" = {
        let x_1 = s("etag");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameExpires", module = "Std.Http.Protocol.H1.Parser")] pub c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_nameexpires "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameExpires" = {
        let x_1 = c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_nameexpires_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_nameexpires_closed_0 "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameExpires._closed_0" = {
        let x_1 = s("expires");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.namePragma", module = "Std.Http.Protocol.H1.Parser")] pub c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namepragma "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.namePragma" = {
        let x_1 = c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namepragma_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namepragma_closed_0 "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.namePragma._closed_0" = {
        let x_1 = s("pragma");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.namePriority", module = "Std.Http.Protocol.H1.Parser")] pub c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namepriority "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.namePriority" = {
        let x_1 = c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namepriority_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namepriority_closed_0 "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.namePriority._closed_0" = {
        let x_1 = s("priority");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameRange", module = "Std.Http.Protocol.H1.Parser")] pub c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namerange "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameRange" = {
        let x_1 = c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namerange_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namerange_closed_0 "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameRange._closed_0" = {
        let x_1 = s("range");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameSecFetchDest", module = "Std.Http.Protocol.H1.Parser")] pub c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namesecfetchdest "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameSecFetchDest" = {
        let x_1 = c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namesecfetchdest_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namesecfetchdest_closed_0 "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameSecFetchDest._closed_0" = {
        let x_1 = s("sec-fetch-dest");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameSecFetchMode", module = "Std.Http.Protocol.H1.Parser")] pub c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namesecfetchmode "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameSecFetchMode" = {
        let x_1 = c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namesecfetchmode_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namesecfetchmode_closed_0 "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameSecFetchMode._closed_0" = {
        let x_1 = s("sec-fetch-mode");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameSecFetchSite", module = "Std.Http.Protocol.H1.Parser")] pub c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namesecfetchsite "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameSecFetchSite" = {
        let x_1 = c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namesecfetchsite_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namesecfetchsite_closed_0 "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameSecFetchSite._closed_0" = {
        let x_1 = s("sec-fetch-site");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameSecFetchUser", module = "Std.Http.Protocol.H1.Parser")] pub c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namesecfetchuser "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameSecFetchUser" = {
        let x_1 = c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namesecfetchuser_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namesecfetchuser_closed_0 "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameSecFetchUser._closed_0" = {
        let x_1 = s("sec-fetch-user");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameTe", module = "Std.Http.Protocol.H1.Parser")] pub c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namete "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameTe" = {
        let x_1 = c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namete_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namete_closed_0 "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameTe._closed_0" = {
        let x_1 = s("te");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameTrailer", module = "Std.Http.Protocol.H1.Parser")] pub c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_nametrailer "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameTrailer" = {
        let x_1 = c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_nametrailer_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_nametrailer_closed_0 "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameTrailer._closed_0" = {
        let x_1 = s("trailer");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameUpgrade", module = "Std.Http.Protocol.H1.Parser")] pub c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_nameupgrade "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameUpgrade" = {
        let x_1 = c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_nameupgrade_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_nameupgrade_closed_0 "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameUpgrade._closed_0" = {
        let x_1 = s("upgrade");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameUpgradeInsecureRequests", module = "Std.Http.Protocol.H1.Parser")] pub c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_nameupgradeinsecurerequests "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameUpgradeInsecureRequests" = {
        let x_1 = c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_nameupgradeinsecurerequests_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_nameupgradeinsecurerequests_closed_0 "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameUpgradeInsecureRequests._closed_0" = {
        let x_1 = s("upgrade-insecure-requests");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameVary", module = "Std.Http.Protocol.H1.Parser")] pub c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namevary "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameVary" = {
        let x_1 = c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namevary_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namevary_closed_0 "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameVary._closed_0" = {
        let x_1 = s("vary");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameXForwardedFor", module = "Std.Http.Protocol.H1.Parser")] pub c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namexforwardedfor "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameXForwardedFor" = {
        let x_1 = c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namexforwardedfor_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_http_protocol_h1_parser_0_std_http_protocol_h1_namexforwardedfor_closed_0 "_private.Std.Http.Protocol.H1.Parser.0.Std.Http.Protocol.H1.nameXForwardedFor._closed_0" = {
        let x_1 = s("x-forwarded-for");
        x_1
    } }
}
