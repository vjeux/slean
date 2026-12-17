//! `Init.System.Uri` (src/Init/System/Uri.lean): `file://` URIs of paths and their `%HH`
//! escapes.

use lean_obj::{LString, Nat};
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use lean_types::{Option, OptionApi as _};

/// `UriEscape.rfc3986ReservedChars`.
const RESERVED: [char; 19] = [
    ';', ':', '?', '#', '[', ']', '@', '&', '=', '+', '$', ',', '!', '\'', '(', ')', '*', '%', ' ',
];

/// `decodeUri.hexDigitToUInt8?` (private).
fn hex_digit(c: u8) -> std::option::Option<u8> {
    match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        b'A'..=b'F' => Some(c - b'A' + 10),
        _ => None,
    }
}

/// `decodeUri` on bytes: each `%HH` decoded; a `%` not followed by two hex digits keeps its bytes
/// (and the one or two after it).
fn decode(raw: &[u8]) -> Vec<u8> {
    let len = raw.len();
    let mut out = Vec::with_capacity(len);
    let mut i = 0;
    while i < len {
        let c = raw[i];
        if c == b'%' && i + 1 < len {
            let h1 = raw[i + 1];
            match hex_digit(h1) {
                Some(d1) if i + 2 < len => {
                    let h2 = raw[i + 2];
                    match hex_digit(h2) {
                        Some(d2) => out.push(d1 * 16 + d2),
                        None => out.extend([c, h1, h2]),
                    }
                    i += 3;
                }
                _ => {
                    out.extend([c, h1]);
                    i += 2;
                }
            }
        } else {
            out.push(c);
            i += 1;
        }
    }
    out
}

/// `System.Uri.UriEscape.decodeUri uri`: `%HH` escapes decoded (a sequence of them may encode one
/// character in UTF-8); `String.fromUTF8!` panics on bytes that are not UTF-8, giving `""`.
#[lean_obj::lean_export("System.Uri.UriEscape.decodeUri")]
pub fn decode_uri(uri: LString) -> LString {
    match String::from_utf8(decode(uri.as_str().as_bytes())) {
        Ok(s) => LString::new(&s),
        Err(_) => {
            // `String.fromUTF8!` (inlined): `panic! "invalid UTF-8 string"`
            let msg = crate::system::init::util::mk_panic_message_with_decl(
                &LString::new("Init.Data.String.Basic"),
                &LString::new("String.fromUTF8!"),
                Nat::small(193),
                Nat::small(46),
                &LString::new("invalid UTF-8 string"),
            );
            use lean_types::init::prelude::{Inhabited, InhabitedApi as _};
            let d = Inhabited::<LString>::mk(LString::new(""));
            ::lean_obj::retype(crate::core_data::init::prelude::panic(
                ::lean_obj::retype_ref(&d),
                msg,
            ))
        }
    }
}

/// `System.Uri.unescapeUri s`: `UriEscape.decodeUri s`.
#[lean_obj::lean_export("System.Uri.unescapeUri")]
pub fn unescape_uri(s: LString) -> LString {
    decode_uri(s)
}

/// `UriEscape.uriEscapeAsciiChar c`, appended to `out`: a reserved or control character as `%HH`
/// (uppercase hex), other ASCII below 127 as itself, anything else as its UTF-8 bytes escaped.
fn escape_char(out: &mut String, c: char) {
    use std::fmt::Write as _;
    if RESERVED.contains(&c) || c < ' ' {
        let _ = write!(out, "%{:02X}", c as u32 as u8);
    } else if (c as u32) < 127 {
        out.push(c);
    } else {
        let mut buf = [0u8; 4];
        for b in c.encode_utf8(&mut buf).bytes() {
            let _ = write!(out, "%{b:02X}");
        }
    }
}

/// `System.Uri.UriEscape.uriEscapeAsciiChar c`.
#[lean_obj::lean_export("System.Uri.UriEscape.uriEscapeAsciiChar", boxed)]
pub fn uri_escape_ascii_char(c: char) -> LString {
    let mut out = String::new();
    escape_char(&mut out, c);
    LString::new(&out)
}

/// The escapes of `s`'s characters.
fn escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        escape_char(&mut out, c);
    }
    out
}

/// `System.Uri.escapeUri uri`: each character through `uriEscapeAsciiChar`.
#[lean_obj::lean_export("System.Uri.escapeUri", boxed)]
pub fn escape_uri(uri: &LString) -> LString {
    LString::new(&escape(uri.as_str()))
}

/// `normalizeDriveLetter uri` (private, Windows): an uppercase drive letter lowered.
fn normalize_drive_letter(uri: &str) -> String {
    let mut it = uri.chars();
    match (it.next(), it.next()) {
        (Some(d), Some(':')) if d.is_ascii_uppercase() => {
            let mut s = String::with_capacity(uri.len());
            s.push(d.to_ascii_lowercase());
            s.push_str(&uri[d.len_utf8()..]);
            s
        }
        _ => uri.to_string(),
    }
}

/// `System.Uri.pathToUri fname`: the normalized path, escaped, as `file:///…` (`file://` before a
/// path that starts with `/`); on Windows with its drive letter lowered and `\` made `/`.
#[lean_obj::lean_export("System.Uri.pathToUri")]
pub fn path_to_uri(fname: FilePath) -> LString {
    let p = super::file_path::normalize(fname);
    let mut uri = p.to_string().as_str().to_string();
    if cfg!(windows) {
        uri = normalize_drive_letter(&uri)
            .chars()
            .map(|c| if c == '\\' { '/' } else { c })
            .collect();
    }
    let uri = escape(&uri);
    LString::new(&if uri.starts_with('/') {
        format!("file://{uri}")
    } else {
        format!("file:///{uri}")
    })
}

/// `normalizeDriveExpression p` (private, Windows): `/c:…` made `C:…`.
fn normalize_drive_expression(p: &str) -> String {
    let mut it = p.chars();
    match (it.next(), it.next(), it.next()) {
        (Some('/'), Some(d), Some(':')) if d.is_ascii_alphabetic() => {
            let rest = &p[1..];
            let mut s = String::with_capacity(rest.len());
            s.push(d.to_ascii_uppercase());
            s.push_str(&rest[d.len_utf8()..]);
            s
        }
        _ => p.to_string(),
    }
}

/// `System.Uri.fileUriToPath? uri`: the unescaped URI without its `file://` prefix and host name
/// (up to the first `/`); `none` for another scheme.
#[lean_obj::lean_export("System.Uri.fileUriToPath?")]
pub fn file_uri_to_path_q(uri: LString) -> Option<FilePath> {
    let s = unescape_uri(uri);
    let Some(p) = s.as_str().strip_prefix("file://") else {
        return Option::none();
    };
    let p = &p[p.find('/').unwrap_or(p.len())..];
    let path = if cfg!(windows) {
        normalize_drive_expression(p)
            .chars()
            .map(|c| if c == '/' { '\\' } else { c })
            .collect()
    } else {
        p.to_string()
    };
    Option::some(FilePath::mk(LString::new(&path)))
}

/// `<= v4.35` borrowed-`uri` adapter for `System.Uri.UriEscape.decodeUri` (spec 036 FR2).
pub fn decode_uri_v435(uri: &LString) -> LString {
    decode_uri(uri.clone())
}

/// `<= v4.35` borrowed-`s` adapter for `System.Uri.unescapeUri` (spec 036 FR2).
pub fn unescape_uri_v435(s: &LString) -> LString {
    unescape_uri(s.clone())
}

/// `<= v4.35` borrowed-`uri` adapter for `System.Uri.fileUriToPath?` (spec 036 FR2).
pub fn file_uri_to_path_q_v435(uri: &LString) -> Option<FilePath> {
    file_uri_to_path_q(uri.clone())
}

/// spec 036 FR2: `System.Uri.UriEscape.decodeUri` for Lean 4.35 and earlier, whose compiled code
/// passes the string borrowed (`@&`); ports-compat.txt maps it there.
pub fn decode_uri_borrowed(uri: &LString) -> LString {
    decode_uri(uri.clone())
}

/// spec 036 FR2: `System.Uri.unescapeUri` for Lean 4.35 and earlier (the string borrowed).
pub fn unescape_uri_borrowed(s: &LString) -> LString {
    unescape_uri(s.clone())
}

/// spec 036 FR2: `System.Uri.escapeUri` for Lean 4.34 and earlier, where the string is owned.
pub fn escape_uri_owned(uri: LString) -> LString {
    escape_uri(&uri)
}

/// spec 036 FR2: `System.Uri.fileUriToPath?` for Lean 4.35 and earlier (the string borrowed).
pub fn file_uri_to_path_q_borrowed(uri: &LString) -> Option<FilePath> {
    file_uri_to_path_q(uri.clone())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `%HH` decoding keeps a `%` not followed by two hex digits, with the bytes after it.
    #[test]
    fn escapes_decode_as_lean_decodes_them() {
        assert_eq!(decode(b"a%20b"), b"a b");
        assert_eq!(decode(b"%C3%A9"), "é".as_bytes());
        assert_eq!(decode(b"%G1x"), b"%G1x");
        assert_eq!(decode(b"%4"), b"%4");
        assert_eq!(decode(b"%4G"), b"%4G");
        assert_eq!(decode(b"%"), b"%");
    }

    /// Reserved and control characters and non-ASCII ones are escaped, uppercase.
    #[test]
    fn characters_escape_as_lean_escapes_them() {
        assert_eq!(escape("/a b/é:#"), "/a%20b/%C3%A9%3A%23");
        assert_eq!(escape("\u{7f}\n"), "%7F%0A");
        assert_eq!(escape("plain-name_1.lean"), "plain-name_1.lean");
    }
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor};
    /// `System.Uri.UriEscape.letterA`
    #[lean_obj::lean_export("System.Uri.UriEscape.letterA", module = "Init.System.Uri")]
    pub fn c_l_system_uri_uriescape_lettera() -> u8 {
        65u8
    }
    /// `System.Uri.UriEscape.lettera`
    #[lean_obj::lean_export("System.Uri.UriEscape.lettera", module = "Init.System.Uri")]
    pub fn c_l_system_uri_uriescape_lettera_2() -> u8 {
        97u8
    }
    /// `System.Uri.UriEscape.letterF`
    #[lean_obj::lean_export("System.Uri.UriEscape.letterF", module = "Init.System.Uri")]
    pub fn c_l_system_uri_uriescape_letterf() -> u8 {
        70u8
    }
    /// `System.Uri.UriEscape.letterf`
    #[lean_obj::lean_export("System.Uri.UriEscape.letterf", module = "Init.System.Uri")]
    pub fn c_l_system_uri_uriescape_letterf_2() -> u8 {
        102u8
    }
    /// `System.Uri.UriEscape.nine`
    #[lean_obj::lean_export("System.Uri.UriEscape.nine", module = "Init.System.Uri")]
    pub fn c_l_system_uri_uriescape_nine() -> u8 {
        57u8
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("System.Uri.UriEscape.rfc3986ReservedChars", module = "Init.System.Uri")] pub c_l_system_uri_uriescape_rfc3986reservedchars "System.Uri.UriEscape.rfc3986ReservedChars" = {
        let v8053_x_1 = boxed(0);
        let v8053_x_2 = c_l_system_uri_uriescape_rfc3986reservedchars_closed_0_boxed_const_1();
        let v8054_x_1 = ctor(1, [v8053_x_2.clone(), v8053_x_1.clone()], 0).finish();
        let v8054_x_2 = c_l_system_uri_uriescape_rfc3986reservedchars_closed_1_boxed_const_1();
        let v8064_x_1 = ctor(1, [v8054_x_2.clone(), v8054_x_1.clone()], 0).finish();
        let v8064_x_2 = c_l_system_uri_uriescape_rfc3986reservedchars_closed_2_boxed_const_1();
        let v8065_x_1 = ctor(1, [v8064_x_2.clone(), v8064_x_1.clone()], 0).finish();
        let v8065_x_2 = c_l_system_uri_uriescape_rfc3986reservedchars_closed_3_boxed_const_1();
        let v8066_x_1 = ctor(1, [v8065_x_2.clone(), v8065_x_1.clone()], 0).finish();
        let v8066_x_2 = c_l_system_uri_uriescape_rfc3986reservedchars_closed_4_boxed_const_1();
        let v8067_x_1 = ctor(1, [v8066_x_2.clone(), v8066_x_1.clone()], 0).finish();
        let v8067_x_2 = c_l_system_uri_uriescape_rfc3986reservedchars_closed_5_boxed_const_1();
        let v8068_x_1 = ctor(1, [v8067_x_2.clone(), v8067_x_1.clone()], 0).finish();
        let v8068_x_2 = c_l_system_uri_uriescape_rfc3986reservedchars_closed_6_boxed_const_1();
        let v8069_x_1 = ctor(1, [v8068_x_2.clone(), v8068_x_1.clone()], 0).finish();
        let v8069_x_2 = c_l_system_uri_uriescape_rfc3986reservedchars_closed_7_boxed_const_1();
        let v8070_x_1 = ctor(1, [v8069_x_2.clone(), v8069_x_1.clone()], 0).finish();
        let v8070_x_2 = c_l_system_uri_uriescape_rfc3986reservedchars_closed_8_boxed_const_1();
        let v8071_x_1 = ctor(1, [v8070_x_2.clone(), v8070_x_1.clone()], 0).finish();
        let v8071_x_2 = c_l_system_uri_uriescape_rfc3986reservedchars_closed_9_boxed_const_1();
        let v8055_x_1 = ctor(1, [v8071_x_2.clone(), v8071_x_1.clone()], 0).finish();
        let v8055_x_2 = c_l_system_uri_uriescape_rfc3986reservedchars_closed_10_boxed_const_1();
        let v8056_x_1 = ctor(1, [v8055_x_2.clone(), v8055_x_1.clone()], 0).finish();
        let v8056_x_2 = c_l_system_uri_uriescape_rfc3986reservedchars_closed_11_boxed_const_1();
        let v8057_x_1 = ctor(1, [v8056_x_2.clone(), v8056_x_1.clone()], 0).finish();
        let v8057_x_2 = c_l_system_uri_uriescape_rfc3986reservedchars_closed_12_boxed_const_1();
        let v8058_x_1 = ctor(1, [v8057_x_2.clone(), v8057_x_1.clone()], 0).finish();
        let v8058_x_2 = c_l_system_uri_uriescape_rfc3986reservedchars_closed_13_boxed_const_1();
        let v8059_x_1 = ctor(1, [v8058_x_2.clone(), v8058_x_1.clone()], 0).finish();
        let v8059_x_2 = c_l_system_uri_uriescape_rfc3986reservedchars_closed_14_boxed_const_1();
        let v8060_x_1 = ctor(1, [v8059_x_2.clone(), v8059_x_1.clone()], 0).finish();
        let v8060_x_2 = c_l_system_uri_uriescape_rfc3986reservedchars_closed_15_boxed_const_1();
        let v8061_x_1 = ctor(1, [v8060_x_2.clone(), v8060_x_1.clone()], 0).finish();
        let v8061_x_2 = c_l_system_uri_uriescape_rfc3986reservedchars_closed_16_boxed_const_1();
        let v8062_x_1 = ctor(1, [v8061_x_2.clone(), v8061_x_1.clone()], 0).finish();
        let v8062_x_2 = c_l_system_uri_uriescape_rfc3986reservedchars_closed_17_boxed_const_1();
        let v8063_x_1 = ctor(1, [v8062_x_2.clone(), v8062_x_1.clone()], 0).finish();
        let v8063_x_2 = c_l_system_uri_uriescape_rfc3986reservedchars_closed_18_boxed_const_1();
        ctor(1, [v8063_x_2.clone(), v8063_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("System.Uri.UriEscape.rfc3986ReservedChars._closed_0._boxed_const_1", module = "Init.System.Uri")] pub c_l_system_uri_uriescape_rfc3986reservedchars_closed_0_boxed_const_1 "System.Uri.UriEscape.rfc3986ReservedChars._closed_0._boxed_const_1" = {
        let x_1 = 32u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("System.Uri.UriEscape.rfc3986ReservedChars._closed_10._boxed_const_1", module = "Init.System.Uri")] pub c_l_system_uri_uriescape_rfc3986reservedchars_closed_10_boxed_const_1 "System.Uri.UriEscape.rfc3986ReservedChars._closed_10._boxed_const_1" = {
        let x_1 = 61u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("System.Uri.UriEscape.rfc3986ReservedChars._closed_11._boxed_const_1", module = "Init.System.Uri")] pub c_l_system_uri_uriescape_rfc3986reservedchars_closed_11_boxed_const_1 "System.Uri.UriEscape.rfc3986ReservedChars._closed_11._boxed_const_1" = {
        let x_1 = 38u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("System.Uri.UriEscape.rfc3986ReservedChars._closed_12._boxed_const_1", module = "Init.System.Uri")] pub c_l_system_uri_uriescape_rfc3986reservedchars_closed_12_boxed_const_1 "System.Uri.UriEscape.rfc3986ReservedChars._closed_12._boxed_const_1" = {
        let x_1 = 64u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("System.Uri.UriEscape.rfc3986ReservedChars._closed_13._boxed_const_1", module = "Init.System.Uri")] pub c_l_system_uri_uriescape_rfc3986reservedchars_closed_13_boxed_const_1 "System.Uri.UriEscape.rfc3986ReservedChars._closed_13._boxed_const_1" = {
        let x_1 = 93u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("System.Uri.UriEscape.rfc3986ReservedChars._closed_14._boxed_const_1", module = "Init.System.Uri")] pub c_l_system_uri_uriescape_rfc3986reservedchars_closed_14_boxed_const_1 "System.Uri.UriEscape.rfc3986ReservedChars._closed_14._boxed_const_1" = {
        let x_1 = 91u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("System.Uri.UriEscape.rfc3986ReservedChars._closed_15._boxed_const_1", module = "Init.System.Uri")] pub c_l_system_uri_uriescape_rfc3986reservedchars_closed_15_boxed_const_1 "System.Uri.UriEscape.rfc3986ReservedChars._closed_15._boxed_const_1" = {
        let x_1 = 35u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("System.Uri.UriEscape.rfc3986ReservedChars._closed_16._boxed_const_1", module = "Init.System.Uri")] pub c_l_system_uri_uriescape_rfc3986reservedchars_closed_16_boxed_const_1 "System.Uri.UriEscape.rfc3986ReservedChars._closed_16._boxed_const_1" = {
        let x_1 = 63u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("System.Uri.UriEscape.rfc3986ReservedChars._closed_17._boxed_const_1", module = "Init.System.Uri")] pub c_l_system_uri_uriescape_rfc3986reservedchars_closed_17_boxed_const_1 "System.Uri.UriEscape.rfc3986ReservedChars._closed_17._boxed_const_1" = {
        let x_1 = 58u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("System.Uri.UriEscape.rfc3986ReservedChars._closed_18._boxed_const_1", module = "Init.System.Uri")] pub c_l_system_uri_uriescape_rfc3986reservedchars_closed_18_boxed_const_1 "System.Uri.UriEscape.rfc3986ReservedChars._closed_18._boxed_const_1" = {
        let x_1 = 59u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("System.Uri.UriEscape.rfc3986ReservedChars._closed_1._boxed_const_1", module = "Init.System.Uri")] pub c_l_system_uri_uriescape_rfc3986reservedchars_closed_1_boxed_const_1 "System.Uri.UriEscape.rfc3986ReservedChars._closed_1._boxed_const_1" = {
        let x_1 = 37u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("System.Uri.UriEscape.rfc3986ReservedChars._closed_2._boxed_const_1", module = "Init.System.Uri")] pub c_l_system_uri_uriescape_rfc3986reservedchars_closed_2_boxed_const_1 "System.Uri.UriEscape.rfc3986ReservedChars._closed_2._boxed_const_1" = {
        let x_1 = 42u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("System.Uri.UriEscape.rfc3986ReservedChars._closed_3._boxed_const_1", module = "Init.System.Uri")] pub c_l_system_uri_uriescape_rfc3986reservedchars_closed_3_boxed_const_1 "System.Uri.UriEscape.rfc3986ReservedChars._closed_3._boxed_const_1" = {
        let x_1 = 41u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("System.Uri.UriEscape.rfc3986ReservedChars._closed_4._boxed_const_1", module = "Init.System.Uri")] pub c_l_system_uri_uriescape_rfc3986reservedchars_closed_4_boxed_const_1 "System.Uri.UriEscape.rfc3986ReservedChars._closed_4._boxed_const_1" = {
        let x_1 = 40u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("System.Uri.UriEscape.rfc3986ReservedChars._closed_5._boxed_const_1", module = "Init.System.Uri")] pub c_l_system_uri_uriescape_rfc3986reservedchars_closed_5_boxed_const_1 "System.Uri.UriEscape.rfc3986ReservedChars._closed_5._boxed_const_1" = {
        let x_1 = 39u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("System.Uri.UriEscape.rfc3986ReservedChars._closed_6._boxed_const_1", module = "Init.System.Uri")] pub c_l_system_uri_uriescape_rfc3986reservedchars_closed_6_boxed_const_1 "System.Uri.UriEscape.rfc3986ReservedChars._closed_6._boxed_const_1" = {
        let x_1 = 33u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("System.Uri.UriEscape.rfc3986ReservedChars._closed_7._boxed_const_1", module = "Init.System.Uri")] pub c_l_system_uri_uriescape_rfc3986reservedchars_closed_7_boxed_const_1 "System.Uri.UriEscape.rfc3986ReservedChars._closed_7._boxed_const_1" = {
        let x_1 = 44u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("System.Uri.UriEscape.rfc3986ReservedChars._closed_8._boxed_const_1", module = "Init.System.Uri")] pub c_l_system_uri_uriescape_rfc3986reservedchars_closed_8_boxed_const_1 "System.Uri.UriEscape.rfc3986ReservedChars._closed_8._boxed_const_1" = {
        let x_1 = 36u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("System.Uri.UriEscape.rfc3986ReservedChars._closed_9._boxed_const_1", module = "Init.System.Uri")] pub c_l_system_uri_uriescape_rfc3986reservedchars_closed_9_boxed_const_1 "System.Uri.UriEscape.rfc3986ReservedChars._closed_9._boxed_const_1" = {
        let x_1 = 43u32;
        boxed(x_1 as usize)
    } }
    /// `System.Uri.UriEscape.zero`
    #[lean_obj::lean_export("System.Uri.UriEscape.zero", module = "Init.System.Uri")]
    pub fn c_l_system_uri_uriescape_zero() -> u8 {
        48u8
    }
}
