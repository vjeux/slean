//! Port of Lake's `Lake.Toml.Data.Value` (`src/lake/Lake/Toml/Data/Value.lean`): printing TOML
//! strings and keys. Printing values and tables (floats, `RBDict` tables) and the instances are
//! the original's. Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::LString;
use lean_types::init::prelude::{Name, NameView};

fn pp_str(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '\x08' => out.push_str("\\b"),
            '\t' => out.push_str("\\t"),
            '\n' => out.push_str("\\n"),
            '\x0C' => out.push_str("\\f"),
            '\r' => out.push_str("\\r"),
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if (c as u32) < 0x20 || c as u32 == 0x7F => {
                // `lpadAscii (Nat.toDigits 16 c.val) '0' 4`: lower-case hex digits.
                out.push_str(&format!("\\u{:0>4}", format!("{:x}", c as u32)));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// `Lake.Toml.ppString`: a basic string with TOML's escapes.
pub fn pp_string(s: &LString) -> LString {
    LString::new(&pp_str(s.as_str()))
}

fn pp_simple_key_str(k: &str) -> String {
    if k.chars()
        .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-')
    {
        k.to_string()
    } else {
        pp_str(k)
    }
}

/// `Lake.Toml.ppSimpleKey`: a bare key when it can be one, else a quoted one.
pub fn pp_simple_key(k: LString) -> LString {
    LString::new(&pp_simple_key_str(k.as_str()))
}

fn pp_key_str(k: &Name) -> String {
    match k.view() {
        NameView::Str { pre, str } => {
            if matches!(pre.view(), NameView::Anonymous) {
                pp_simple_key_str(str.as_str())
            } else {
                format!("{}.{}", pp_key_str(pre), pp_simple_key_str(str.as_str()))
            }
        }
        _ => String::new(),
    }
}

/// `Lake.Toml.ppKey`: a dotted key of the name's string components.
pub fn pp_key(k: Name) -> LString {
    LString::new(&pp_key_str(&k))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn toml_strings_escape_as_lake_escapes_them() {
        assert_eq!(
            pp_str("a\"b\\\n\x01\x7f"),
            "\"a\\\"b\\\\\\n\\u0001\\u007f\""
        );
        assert_eq!(pp_simple_key_str("foo-bar_1"), "foo-bar_1");
        assert_eq!(pp_simple_key_str("a.b"), "\"a.b\"");
        assert_eq!(pp_simple_key_str(""), "");
    }
}
