//! Port of Lake's `Lake.Util.Casing` (`src/lake/Lake/Util/Casing.lean`): converting snake,
//! kebab and lower camel case to upper camel case. Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::LString;
use lean_types::init::prelude::{Name, NameApi, NameView};

/// `toUpperCamelCaseString` on UTF-8: the parts between `_` and `-` (empty ones included), each
/// with its first character upper-cased by `Char.toUpper` (ASCII letters only), concatenated.
pub fn upper_camel_case(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut start = true;
    for c in s.chars() {
        if c == '_' || c == '-' {
            start = true;
            continue;
        }
        out.push(if start { c.to_ascii_uppercase() } else { c });
        start = false;
    }
    out
}

/// `Lake.toUpperCamelCaseString`.
#[lean_obj::lean_export("Lake.toUpperCamelCaseString")]
pub fn to_upper_camel_case_string(s: LString) -> LString {
    LString::new(&upper_camel_case(s.as_str()))
}

/// `Lake.toUpperCamelCase`: every `.str` component rebuilt (`Name.mkStr`) up to the first
/// `.num` component or `.anonymous`, which is kept as is.
#[lean_obj::lean_export("Lake.toUpperCamelCase")]
pub fn to_upper_camel_case(n: Name) -> Name {
    let rebuilt = match n.view() {
        NameView::Str { pre, str } => Some((pre.clone(), upper_camel_case(str.as_str()))),
        NameView::Num { .. } | NameView::Anonymous => None,
    };
    match rebuilt {
        Some((pre, s)) => Name::str(to_upper_camel_case(pre), LString::new(&s)),
        None => n,
    }
}

#[cfg(test)]
mod tests {
    use super::upper_camel_case;

    #[test]
    fn upper_camel_case_matches_lake() {
        // `Lake.toUpperCamelCaseString` on these, evaluated by Lean v4.36.0.
        for (s, expected) in [
            ("foo_bar", "FooBar"),
            ("foo-bar", "FooBar"),
            ("fooBar", "FooBar"),
            ("_foo__bar_", "FooBar"),
            ("", ""),
            ("-", ""),
            ("élan_x", "élanX"),
            ("a1_2b", "A12b"),
        ] {
            assert_eq!(upper_camel_case(s), expected, "{s}");
        }
    }
}
