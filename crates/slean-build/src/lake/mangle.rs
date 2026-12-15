//! Lean's name mangling (`Lean/Compiler/NameMangling.lean`), for the names Lake derives from it:
//! a library's native name (`LeanLib.libName`, through `Lean.mkModuleInitializationStem`).

use super::hash::{Name, NamePart};

/// `String.mangleAux`: letters and digits stay, `_` doubles, every other character becomes `_x`,
/// `_u` or `_U` and its code point in 2, 4 or 8 lowercase hexadecimal digits.
pub fn mangle_str(s: &str) -> String {
    let mut r = String::with_capacity(s.len());
    for c in s.chars() {
        let v = c as u32;
        if c.is_ascii_alphanumeric() {
            r.push(c);
        } else if c == '_' {
            r.push_str("__");
        } else if v < 0x100 {
            r.push_str(&format!("_x{v:02x}"));
        } else if v < 0x10000 {
            r.push_str(&format!("_u{v:04x}"));
        } else {
            r.push_str(&format!("_U{v:08x}"));
        }
    }
    r
}

/// `Lean.checkLowerHex`: whether the `k` characters at the start of `s` are lowercase hexadecimal
/// digits.
fn check_lower_hex(k: usize, s: &str) -> bool {
    let mut it = s.chars();
    (0..k).all(|_| {
        it.next()
            .is_some_and(|c| c.is_ascii_digit() || ('a'..='f').contains(&c))
    })
}

/// `Lean.checkDisambiguation`: whether a mangled component could be read as an escape or a number
/// (after its leading `_`s), so that it needs `00` in front.
fn check_disambiguation(s: &str) -> bool {
    let rest = s.trim_start_matches('_');
    let mut it = rest.chars();
    match it.next() {
        None => true,
        Some('x') => check_lower_hex(2, it.as_str()),
        Some('u') => check_lower_hex(4, it.as_str()),
        Some('U') => check_lower_hex(8, it.as_str()),
        Some(c) => c.is_ascii_digit(),
    }
}

/// `Lean.Name.mangle n pre`: `pre`, then the components mangled and joined by `_` (`_00` where a
/// component needs disambiguation, `_i_` for a numeric one).
pub fn name_mangle(n: &Name, pre: &str) -> String {
    let mut out = String::from(pre);
    let mut prev: Option<&NamePart> = None;
    for part in &n.0 {
        match part {
            NamePart::Str(s) => {
                let m = mangle_str(s);
                match prev {
                    None => {
                        if check_disambiguation(&m) {
                            out.push_str("00");
                        }
                    }
                    Some(p) => {
                        let after_underscore = matches!(p, NamePart::Str(q) if q.ends_with('_'));
                        out.push_str(if after_underscore || check_disambiguation(&m) {
                            "_00"
                        } else {
                            "_"
                        });
                    }
                }
                out.push_str(&m);
            }
            NamePart::Num(i) => match prev {
                None => out.push_str(&format!("{i}_")),
                Some(_) => out.push_str(&format!("_{i}_")),
            },
        }
        prev = Some(part);
    }
    out
}

/// `Lean.mkModuleInitializationStem`: the module's mangled name after its package's (mangled, and
/// `_`), as initializer symbols and Lake's library names use it.
pub fn module_initialization_stem(module: &Name, pkg: Option<&str>) -> String {
    let pre = pkg
        .map(|p| format!("{}_", mangle_str(p)))
        .unwrap_or_default();
    name_mangle(module, &pre)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR28: library names as Lake derives them (`libst_Foo.a` for library `Foo` of
    /// package `st`), with Lean's escapes and disambiguation.
    #[test]
    fn names_mangle_as_leans() {
        let n = Name::from_dotted;
        assert_eq!(module_initialization_stem(&n("Foo"), Some("st")), "st_Foo");
        assert_eq!(module_initialization_stem(&n("Foo.Bar"), None), "Foo_Bar");
        assert_eq!(
            module_initialization_stem(&n("Foo"), Some("my_pkg")),
            "my__pkg_Foo"
        );
        assert_eq!(
            module_initialization_stem(&n("Foo"), Some("lean-svm")),
            "lean_x2dsvm_Foo"
        );
        assert_eq!(name_mangle(&n("a.x12"), ""), "a_00x12");
        assert_eq!(name_mangle(&n("a_.b"), ""), "a___00b");
        assert_eq!(name_mangle(&n("1x"), ""), "001x");
        assert_eq!(
            name_mangle(&Name(vec![NamePart::Str("a".into()), NamePart::Num(3)]), ""),
            "a_3_"
        );
        assert_eq!(mangle_str("é"), "_xe9");
        assert_eq!(mangle_str("α"), "_u03b1");
    }
}
