//! Port of `Lean.Compiler.NameMangling` (`src/Lean/Compiler/NameMangling.lean`): the C symbols of
//! Lean declarations (`Name.mangle`), the module initializer and package symbol names, and the
//! inverse (`Name.demangle`). Strings are walked by UTF-8 byte positions, as Lean's `String.Pos`.

use lean_obj::{LString, Nat};
use lean_types::init::prelude::{Name, NameApi, NameView};
use lean_types::lean::setup::IRPhases;
use lean_types::{Option as LOption, OptionApi};
use std::fmt::Write as _;

/// `String.digitChar`: the lowercase hexadecimal digit of `n < 16`.
fn digit_char(n: u32) -> char {
    let c = if n < 10 { n + 48 } else { n + 87 };
    char::from_u32(c).unwrap_or('\0')
}

/// `String.pushHex`: pushes the `n` low hexadecimal digits of `val`, the most significant first.
fn push_hex(n: u32, val: u32, s: &mut String) {
    for k in (0..n).rev() {
        // `val >>> (4 * k)` on `UInt32` shifts modulo 32.
        let i = val.wrapping_shr(4 * k) & 15;
        s.push(digit_char(i));
    }
}

/// `String.mangleAux`: appends the mangled characters of `s` to `r`, a run of letters and digits
/// copied at once (spec 015 FR34: module initializers' names are mangled at every import).
fn mangle_aux(s: &str, r: &mut String) {
    let mut run = 0;
    for (i, c) in s.char_indices() {
        if c.is_ascii_alphabetic() || c.is_ascii_digit() {
            continue;
        }
        r.push_str(&s[run..i]);
        run = i + c.len_utf8();
        if c == '_' {
            r.push_str("__");
        } else if (c as u32) < 0x100 {
            r.push_str("_x");
            push_hex(2, c as u32, r);
        } else if (c as u32) < 0x10000 {
            r.push_str("_u");
            push_hex(4, c as u32, r);
        } else {
            r.push_str("_U");
            push_hex(8, c as u32, r);
        }
    }
    r.push_str(&s[run..]);
}

/// `String.Internal.mangle` on a Rust string.
pub fn mangle_str(s: &str) -> String {
    let mut r = String::with_capacity(s.len());
    mangle_aux(s, &mut r);
    r
}

/// `String.Internal.mangle`: letters and digits stay, `_` doubles, every other character becomes
/// `_x`, `_u` or `_U` and its code point in 2, 4 or 8 lowercase hexadecimal digits.
#[lean_obj::lean_export("String.Internal.mangle", boxed)]
pub fn string_internal_mangle(s: &LString) -> LString {
    LString::new(&mangle_str(s.as_str()))
}

/// `Lean.checkLowerHex`: whether the `k` characters at the start of `s` are lowercase hexadecimal
/// digits.
fn check_lower_hex(k: usize, s: &str) -> bool {
    let mut it = s.chars();
    for _ in 0..k {
        match it.next() {
            None => return false,
            Some(ch) => {
                if !(ch.is_ascii_digit() || (97..=102).contains(&(ch as u32))) {
                    return false;
                }
            }
        }
    }
    true
}

/// `Lean.fromHex?`.
fn from_hex_q(c: char) -> Option<u32> {
    if c.is_ascii_digit() {
        Some(c as u32 - 48)
    } else if (97..=102).contains(&(c as u32)) {
        Some(c as u32 - 87)
    } else {
        None
    }
}

/// `Lean.parseLowerHex?`: reads `k` lowercase hexadecimal digits at byte position `p` of `s` into
/// `acc`, returning the position after them.
fn parse_lower_hex_q(k: usize, s: &str, mut p: usize, mut acc: u64) -> Option<(usize, u64)> {
    for _ in 0..k {
        let ch = s[p..].chars().next()?;
        let d = from_hex_q(ch)?;
        acc = (acc << 4) | d as u64;
        p += ch.len_utf8();
    }
    Some((p, acc))
}

/// `Lean.checkDisambiguation`: whether a mangled component starting with `s` needs the `00`
/// marker (it could be read as an escape or a number).
fn check_disambiguation(s: &str) -> bool {
    let mut rest = s;
    loop {
        let Some(b) = rest.chars().next() else {
            return true;
        };
        let after = &rest[b.len_utf8()..];
        if b == '_' {
            rest = after;
        } else if b == 'x' {
            return check_lower_hex(2, after);
        } else if b == 'u' {
            return check_lower_hex(4, after);
        } else if b == 'U' {
            return check_lower_hex(8, after);
        } else {
            return b.is_ascii_digit();
        }
    }
}

/// `Lean.needDisambiguation`.
fn need_disambiguation(prev: &Name, next: &str) -> bool {
    (match prev.view() {
        NameView::Str { str, .. } => str.as_str().ends_with('_'),
        _ => false,
    }) || check_disambiguation(next)
}

/// `Lean.Name.mangleAux`: appends the mangled components of `n` to `out`, each mangled in place
/// (the `00` that disambiguates a component inserted before it once its mangled form is known).
fn name_mangle_aux(n: &Name, out: &mut String) {
    match n.view() {
        NameView::Anonymous => {}
        NameView::Str { pre, str } => {
            let top = matches!(pre.view(), NameView::Anonymous);
            if !top {
                name_mangle_aux(pre, out);
                out.push('_');
            }
            let start = out.len();
            mangle_aux(str.as_str(), out);
            let m = &out[start..];
            if if top {
                check_disambiguation(m)
            } else {
                need_disambiguation(pre, m)
            } {
                out.insert_str(start, "00");
            }
        }
        NameView::Num { pre, i } => match pre.view() {
            NameView::Anonymous => {
                let _ = write!(out, "{i}_");
            }
            _ => {
                name_mangle_aux(pre, out);
                let _ = write!(out, "_{i}_");
            }
        },
        NameView::_Phantom(..) => unreachable!(),
    }
}

/// `Lean.Name.mangle` on Rust strings: `pre` followed by the mangled name (in a string sized
/// for the usual symbol, not grown from the prefix's).
pub fn name_mangle_str(n: &Name, pre: &str) -> String {
    let mut out = String::with_capacity(pre.len() + 96);
    out.push_str(pre);
    name_mangle_aux(n, &mut out);
    out
}

/// `Lean.Name.mangle`.
#[lean_obj::lean_export("Lean.Name.mangle")]
pub fn name_mangle(n: Name, pre: LString) -> LString {
    let mut out = String::new();
    name_mangle_aux(&n, &mut out);
    pre.append(&out)
}

/// `Lean.mkMangledBoxedName`: the mangled name of `mkBoxedName nm` from the mangled name of `nm`.
#[lean_obj::lean_export("Lean.mkMangledBoxedName", symbol = "lean_mk_mangled_boxed_name")]
pub fn mk_mangled_boxed_name(s: LString) -> LString {
    if s.as_str().ends_with("__") {
        s.append("_00__boxed")
    } else {
        s.append("___boxed")
    }
}

/// `pkg?.elim "" (s!"{String.Internal.mangle ·}_")`.
fn package_prefix(pkg_q: &LOption<LString>) -> String {
    match pkg_q.get() {
        None => String::new(),
        Some(p) => {
            let mut s = mangle_str(p.as_str());
            s.push('_');
            s
        }
    }
}

/// `Lean.mkModuleInitializationStem`.
#[lean_obj::lean_export("Lean.mkModuleInitializationStem", boxed)]
pub fn mk_module_initialization_stem(module_name: Name, pkg_q: &LOption<LString>) -> LString {
    LString::new(&name_mangle_str(&module_name, &package_prefix(pkg_q)))
}

/// `Lean.mkModuleInitializationPrefix`.
#[lean_obj::lean_export("Lean.mkModuleInitializationPrefix", boxed, repr(x0 = u8))]
pub fn mk_module_initialization_prefix(phases: IRPhases) -> LString {
    LString::new(module_initialization_prefix(phases))
}

fn module_initialization_prefix(phases: IRPhases) -> &'static str {
    match phases {
        IRPhases::Comptime => "meta_",
        IRPhases::Runtime => "runtime_",
        IRPhases::All => "",
    }
}

/// `Lean.mkModuleInitializationFunctionName`.
#[lean_obj::lean_export("Lean.mkModuleInitializationFunctionName", boxed, repr(x2 = u8))]
pub fn mk_module_initialization_function_name(
    module_name: Name,
    pkg_q: &LOption<LString>,
    phases: IRPhases,
) -> LString {
    let mut s = String::from(module_initialization_prefix(phases));
    s.push_str("initialize_");
    s.push_str(&name_mangle_str(&module_name, &package_prefix(pkg_q)));
    LString::new(&s)
}

/// `Lean.mkPackageSymbolPrefix` on a Rust string.
pub fn package_symbol_prefix(pkg_q: &LOption<LString>) -> String {
    match pkg_q.get() {
        None => "l_".to_string(),
        Some(p) => format!("lp_{}_", mangle_str(p.as_str())),
    }
}

/// `Lean.mkPackageSymbolPrefix`.
#[lean_obj::lean_export("Lean.mkPackageSymbolPrefix", boxed)]
pub fn mk_package_symbol_prefix(pkg_q: &LOption<LString>) -> LString {
    LString::new(&package_symbol_prefix(pkg_q))
}

/// `acc.pushn '_' n`.
fn pushn_underscores(acc: &mut String, n: usize) {
    for _ in 0..n {
        acc.push('_');
    }
}

/// The character at byte position `p` of `s` (`p` is not the end).
fn char_at(s: &str, p: usize) -> char {
    s[p..].chars().next().unwrap_or('\0')
}

/// `Char.ofNat`: the character of a code point, `'\0'` for an invalid one.
fn char_of_nat(v: u64) -> char {
    u32::try_from(v)
        .ok()
        .and_then(char::from_u32)
        .unwrap_or('\0')
}

fn name_str(pre: Name, s: &str) -> Name {
    Name::str(pre, LString::new(s))
}

/// `Lean.Name.demangleAux` (assumes `s` was produced by `Name.mangle _ ""`).
fn demangle_aux(s: &str, mut p0: usize, mut res: Name, mut acc: String, mut ucount: usize) -> Name {
    loop {
        if p0 == s.len() {
            pushn_underscores(&mut acc, ucount / 2);
            return name_str(res, &acc);
        }
        let ch = char_at(s, p0);
        let p = p0 + ch.len_utf8();
        if ch == '_' {
            p0 = p;
            ucount += 1;
            continue;
        }
        if ucount % 2 == 0 {
            pushn_underscores(&mut acc, ucount / 2);
            acc.push(ch);
            p0 = p;
            ucount = 0;
            continue;
        }
        if ch.is_ascii_digit() {
            pushn_underscores(&mut acc, ucount / 2);
            let res = name_str(res, &acc);
            if ch == '0' && p < s.len() && char_at(s, p) == '0' {
                return demangle_aux(s, p + 1, res, String::new(), 0);
            }
            return demangle_aux_decode_num(s, p, res, Nat::small(ch as usize - 48));
        }
        let escape = match ch {
            'x' => parse_lower_hex_q(2, s, p, 0),
            'u' => parse_lower_hex_q(4, s, p, 0),
            'U' => parse_lower_hex_q(8, s, p, 0),
            _ => None,
        };
        if let Some((q, v)) = escape {
            pushn_underscores(&mut acc, ucount / 2);
            acc.push(char_of_nat(v));
            p0 = q;
            ucount = 0;
            continue;
        }
        res = name_str(res, &acc);
        acc = String::new();
        pushn_underscores(&mut acc, ucount / 2);
        acc.push(ch);
        p0 = p;
        ucount = 0;
    }
}

/// `Lean.Name.demangleAux.decodeNum`.
fn demangle_aux_decode_num(s: &str, mut p: usize, res: Name, mut n: Nat) -> Name {
    loop {
        if p == s.len() {
            return Name::num(res, n);
        }
        let ch = char_at(s, p);
        p += ch.len_utf8();
        if ch.is_ascii_digit() {
            n = n.mul(&Nat::small(10)).add(&Nat::small(ch as usize - 48));
            continue;
        }
        // `ch` is assumed to be `_`.
        let res = Name::num(res, n);
        if p == s.len() {
            return res;
        }
        // Skips the separator `_`.
        let sep = char_at(s, p);
        return demangle_aux_name_start(s, p + sep.len_utf8(), res);
    }
}

/// `Lean.Name.demangleAux.nameStart`.
fn demangle_aux_name_start(s: &str, p: usize, res: Name) -> Name {
    if p == s.len() {
        return res;
    }
    let ch = char_at(s, p);
    let p = p + ch.len_utf8();
    if ch.is_ascii_digit() {
        if ch == '0' && p < s.len() && char_at(s, p) == '0' {
            demangle_aux(s, p + 1, res, String::new(), 0)
        } else {
            demangle_aux_decode_num(s, p, res, Nat::small(ch as usize - 48))
        }
    } else if ch == '_' {
        demangle_aux(s, p, res, String::new(), 1)
    } else {
        demangle_aux(s, p, res, ch.to_string(), 0)
    }
}

/// `Lean.Name.demangle` on a Rust string.
pub fn demangle_str(s: &str) -> Name {
    demangle_aux_name_start(s, 0, Name::anonymous())
}

/// `Lean.Name.demangle`: the name `s = Name.mangle n ""` was produced from.
#[lean_obj::lean_export("Lean.Name.demangle", boxed)]
pub fn name_demangle(s: &LString) -> Name {
    demangle_str(s.as_str())
}

/// `Lean.Name.demangle?` on a Rust string.
pub fn demangle_q_str(s: &str) -> Option<Name> {
    let n = demangle_str(s);
    let mut m = String::new();
    name_mangle_aux(&n, &mut m);
    (m == s).then_some(n)
}

/// `Lean.Name.demangle?`: the demangled name, if `s` is the result of `Name.mangle _ ""`.
#[lean_obj::lean_export("Lean.Name.demangle?", boxed)]
pub fn name_demangle_q(s: &LString) -> LOption<Name> {
    LOption::from_option(demangle_q_str(s.as_str()))
}

#[cfg(test)]
mod tests {
    /// `String.mangleAux` as Lean writes it, a character at a time.
    fn reference(s: &str) -> String {
        let mut r = String::new();
        for c in s.chars() {
            if c.is_ascii_alphanumeric() {
                r.push(c);
            } else if c == '_' {
                r.push_str("__");
            } else if (c as u32) < 0x100 {
                r.push_str(&format!("_x{:02x}", c as u32));
            } else if (c as u32) < 0x10000 {
                r.push_str(&format!("_u{:04x}", c as u32));
            } else {
                r.push_str(&format!("_U{:08x}", c as u32));
            }
        }
        r
    }

    /// spec 015 FR34: mangling a string a run of letters and digits at a time gives what Lean's
    /// `String.mangleAux` gives a character at a time: underscores, escapes of every width, and
    /// runs at either end.
    #[test]
    fn mangling_by_runs_matches_lean() {
        for s in [
            "Lean",
            "_closed_3",
            "a_b__c_",
            "x\u{ab}y",
            "\u{3b1}\u{2081}",
            "a\u{271d}",
            "b'",
            "",
            "_",
            "\u{1f600}z",
            "\u{7f}\u{100}\u{ffff}\u{10000}",
            "a.b c",
        ] {
            let mut r = String::from("pre");
            super::mangle_aux(s, &mut r);
            assert_eq!(r, format!("pre{}", reference(s)), "{s:?}");
        }
    }
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Compiler.NameMangling.0.Lean.Name.demangleAux.match_1.splitter._redArg._boxed_const_1", module = "Lean.Compiler.NameMangling")] pub c_l_private_lean_compiler_namemangling_0_lean_name_demangleaux_match_1_splitter_redarg_boxed_const_1 "_private.Lean.Compiler.NameMangling.0.Lean.Name.demangleAux.match_1.splitter._redArg._boxed_const_1" = {
        let x_1 = 85u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Compiler.NameMangling.0.Lean.Name.demangleAux.match_4.splitter._redArg._boxed_const_1", module = "Lean.Compiler.NameMangling")] pub c_l_private_lean_compiler_namemangling_0_lean_name_demangleaux_match_4_splitter_redarg_boxed_const_1 "_private.Lean.Compiler.NameMangling.0.Lean.Name.demangleAux.match_4.splitter._redArg._boxed_const_1" = {
        let x_1 = 117u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Compiler.NameMangling.0.Lean.Name.demangleAux.match_6.splitter._redArg._boxed_const_1", module = "Lean.Compiler.NameMangling")] pub c_l_private_lean_compiler_namemangling_0_lean_name_demangleaux_match_6_splitter_redarg_boxed_const_1 "_private.Lean.Compiler.NameMangling.0.Lean.Name.demangleAux.match_6.splitter._redArg._boxed_const_1" = {
        let x_1 = 120u32;
        boxed(x_1 as usize)
    } }
}
