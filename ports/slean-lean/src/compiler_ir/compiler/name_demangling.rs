//! Port of `Lean.Compiler.NameDemangling` (`src/Lean/Compiler/NameDemangling.lean`): readable
//! names of compiler symbols for backtraces (`@[export lean_demangle_bt_line_cstr]`), on Rust
//! strings and a Rust `NamePart`.

use crate::compiler_ir::compiler::name_mangling::{demangle_q_str, demangle_str};
use lean_obj::{LString, Nat};
use lean_types::init::prelude::{Name, NameApi, NameView};
use lean_types::{Option as LOption, OptionApi};

/// `Lean.NamePart` (Lean.Data.NameTrie).
#[derive(Clone, PartialEq, Eq)]
pub enum NamePart {
    Str(String),
    Num(Nat),
}

fn str_part(s: &str) -> NamePart {
    NamePart::Str(s.to_string())
}

/// `Lean.Name.Demangle.dropPrefix?`.
pub fn drop_prefix_q<'a>(s: &'a str, pre: &str) -> Option<&'a str> {
    s.strip_prefix(pre)
}

/// `Lean.Name.Demangle.isAllDigits`.
pub fn is_all_digits(s: &str) -> bool {
    !s.is_empty() && s.chars().all(|c| c.is_ascii_digit())
}

/// `Lean.Name.Demangle.nameToNameParts`.
pub fn name_to_name_parts(n: &Name) -> Vec<NamePart> {
    let mut acc = Vec::new();
    let mut n = n;
    loop {
        match n.view() {
            NameView::Anonymous => break,
            NameView::Str { pre, str } => {
                acc.push(NamePart::Str(str.as_str().to_string()));
                n = pre;
            }
            NameView::Num { pre, i } => {
                acc.push(NamePart::Num(i.clone()));
                n = pre;
            }
            NameView::_Phantom(..) => unreachable!(),
        }
    }
    acc.reverse();
    acc
}

/// `Lean.Name.Demangle.namePartsToName`.
pub fn name_parts_to_name(parts: &[NamePart]) -> Name {
    parts.iter().fold(Name::anonymous(), |acc, p| match p {
        NamePart::Str(s) => Name::str(acc, LString::new(s)),
        NamePart::Num(n) => Name::num(acc, n.clone()),
    })
}

/// `Lean.Name.Demangle.formatNameParts`: `Name.toString` (with its escaping) of the parts.
pub fn format_name_parts(comps: &[NamePart]) -> String {
    if comps.is_empty() {
        return String::new();
    }
    slean_init::core_data::init::data::to_string::name::name_to_string(
        name_parts_to_name(comps),
        true,
    )
    .as_str()
    .to_string()
}

/// `Lean.Name.Demangle.matchSuffix`: the flag of a compiler-generated suffix.
pub fn match_suffix(c: &NamePart) -> Option<&'static str> {
    match c {
        NamePart::Str(s) => {
            let s = s.as_str();
            if s == "_redArg" {
                Some("arity↓")
            } else if s == "_boxed" {
                Some("boxed")
            } else if s == "_impl" {
                Some("impl")
            } else if s == "_lam" || s == "_lambda" || s == "_elam" {
                Some("λ")
            } else if s == "_jp" {
                Some("jp")
            } else if s == "_closed" {
                Some("closed")
            } else if drop_prefix_q(s, "_lam_").is_some_and(is_all_digits)
                || drop_prefix_q(s, "_elam_").is_some_and(is_all_digits)
            {
                Some("λ")
            } else {
                None
            }
        }
        _ => None,
    }
}

/// `Lean.Name.Demangle.isSpecIndex`.
pub fn is_spec_index(c: &NamePart) -> bool {
    match c {
        NamePart::Str(s) => drop_prefix_q(s, "spec_").is_some_and(is_all_digits),
        _ => false,
    }
}

fn is_num0(p: Option<&NamePart>) -> bool {
    matches!(p, Some(NamePart::Num(n)) if n.is_zero())
}

fn is_private(p: Option<&NamePart>) -> bool {
    matches!(p, Some(NamePart::Str(s)) if s == "_private")
}

/// `Lean.Name.Demangle.stripPrivate`: the start after a `_private.<Module>.0.` prefix.
pub fn strip_private(comps: &[NamePart], start: usize, stop: usize) -> (usize, bool) {
    if stop.saturating_sub(start) >= 3 && is_private(comps.get(start)) {
        for i in start + 1..stop {
            if is_num0(comps.get(i)) {
                if i + 1 < stop {
                    return (i + 1, true);
                } else {
                    return (start, false);
                }
            }
        }
        (start, false)
    } else {
        (start, false)
    }
}

/// `Lean.Name.Demangle.SpecEntry`.
pub struct SpecEntry {
    pub name: String,
    pub flags: Vec<&'static str>,
}

/// `Lean.Name.Demangle.processSpecContext`.
pub fn process_spec_context(comps: &[NamePart]) -> SpecEntry {
    let mut begin = 0;
    if comps.len() >= 3 && is_private(comps.first()) {
        for i in 1..comps.len() {
            if is_num0(comps.get(i)) && i + 1 < comps.len() {
                begin = i + 1;
                break;
            }
        }
    }
    let mut parts: Vec<NamePart> = Vec::new();
    let mut flags: Vec<&'static str> = Vec::new();
    for c in &comps[begin..] {
        match match_suffix(c) {
            Some(flag) => {
                if !flags.contains(&flag) {
                    flags.push(flag);
                }
            }
            None => {
                if !is_spec_index(c) {
                    parts.push(c.clone());
                }
            }
        }
    }
    SpecEntry {
        name: format_name_parts(&parts),
        flags,
    }
}

/// `Lean.Name.Demangle.postprocessNameParts`: the readable name with its flags and
/// specialization contexts.
pub fn postprocess_name_parts(components: &[NamePart]) -> String {
    if components.is_empty() {
        return String::new();
    }
    let (priv_start, is_priv) = strip_private(components, 0, components.len());
    let mut parts: Vec<NamePart> = components[priv_start..].to_vec();
    let mut flags: Vec<&'static str> = Vec::new();
    let mut cont = true;
    while cont && !parts.is_empty() {
        let last = parts.last().unwrap();
        match match_suffix(last) {
            Some(flag) => {
                flags.push(flag);
                parts.pop();
            }
            None => match last {
                NamePart::Num(_) => {
                    if parts.len() >= 2 {
                        match match_suffix(&parts[parts.len() - 2]) {
                            Some(flag) => {
                                flags.push(flag);
                                parts.pop();
                                parts.pop();
                            }
                            None => cont = false,
                        }
                    } else {
                        cont = false;
                    }
                }
                _ => cont = false,
            },
        }
    }
    if is_priv {
        flags.push("private");
    }
    // Hygienic suffixes (`_@` onward).
    if let Some(i) = parts
        .iter()
        .position(|p| matches!(p, NamePart::Str(s) if s.starts_with("_@")))
    {
        parts.truncate(i);
    }
    // Specialization contexts (`_at_ ... _spec N`).
    let mut spec_entries: Vec<SpecEntry> = Vec::new();
    let at = str_part("_at_");
    let spec = str_part("_spec");
    if let Some(fa) = parts.iter().position(|p| *p == at) {
        let base: Vec<NamePart> = parts[..fa].to_vec();
        let rest: Vec<NamePart> = parts[fa..].to_vec();
        let mut entries: Vec<Vec<NamePart>> = Vec::new();
        let mut current_ctx: Option<Vec<NamePart>> = None;
        let mut remaining: Vec<NamePart> = Vec::new();
        let mut skip_next = false;
        for p in &rest {
            if skip_next {
                skip_next = false;
                continue;
            }
            if *p == at {
                if let Some(ctx) = current_ctx.take() {
                    entries.push(ctx);
                }
                current_ctx = Some(Vec::new());
            } else if *p == spec {
                if let Some(ctx) = current_ctx.take() {
                    entries.push(ctx);
                }
                skip_next = true;
            } else if matches!(p, NamePart::Str(s) if s.starts_with("_spec")) {
                if let Some(ctx) = current_ctx.take() {
                    entries.push(ctx);
                }
            } else {
                match current_ctx.as_mut() {
                    Some(ctx) => ctx.push(p.clone()),
                    None => remaining.push(p.clone()),
                }
            }
        }
        if let Some(ctx) = current_ctx {
            if !ctx.is_empty() {
                entries.push(ctx);
            }
        }
        for entry in &entries {
            let se = process_spec_context(entry);
            if !se.name.is_empty() || !se.flags.is_empty() {
                spec_entries.push(se);
            }
        }
        parts = base;
        parts.extend(remaining);
    }
    let name = if parts.is_empty() {
        "?".to_string()
    } else {
        format_name_parts(&parts)
    };
    let mut result = name;
    if !flags.is_empty() {
        result.push_str(" [");
        result.push_str(&flags.join(", "));
        result.push(']');
    }
    for entry in &spec_entries {
        let ctx_str = if entry.name.is_empty() {
            "?"
        } else {
            entry.name.as_str()
        };
        result.push_str(" spec at ");
        result.push_str(ctx_str);
        if !entry.flags.is_empty() {
            result.push('[');
            result.push_str(&entry.flags.join(", "));
            result.push(']');
        }
    }
    result
}

/// `Lean.Name.Demangle.demangleBody`.
pub fn demangle_body(body: &str) -> String {
    postprocess_name_parts(&name_to_name_parts(&demangle_str(body)))
}

/// `n` as `.str .anonymous s`.
fn single_str(n: &Name) -> Option<String> {
    match n.view() {
        NameView::Str { pre, str } if matches!(pre.view(), NameView::Anonymous) => {
            Some(str.as_str().to_string())
        }
        _ => None,
    }
}

/// `Lean.Name.Demangle.demangleWithPkg`: an `lp_`-prefixed symbol's body and package, split at
/// the first `_` that leaves a one-component package and a mangled body.
pub fn demangle_with_pkg(s: &str) -> Option<(String, String)> {
    for (pos, c) in s.char_indices() {
        if c == '_' && pos != 0 {
            let next = pos + c.len_utf8();
            if next == s.len() {
                continue;
            }
            let pkg = &s[..pos];
            let body = &s[next..];
            let valid_pkg = demangle_q_str(pkg).is_some_and(|n| single_str(&n).is_some());
            if valid_pkg && demangle_q_str(body).is_some() {
                let pkg_name = single_str(&demangle_str(pkg)).unwrap_or_else(|| pkg.to_string());
                return Some((demangle_body(body), pkg_name));
            }
        }
    }
    None
}

/// `Lean.Name.Demangle.stripColdSuffix`.
pub fn strip_cold_suffix(s: &str) -> (&str, &str) {
    match s.find(".cold") {
        Some(pos) => (&s[..pos], &s[pos..]),
        None => (s, ""),
    }
}

/// `Lean.Name.Demangle.demangleCore`.
pub fn demangle_core(s: &str) -> Option<String> {
    if let Some(body) = drop_prefix_q(s, "_init_l_") {
        if !body.is_empty() {
            return Some(format!("[init] {}", demangle_body(body)));
        }
    }
    if let Some(after) = drop_prefix_q(s, "_init_lp_") {
        if let Some((name, pkg)) = demangle_with_pkg(after) {
            return Some(format!("[init] {name} ({pkg})"));
        }
    }
    if let Some(body) = drop_prefix_q(s, "initialize_l_") {
        if !body.is_empty() {
            return Some(format!("[module_init] {}", demangle_body(body)));
        }
    }
    if let Some(after) = drop_prefix_q(s, "initialize_lp_") {
        if let Some((name, pkg)) = demangle_with_pkg(after) {
            return Some(format!("[module_init] {name} ({pkg})"));
        }
    }
    if let Some(body) = drop_prefix_q(s, "initialize_") {
        if !body.is_empty() {
            return Some(format!("[module_init] {}", demangle_body(body)));
        }
    }
    if let Some(body) = drop_prefix_q(s, "l_") {
        if !body.is_empty() {
            return Some(demangle_body(body));
        }
    }
    if let Some(after) = drop_prefix_q(s, slean_base::symbol::OF_A_PACKAGE) {
        if let Some((name, pkg)) = demangle_with_pkg(after) {
            return Some(format!("{name} ({pkg})"));
        }
    }
    None
}

/// `Lean.Name.Demangle.demangleSymbol` on a Rust string.
pub fn demangle_symbol_str(symbol: &str) -> Option<String> {
    if symbol.is_empty() {
        return None;
    }
    let (core, cold_suffix) = strip_cold_suffix(symbol);
    if let Some(rest) = drop_prefix_q(core, "lean_apply_") {
        if is_all_digits(rest) {
            let r = format!("<apply/{rest}>");
            return Some(if cold_suffix.is_empty() {
                r
            } else {
                format!("{r} {cold_suffix}")
            });
        }
    }
    if core == "_lean_main" {
        return Some(if cold_suffix.is_empty() {
            "[lean] main".to_string()
        } else {
            format!("[lean] main {cold_suffix}")
        });
    }
    let result = demangle_core(core)?;
    Some(if cold_suffix.is_empty() {
        result
    } else {
        format!("{result} {cold_suffix}")
    })
}

/// `Lean.Name.Demangle.demangleSymbol`.
#[lean_obj::lean_export("Lean.Name.Demangle.demangleSymbol")]
pub fn demangle_symbol(symbol: LString) -> LOption<LString> {
    LOption::from_option(demangle_symbol_str(symbol.as_str()).map(|s| LString::new(&s)))
}

/// `Lean.Name.Demangle.skipWhile`: the first byte position from `pos` whose character fails
/// `pred`.
fn skip_while(s: &str, pos: usize, pred: impl Fn(char) -> bool) -> usize {
    let mut p = pos;
    for c in s[pos..].chars() {
        if !pred(c) {
            break;
        }
        p += c.len_utf8();
    }
    p
}

/// `Lean.Name.Demangle.splitAt₂`.
fn split_at2(s: &str, p1: usize, p2: usize) -> (String, String, String) {
    (
        s[..p1].to_string(),
        s[p1..p2].to_string(),
        s[p2..].to_string(),
    )
}

/// `Lean.Name.Demangle.extractSymbol.tryLinux`: `./lean(SYMBOL+0x2a) [0x555...]`.
fn try_linux(line: &str) -> Option<(String, String, String)> {
    let paren_pos = line.find('(')?;
    let sym_start = paren_pos + 1;
    let delim_pos = sym_start + line[sym_start..].find(['+', ')'])?;
    if delim_pos == sym_start {
        return None;
    }
    Some(split_at2(line, sym_start, delim_pos))
}

/// `Lean.Name.Demangle.extractSymbol.tryMacOS`: `N   lib   0xADDR SYMBOL + offset`.
fn try_mac_os(line: &str) -> Option<(String, String, String)> {
    let zx_pos = line.find("0x")?;
    let after_zero = zx_pos + 1;
    if after_zero == line.len() {
        return None;
    }
    let after_x = after_zero + 1;
    let after_hex = skip_while(line, after_x, |c| c.is_ascii_hexdigit());
    let sym_start = skip_while(line, after_hex, |c| c == ' ');
    if sym_start == line.len() {
        return None;
    }
    let sym_end = line[sym_start..]
        .find(" + ")
        .map_or(line.len(), |i| sym_start + i);
    if sym_end == sym_start {
        return None;
    }
    Some(split_at2(line, sym_start, sym_end))
}

/// `Lean.Name.Demangle.extractSymbol`: the symbol of a backtrace line (glibc or macOS form).
pub fn extract_symbol(line: &str) -> Option<(String, String, String)> {
    try_linux(line).or_else(|| try_mac_os(line))
}

/// `Lean.Name.Demangle.demangleBtLine` on a Rust string.
pub fn demangle_bt_line_str(line: &str) -> Option<String> {
    let (pfx, sym, sfx) = extract_symbol(line)?;
    let demangled = demangle_symbol_str(&sym)?;
    Some(format!("{pfx}{demangled}{sfx}"))
}

/// `Lean.Name.Demangle.demangleBtLine`: the backtrace line with its symbol demangled.
#[lean_obj::lean_export("Lean.Name.Demangle.demangleBtLine")]
pub fn demangle_bt_line(line: LString) -> LOption<LString> {
    LOption::from_option(demangle_bt_line_str(line.as_str()).map(|s| LString::new(&s)))
}

/// `Lean.Name.Demangle.demangleBtLineCStr` (`@[export lean_demangle_bt_line_cstr]`): the
/// demangled line, `""` when it has no Lean symbol.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.NameDemangling.0.Lean.Name.Demangle.demangleBtLineCStr",
    symbol = "lean_demangle_bt_line_cstr"
)]
pub fn demangle_bt_line_c_str(line: LString) -> LString {
    LString::new(&demangle_bt_line_str(line.as_str()).unwrap_or_default())
}

/// Registers [`demangle_bt_line_str`] as the runtime's backtrace demangler: what
/// `lean_demangle_bt_line_cstr` does for object.cpp's `print_backtrace` (a panic's frames read
/// `String.Slice.pos! [boxed]+0x8b`, not `l_String_Slice_pos_x21___boxed+0x26`). The driver calls
/// it at startup, and before Lean runs in a program linked against slean's `libleanshared`.
pub fn install_backtrace_demangler() {
    slean_rt::object::set_backtrace_demangler(demangle_bt_line_str);
}
