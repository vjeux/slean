//! What isn't alike on Linux, macOS and Windows, for `cargo xtask one-answer` (spec 006 FR20).
//!
//! vjeux, Dec 29, 2026: "Please stop having divergences in behavior between the three platforms. Do the work completely."
//! What was quicker, or a repair, had come to Linux alone again and again, with nothing or a slower way for the other two.
//!
//! This reads the conditions of a file (`cfg`), and asks of each thing under one, by its name: who has it? It is found where
//!
//! 1. Linux has it, and macOS or Windows doesn't: `#[cfg(unix)] fn f`, and no `f` for Windows;
//! 2. Linux has a way of its own, and the other two share one: `#[cfg(target_os = "linux")] fn f` beside
//!    `#[cfg(not(target_os = "linux"))] fn f`, which mostly does nothing, or is what Linux had before.
//!
//! A way for each of the three is none, and neither is what macOS or Windows alone needs.
//!
//! What it can't tell is for the commit's reader to see: whether an arm does what the others do, and how much there is in
//! one. A module that's Linux's own is one place, whatever is in it, by its `mod` line; so one that's done for all three a
//! function at a time can be two for a while. And where Windows has the same by another name, it's a place until both have
//! one.

use crate::platform::Platform;
use proc_macro2::{Delimiter, TokenStream, TokenTree};
use std::collections::BTreeMap;
use syn::Meta;
use syn::punctuated::Punctuated;

/// Some of the platforms that slean is for, a bit each.
type On = u8;

const fn bit(p: Platform) -> On {
    1 << p as u8
}

const LINUX: On = bit(Platform::Linux) | bit(Platform::LinuxAarch64);
const MACOS: On = bit(Platform::Darwin) | bit(Platform::DarwinAarch64);
const WINDOWS: On = bit(Platform::Windows);

/// Whether the condition holds on `p` in slean as it's released: with every feature, and without what's there for tests alone.
fn holds(condition: &Meta, p: Platform) -> bool {
    let (os, arch) = p.system();
    match condition {
        Meta::Path(name) if name.is_ident("unix") => !p.is_windows(),
        Meta::Path(name) if name.is_ident("windows") => p.is_windows(),
        Meta::Path(name) => {
            let is = |n: &&str| name.is_ident(n);
            !["test", "debug_assertions", "miri", "fuzzing"]
                .iter()
                .any(is)
        }
        Meta::NameValue(is) => {
            let value = match &is.value {
                syn::Expr::Lit(l) => match &l.lit {
                    syn::Lit::Str(s) => s.value(),
                    _ => return true,
                },
                _ => return true,
            };
            let has = |name: &str| is.path.is_ident(name);
            if has("target_os") {
                value == os
            } else if has("target_family") {
                value == if p.is_windows() { "windows" } else { "unix" }
            } else if has("target_vendor") {
                (value == "apple") == p.is_mac()
            } else if has("target_env") {
                value == if p.is_mac() { "" } else { "gnu" }
            } else {
                !has("target_arch") || value == arch
            }
        }
        Meta::List(of) => {
            let mut each = parts(of).into_iter().map(|c| holds(&c, p));
            if of.path.is_ident("all") {
                each.all(|h| h)
            } else if of.path.is_ident("any") {
                each.any(|h| h)
            } else {
                !of.path.is_ident("not") || !each.next().unwrap_or(false)
            }
        }
    }
}

fn parts(of: &syn::MetaList) -> Vec<Meta> {
    let each = of.parse_args_with(Punctuated::<Meta, syn::Token![,]>::parse_terminated);
    each.map(|e| e.into_iter().collect()).unwrap_or_default()
}

/// Whether the condition asks for a system. (One that asks for a processor alone is none of these.)
fn asks_a_system(condition: &Meta) -> bool {
    let of = [
        "unix",
        "windows",
        "target_os",
        "target_family",
        "target_vendor",
    ];
    of.iter().any(|n| condition.path().is_ident(n))
        || matches!(condition, Meta::List(l) if parts(l).iter().any(asks_a_system))
}

/// Those of the platforms `outer` on which the condition `code` holds, if it asks for a system.
fn these(code: TokenStream, outer: On) -> Option<On> {
    let condition: Meta = syn::parse2(code).ok()?;
    let all = Platform::ALL.into_iter();
    let its = all.filter(|p| holds(&condition, *p)).map(bit);
    asks_a_system(&condition).then(|| outer & its.sum::<On>())
}

/// Whether a thing isn't alike on the platforms `outer`, of which each of `arms` has it in a way of its own: Linux has it and another one doesn't, or
/// Linux has a way alone and macOS and Windows share one.
fn is_unlike(arms: &[On], outer: On) -> bool {
    let has = arms.iter().fold(0, |all, a| all | a);
    let alone = |a: &On| *a != 0 && a & !LINUX == 0;
    let shared = |a: &On| a & MACOS != 0 && a & WINDOWS != 0;
    has & LINUX != 0 && (has != outer || arms.iter().any(alone) && arms.iter().any(shared))
}

/// What a thing in a list of code is called.
enum Called {
    /// An item, a `let`, a field, by its name.
    Name(String),
    /// A `use`, by what it brings. (A block of foreign functions brings nothing.)
    Brings(Vec<String>),
    /// A statement, a block, an arm of a `match`: a row of them is one thing.
    Nothing,
}

/// A thing in a list of code.
struct Thing {
    called: Called,
    line: usize,
    /// The platforms that have it.
    on: On,
    /// It's under a condition that asks for a system.
    gated: bool,
}

fn mark(t: Option<&TokenTree>, c: char) -> bool {
    matches!(t, Some(TokenTree::Punct(p)) if p.as_char() == c)
}

fn word(t: Option<&TokenTree>) -> Option<String> {
    match t {
        Some(TokenTree::Ident(n)) => Some(n.to_string()),
        _ => None,
    }
}

fn group(t: Option<&TokenTree>, of: Delimiter) -> Option<TokenStream> {
    match t {
        Some(TokenTree::Group(g)) if g.delimiter() == of => Some(g.stream()),
        _ => None,
    }
}

/// The word that says what an item is, and where: behind `pub(crate) unsafe extern "C"`.
fn kind_of(code: &[TokenTree]) -> Option<(String, usize)> {
    let mut i = 0;
    loop {
        let w = word(code.get(i))?;
        let next = word(code.get(i + 1));
        i += match &*w {
            "pub" if group(code.get(i + 1), Delimiter::Parenthesis).is_some() => 2,
            "pub" | "unsafe" | "async" | "default" => 1,
            "const" if matches!(next.as_deref(), Some("fn" | "unsafe" | "extern")) => 1,
            // (`extern "C" fn`; `extern "C" { … }` is a block of foreign functions)
            "extern" => match (code.get(i + 1), word(code.get(i + 2))) {
                (Some(TokenTree::Literal(_)), Some(_)) => 2,
                (Some(TokenTree::Ident(_)), _) => 1,
                _ => return Some((w, i)),
            },
            _ => return Some((w, i)),
        };
    }
}

const NAMED: [&str; 9] = [
    "fn", "struct", "enum", "union", "trait", "mod", "const", "static", "type",
];

/// What the thing that's `code` is called.
fn called(code: &[TokenTree]) -> Called {
    let text = |code: &[TokenTree]| code.iter().cloned().collect::<TokenStream>().to_string();
    let colon = |i: usize| mark(code.get(i), ':');
    if let Some((kind, at)) = kind_of(code) {
        let name = |n: usize| word(code.get(at + n)).filter(|w| w != "mut");
        match &*kind {
            kind if NAMED.contains(&kind) => {
                if let Some(name) = name(1).or_else(|| name(2)) {
                    return Called::Name(name);
                }
            }
            "macro_rules" => return name(2).map_or(Called::Nothing, Called::Name),
            "impl" => {
                let body = |t: &TokenTree| group(Some(t), Delimiter::Brace).is_some();
                let end = code.iter().position(body).unwrap_or(code.len());
                return Called::Name(text(&code[..end]));
            }
            // (`let a: B = c`, `let A::B(c) = d`)
            "let" => {
                let ends = |i: &usize| {
                    mark(code.get(*i), '=') || colon(*i) && !colon(*i + 1) && !colon(*i - 1)
                };
                let end = (1..code.len()).find(ends).unwrap_or(code.len());
                return Called::Name(text(&code[..end]));
            }
            "use" => {
                let mut names = Vec::new();
                let item: TokenStream = format!("{};", text(code)).parse().unwrap_or_default();
                if let Ok(item) = syn::parse2::<syn::ItemUse>(item) {
                    brought(&item.tree, &mut names);
                }
                return Called::Brings(names);
            }
            "extern" => return Called::Brings(Vec::new()),
            _ => {}
        }
    }
    let field = word(code.first()).filter(|_| colon(1) && !colon(2));
    field.map_or(Called::Nothing, |n| Called::Name(format!(".{n}")))
}

/// Where the thing that `code` begins with ends.
fn end_of(code: &[TokenTree]) -> usize {
    let kind = kind_of(code).map(|(kind, _)| kind);
    let kind = kind.as_deref().unwrap_or("");
    let whole = ["let", "use", "const", "static", "type"].contains(&kind);
    let item = ["fn", "struct", "enum", "union", "trait", "mod", "impl"].contains(&kind);
    let mut i = 0;
    while i < code.len() {
        if mark(code.get(i), ';') || !whole && !item && mark(code.get(i), ',') {
            return i;
        }
        i += 1;
        if whole || group(code.get(i - 1), Delimiter::Brace).is_none() {
            continue;
        }
        // (`if a { } else { }`, `match a { }.b()`, `if let A { b } = c { }`)
        let goes_on = |c: &char| mark(code.get(i), *c);
        if word(code.get(i)).as_deref() != Some("else") && !['.', '?', '=', '|'].iter().any(goes_on)
        {
            return i;
        }
    }
    i
}

/// The names that a `use` brings.
fn brought(tree: &syn::UseTree, out: &mut Vec<String>) {
    match tree {
        syn::UseTree::Path(p) => brought(&p.tree, out),
        syn::UseTree::Group(g) => g.items.iter().for_each(|t| brought(t, out)),
        syn::UseTree::Name(n) => out.push(n.ident.to_string()),
        syn::UseTree::Rename(r) => out.push(r.rename.to_string()),
        syn::UseTree::Glob(_) => {}
    }
}

/// What isn't alike on the platforms `outer` in the list `code`, which they have, and in what's in it: each with its line.
fn look(code: TokenStream, mut outer: On, out: &mut Vec<(usize, String)>) {
    let all: Vec<TokenTree> = code.into_iter().collect();
    let mut things = Vec::new();
    let mut i = 0;
    while i < all.len() {
        if mark(all.get(i), ';') || mark(all.get(i), ',') {
            i += 1;
            continue;
        }
        let line = |i: usize| all.get(i).map_or(0, |t| t.span().start().line);
        let (mut on, mut gated, mut for_tests) = (outer, None, false);
        while mark(all.get(i), '#') {
            let of_all = usize::from(mark(all.get(i + 1), '!'));
            let Some(attribute) = group(all.get(i + 1 + of_all), Delimiter::Bracket) else {
                break;
            };
            let at = line(i);
            i += 2 + of_all;
            for_tests |= crate::one_answer::for_tests(attribute.clone());
            let attribute: Vec<TokenTree> = attribute.into_iter().collect();
            let is_cfg = word(attribute.first()).as_deref() == Some("cfg");
            let condition = group(attribute.get(1), Delimiter::Parenthesis).filter(|_| is_cfg);
            let Some(its) = condition.and_then(|c| these(c, on)) else {
                continue;
            };
            // `#![cfg(…)]` is about the whole list
            if of_all == 1 {
                if is_unlike(&[its], outer) {
                    out.push((at, format!("all of it: {}", who(&[its], outer))));
                }
                outer = its;
            } else {
                gated.get_or_insert(at);
            }
            on = its;
        }
        let begin = i;
        i += end_of(&all[i..]);
        let thing = &all[begin..i];
        if for_tests {
            continue;
        }
        things.push(Thing {
            called: called(thing),
            line: gated.unwrap_or_else(|| line(begin)),
            on,
            gated: gated.is_some(),
        });
        asked(thing, on, out);
        for t in thing {
            if let TokenTree::Group(g) = t {
                look(g.stream(), on, out);
            }
        }
    }
    let mut named: BTreeMap<&str, Vec<&Thing>> = BTreeMap::new();
    let mut rows: Vec<Vec<&Thing>> = vec![Vec::new()];
    for t in &things {
        match (&t.called, rows.last_mut()) {
            (Called::Name(name), _) => named.entry(name).or_default().push(t),
            (Called::Nothing, Some(row)) if t.gated => row.push(t),
            (Called::Nothing, _) => rows.push(Vec::new()),
            (Called::Brings(_), _) => {}
        }
    }
    // (an import by itself is no place: what uses it is. Another thing by the same name on each is one, like an item's)
    let mut brought: BTreeMap<&str, Vec<&Thing>> = BTreeMap::new();
    for t in &things {
        if let Called::Brings(names) = &t.called {
            for name in names {
                match named.get_mut(name.as_str()) {
                    Some(of) => of.push(t),
                    None => brought.entry(name).or_default().push(t),
                }
            }
        }
    }
    brought.retain(|_, of| of.iter().fold(0, |all, t| all | t.on) == outer);
    named.append(&mut brought);
    let rows = rows.into_iter().map(|of| ("a statement", of));
    for (name, of) in named.into_iter().chain(rows) {
        let arms: Vec<On> = of.iter().map(|t| t.on).collect();
        if let Some(first) = of.iter().filter(|t| t.gated).map(|t| t.line).min()
            && is_unlike(&arms, outer)
        {
            out.push((first, format!("{name}: {}", who(&arms, outer))));
        }
    }
}

/// Where `code`, which the platforms `outer` have, asks for Linux by itself: `cfg!(…)`, `OS == "linux"`.
fn asked(code: &[TokenTree], outer: On, out: &mut Vec<(usize, String)>) {
    for (i, t) in code.iter().enumerate() {
        let line = t.span().start().line;
        let before = |n: usize, c: char| i >= n && mark(code.get(i - n), c);
        if word(Some(t)).as_deref() == Some("cfg")
            && mark(code.get(i + 1), '!')
            && let Some(condition) = group(code.get(i + 2), Delimiter::Parenthesis)
        {
            let shown = format!("cfg!({condition})");
            // (where it says no, the others go another way: `cfg!(windows)` is what Windows needs, `cfg!(not(target_os = "linux"))` a way that two share)
            let arms = these(condition, outer).map(|on| [on, outer & !on]);
            let is_unlike = |[on, not]: &[On; 2]| match on & LINUX {
                0 => is_unlike(&[*on, *not], outer),
                _ => *not != 0,
            };
            if let Some([on, _]) = arms.filter(is_unlike) {
                out.push((line, format!("{shown}: {}", who(&[on], outer))));
            }
        }
        let is_linux = matches!(t, TokenTree::Literal(l) if l.to_string() == "\"linux\"");
        if is_linux && before(1, '=') && (before(2, '=') || before(2, '!')) {
            out.push((line, "\"linux\": Linux by itself".to_string()));
        }
    }
}

/// Which of the systems `outer` have none of `arms`, in words.
fn who(arms: &[On], outer: On) -> String {
    let has = arms.iter().fold(0, |all, a| all | a);
    let systems = [("Linux", LINUX), ("macOS", MACOS), ("Windows", WINDOWS)];
    let without = systems.iter().filter(|(_, s)| outer & s & !has != 0);
    let without: Vec<&str> = without.map(|(name, _)| *name).collect();
    match without[..] {
        [] => "Linux goes its own way, and the others share one".into(),
        _ => format!("not on {}", without.join(" and ")),
    }
}

/// What the file `text` has that isn't alike on Linux, macOS and Windows, but for what's only there for tests: each with its line.
pub fn unlike(text: &str) -> Vec<(usize, String)> {
    let mut out = Vec::new();
    if (text.contains("cfg") || text.contains("\"linux\""))
        && let Ok(code) = text.parse::<TokenStream>()
    {
        look(code, LINUX | MACOS | WINDOWS, &mut out);
    }
    out.sort();
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn found(text: &str) -> Vec<String> {
        let of = unlike(text).into_iter();
        of.map(|(line, what)| format!("{line} {what}")).collect()
    }

    /// spec 006 FR20: where each system has its own way, or an import brings it, nothing is said; nor of what macOS or Windows alone needs, of what goes by the
    /// processor or a feature, or of what's there for tests.
    #[test]
    fn what_each_system_has_is_no_place() {
        for alike in [
            "fn f() {}",
            "#[cfg(unix)] fn f() {}\n#[cfg(windows)] fn f() {}",
            "#[cfg(target_os = \"linux\")] fn f() {}\n#[cfg(target_os = \"macos\")] fn f() {}\n#[cfg(windows)] fn f() {}",
            "#[cfg(not(target_os = \"macos\"))] mod a;\n#[cfg(target_vendor = \"apple\")] mod a;",
            "#[cfg(unix)] struct A;\n#[cfg(not(unix))] type A = u8;",
            "#[cfg(unix)] use a::{b, c as f};\n#[cfg(windows)] pub(crate) unsafe extern \"C\" fn f() {}",
            // statements, arms, fields
            "fn f() { #[cfg(unix)] { a() } #[cfg(windows)] { b() } }",
            "fn f() { #[cfg(unix)] a(); #[cfg(windows)] b(); }",
            "fn f() { #[cfg(unix)] if a { b() } else { c() } #[cfg(windows)] d(); }",
            "fn f() { match x { #[cfg(unix)] A => 1, #[cfg(windows)] 3 => 1, _ => 2 } }",
            "fn f() { #[cfg(unix)] let a: A = { 1 }; b(); #[cfg(windows)] let a = 2; }",
            "fn f() -> A { A { #[cfg(unix)] a: 1, #[cfg(windows)] a: 2, b } }",
            // what the others need
            "#[cfg(windows)] fn wide() {}",
            "#[cfg(target_os = \"macos\")] fn f() {}",
            "fn f() { if cfg!(windows) { a() } if cfg!(target_os = \"macos\") { b() } }",
            // the processor, a feature, tests
            "#[cfg(target_arch = \"x86_64\")] fn f() {}",
            "#[cfg(feature = \"a\")] fn f() {}",
            "#[cfg(all(test, unix))] fn t() {}",
            "#[cfg(test)] mod tests { #[cfg(unix)] fn t() {} }",
            // in what Windows doesn't have anyway, and has by itself
            "#[cfg(unix)] fn f() { #[cfg(target_os = \"linux\")] a(); #[cfg(target_os = \"macos\")] b(); }\n#[cfg(windows)] fn f() {}",
            // an import is no place where nobody else has the name, only what uses it is; and a comment is none
            "#[cfg(target_os = \"linux\")] use a::b;\n// #[cfg(unix)] fn f() {}",
        ] {
            assert_eq!(found(alike), [""; 0], "{alike}");
        }
    }

    /// spec 006 FR20: what Linux has and macOS or Windows hasn't is a place, by its name and the line of its condition, and so is a way of Linux's own beside one
    /// that the other two share, for one processor or one C library too.
    #[test]
    fn what_a_system_is_without_is_a_place() {
        let two = "not on macOS and Windows";
        let shared = "Linux goes its own way, and the others share one";
        for (text, places) in [
            (
                "/// f\n#[cfg(unix)]\nfn f() {}",
                vec!["2 f: not on Windows".to_string()],
            ),
            (
                "#[cfg(target_os = \"linux\")] fn f() {}",
                vec![format!("1 f: {two}")],
            ),
            (
                "#[cfg(target_os = \"linux\")] fn f() {}\n#[cfg(windows)] fn f() {}",
                vec!["1 f: not on macOS".into()],
            ),
            (
                "#[cfg(target_os = \"linux\")] fn f() {}\n#[cfg(not(target_os = \"linux\"))] fn f() {}",
                vec![format!("1 f: {shared}")],
            ),
            (
                "#[cfg(all(target_os = \"linux\", target_env = \"gnu\", feature = \"a\"))] fn f() {}\n\
                 #[cfg(not(all(target_os = \"linux\", target_env = \"gnu\", feature = \"a\")))] fn f() {}",
                vec![format!("1 f: {shared}")],
            ),
            (
                "fn f() {\n #[cfg(all(target_os = \"linux\", target_arch = \"x86_64\"))] { a() }\n\
                 #[cfg(all(target_os = \"linux\", target_arch = \"aarch64\"))] { b() }\n\
                 #[cfg(not(target_os = \"linux\"))] { c() } }",
                vec![format!("2 a statement: {shared}")],
            ),
            // (the two aren't one row: what's between them runs everywhere)
            (
                "fn f() { #[cfg(target_os = \"linux\")] a(); b(); #[cfg(not(target_os = \"linux\"))] c(); }",
                vec![format!("1 a statement: {two}")],
            ),
            (
                "#[cfg(target_os = \"linux\")] use a::Quick as Alloc;\n#[cfg(not(target_os = \"linux\"))] use std::alloc::System as Alloc;",
                vec![format!("1 Alloc: {shared}")],
            ),
            (
                "fn f() { let a = 1;\n #[cfg(target_os = \"linux\")] let a = 2; }",
                vec![format!("2 let a: {shared}")],
            ),
            (
                "mod a {\n #[cfg(unix)] impl A for B {}\n struct C { #[cfg(unix)] c: u8, d: u8 } }",
                vec![
                    "2 impl A for B: not on Windows".into(),
                    "3 .c: not on Windows".into(),
                ],
            ),
            // a question in the code
            (
                "fn f() { if cfg!(target_os = \"linux\") { a() } }",
                vec![format!("1 cfg!(target_os = \"linux\"): {two}")],
            ),
            (
                "fn f() { g(cfg!(unix)); let b = !cfg!(not(target_os = \"linux\")); }",
                vec![
                    "1 cfg!(not (target_os = \"linux\")): not on Linux".into(),
                    "1 cfg!(unix): not on Windows".into(),
                ],
            ),
            (
                "fn f() { if std::env::consts::OS == \"linux\" { a(\"linux\") } }",
                vec!["1 \"linux\": Linux by itself".into()],
            ),
            // a whole file
            (
                "//! f\n#![cfg(target_os = \"linux\")]\nfn f() { cfg!(target_os = \"linux\") }",
                vec![format!("2 all of it: {two}")],
            ),
        ] {
            assert_eq!(found(text), places, "{text}");
        }
    }
}
