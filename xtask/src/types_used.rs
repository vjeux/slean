//! spec 016 FR60: which of lean-types' generated views the workspace names. `cargo xtask abi-gen
//! --safe --prune-types` writes them to crates/lean-abi-gen/types-used.txt, and the checked-in
//! views are those types and the ones their constructors' fields reach.
//!
//! A type is named where its path is: `lean_types::<module>::<T>` (or `<T>Api`, `<T>View`,
//! `kinds::<T>`), in code or in a `use` (brace groups expanded); its bare name in a file that
//! imports its module's types with a glob (`use lean_types::<module>::*`); `<alias>::<T>` where
//! `use lean_types::<module> [as <alias>]` names its module. Inside lean-types' hand-written
//! modules, `crate::<module>::<T>` is the same. Bare words alone (`Config`, `State`) name nothing:
//! most such words are other types or fields.

use rustc_hash::{FxHashMap, FxHashSet};
use std::path::Path;

/// The known views: path (`lean::expr::Expr`) -> Lean name, and module -> its (Rust name, Lean
/// name)s.
pub struct Views {
    by_path: FxHashMap<String, String>,
    by_module: FxHashMap<String, Vec<(String, String)>>,
}

impl Views {
    /// From each view's Lean name and path relative to lean-types' root.
    pub fn new(views: &[(String, String)]) -> Views {
        let mut by_path = FxHashMap::default();
        let mut by_module: FxHashMap<String, Vec<(String, String)>> = FxHashMap::default();
        for (lean, path) in views {
            by_path.insert(path.clone(), lean.clone());
            if let Some((m, ident)) = path.rsplit_once("::") {
                by_module
                    .entry(m.to_string())
                    .or_default()
                    .push((ident.to_string(), lean.clone()));
            }
        }
        Views { by_path, by_module }
    }

    /// The Lean type a path's last segment names: `<T>`, `<T>Api`, `<T>View`, or `kinds::<T>`.
    fn lookup(&self, segs: &[&str]) -> Option<&String> {
        let (last, init) = segs.split_last()?;
        let module = if init.last() == Some(&"kinds") {
            &init[..init.len() - 1]
        } else {
            init
        };
        let module = module.join("::");
        [
            *last,
            last.strip_suffix("Api").unwrap_or(""),
            last.strip_suffix("View").unwrap_or(""),
        ]
        .into_iter()
        .filter(|n| !n.is_empty())
        .find_map(|n| self.by_path.get(&format!("{module}::{n}")))
    }
}

fn is_ident_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// The path segments at `s[*i..]` (`a::r#match::B`, raw identifiers kept), up to anything else.
fn chain(s: &str, i: &mut usize) -> Vec<String> {
    let mut segs = vec![];
    loop {
        let st = *i;
        if s[*i..].starts_with("r#") {
            *i += 2;
        }
        while *i < s.len() && s[*i..].starts_with(is_ident_char) {
            *i += s[*i..].chars().next().map_or(1, char::len_utf8);
        }
        if *i == st || &s[st..*i] == "r#" {
            *i = st;
            break;
        }
        segs.push(s[st..*i].to_string());
        if s[*i..].starts_with("::")
            && (s[*i + 2..].starts_with(is_ident_char) || s[*i + 2..].starts_with("r#"))
        {
            *i += 2;
        } else {
            break;
        }
    }
    segs
}

/// The paths a `use` tree starting at `s[*i..]` names (relative to its prefix): a chain of
/// segments, then optionally `{ tree, ... }`, `*` or `as <alias>`. Each path comes with its alias
/// when it has one; a glob's last segment is `*`.
fn use_tree(s: &str, i: &mut usize) -> Vec<(Vec<String>, Option<String>)> {
    let b = s.as_bytes();
    let skip_ws = |i: &mut usize| {
        while *i < b.len() && (b[*i] as char).is_whitespace() {
            *i += 1;
        }
    };
    let mut segs: Vec<String> = vec![];
    loop {
        skip_ws(i);
        if *i < b.len() && b[*i] == b'{' {
            *i += 1;
            let mut out = vec![];
            loop {
                skip_ws(i);
                if *i >= b.len() {
                    return out;
                }
                if b[*i] == b'}' {
                    *i += 1;
                    return out;
                }
                if b[*i] == b',' {
                    *i += 1;
                    continue;
                }
                let start = *i;
                for (mut p, a) in use_tree(s, i) {
                    // `self` names the module itself.
                    if p.first().is_some_and(|x| x == "self") {
                        p.remove(0);
                    }
                    let mut full = segs.clone();
                    full.extend(p);
                    out.push((full, a));
                }
                if *i == start {
                    *i += 1;
                }
            }
        }
        if *i < b.len() && b[*i] == b'*' {
            *i += 1;
            segs.push("*".into());
            return vec![(segs, None)];
        }
        let start = *i;
        if s[*i..].starts_with("r#") {
            *i += 2;
        }
        while *i < b.len() && is_ident_char(b[*i] as char) {
            *i += 1;
        }
        if *i == start {
            return vec![(segs, None)];
        }
        segs.push(s[start..*i].to_string());
        skip_ws(i);
        if s[*i..].starts_with("::") {
            *i += 2;
            continue;
        }
        if s[*i..].starts_with("as") && s[*i + 2..].starts_with(|c: char| c.is_whitespace()) {
            *i += 2;
            skip_ws(i);
            let a = *i;
            while *i < b.len() && is_ident_char(b[*i] as char) {
                *i += 1;
            }
            return vec![(segs, Some(s[a..*i].to_string()))];
        }
        return vec![(segs, None)];
    }
}

/// The Lean types file `text` names, its paths starting with `prefix` (`lean_types::`, or
/// `crate::` in lean-types itself).
pub fn named_in(text: &str, prefix: &str, views: &Views) -> FxHashSet<String> {
    let mut out = FxHashSet::default();
    let mut globs: Vec<String> = vec![];
    let mut aliases: Vec<(String, String)> = vec![];
    let mut from = 0;
    while let Some(at) = text[from..].find(prefix) {
        let s = from + at;
        from = s + prefix.len();
        if text[..s].ends_with(|c: char| is_ident_char(c) || c == ':') {
            continue;
        }
        let line_start = text[..s].rfind('\n').map_or(0, |n| n + 1);
        let before = text[line_start..s].trim();
        let in_use = before == "use" || before.ends_with(" use") || before.ends_with(")use");
        let mut i = from;
        let paths = if in_use {
            use_tree(text, &mut i)
        } else {
            // A path in code: its segments, up to anything else (`<`, `(`, ...).
            vec![(chain(text, &mut i), None)]
        };
        for (segs, alias) in paths {
            let refs: Vec<&str> = segs.iter().map(String::as_str).collect();
            if refs.last() == Some(&"*") {
                globs.push(refs[..refs.len() - 1].join("::"));
                continue;
            }
            // Any prefix of the path may be the type (`Expr::app`, `Name::anonymous`).
            for k in 1..=refs.len() {
                if let Some(l) = views.lookup(&refs[..k]) {
                    out.insert(l.clone());
                }
            }
            // A module named by a `use` (any module, not only one with views): its alias (or last
            // segment) qualifies paths below.
            if in_use && !segs.is_empty() && views.lookup(&refs).is_none() {
                let a = alias.unwrap_or_else(|| segs.last().cloned().unwrap_or_default());
                if a != "_" {
                    aliases.push((a, segs.join("::")));
                }
            }
        }
    }
    if !globs.is_empty() || !aliases.is_empty() {
        let words: FxHashSet<&str> = text
            .split(|c: char| !is_ident_char(c))
            .filter(|w| !w.is_empty())
            .collect();
        for m in globs {
            for (ident, lean) in views.by_module.get(&m).into_iter().flatten() {
                if words.contains(ident.as_str())
                    || words.contains(format!("{ident}Api").as_str())
                    || words.contains(format!("{ident}View").as_str())
                {
                    out.insert(lean.clone());
                }
            }
        }
        for (a, m) in aliases {
            let pat = format!("{a}::");
            let mut from = 0;
            while let Some(at) = text[from..].find(&pat) {
                let s = from + at;
                from = s + pat.len();
                if text[..s].ends_with(|c: char| is_ident_char(c) || c == ':' || c == '#') {
                    continue;
                }
                let mut i = from;
                let rest = chain(text, &mut i);
                let mut full: Vec<String> = m.split("::").map(String::from).collect();
                full.extend(rest);
                let refs: Vec<&str> = full.iter().map(String::as_str).collect();
                for k in 1..=refs.len() {
                    if let Some(l) = views.lookup(&refs[..k]) {
                        out.insert(l.clone());
                    }
                }
            }
        }
    }
    out
}

/// The Lean types the workspace's Rust sources name (lean-types' generated views and prelude
/// aside, which name every type), xtask included.
pub fn named_in_workspace(root: &Path, views: &Views) -> Result<FxHashSet<String>, String> {
    let mut out = FxHashSet::default();
    let mut stack = vec![root.join("crates"), root.join("xtask")];
    while let Some(dir) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else {
            continue;
        };
        for e in entries.flatten() {
            let p = e.path();
            let rel = p
                .strip_prefix(root)
                .unwrap_or(&p)
                .to_string_lossy()
                .replace('\\', "/");
            if rel.ends_with("/target")
                || rel == "crates/lean-types/src/gen"
                || rel == "crates/lean-types/compat"
            {
                continue;
            }
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().is_some_and(|x| x == "rs")
                && rel != "crates/lean-types/src/prelude.rs"
            {
                let text = std::fs::read_to_string(&p).map_err(|e| format!("{rel}: {e}"))?;
                out.extend(named_in(&text, "lean_types::", views));
                if rel.starts_with("crates/lean-types/") {
                    out.extend(named_in(&text, "crate::", views));
                }
            }
        }
    }
    Ok(out)
}

/// spec 016 FR60: the functional updates (`with_<field>`) the workspace's Rust sources call (as
/// words: a view's update is the only kind of method so named that lean-types generates),
/// lean-types' generated views and prelude aside; sorted.
pub fn withs_in_workspace(root: &Path) -> Result<Vec<String>, String> {
    let mut out: FxHashSet<String> = FxHashSet::default();
    let mut stack = vec![root.join("crates"), root.join("xtask")];
    while let Some(dir) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else {
            continue;
        };
        for e in entries.flatten() {
            let p = e.path();
            let rel = p
                .strip_prefix(root)
                .unwrap_or(&p)
                .to_string_lossy()
                .replace('\\', "/");
            if rel.ends_with("/target")
                || rel == "crates/lean-types/src/gen"
                || rel == "crates/lean-types/compat"
            {
                continue;
            }
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().is_some_and(|x| x == "rs")
                && rel != "crates/lean-types/src/prelude.rs"
            {
                let text = std::fs::read_to_string(&p).map_err(|e| format!("{rel}: {e}"))?;
                for w in text.split(|c: char| !is_ident_char(c)) {
                    if w.starts_with("with_") && !out.contains(w) {
                        out.insert(w.to_string());
                    }
                }
            }
        }
    }
    let mut v: Vec<String> = out.into_iter().collect();
    v.sort();
    Ok(v)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016 FR60: a type is named by its path, in code or a `use` (brace groups, `self`,
    /// aliases, `Api`/`View`/`kinds::`), or by its bare name under a glob import of its module;
    /// a bare word alone names nothing.
    #[test]
    fn types_are_named_by_their_paths() {
        let views = Views::new(&[
            ("Lean.Expr".into(), "lean::expr::Expr".into()),
            ("Lean.Name".into(), "init::prelude::Name".into()),
            (
                "Lean.Meta.Config".into(),
                "lean::meta::basic::Config".into(),
            ),
            ("Lean.Meta.State".into(), "lean::meta::basic::State".into()),
            ("Lean.Meta.Cache".into(), "lean::meta::basic::Cache".into()),
            ("Lean.Syntax".into(), "init::prelude::Syntax".into()),
            ("Lean.Level".into(), "lean::level::Level".into()),
            (
                "Lean.Parser.Token".into(),
                "lean::parser::types::Token".into(),
            ),
            (
                "Lean.Parser.Alias".into(),
                "lean::parser::types::Alias".into(),
            ),
            (
                "Lean.Elab.Match.Context".into(),
                "lean::elab::r#match::Context".into(),
            ),
        ]);
        let text = r#"
use lean_types::lean::expr::{Expr, ExprApi as _};
use lean_types::lean::meta::basic::{self as mb, StateView};
use lean_types::lean::parser::types::*;
fn f(x: lean_types::init::prelude::Name::Lean) -> Config { mb::Cache::mk(); Token::x() }
fn g(l: &lean_obj::Lean<lean_types::lean::level::kinds::Level>) {}
"#;
        let mut named: Vec<String> = named_in(text, "lean_types::", &views).into_iter().collect();
        named.sort();
        assert_eq!(
            named,
            [
                "Lean.Expr",
                "Lean.Level",
                "Lean.Meta.Cache",
                "Lean.Meta.State",
                "Lean.Name",
                "Lean.Parser.Token"
            ]
        );
        // lean-types' own modules name its views through `crate::`.
        let text = "impl crate::init::prelude::Syntax {}";
        assert!(named_in(text, "crate::", &views).contains("Lean.Syntax"));
        // A raw identifier in a path, through an alias of a module with no views of its own.
        let text = "use crate::lean::elab;\nfn f(_: elab::r#match::Context) {}";
        assert!(named_in(text, "crate::", &views).contains("Lean.Elab.Match.Context"));
    }
}
