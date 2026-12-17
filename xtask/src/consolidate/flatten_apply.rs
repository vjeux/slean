//! `cargo xtask consolidate flatten --apply`: the moves of [`super::flatten`]'s table, with the
//! module tree and every module path following.
//!
//! 1. Each file's top-level `mod x;` declarations (column 0, no `#[path]`) are taken out; each
//!    child module's attributes and visibility are kept (private becomes `pub(crate)`, as a
//!    module may now be used from another parent's subtree).
//! 2. The files move; a file and a directory of the same module are united in the directory's
//!    `mod.rs`; a directory without a module file gets one.
//! 3. Each module file declares its directory's children again.
//! 4. Paths: `crate::a::b` and `slean_lean::a::b` (longest moved module prefix, `crate::{…}`
//!    groups item by item), `super::` and `self::` resolved against the file's old module (inline
//!    `mod x { … }` blocks included): kept when they still reach the same item, else written as
//!    `crate::` paths.
//! 5. Repository paths (`<crate>/src/<old>`) and `slean_lean::` paths in other text files.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use super::flatten::module_path;

/// One top-level module declaration taken out of a file.
#[derive(Debug, Clone)]
pub struct Decl {
    /// Its outer doc comments and attributes, as written above it.
    pub attrs: Vec<String>,
    pub vis: String,
    /// Its place among all the old declarations (files in order, then lines): the new
    /// declarations keep it, so that `#[macro_use]` modules still come before their users.
    pub order: usize,
}

/// The module a child declaration `mod name;` in `file` (relative to src/) defines.
fn child_module(file: &str, name: &str) -> String {
    let m = module_path(file);
    if m.is_empty() {
        name.to_string()
    } else {
        format!("{m}::{name}")
    }
}

/// The line `take_decls` leaves where the declarations were.
const MODS_MARKER: &str = "//@@flatten-mods@@";

/// The module name as written (`r#match` → `match`).
fn bare(name: &str) -> &str {
    name.strip_prefix("r#").unwrap_or(name)
}

/// A module name as a declaration writes it (`match` → `r#match`).
pub fn declared(name: &str) -> String {
    if super::flatten::is_keyword(name) {
        format!("r#{name}")
    } else {
        name.to_string()
    }
}

/// Takes the top-level `mod x;` declarations out of `text` (except those of `keep`): (new text,
/// child name → decl). A declaration's doc comments and attributes go with it.
pub fn take_decls(text: &str, keep: &BTreeSet<String>) -> (String, Vec<(String, Decl)>) {
    let lines: Vec<&str> = text.split_inclusive('\n').collect();
    let mut out: Vec<String> = vec![];
    let mut decls = vec![];
    let mut i = 0;
    while i < lines.len() {
        let l = lines[i].trim_end_matches('\n');
        let (vis, rest) = split_vis(l);
        if let Some(name) = rest.strip_prefix("mod ").and_then(|r| r.strip_suffix(';')) {
            let name = bare(name.trim()).to_string();
            if name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                && !name.is_empty()
                && !keep.contains(&name)
            {
                let mut attrs: Vec<String> = vec![];
                while let Some(last) = out.last() {
                    let t = last.trim_end_matches('\n');
                    if (t.starts_with("#[") && !t.starts_with("#![")) || t.starts_with("///") {
                        attrs.insert(0, t.to_string());
                        out.pop();
                    } else {
                        break;
                    }
                }
                if attrs.iter().any(|a| a.starts_with("#[path")) {
                    // Pinned by `#[path]`: left as it is.
                    for a in attrs {
                        out.push(format!("{a}\n"));
                    }
                    out.push(lines[i].to_string());
                    i += 1;
                    continue;
                }
                if decls.is_empty() {
                    // Where the regenerated declarations go (macros defined above them stay
                    // visible to the modules they declare).
                    out.push(format!("{MODS_MARKER}\n"));
                }
                decls.push((
                    name,
                    Decl {
                        attrs,
                        vis: vis.to_string(),
                        order: 0,
                    },
                ));
                i += 1;
                continue;
            }
        }
        out.push(lines[i].to_string());
        i += 1;
    }
    (out.concat(), decls)
}

/// `pub(crate) mod x;` → (`pub(crate)`, `mod x;`); column 0 only.
fn split_vis(l: &str) -> (&str, &str) {
    if l.starts_with(' ') || l.starts_with('\t') {
        return ("", "");
    }
    if let Some(r) = l.strip_prefix("pub(") {
        if let Some(close) = r.find(')') {
            let end = 4 + close + 1;
            return (&l[..end], l[end..].trim_start());
        }
    }
    if let Some(r) = l.strip_prefix("pub ") {
        return ("pub", r.trim_start());
    }
    ("", l)
}

/// The new path of an old module path (longest moved prefix), `None` when nothing moved.
pub fn map_module(old: &str, modmap: &BTreeMap<String, String>) -> Option<String> {
    let segs: Vec<&str> = old.split("::").collect();
    for n in (1..=segs.len()).rev() {
        let prefix = segs[..n].join("::");
        if let Some(new) = modmap.get(&prefix) {
            let rest = segs[n..].join("::");
            return Some(if rest.is_empty() {
                new.clone()
            } else if new.is_empty() {
                rest
            } else {
                format!("{new}::{rest}")
            });
        }
    }
    None
}

/// The identifier path at the start of `s` (`a::b::c`, stopping before `::{`, `::*` or a
/// non-path character): (path, its length in bytes).
fn path_at(s: &str) -> (String, usize) {
    let b = s.as_bytes();
    let mut i = 0;
    let mut segs: Vec<&str> = vec![];
    loop {
        let start = i;
        while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
            i += 1;
        }
        if i == start {
            // `a::` followed by `{` or `*`: back off the `::`.
            if !segs.is_empty() {
                i = start - 2;
            }
            break;
        }
        segs.push(&s[start..i]);
        if s[i..].starts_with("::")
            && s[i + 2..]
                .chars()
                .next()
                .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_')
        {
            i += 2;
            continue;
        }
        break;
    }
    (segs.join("::"), i)
}

/// Rewrites a file's paths. `old_mod`/`new_mod`: the file's module before and after; `modmap`:
/// every moved module; `crate_names`: the prefixes meaning this crate (`crate`, and from other
/// crates `slean_lean`).
pub fn rewrite_file(
    text: &str,
    old_mod: Option<&str>,
    new_mod: Option<&str>,
    modmap: &BTreeMap<String, String>,
    crate_names: &[&str],
    old_mods: Option<&BTreeSet<String>>,
) -> (String, usize) {
    let mut out = String::with_capacity(text.len() + 256);
    let mut n = 0;
    // Inline module stack: (name, brace depth at which it closes).
    let mut stack: Vec<(String, i64)> = vec![];
    let mut depth: i64 = 0;
    for line in text.split_inclusive('\n') {
        let code = line.split("//").next().unwrap_or(line);
        // An inline module opening on this line.
        let t = code.trim_start();
        let (_, rest) = split_vis_any(t);
        if let Some(r) = rest.strip_prefix("mod ") {
            let name: String = r
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                .collect();
            if r[name.len()..].trim_start().starts_with('{') && !name.is_empty() {
                stack.push((name, depth + 1));
            }
        }
        let enclosing_old = old_mod.map(|m| join_mod(m, &stack));
        let enclosing_new = new_mod.map(|m| join_mod(m, &stack));
        // `use child::x;` (a path from the current module, as Rust 2018 allows): as `self::child`.
        let line_owned;
        let line = match (old_mods, enclosing_old.as_deref()) {
            (Some(mods), Some(eo)) => {
                let t = line.trim_start();
                let (_, r) = split_vis_any(t);
                match r.strip_prefix("use ") {
                    Some(after) => {
                        let id: String = after
                            .chars()
                            .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                            .collect();
                        let full = if eo.is_empty() {
                            id.clone()
                        } else {
                            format!("{eo}::{id}")
                        };
                        let next = &after[id.len()..];
                        if !id.is_empty()
                            && !["crate", "super", "self", "std", "core", "alloc"]
                                .contains(&id.as_str())
                            && (next.starts_with("::") || next.starts_with(';'))
                            && mods.contains(&full)
                        {
                            let at = line.len() - after.len();
                            line_owned = format!("{}self::{}", &line[..at], &line[at..]);
                            line_owned.as_str()
                        } else {
                            line
                        }
                    }
                    None => line,
                }
            }
            _ => line,
        };
        out.push_str(&rewrite_line(
            line,
            enclosing_old.as_deref(),
            enclosing_new.as_deref(),
            modmap,
            crate_names,
            &mut n,
        ));
        for ch in code.chars() {
            match ch {
                '{' => depth += 1,
                '}' => {
                    depth -= 1;
                    while stack.last().is_some_and(|(_, d)| depth < *d) {
                        stack.pop();
                    }
                }
                _ => {}
            }
        }
    }
    (out, n)
}

fn split_vis_any(t: &str) -> (&str, &str) {
    if let Some(r) = t.strip_prefix("pub(") {
        if let Some(close) = r.find(')') {
            return (&t[..4 + close + 1], t[4 + close + 1..].trim_start());
        }
    }
    if let Some(r) = t.strip_prefix("pub ") {
        return ("pub", r.trim_start());
    }
    ("", t)
}

fn join_mod(m: &str, stack: &[(String, i64)]) -> String {
    let mut s = m.to_string();
    for (name, _) in stack {
        if s.is_empty() {
            s = name.clone();
        } else {
            s = format!("{s}::{name}");
        }
    }
    s
}

fn parent_of(m: &str, k: usize) -> Option<String> {
    let mut segs: Vec<&str> = if m.is_empty() {
        vec![]
    } else {
        m.split("::").collect()
    };
    for _ in 0..k {
        segs.pop()?;
    }
    Some(segs.join("::"))
}

fn rewrite_line(
    line: &str,
    enc_old: Option<&str>,
    enc_new: Option<&str>,
    modmap: &BTreeMap<String, String>,
    crate_names: &[&str],
    n: &mut usize,
) -> String {
    let b = line.as_bytes();
    let mut out = String::with_capacity(line.len() + 32);
    let mut i = 0;
    'outer: while i < b.len() {
        let boundary = i == 0
            || !(b[i - 1].is_ascii_alphanumeric()
                || b[i - 1] == b'_'
                || b[i - 1] == b':'
                || b[i - 1] == b'$');
        if boundary {
            // `crate::…` / `slean_lean::…`
            for name in crate_names {
                let pre = format!("{name}::");
                if line[i..].starts_with(&pre) {
                    let after = &line[i + pre.len()..];
                    if after.starts_with('{') {
                        // A group: each item from the crate root.
                        if let Some((group, len)) = rewrite_group(after, "", modmap) {
                            if group != after[..len] {
                                *n += 1;
                            }
                            out.push_str(&pre);
                            out.push_str(&group);
                            i += pre.len() + len;
                            continue 'outer;
                        }
                    }
                    let (p, len) = path_at(after);
                    // `crate::a::b::{c, d}`: the items one by one, as absolute paths.
                    if !p.is_empty() && after[len..].starts_with("::{") {
                        if let Some((group, glen)) = rewrite_group(&after[len + 2..], &p, modmap) {
                            let orig = &after[..len + 2 + glen];
                            let changed =
                                group_changes(&after[len + 2..len + 2 + glen], &p, modmap);
                            if changed {
                                *n += 1;
                                out.push_str(&pre);
                                out.push_str(&group);
                            } else {
                                out.push_str(&pre);
                                out.push_str(orig);
                            }
                            i += pre.len() + len + 2 + glen;
                            continue 'outer;
                        }
                    }
                    if !p.is_empty() {
                        if let Some(np) = map_module(&p, modmap) {
                            if np != p {
                                *n += 1;
                            }
                            out.push_str(&pre);
                            out.push_str(&np);
                            i += pre.len() + len;
                            continue 'outer;
                        }
                    }
                }
            }
            // `super::…` (repeated) and `self::…`, inside the crate's own sources.
            if let (Some(eo), Some(en)) = (enc_old, enc_new) {
                let mut k = 0;
                let mut j = i;
                while line[j..].starts_with("super::") {
                    k += 1;
                    j += 7;
                }
                let is_self = k == 0 && line[i..].starts_with("self::");
                if is_self {
                    j = i + 6;
                }
                if k > 0 || is_self {
                    let after = &line[j..];
                    // `super::{a, b}`: the items as absolute paths when anything moved.
                    if after.starts_with('{') {
                        if let (Some(base_old), Some(base_new)) =
                            (parent_of(eo, k), parent_of(en, k))
                        {
                            if let Some((group, glen)) = rewrite_group(after, &base_old, modmap) {
                                let base_moved = map_module(&base_old, modmap)
                                    .unwrap_or(base_old.clone())
                                    != base_new;
                                if base_moved || group_changes(&after[..glen], &base_old, modmap) {
                                    *n += 1;
                                    out.push_str("crate::");
                                    out.push_str(&group);
                                } else {
                                    out.push_str(&line[i..j + glen]);
                                }
                                i = j + glen;
                                continue 'outer;
                            }
                        }
                    }
                    let (p, len) = path_at(after);
                    if let (false, Some(base_old), Some(base_new)) =
                        (p.is_empty(), parent_of(eo, k), parent_of(en, k))
                    {
                        let full_old = if base_old.is_empty() {
                            p.clone()
                        } else {
                            format!("{base_old}::{p}")
                        };
                        let full_new = map_module(&full_old, modmap).unwrap_or(full_old.clone());
                        let kept = if base_new.is_empty() {
                            p.clone()
                        } else {
                            format!("{base_new}::{p}")
                        };
                        if full_new == kept {
                            out.push_str(&line[i..j + len]);
                        } else {
                            *n += 1;
                            out.push_str("crate::");
                            out.push_str(&full_new);
                        }
                        i = j + len;
                        continue 'outer;
                    }
                }
            }
        }
        let ch = line[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

/// Whether any item of a `{…}` group under `base` names a moved module.
fn group_changes(s: &str, base: &str, modmap: &BTreeMap<String, String>) -> bool {
    if map_module(base, modmap).is_some_and(|n| n != base) {
        return true;
    }
    let inner = s.trim_start_matches('{').trim_end_matches('}');
    inner
        .split([',', '{', '}'])
        .map(|t| t.trim())
        .filter(|t| !t.is_empty())
        .any(|t| {
            let (p, _) = path_at(t);
            let full = if p.is_empty() || p == "self" {
                base.to_string()
            } else {
                format!("{base}::{p}")
            };
            map_module(&full, modmap).is_some_and(|n| n != full)
        })
}

/// A `{a::b, c::{d, e}}` group under the module `base` (old paths), rewritten item by item as
/// absolute items under the crate root: (text, length consumed). `None` if unbalanced.
fn rewrite_group(
    s: &str,
    base: &str,
    modmap: &BTreeMap<String, String>,
) -> Option<(String, usize)> {
    let b = s.as_bytes();
    if b.first() != Some(&b'{') {
        return None;
    }
    let mut depth = 0;
    let mut end = None;
    for (i, &c) in b.iter().enumerate() {
        match c {
            b'{' => depth += 1,
            b'}' => {
                depth -= 1;
                if depth == 0 {
                    end = Some(i);
                    break;
                }
            }
            _ => {}
        }
    }
    let end = end?;
    let inner = &s[1..end];
    let mut items: Vec<String> = vec![];
    let mut cur = String::new();
    let mut d = 0;
    for ch in inner.chars() {
        match ch {
            '{' => d += 1,
            '}' => d -= 1,
            ',' if d == 0 => {
                items.push(std::mem::take(&mut cur));
                continue;
            }
            _ => {}
        }
        cur.push(ch);
    }
    items.push(cur);
    let mut out: Vec<String> = vec![];
    for it in items {
        let t = it.trim();
        if t.is_empty() {
            continue;
        }
        let (p, len) = path_at(t);
        let rest = &t[len..];
        if p == "self" {
            // `a::{self}`: the module itself.
            if base.is_empty() {
                out.push(t.to_string());
            } else {
                let np = map_module(base, modmap).unwrap_or(base.to_string());
                out.push(format!("{np}::{{self{rest}}}"));
            }
            continue;
        }
        let full = match (base.is_empty(), p.is_empty()) {
            (true, _) => p.clone(),
            (false, true) => base.to_string(),
            (false, false) => format!("{base}::{p}"),
        };
        if let Some(sub) = rest.strip_prefix("::") {
            if sub.starts_with('{') {
                // A nested group: its items absolute too.
                if let Some((g, _)) = rewrite_group(sub, &full, modmap) {
                    out.push(
                        g.trim_start_matches('{')
                            .trim_end_matches('}')
                            .trim()
                            .to_string(),
                    );
                    continue;
                }
            }
            // `a::*`
            let np = map_module(&full, modmap).unwrap_or(full.clone());
            out.push(format!("{np}::{sub}"));
            continue;
        }
        let np = map_module(&full, modmap).unwrap_or(full.clone());
        out.push(format!("{np}{rest}"));
    }
    Some((format!("{{{}}}", out.join(", ")), end + 1))
}

/// Performs the flatten on the crate at `crate_dir` (relative to `root`), `moves` being the
/// table old → new (relative to `src/`), `merge`: files united into a directory's `mod.rs`.
pub fn apply(
    root: &Path,
    crate_dir: &str,
    moves: &BTreeMap<String, String>,
    other_rust: &[std::path::PathBuf],
    skip: &[String],
    manual: &mut Vec<String>,
) -> Result<(usize, usize), String> {
    let src = root.join(crate_dir).join("src");
    let ident = "slean_lean";
    // Every .rs file under src/, old relative paths.
    let mut all = vec![];
    crate::util::walk(&src, &mut all);
    let all: Vec<String> = all
        .iter()
        .filter_map(|p| {
            p.strip_prefix(&src)
                .ok()
                .map(|p| p.to_string_lossy().to_string())
        })
        .filter(|p| p.ends_with(".rs"))
        .filter(|p| {
            !skip
                .iter()
                .any(|s| p.starts_with(&format!("{}/", s.trim_end_matches('/'))))
        })
        .collect();
    let mut all = all;
    all.sort();
    // Skipped directories keep their declarations.
    let keep: BTreeSet<String> = skip
        .iter()
        .map(|s| {
            s.trim_end_matches('/')
                .rsplit('/')
                .next()
                .unwrap_or("")
                .to_string()
        })
        .collect();
    let new_of =
        |old: &str| -> String { moves.get(old).cloned().unwrap_or_else(|| old.to_string()) };
    // 1. Declarations out; module map.
    let mut decls: BTreeMap<String, Decl> = BTreeMap::new(); // child old module → decl
    let mut texts: BTreeMap<String, String> = BTreeMap::new(); // old path → text (decls out)
    for f in &all {
        let text = std::fs::read_to_string(src.join(f)).map_err(|e| format!("{f}: {e}"))?;
        let (t, ds) = take_decls(&text, &keep);
        for (name, mut d) in ds {
            d.order = decls.len();
            decls.insert(child_module(f, &name), d);
        }
        texts.insert(f.clone(), t);
    }
    // Every old module (for `use child::x;` paths).
    let old_mods: BTreeSet<String> = all.iter().map(|f| module_path(f)).collect();
    // Every module, moved or not: an unmoved module under a moved one must match itself before
    // its parent's prefix does.
    let mut modmap: BTreeMap<String, String> = BTreeMap::new();
    for f in &all {
        let (o, n) = (module_path(f), module_path(&new_of(f)));
        modmap.insert(o, n);
    }
    // 2. Paths rewritten (against old modules), then the files written at their new places.
    let mut sites = 0;
    let mut new_texts: BTreeMap<String, String> = BTreeMap::new();
    for f in &all {
        let old_mod = module_path(f);
        let new_mod = module_path(&new_of(f));
        let (t, k) = rewrite_file(
            &texts[f],
            Some(&old_mod),
            Some(&new_mod),
            &modmap,
            &["$crate", "crate", ident],
            Some(&old_mods),
        );
        sites += k;
        let dst = new_of(f);
        if let Some(prev) = new_texts.get_mut(&dst) {
            // A module file and a directory's mod.rs: one file (inner docs and attributes first).
            let (head_a, body_a) = split_head(prev);
            let (head_b, body_b) = split_head(&t);
            *prev = format!("{head_a}{head_b}\n{body_a}\n{body_b}");
            manual.push(format!(
                "{crate_dir}/src/{dst}: united from two files (check for clashing items)"
            ));
        } else {
            new_texts.insert(dst, t);
        }
    }
    for f in &all {
        std::fs::remove_file(src.join(f)).map_err(|e| format!("{f}: {e}"))?;
    }
    // Macros reached by textual scope (`macro_rules!` in a module, used in its submodules): a
    // user that is no longer under the module imports it through the module's re-export.
    {
        let originals = texts.clone();
        let mut defs: Vec<(String, String, bool)> = vec![]; // (file, macro, re-exported)
        for (f, t) in &originals {
            let mut exported_next = false;
            for line in t.lines() {
                let l = line.trim_start();
                if l.starts_with("#[macro_export") {
                    exported_next = true;
                    continue;
                }
                if let Some(rest) = l.strip_prefix("macro_rules!") {
                    let name: String = rest
                        .trim_start()
                        .chars()
                        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                        .collect();
                    if !name.is_empty() && !exported_next {
                        let re = t.contains(&format!("pub(crate) use {name};"))
                            || t.contains(&format!("pub use {name};"));
                        defs.push((f.clone(), name, re));
                    }
                }
                if !l.starts_with("#[") {
                    exported_next = false;
                }
            }
        }
        let under =
            |m: &str, parent: &str| parent.is_empty() || m.starts_with(&format!("{parent}::"));
        let parent_mod = |m: &str| {
            m.rsplit_once("::")
                .map(|(p, _)| p.to_string())
                .unwrap_or_default()
        };
        // Where each macro is re-exported (`pub(crate) use …name;`), by name.
        let mut reexported_in: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for (f2, t2) in &originals {
            for line in t2.lines() {
                let l = line.trim();
                let l = l
                    .strip_prefix("pub(crate) use ")
                    .or_else(|| l.strip_prefix("pub use "));
                if let Some(rest) = l.and_then(|r| r.strip_suffix(';')) {
                    let last = rest.rsplit("::").next().unwrap_or(rest).trim();
                    reexported_in
                        .entry(last.to_string())
                        .or_default()
                        .insert(f2.clone());
                }
            }
        }
        // A name several files define is left alone (which one a user means is not textual).
        let mut def_count: BTreeMap<String, usize> = BTreeMap::new();
        for (_, name, _) in &defs {
            *def_count.entry(name.clone()).or_default() += 1;
        }
        for (g, t) in &originals {
            let (gm_old, gm_new) = (module_path(g), module_path(&new_of(g)));
            for (f, name, re) in &defs {
                if def_count[name] > 1 {
                    // Several definitions: only the one whose textual scope reached this file.
                    let gm = module_path(g);
                    let reachers: Vec<&String> = defs
                        .iter()
                        .filter(|(f2, n2, _)| {
                            n2 == name && {
                                let fm = module_path(f2);
                                under(&gm, &fm) || under(&gm, &parent_mod(&fm))
                            }
                        })
                        .map(|(f2, _, _)| f2)
                        .collect();
                    if reachers.len() != 1 || reachers[0] != f {
                        continue;
                    }
                }
                if f == g
                    || !t.contains(&format!("{name}!"))
                    || t.contains(&format!("macro_rules! {name}"))
                {
                    continue;
                }
                if t.contains(&format!("::{name};")) || t.contains(&format!("use {name};")) {
                    continue; // imported already
                }
                let (fm_old, fm_new) = (module_path(f), module_path(&new_of(f)));
                // Textual scope reached it: under the defining module, or a sibling after a
                // `#[macro_use]` declaration (under its parent). Kept if that still holds.
                let reached = under(&gm_old, &fm_old) || under(&gm_old, &parent_mod(&fm_old));
                let still = (under(&gm_old, &fm_old) && under(&gm_new, &fm_new))
                    || (!under(&gm_old, &fm_old)
                        && parent_mod(&gm_new) == parent_mod(&fm_new)
                        && parent_mod(&gm_old) == parent_mod(&fm_old));
                if !reached || still {
                    continue;
                }
                let dst = new_of(g);
                let via: Option<String> = if *re {
                    Some(fm_new.clone())
                } else {
                    reexported_in
                        .get(name)
                        .filter(|s| s.len() == 1)
                        .and_then(|s| s.iter().next())
                        .map(|r| module_path(&new_of(r)))
                };
                match via {
                    Some(m) => {
                        if let Some(text) = new_texts.get_mut(&dst) {
                            let path = if m.is_empty() {
                                name.clone()
                            } else {
                                format!("{m}::{name}")
                            };
                            let (head, body) = split_head(text);
                            *text = format!("{head}use crate::{path};\n{body}");
                        }
                    }
                    None => manual.push(format!(
                        "{crate_dir}/src/{dst}: uses `{name}!`, defined in {f} without a re-export"
                    )),
                }
            }
        }
    }
    // 3. Module files for every directory, declaring its children.
    let mut dirs: BTreeSet<String> = BTreeSet::new();
    for f in new_texts.keys() {
        let mut d = f.as_str();
        while let Some((parent, _)) = d.rsplit_once('/') {
            dirs.insert(parent.to_string());
            d = parent;
        }
    }
    // Whether a module file already declares `name` (inline `mod name {`, or a kept `mod name;`).
    let declares = |text: &str, name: &str| -> bool {
        // Top-level declarations only (column 0): an inline block's `mod x;` is another module's.
        let pats = [
            format!("mod {name} {{"),
            format!("mod r#{name} {{"),
            format!("mod {name};"),
            format!("mod r#{name};"),
        ];
        text.lines().any(|l| {
            if l.starts_with(' ') || l.starts_with('\t') {
                return false;
            }
            let (_, rest) = split_vis_any(l);
            pats.iter().any(|p| rest.starts_with(p.as_str()))
        })
    };
    for d in &dirs {
        let m = format!("{d}/mod.rs");
        let (parent, last) = d.rsplit_once('/').unwrap_or(("", d.as_str()));
        let parent_file = if parent.is_empty() {
            "lib.rs".to_string()
        } else {
            format!("{parent}/mod.rs")
        };
        let inline = new_texts
            .get(&parent_file)
            .is_some_and(|t| declares(t, last))
            || new_texts
                .get(&format!("{parent}.rs"))
                .is_some_and(|t| declares(t, last));
        if !inline && !new_texts.contains_key(&m) && !new_texts.contains_key(&format!("{d}.rs")) {
            new_texts.insert(m, format!("//! `{}`.\n", d.replace('/', "::")));
        }
    }
    let files: Vec<String> = new_texts.keys().cloned().collect();
    for f in &files {
        let is_mod_file = f == "lib.rs" || f.ends_with("/mod.rs");
        let dir = if is_mod_file {
            f.rsplit_once('/')
                .map(|(d, _)| d.to_string())
                .unwrap_or_default()
        } else {
            f.trim_end_matches(".rs").to_string()
        };
        let mut children: BTreeSet<String> = BTreeSet::new();
        for g in &files {
            let rest = if dir.is_empty() {
                Some(g.as_str())
            } else {
                g.strip_prefix(&format!("{dir}/"))
            };
            let Some(rest) = rest else { continue };
            if g == f || (dir.is_empty() && (rest == "lib.rs" || rest == "main.rs")) {
                continue;
            }
            let child = match rest.split_once('/') {
                Some((c, r))
                    if r == "mod.rs"
                        || !r.contains('/')
                            && files.contains(
                                &format!("{dir}/{c}/mod.rs")
                                    .trim_start_matches('/')
                                    .to_string(),
                            ) =>
                {
                    c.to_string()
                }
                Some((c, _)) => {
                    if files.iter().any(|x| {
                        x == &format!(
                            "{}{c}/mod.rs",
                            if dir.is_empty() {
                                String::new()
                            } else {
                                format!("{dir}/")
                            }
                        )
                    }) {
                        c.to_string()
                    } else {
                        continue;
                    }
                }
                None => rest.trim_end_matches(".rs").to_string(),
            };
            if child == "mod" {
                continue;
            }
            children.insert(child);
        }
        let current = new_texts[f].clone();
        // A child declared inline (`pub mod do_ { … }`) gets its directory's new files declared
        // inside its block.
        let subdirs: BTreeSet<String> = files
            .iter()
            .filter_map(|g| {
                let rest = if dir.is_empty() {
                    Some(g.as_str())
                } else {
                    g.strip_prefix(&format!("{dir}/"))
                };
                rest.and_then(|r| r.split_once('/'))
                    .map(|(d, _)| d.to_string())
            })
            .collect();
        for c in subdirs.iter().filter(|c| declares(&current, c)) {
            let sub = if dir.is_empty() {
                c.clone()
            } else {
                format!("{dir}/{c}")
            };
            let mut inner: Vec<String> = vec![];
            for g in &files {
                if let Some(rest) = g.strip_prefix(&format!("{sub}/")) {
                    let name = match rest.split_once('/') {
                        Some((d, "mod.rs")) => d.to_string(),
                        Some(_) => continue,
                        None => rest.trim_end_matches(".rs").to_string(),
                    };
                    if name != "mod" {
                        inner.push(name);
                    }
                }
            }
            if inner.is_empty() {
                continue;
            }
            let text = new_texts.get_mut(f).unwrap();
            let lines: Vec<String> = text.split_inclusive('\n').map(String::from).collect();
            let open = lines.iter().position(|l| {
                let (_, rest) = split_vis_any(l);
                !l.starts_with(' ')
                    && (rest.starts_with(&format!("mod {c} {{"))
                        || rest.starts_with(&format!("mod r#{c} {{")))
            });
            let Some(open) = open else { continue };
            // The block's extent: to the first column-0 `}` after it.
            let close = lines[open + 1..]
                .iter()
                .position(|l| l.starts_with('}'))
                .map(|k| open + 1 + k)
                .unwrap_or(lines.len());
            let block: String = lines[open + 1..close].concat();
            let block_mod = if module_path(f).is_empty() {
                c.clone()
            } else {
                format!("{}::{c}", module_path(f))
            };
            let mut add = String::new();
            // A re-export of a module that now lives here becomes its declaration.
            let mut replace_lines: BTreeSet<usize> = BTreeSet::new();
            for name in inner {
                let declared_inside = [
                    format!("mod {name};"),
                    format!("mod r#{name};"),
                    format!("mod {name} {{"),
                ]
                .iter()
                .any(|p| block.contains(p.as_str()));
                if declared_inside {
                    continue;
                }
                let reexport = format!("use crate::{block_mod}::{name};");
                if let Some(k) = (open + 1..close).find(|&k| {
                    let t = lines[k].trim();
                    t.ends_with(&reexport) && t.starts_with("pub")
                }) {
                    replace_lines.insert(k);
                    continue;
                }
                add.push_str(&format!("    pub mod {};\n", declared(&name)));
            }
            if !add.is_empty() || !replace_lines.is_empty() {
                let mut out: Vec<String> = lines[..=open].to_vec();
                out.push(add);
                for (k, l) in lines.iter().enumerate().skip(open + 1) {
                    if replace_lines.contains(&k) {
                        let name = l
                            .trim()
                            .trim_end_matches(';')
                            .rsplit("::")
                            .next()
                            .unwrap_or("")
                            .to_string();
                        out.push(format!("    pub mod {};\n", declared(&name)));
                    } else {
                        out.push(l.clone());
                    }
                }
                *text = out.concat();
            }
        }
        let current = new_texts[f].clone();
        children.retain(|c| !declares(&current, c));
        if children.is_empty() {
            continue;
        }
        let mut block = String::new();
        // Each child with its old declaration, in the old order (`#[macro_use]` ones first).
        let mut ordered: Vec<(bool, usize, String, Vec<String>, String)> = vec![];
        for c in &children {
            let new_child = if module_path(f).is_empty() {
                c.clone()
            } else {
                format!("{}::{c}", module_path(f))
            };
            // The child's old module: the module whose new path this is.
            let old_child = modmap
                .iter()
                .find(|(_, n)| **n == new_child)
                .map(|(o, _)| o.clone())
                .unwrap_or(new_child.clone());
            let (attrs, vis, order) = match decls.get(&old_child) {
                Some(d) => (
                    d.attrs.clone(),
                    if d.vis.is_empty() {
                        "pub(crate)".to_string()
                    } else {
                        d.vis.clone()
                    },
                    d.order,
                ),
                None => (vec![], "pub".to_string(), usize::MAX),
            };
            let macro_use = attrs.iter().any(|a| a.contains("macro_use"));
            ordered.push((!macro_use, order, c.clone(), attrs, vis));
        }
        ordered.sort_by(|a, b| (a.0, a.1, &a.2).cmp(&(b.0, b.1, &b.2)));
        let ordered_names: Vec<String> = ordered.iter().map(|x| x.2.clone()).collect();
        for (_, _, c, attrs, vis) in ordered {
            for a in attrs {
                block.push_str(&a);
                block.push('\n');
            }
            block.push_str(&format!("{vis} mod {};\n", declared(&c)));
        }
        let text = new_texts.get_mut(f).unwrap();
        // A united container's re-exports of what are now this module's own children go.
        let me = module_path(f);
        let own: Vec<String> = ordered_names
            .iter()
            .flat_map(|c| {
                let p = if me.is_empty() {
                    c.clone()
                } else {
                    format!("{me}::{c}")
                };
                ["pub use", "pub(crate) use", "use"]
                    .iter()
                    .map(move |u| format!("{u} crate::{p};"))
                    .collect::<Vec<_>>()
            })
            .collect();
        *text = text
            .split_inclusive('\n')
            .filter(|l| !own.iter().any(|o| l.trim() == o.as_str()))
            .collect();
        let marker = format!("{MODS_MARKER}\n");
        if text.contains(&marker) {
            *text = text.replacen(&marker, &block, 1);
        } else {
            let (head, body) = split_head(text);
            *text = format!(
                "{head}{}{block}\n{}",
                if head.is_empty() { "" } else { "\n" },
                body.trim_start_matches('\n')
            );
        }
    }
    for t in new_texts.values_mut() {
        if t.contains(MODS_MARKER) {
            *t = t
                .split_inclusive('\n')
                .filter(|l| l.trim() != MODS_MARKER)
                .collect();
        }
    }
    for (f, t) in &new_texts {
        let p = src.join(f);
        if let Some(parent) = p.parent() {
            std::fs::create_dir_all(parent).map_err(|e| e.to_string())?;
        }
        std::fs::write(&p, t).map_err(|e| format!("{f}: {e}"))?;
    }
    // Skipped directories stay, but their paths to moved modules follow.
    for s in skip {
        let mut v = vec![];
        crate::util::walk(&src.join(s.trim_end_matches('/')), &mut v);
        for p in v
            .into_iter()
            .filter(|p| p.extension().is_some_and(|e| e == "rs"))
        {
            let Ok(rel) = p
                .strip_prefix(&src)
                .map(|r| r.to_string_lossy().to_string())
            else {
                continue;
            };
            let Ok(t) = std::fs::read_to_string(&p) else {
                continue;
            };
            let m = module_path(&rel);
            let (nt, k) = rewrite_file(
                &t,
                Some(&m),
                Some(&m),
                &modmap,
                &["$crate", "crate", ident],
                Some(&old_mods),
            );
            if k > 0 {
                sites += k;
                std::fs::write(&p, nt).map_err(|e| e.to_string())?;
            }
        }
    }
    // 4. Other crates' `slean_lean::` paths.
    for p in other_rust {
        let Ok(t) = std::fs::read_to_string(p) else {
            continue;
        };
        let (nt, k) = rewrite_file(&t, None, None, &modmap, &[ident], None);
        if k > 0 {
            sites += k;
            std::fs::write(p, nt).map_err(|e| e.to_string())?;
        }
    }
    Ok((new_texts.len(), sites))
}

/// A file's leading inner docs and attributes (`//!`, `#![…]`, with the blank lines and comments
/// between them), and the rest.
fn split_head(t: &str) -> (String, String) {
    let lines: Vec<&str> = t.split_inclusive('\n').collect();
    let mut last_inner: Option<usize> = None;
    let mut depth: i64 = 0; // inside a multi-line `#![…]`
    for (i, line) in lines.iter().enumerate() {
        let l = line.trim_start();
        if depth > 0 {
            depth += l.matches('[').count() as i64 - l.matches(']').count() as i64;
            last_inner = Some(i);
            continue;
        }
        if l.starts_with("//!") {
            last_inner = Some(i);
        } else if l.starts_with("#![") {
            depth = l.matches('[').count() as i64 - l.matches(']').count() as i64;
            last_inner = Some(i);
        } else if !(l.trim().is_empty() || l.starts_with("//")) {
            break;
        }
    }
    match last_inner {
        None => (String::new(), t.to_string()),
        Some(i) => (lines[..=i].concat(), lines[i + 1..].concat()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Module paths follow their modules; `super::` stays where it still reaches the same item.
    #[test]
    fn flatten_rewrites_module_paths() {
        let modmap: BTreeMap<String, String> = [
            ("simp".to_string(), "meta::tactic::simp".to_string()),
            (
                "simp::rewrite".to_string(),
                "meta::tactic::simp::rewrite".to_string(),
            ),
            (
                "tactic_meta::fun_ind".to_string(),
                "meta::tactic::fun_ind".to_string(),
            ),
        ]
        .into_iter()
        .collect();
        let (t, n) = rewrite_file(
            "use crate::simp::rewrite::go;\nuse super::main::x;\nuse super::super::tactic_meta::fun_ind::y;\nuse crate::{simp::a, meta::b};\n",
            Some("simp::rewrite"),
            Some("meta::tactic::simp::rewrite"),
            &modmap,
            &["crate", "slean_lean"],
            None,
        );
        assert_eq!(
            t,
            "use crate::meta::tactic::simp::rewrite::go;\nuse super::main::x;\nuse crate::meta::tactic::fun_ind::y;\nuse crate::{meta::tactic::simp::a, meta::b};\n"
        );
        assert_eq!(n, 3);
        let (t, ds) = take_decls(
            "//! Docs.\n#[cfg(test)]\nmod tests;\npub mod a;\n#[path = \"x.rs\"]\nmod y;\nfn f() {}\n",
            &BTreeSet::new(),
        );
        assert_eq!(
            t,
            format!("//! Docs.\n{MODS_MARKER}\n#[path = \"x.rs\"]\nmod y;\nfn f() {{}}\n")
        );
        assert_eq!(ds.len(), 2);
        assert_eq!(ds[0].1.attrs, vec!["#[cfg(test)]".to_string()]);
    }
}
