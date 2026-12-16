//! `cargo xtask version-diff` (spec 036 FR5): exhaustive behavioral source-body audit of every
//! hand-ported declaration (`Init`, `Std`, `Lean`, and `Lake`) across all five shipped Lean
//! versions (`v4.33.1`, `v4.34.1`, `v4.35.0`, `v4.36.0`, `v4.37.0`).
//!
//! Diffs the normalized upstream `.lean` source bodies (stripping line/block comments, docstrings,
//! and whitespace) across consecutive version pairs (`4.33..4.34`, `4.34..4.35`, `4.35..4.36`,
//! `4.36..4.37`), separates visibility/modifier-only sweeps (`public`, `meta`, `@[expose]`, ...)
//! from genuine behavioral logic diffs, and filters out declarations already covered by
//! `ports-compat.txt` holds/redirects or boundary-matching `slean_version` gates in Rust — while
//! flagging `HELD-DIRECT-CALL` ports whose Rust function is still called directly from Rust.

use crate::port_drift::Toolchain;
use rayon::prelude::*;
use slean_version::LeanMinor;
use std::collections::{BTreeMap, HashMap};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

pub const USAGE: &str =
    "  version-diff [--crate C] [--pair A..B] [--tier 1|2|all] [--include-gated] [--include-modifiers] [--diff] [--out FILE]
      Exhaustive behavioral audit of every hand-ported Lean/Lake/Init/Std declaration across
      v4.33.1 -> v4.34.1 -> v4.35.0 -> v4.36.0 -> v4.37.0 (spec 036 FR5). Compares normalized
      upstream .lean source bodies (ignoring comments/docstrings/whitespace), separates visibility-
      only modifier changes from behavioral diffs, filters out declarations already gated by
      ports-compat.txt or boundary-specific slean_version macros, and flags held ports that Rust
      still calls directly. --out writes a full Markdown audit table.
";

const ALL_VERSIONS: [LeanMinor; 5] = [
    LeanMinor::V4_33,
    LeanMinor::V4_34,
    LeanMinor::V4_35,
    LeanMinor::V4_36,
    LeanMinor::V4_37,
];

const ALL_PAIRS: [(LeanMinor, LeanMinor); 4] = [
    (LeanMinor::V4_35, LeanMinor::V4_36),
    (LeanMinor::V4_36, LeanMinor::V4_37),
    (LeanMinor::V4_34, LeanMinor::V4_35),
    (LeanMinor::V4_33, LeanMinor::V4_34),
];

/// Priority tier: Tier 1 = elaborator/meta/simp/tactic/grind/kernel/env (highest semantic risk);
/// Tier 2 = Init/Std/compiler/lake/parser/pp/server/data/linter.
fn crate_tier(krate: &str) -> u8 {
    match krate {
        "slean-meta" | "slean-simp" | "slean-tactic" | "slean-tactic-meta" | "slean-elab"
        | "slean-elab-decl" | "slean-elab-do" | "slean-kernel" | "slean-kernel-lean"
        | "slean-env" | "slean-grind" | "slean-grind-elab" | "slean-sym" => 1,
        _ => 2,
    }
}

fn lane_owner(krate: &str) -> &'static str {
    match krate {
        "slean-kernel" | "slean-kernel-lean" => "kernel",
        "slean-meta" | "slean-meta-match" => "elaborator-core / perf-meta",
        "slean-simp" | "slean-tactic" | "slean-tactic-meta" | "slean-tactic-do" => "tactics",
        "slean-grind" | "slean-grind-elab" | "slean-sym" => "kernel / grind",
        "slean-elab" | "slean-elab-decl" | "slean-elab-do" | "slean-linter" | "slean-server"
        | "slean-doc" => "frontend",
        "slean-env" => "olean/db",
        "slean-compiler" | "slean-compiler-ir" => "IR / compiler",
        "slean-lake" | "slean-lake-runner" | "slean-build" => "build / lake",
        "slean-parser" | "slean-pp" | "slean-grammar" => "runtime / parser",
        "slean-init" | "slean-data" | "slean-core" | "slean-sat-lean" => "init / runtime",
        _ => "other",
    }
}

/// Normalize Lean source text: strip `-- ...` line comments, nested `/- ... -/` block comments /
/// docstrings (preserving string literals `"..."`), and collapse whitespace to single ASCII spaces.
pub(crate) fn normalize_lean_source(src: &str) -> String {
    let b = src.as_bytes();
    let n = b.len();
    let mut out = String::with_capacity(n);
    let mut i = 0usize;
    let mut depth = 0usize;
    let mut in_str = false;
    let mut prev_space = true;

    let push_space = |out: &mut String, prev_space: &mut bool| {
        if !*prev_space {
            out.push(' ');
            *prev_space = true;
        }
    };

    while i < n {
        if depth > 0 {
            if i + 1 < n && b[i] == b'/' && b[i + 1] == b'-' {
                depth += 1;
                i += 2;
            } else if i + 1 < n && b[i] == b'-' && b[i + 1] == b'/' {
                depth -= 1;
                i += 2;
                if depth == 0 {
                    push_space(&mut out, &mut prev_space);
                }
            } else {
                i += 1;
            }
            continue;
        }
        if in_str {
            if b[i] == b'\\' && i + 1 < n {
                out.push(b[i] as char);
                out.push(b[i + 1] as char);
                i += 2;
                prev_space = false;
                continue;
            }
            if b[i] == b'"' {
                in_str = false;
            }
            let ch = src[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
            prev_space = false;
            continue;
        }
        // Outside strings and block comments:
        if i + 1 < n && b[i] == b'-' && b[i + 1] == b'-' {
            while i < n && b[i] != b'\n' {
                i += 1;
            }
            push_space(&mut out, &mut prev_space);
            continue;
        }
        if i + 1 < n && b[i] == b'/' && b[i + 1] == b'-' {
            depth = 1;
            i += 2;
            continue;
        }
        let ch = src[i..].chars().next().unwrap();
        if ch == '"' {
            in_str = true;
            out.push('"');
            prev_space = false;
        } else if ch.is_whitespace() {
            push_space(&mut out, &mut prev_space);
        } else {
            out.push(ch);
            prev_space = false;
        }
        i += ch.len_utf8();
    }
    if out.ends_with(' ') {
        out.pop();
    }
    out
}

/// Strip visibility/module-system/inlining annotations that carry no runtime behavioral change
/// (`public`, `private`, `protected`, `meta`, `noncomputable`, `partial`, `@[expose]`, `@[inline]`,
/// `@[always_inline]`, `@[macro_inline]`, `@[specialize]`, `@[nospecialize]`,
/// `@[inherit_doc ...]`).
pub(crate) fn strip_lean_modifiers(norm: &str) -> String {
    const DROP_TOKENS: &[&str] = &[
        "public",
        "private",
        "protected",
        "meta",
        "noncomputable",
        "@[expose]",
        "@[inline]",
        "@[always_inline]",
        "@[macro_inline]",
        "@[specialize]",
        "@[nospecialize]",
    ];
    // Also remove `expose` inside multi-attribute lists like `@[expose, inline]` -> `@[]` -> dropped.
    let cleaned = norm
        .replace("@[expose, ", "@[")
        .replace(", expose]", "]")
        .replace(", expose, ", ", ")
        .replace("@[inline, ", "@[")
        .replace(", inline]", "]")
        .replace(", inline, ", ", ")
        .replace("@[always_inline, ", "@[")
        .replace(", always_inline]", "]")
        .replace("@[macro_inline, ", "@[")
        .replace(", macro_inline]", "]");
    let mut out = Vec::new();
    for tok in cleaned.split_whitespace() {
        if DROP_TOKENS.contains(&tok) || tok == "@[]" {
            continue;
        }
        out.push(tok);
    }
    out.join(" ")
}

/// Approximate token-level diff size + concise 1-line before/after snippet of the first divergence.
fn diff_summary(a: &str, b: &str) -> (usize, String) {
    let ta: Vec<&str> = a.split_whitespace().collect();
    let tb: Vec<&str> = b.split_whitespace().collect();
    let mut pre = 0usize;
    while pre < ta.len() && pre < tb.len() && ta[pre] == tb[pre] {
        pre += 1;
    }
    let mut suf = 0usize;
    while suf + pre < ta.len()
        && suf + pre < tb.len()
        && ta[ta.len() - 1 - suf] == tb[tb.len() - 1 - suf]
    {
        suf += 1;
    }
    let da = &ta[pre..ta.len() - suf];
    let db = &tb[pre..tb.len() - suf];
    let score = da.len() + db.len();
    let clip = |v: &[&str]| -> String {
        let joined = v.iter().take(12).copied().collect::<Vec<_>>().join(" ");
        let cleaned = joined.replace('|', "\\|").replace('`', "'");
        let mut s: String = cleaned.chars().take(72).collect();
        if cleaned.chars().count() > 72 || v.len() > 12 {
            s.push_str("...");
        }
        s
    };
    let snippet = format!("`{}` -> `{}`", clip(da), clip(db));
    (score, snippet)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CompatRule {
    Held,
    Redirected,
}

/// Parse `<crate>/ports-compat.txt` into `(predicate, decl, rule)` rows.
fn parse_compat_rules(text: &str) -> Vec<(String, String, CompatRule)> {
    let mut out = Vec::new();
    for raw in text.lines() {
        let l = raw.trim();
        if l.is_empty() || l.starts_with('#') {
            continue;
        }
        let Some((pred, rest)) = l.split_once(char::is_whitespace) else {
            continue;
        };
        let rest = rest.trim();
        let Some((decl, rhs)) = rest.split_once('=') else {
            continue;
        };
        let rhs = rhs.trim();
        let rule = if rhs == "pending" {
            CompatRule::Held
        } else {
            CompatRule::Redirected
        };
        out.push((pred.to_owned(), decl.trim().to_owned(), rule));
    }
    out
}

pub(crate) fn pred_matches(pred: &str, minor: LeanMinor) -> bool {
    let m = minor.minor();
    if let Some(v) = pred.strip_prefix("<=") {
        LeanMinor::parse(v).is_ok_and(|x| m <= x.minor())
    } else if let Some(v) = pred.strip_prefix(">=") {
        LeanMinor::parse(v).is_ok_and(|x| m >= x.minor())
    } else if let Some(v) = pred.strip_prefix("==") {
        LeanMinor::parse(v).is_ok_and(|x| m == x.minor())
    } else if let Some(v) = pred.strip_prefix('<') {
        LeanMinor::parse(v).is_ok_and(|x| m < x.minor())
    } else if let Some(v) = pred.strip_prefix('>') {
        LeanMinor::parse(v).is_ok_and(|x| m > x.minor())
    } else {
        LeanMinor::parse(pred).is_ok_and(|x| m == x.minor())
    }
}

/// Effective `ports-compat.txt` status of `decl` on `target` (last matching rule wins, matching
/// `abi-gen`).
pub(crate) fn compat_status(
    rules: &[(String, String, CompatRule)],
    decl: &str,
    target: LeanMinor,
) -> Option<CompatRule> {
    let mut found = None;
    for (pred, d, rule) in rules {
        if d == decl && pred_matches(pred, target) {
            found = Some(*rule);
        }
    }
    found
}

/// Active hand-written ports of every crate: `crate -> Vec<(lean_decl, rust_path)>`.
/// Skips `derived::*`, `gen_constants::*`, and `= module` (auto-generated per version by abi-gen).
fn hand_ported_entries(root: &Path) -> BTreeMap<String, Vec<(String, String)>> {
    let mut out = BTreeMap::new();
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return out;
    };
    for d in dirs.flatten() {
        let Ok(text) = std::fs::read_to_string(d.path().join("ports.txt")) else {
            continue;
        };
        let krate = d.file_name().to_string_lossy().into_owned();
        let mut entries = Vec::new();
        for l in text.lines().map(str::trim) {
            if l.is_empty() || l.starts_with('#') {
                continue;
            }
            let Some((lean, rust)) = l.split_once('=') else {
                continue;
            };
            let (lean, rust) = (lean.trim(), rust.trim());
            if lean.is_empty()
                || rust.is_empty()
                || rust == "module"
                || rust.starts_with("derived::")
                || rust.starts_with("gen_constants::")
                || rust.starts_with("gen::")
            {
                continue;
            }
            entries.push((lean.to_owned(), rust.to_owned()));
        }
        if !entries.is_empty() {
            out.insert(krate, entries);
        }
    }
    out
}

/// Whether a Rust snippet carries a version gate touching the `lo..hi` boundary.
/// Whether a Rust snippet carries a version gate touching the `lo..hi` boundary, delegates layout
/// differences to `lean_types::compat::*`, or carries an explicit `// version-diff: same` marker
/// for a verified behavior-preserving refactor.
pub(crate) fn text_has_boundary_gate(text: &str, lo: LeanMinor, hi: LeanMinor) -> bool {
    if text.contains("version-diff: same") || text.contains("lean_types::compat::") {
        return true;
    }
    let lm = lo.minor();
    let hm = hi.minor();
    let needles = [
        format!("_4_{hm}!"),
        format!("_4_{lm}!"),
        format!("lean_4_{hm}"),
        format!("lean_4_{lm}"),
        format!("V4_{hm}"),
        format!("V4_{lm}"),
        format!("minor() >= {hm}"),
        format!("minor() <= {lm}"),
        format!("minor() < {hm}"),
        format!("LEAN_MINOR >= {hm}"),
        format!("LEAN_MINOR <= {lm}"),
    ];
    needles.iter().any(|n| text.contains(n.as_str()))
}

/// Indexed Rust source files of the workspace (excluding `gen/` and `target/`) for fast function-
/// body gate detection and direct-caller checks.
struct RustIndex {
    /// `file_path` -> file text
    files: HashMap<PathBuf, String>,
    /// `crate_dir` -> list of `file_path`
    crate_files: HashMap<String, Vec<PathBuf>>,
    /// `fn_ident` -> list of `(crate_dir, file_path, enclosing_fn)` where `ident(` is called
    /// outside `fn ident(` / `pub mod exports` / `#[cfg(test)]`.
    call_sites: HashMap<String, Vec<(String, PathBuf, String)>>,
}

impl RustIndex {
    fn build(root: &Path) -> Self {
        let mut files = HashMap::new();
        let mut crate_files: HashMap<String, Vec<PathBuf>> = HashMap::new();
        let mut call_sites: HashMap<String, Vec<(String, PathBuf, String)>> = HashMap::new();
        let mut stack = vec![root.join("crates")];
        while let Some(dir) = stack.pop() {
            let Ok(rd) = std::fs::read_dir(&dir) else {
                continue;
            };
            for e in rd.flatten() {
                let p = e.path();
                if p.is_dir() {
                    if p.file_name().is_some_and(|n| n != "gen" && n != "target") {
                        stack.push(p);
                    }
                } else if p.extension().is_some_and(|x| x == "rs")
                    && p.components().any(|c| c.as_os_str() == "src")
                    && let Ok(t) = std::fs::read_to_string(&p)
                {
                    let krate = p
                        .strip_prefix(root.join("crates"))
                        .ok()
                        .and_then(|r| r.components().next())
                        .map(|c| c.as_os_str().to_string_lossy().into_owned())
                        .unwrap_or_default();
                    let mut in_test_or_exports = false;
                    let mut enclosing = String::new();
                    for line in t.lines() {
                        let tr = line.trim();
                        if tr.starts_with("#[cfg(test)]") || tr.starts_with("pub mod exports") {
                            in_test_or_exports = true;
                        }
                        if in_test_or_exports || tr.starts_with("//") {
                            continue;
                        }
                        if let Some(rest) = tr.split("fn ").nth(1)
                            && (tr.starts_with("fn ")
                                || tr.starts_with("pub fn ")
                                || tr.starts_with("pub(crate) fn ")
                                || tr.starts_with("pub(super) fn ")
                                || tr.starts_with("pub unsafe fn ")
                                || tr.starts_with("unsafe fn "))
                        {
                            enclosing = rest
                                .chars()
                                .take_while(|c| c.is_alphanumeric() || *c == '_')
                                .collect();
                        }
                        let b = line.as_bytes();
                        let mut j = 0;
                        while j < b.len() {
                            if b[j].is_ascii_alphabetic() || b[j] == b'_' {
                                let s = j;
                                while j < b.len() && (b[j].is_ascii_alphanumeric() || b[j] == b'_')
                                {
                                    j += 1;
                                }
                                if j < b.len()
                                    && b[j] == b'('
                                    && !line[..s].trim_end().ends_with("fn")
                                {
                                    let id = &line[s..j];
                                    if id.len() >= 4 {
                                        call_sites.entry(id.to_owned()).or_default().push((
                                            krate.clone(),
                                            p.clone(),
                                            enclosing.clone(),
                                        ));
                                    }
                                }
                            } else {
                                j += 1;
                            }
                        }
                    }
                    crate_files.entry(krate).or_default().push(p.clone());
                    files.insert(p, t);
                }
            }
        }
        Self {
            files,
            crate_files,
            call_sites,
        }
    }

    /// Resolve `(crate, rust_path)` (e.g. `synth_instance::exports::synth_instance_core`) to its
    /// source file and function name.
    fn resolve_rust_fn(
        &self,
        root: &Path,
        krate: &str,
        rust_path: &str,
    ) -> Option<(PathBuf, String)> {
        // A raw identifier names its module's file without `r#` (`r#try` is `try.rs`).
        let segs: Vec<&str> = rust_path
            .split("::")
            .filter(|s| !s.is_empty() && *s != "crate")
            .map(|s| s.trim_start_matches("r#"))
            .collect();
        let fn_name = (*segs.last()?).to_owned();
        let mod_segs: Vec<&str> = segs[..segs.len() - 1]
            .iter()
            .copied()
            .filter(|s| *s != "exports")
            .collect();
        let src = root.join("crates").join(krate).join("src");
        let mut try_paths = Vec::new();
        if !mod_segs.is_empty() {
            let rel = mod_segs.join("/");
            try_paths.push(src.join(format!("{rel}.rs")));
            try_paths.push(src.join(&rel).join("mod.rs"));
            if mod_segs.len() >= 2 {
                let parent = mod_segs[..mod_segs.len() - 1].join("/");
                try_paths.push(src.join(format!("{parent}.rs")));
                try_paths.push(src.join(&parent).join("mod.rs"));
            }
        } else {
            try_paths.push(src.join("lib.rs"));
        }
        for p in try_paths {
            if self.files.contains_key(&p) {
                return Some((p, fn_name));
            }
        }
        // Fallback: search crate files for `fn <fn_name>`.
        let needle = format!("fn {fn_name}");
        for p in self.crate_files.get(krate)? {
            if self.files.get(p).is_some_and(|t| t.contains(&needle)) {
                return Some((p.clone(), fn_name));
            }
        }
        None
    }

    /// Extract the source text of `fn <name>`, also following one level of same-file callees
    /// (`super::<callee>(` and direct `callee(` defined in the same file) so thin entry wrappers
    /// pick up gates in their underlying implementation.
    fn fn_bodies(&self, path: &Path, fn_name: &str) -> String {
        let primary = self.fn_bodies_direct(path, fn_name);
        let mut combined = primary.clone();
        let mut seen = vec![fn_name.to_owned()];
        // Collect every `ident(` invoked inside `primary` (including `super::ident(`) and follow
        // any same-file helper definition one level deep.
        let b = primary.as_bytes();
        let mut j = 0;
        while j < b.len() {
            if b[j].is_ascii_alphabetic() || b[j] == b'_' {
                let s = j;
                while j < b.len() && (b[j].is_ascii_alphanumeric() || b[j] == b'_') {
                    j += 1;
                }
                if j < b.len() && (b[j] == b'(' || (b[j] == b':' && b.get(j + 1) == Some(&b':'))) {
                    let target = &primary[s..j];
                    if target.len() >= 3
                        && !matches!(target, "pub" | "let" | "for" | "match" | "while" | "return")
                        && !seen.iter().any(|x| x == target)
                    {
                        let body = self.fn_bodies_direct(path, target);
                        if !body.is_empty() {
                            seen.push(target.to_owned());
                            combined.push_str(&body);
                        }
                    }
                }
            } else {
                j += 1;
            }
        }
        combined
    }

    fn fn_bodies_direct(&self, path: &Path, fn_name: &str) -> String {
        let Some(text) = self.files.get(path) else {
            return String::new();
        };
        let mut combined = String::new();
        let pat_a = format!("fn {fn_name}(");
        let pat_b = format!("fn {fn_name}<");
        let lines: Vec<&str> = text.lines().collect();
        let mut i = 0;
        while i < lines.len() {
            let tr = lines[i].trim_start();
            let is_fn = (tr.starts_with("fn ")
                || tr.starts_with("pub fn ")
                || tr.starts_with("pub(crate) fn ")
                || tr.starts_with("pub(super) fn ")
                || tr.starts_with("pub unsafe fn ")
                || tr.starts_with("unsafe fn "))
                && (tr.contains(&pat_a) || tr.contains(&pat_b));
            if is_fn {
                // Include up to 5 preceding lines for `#[cfg(...)]` / `if_ge_4_XX!` wrapper lines.
                let start = i.saturating_sub(5);
                for l in &lines[start..i] {
                    combined.push_str(l);
                    combined.push('\n');
                }
                let mut depth = 0i32;
                let mut saw_open = false;
                while i < lines.len() {
                    let l = lines[i];
                    combined.push_str(l);
                    combined.push('\n');
                    for ch in l.chars() {
                        if ch == '{' {
                            depth += 1;
                            saw_open = true;
                        } else if ch == '}' {
                            depth -= 1;
                        }
                    }
                    i += 1;
                    if saw_open && depth <= 0 {
                        break;
                    }
                }
            } else {
                i += 1;
            }
        }
        combined
    }

    /// True if `path` is excluded from compilation on `minor` by a module-level `slean_version`
    /// gate in `lib.rs` / `mod.rs` or at the top of `path`.
    fn module_excluded_on(&self, root: &Path, krate: &str, path: &Path, minor: LeanMinor) -> bool {
        let src = root.join("crates").join(krate).join("src");
        let gates = crate::import_drift::module_gates(path, &src);
        !crate::import_drift::compiled_for(&gates, minor.minor() as u32)
    }

    /// True if any Rust code outside `exports`/`tests` calls `fn_name(` from a function that is
    /// neither module-excluded nor itself held on `minor`.
    fn has_direct_rust_caller(
        &self,
        root: &Path,
        krate: &str,
        fn_name: &str,
        minor: LeanMinor,
        held_fns: &HashMap<String, std::collections::HashSet<String>>,
    ) -> bool {
        let Some(sites) = self.call_sites.get(fn_name) else {
            return false;
        };
        let krate_ident = krate.replace('-', "_");
        sites.iter().any(|(caller_krate, caller_path, enclosing)| {
            if self.module_excluded_on(root, caller_krate, caller_path, minor) {
                return false;
            }
            if !enclosing.is_empty()
                && held_fns
                    .get(caller_krate)
                    .is_some_and(|s| s.contains(enclosing))
            {
                return false;
            }
            if caller_krate == krate {
                return true;
            }
            self.files
                .get(caller_path)
                .is_some_and(|t| t.contains(&krate_ident))
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Status {
    Ungated,
    HeldDirectCall,
    ModifierOnly,
    Gated,
}

struct Row {
    tier: u8,
    pair_idx: usize,
    lo: LeanMinor,
    hi: LeanMinor,
    krate: String,
    decl: String,
    module: String,
    lo_lines: (usize, usize),
    hi_lines: (usize, usize),
    rust_path: String,
    entries: usize,
    status: Status,
    reason: String,
    diff_score: usize,
    snippet: String,
    lo_text: String,
    hi_text: String,
}

fn parse_pair(s: &str) -> Result<(LeanMinor, LeanMinor), String> {
    let (a, b) = s
        .split_once("..")
        .ok_or_else(|| format!("--pair expects A..B (e.g. 4.35..4.36), got {s}"))?;
    Ok((LeanMinor::parse(a)?, LeanMinor::parse(b)?))
}

/// Resolve `minor`'s elan stock toolchain directly from `ELAN_HOME`/`~/.elan`, ignoring
/// `LEAN_SYSROOT` so an ambient single-version `LEAN_SYSROOT` never makes `version-diff` compare
/// one toolchain against itself.
fn resolve_elan_sysroot(minor: LeanMinor) -> Result<PathBuf, String> {
    let elan = std::env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".elan")))
        .ok_or_else(|| "HOME/ELAN_HOME not set".to_owned())?;
    for dir in minor.elan_toolchain_dirs() {
        let p = elan.join("toolchains").join(dir);
        if p.join("lib/lean").is_dir() {
            return Ok(p);
        }
    }
    Err(format!(
        "no elan toolchain installed for Lean {} under {}/toolchains (run `elan toolchain install leanprover/lean4:v{}`)",
        minor.minor_str(),
        elan.display(),
        minor.release_str()
    ))
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let flag = |f: &str| -> Option<String> {
        let eq = format!("{f}=");
        args.iter().enumerate().find_map(|(i, a)| {
            a.strip_prefix(&eq)
                .map(str::to_owned)
                .or_else(|| (a == f).then(|| args.get(i + 1).cloned()).flatten())
        })
    };
    let only_crate = flag("--crate");
    let only_pair = flag("--pair").map(|p| parse_pair(&p)).transpose()?;
    let tier_filter = flag("--tier").unwrap_or_else(|| "all".into());
    let include_gated = args.iter().any(|a| a == "--include-gated");
    let include_modifiers = args.iter().any(|a| a == "--include-modifiers");
    let show_diff = args.iter().any(|a| a == "--diff");
    let out_file = flag("--out").map(PathBuf::from);

    let pairs: Vec<(LeanMinor, LeanMinor)> = match only_pair {
        Some(p) => vec![p],
        None => ALL_PAIRS.to_vec(),
    };
    let needed_versions: Vec<LeanMinor> = ALL_VERSIONS
        .iter()
        .copied()
        .filter(|v| pairs.iter().any(|(a, b)| a == v || b == v))
        .collect();

    let started = std::time::Instant::now();
    let roots: Vec<(LeanMinor, PathBuf)> = needed_versions
        .iter()
        .map(|&v| Ok((v, resolve_elan_sysroot(v)?)))
        .collect::<Result<_, String>>()?;
    let mut seen_roots: HashMap<PathBuf, LeanMinor> = HashMap::new();
    for (v, p) in &roots {
        if let Some(prev) = seen_roots.insert(p.clone(), *v) {
            return Err(format!(
                "version-diff: Lean {} and {} both resolved to {}",
                prev.minor_str(),
                v.minor_str(),
                p.display()
            ));
        }
    }
    let loaded: Vec<(LeanMinor, Result<Toolchain, String>)> = roots
        .into_par_iter()
        .map(|(v, sysroot)| (v, Toolchain::load(sysroot)))
        .collect();
    let mut toolchains: HashMap<LeanMinor, Toolchain> = HashMap::new();
    for (v, res) in loaded {
        toolchains.insert(v, res?);
    }
    eprintln!(
        "version-diff: loaded {} toolchains in {:.1}s",
        toolchains.len(),
        started.elapsed().as_secs_f64()
    );

    let root = crate::util::repo_root();
    let ports = hand_ported_entries(&root);
    let rust_idx = RustIndex::build(&root);
    let mut compat_by_crate: HashMap<String, Vec<(String, String, CompatRule)>> = HashMap::new();
    for krate in ports.keys() {
        let p = root.join("crates").join(krate).join("ports-compat.txt");
        if let Ok(t) = std::fs::read_to_string(&p) {
            compat_by_crate.insert(krate.clone(), parse_compat_rules(&t));
        }
    }

    // For each minor, the Rust function names whose ports are held in ports-compat.txt on that
    // minor (so intra-file calls from one held function to another aren't flagged HELD-DIRECT-CALL).
    let mut held_fns_by_minor: HashMap<
        LeanMinor,
        HashMap<String, std::collections::HashSet<String>>,
    > = HashMap::new();
    for &v in &needed_versions {
        let mut per_crate: HashMap<String, std::collections::HashSet<String>> = HashMap::new();
        for (krate, entries) in &ports {
            let Some(rules) = compat_by_crate.get(krate) else {
                continue;
            };
            let set = per_crate.entry(krate.clone()).or_default();
            for (lean, rust) in entries {
                if compat_status(rules, lean, v) == Some(CompatRule::Held)
                    && let Some(fn_name) = rust.rsplit("::").next()
                {
                    set.insert(fn_name.trim_start_matches("r#").to_owned());
                }
            }
        }
        held_fns_by_minor.insert(v, per_crate);
    }

    // Per-version file-line cache for fast source extraction.
    let mut file_caches: HashMap<LeanMinor, HashMap<PathBuf, Vec<String>>> = needed_versions
        .iter()
        .map(|&v| (v, HashMap::new()))
        .collect();

    // Locate each crate's active hand-ported entries in v4.36 (the base port version) once.
    let tc436 = &toolchains[&LeanMinor::V4_36];
    let mut rows: Vec<Row> = Vec::new();
    let mut total_decls_checked = 0usize;
    let mut total_behavioral = 0usize;
    let mut total_modifier_only = 0usize;
    let mut total_gated = 0usize;

    for (krate, entries) in &ports {
        if only_crate.as_ref().is_some_and(|c| c != krate) {
            continue;
        }
        let tier = crate_tier(krate);
        if (tier_filter == "1" && tier != 1) || (tier_filter == "2" && tier != 2) {
            continue;
        }
        // Group port entries by their located source declaration in v4.36.
        let mut by_decl: BTreeMap<String, Vec<(&str, &str)>> = BTreeMap::new();
        for (lean, rust) in entries {
            if let Some(loc) = tc436.locate(lean) {
                by_decl.entry(loc).or_default().push((lean, rust));
            }
        }
        total_decls_checked += by_decl.len();
        let compat_rules = compat_by_crate.get(krate).map(Vec::as_slice).unwrap_or(&[]);

        for (decl, decl_entries) in &by_decl {
            // Primary Rust path: prefer exact match `lean == decl`, else shortest path.
            let primary_rust = decl_entries
                .iter()
                .find(|(l, _)| *l == decl.as_str())
                .or_else(|| decl_entries.iter().min_by_key(|(_, r)| r.len()))
                .map(|(_, r)| *r)
                .unwrap_or("");
            let resolved_fn = rust_idx.resolve_rust_fn(&root, krate, primary_rust);
            let fn_body = resolved_fn
                .as_ref()
                .map(|(p, f)| rust_idx.fn_bodies(p, f))
                .unwrap_or_default();

            for (pair_idx, &(lo, hi)) in pairs.iter().enumerate() {
                let tc_lo = &toolchains[&lo];
                let tc_hi = &toolchains[&hi];
                // Resolve `decl` (located in v4.36) in both `lo` and `hi`.
                let Some(d_lo) = tc436.resolve_in(decl, tc_lo) else {
                    continue;
                };
                let Some(d_hi) = tc436.resolve_in(decl, tc_hi) else {
                    continue;
                };
                let lo_info = tc_lo.decls[d_lo].clone();
                let hi_info = tc_hi.decls[d_hi].clone();
                let Some(lo_raw) = tc_lo.text(d_lo, file_caches.get_mut(&lo).unwrap()) else {
                    continue;
                };
                let Some(hi_raw) = tc_hi.text(d_hi, file_caches.get_mut(&hi).unwrap()) else {
                    continue;
                };
                let lo_norm = normalize_lean_source(&lo_raw);
                let hi_norm = normalize_lean_source(&hi_raw);
                if lo_norm == hi_norm {
                    continue;
                }
                let is_modifier_only =
                    strip_lean_modifiers(&lo_norm) == strip_lean_modifiers(&hi_norm);
                if is_modifier_only {
                    total_modifier_only += 1;
                    if !include_modifiers {
                        continue;
                    }
                } else {
                    total_behavioral += 1;
                }

                // Which side of `lo..hi` diverges from our v4.36 port?
                // For `<=4.36` pairs (`4.35..4.36`, `4.34..4.35`, `4.33..4.34`), `lo` is the
                // older side; for `4.36..4.37`, `hi` (`4.37`) is the newer side.
                let non_default_side = if hi.minor() > 36 { hi } else { lo };
                let module_gated = resolved_fn.as_ref().is_some_and(|(p, _)| {
                    rust_idx.module_excluded_on(&root, krate, p, non_default_side)
                });
                let rust_gated = text_has_boundary_gate(&fn_body, lo, hi);
                // Check ports-compat.txt on ALL active entries for this declaration (and on the
                // located root `decl` itself, since redirecting/holding a root covers its lambdas).
                let root_compat = compat_status(compat_rules, decl, non_default_side);
                let all_compat_covered = root_compat.is_some()
                    || decl_entries
                        .iter()
                        .all(|(l, _)| compat_status(compat_rules, l, non_default_side).is_some());
                let any_compat_held = root_compat == Some(CompatRule::Held)
                    || decl_entries.iter().any(|(l, _)| {
                        compat_status(compat_rules, l, non_default_side) == Some(CompatRule::Held)
                    });
                let all_compat_redirected = root_compat == Some(CompatRule::Redirected)
                    || decl_entries.iter().all(|(l, _)| {
                        compat_status(compat_rules, l, non_default_side)
                            == Some(CompatRule::Redirected)
                    });

                let (status, reason) = if is_modifier_only {
                    (Status::ModifierOnly, "visibility/modifier-only".to_owned())
                } else if module_gated {
                    total_gated += 1;
                    (
                        Status::Gated,
                        format!("module cfg excludes {}", non_default_side.minor_str()),
                    )
                } else if rust_gated {
                    total_gated += 1;
                    (
                        Status::Gated,
                        format!(
                            "Rust slean_version gate for {}..{}",
                            lo.minor_str(),
                            hi.minor_str()
                        ),
                    )
                } else if all_compat_redirected {
                    total_gated += 1;
                    (
                        Status::Gated,
                        format!(
                            "ports-compat.txt redirect on {}",
                            non_default_side.minor_str()
                        ),
                    )
                } else if all_compat_covered && any_compat_held {
                    // Held in ports-compat.txt — check if Rust still calls this function directly!
                    let empty_held = HashMap::new();
                    let held_on_side = held_fns_by_minor
                        .get(&non_default_side)
                        .unwrap_or(&empty_held);
                    let direct_call = resolved_fn.as_ref().is_some_and(|(_, f)| {
                        rust_idx.has_direct_rust_caller(
                            &root,
                            krate,
                            f,
                            non_default_side,
                            held_on_side,
                        )
                    });
                    if direct_call {
                        (
                            Status::HeldDirectCall,
                            format!(
                                "held on {} in ports-compat.txt BUT called directly from Rust without gate",
                                non_default_side.minor_str()
                            ),
                        )
                    } else {
                        total_gated += 1;
                        (
                            Status::Gated,
                            format!("ports-compat.txt hold on {}", non_default_side.minor_str()),
                        )
                    }
                } else {
                    (Status::Ungated, "UNGATED behavioral diff".to_owned())
                };

                if status == Status::Gated && !include_gated {
                    continue;
                }
                let (diff_score, snippet) = diff_summary(&lo_norm, &hi_norm);
                rows.push(Row {
                    tier,
                    pair_idx,
                    lo,
                    hi,
                    krate: krate.clone(),
                    decl: decl.clone(),
                    module: hi_info.0,
                    lo_lines: (lo_info.1.0.0, lo_info.1.1.0),
                    hi_lines: (hi_info.1.0.0, hi_info.1.1.0),
                    rust_path: primary_rust.to_owned(),
                    entries: decl_entries.len(),
                    status,
                    reason,
                    diff_score,
                    snippet,
                    lo_text: lo_raw,
                    hi_text: hi_raw,
                });
            }
        }
    }

    rows.sort_by(|a, b| {
        a.tier
            .cmp(&b.tier)
            .then_with(|| a.status.cmp(&b.status))
            .then_with(|| a.pair_idx.cmp(&b.pair_idx))
            .then_with(|| b.diff_score.cmp(&a.diff_score))
            .then_with(|| a.krate.cmp(&b.krate))
            .then_with(|| a.decl.cmp(&b.decl))
    });

    let ungated_t1 = rows
        .iter()
        .filter(|r| r.tier == 1 && r.status == Status::Ungated)
        .count();
    let held_call_t1 = rows
        .iter()
        .filter(|r| r.tier == 1 && r.status == Status::HeldDirectCall)
        .count();
    let ungated_t2 = rows
        .iter()
        .filter(|r| r.tier == 2 && r.status == Status::Ungated)
        .count();
    let held_call_t2 = rows
        .iter()
        .filter(|r| r.tier == 2 && r.status == Status::HeldDirectCall)
        .count();

    let mut md = String::new();
    let _ = writeln!(
        md,
        "# Exhaustive Multi-Version Behavioral Audit (`cargo xtask version-diff`)\n"
    );
    let _ = writeln!(
        md,
        "- **Versions audited:** `v4.33.1 → v4.34.1 → v4.35.0 → v4.36.0 → v4.37.0` ({:.1} s)",
        started.elapsed().as_secs_f64()
    );
    let _ = writeln!(
        md,
        "- **Hand-ported declarations audited:** `{total_decls_checked}` (across `Init`, `Std`, `Lean`, `Lake`; auto-generated `derived::*` and `gen_constants::*` excluded)"
    );
    let _ = writeln!(
        md,
        "- **Behavioral diffs found:** `{total_behavioral}` (`{total_gated}` already gated, `{}` **UNGATED**, `{}` **HELD-DIRECT-CALL**); `{total_modifier_only}` visibility/modifier-only diffs filtered out",
        ungated_t1 + ungated_t2,
        held_call_t1 + held_call_t2
    );
    let _ = writeln!(
        md,
        "- **Priority breakdown:** Tier 1 (`Meta`/`Simp`/`Tactic`/`Elab`/`Kernel`/`Env`/`Grind`): **`{ungated_t1}` UNGATED + `{held_call_t1}` HELD-DIRECT-CALL**; Tier 2 (`Init`/`Std`/`Compiler`/`Lake`/`Parser`/`PP`/`Server`/`Data`/`Linter`): **`{ungated_t2}` UNGATED + `{held_call_t2}` HELD-DIRECT-CALL**\n"
    );

    // Summary table per crate × pair
    let mut summary: BTreeMap<(u8, String), [usize; 4]> = BTreeMap::new();
    for r in &rows {
        if matches!(r.status, Status::Ungated | Status::HeldDirectCall) {
            let e = summary.entry((r.tier, r.krate.clone())).or_insert([0; 4]);
            let col = match (r.lo, r.hi) {
                (LeanMinor::V4_33, LeanMinor::V4_34) => 0,
                (LeanMinor::V4_34, LeanMinor::V4_35) => 1,
                (LeanMinor::V4_35, LeanMinor::V4_36) => 2,
                _ => 3,
            };
            e[col] += 1;
        }
    }
    let _ = writeln!(
        md,
        "## Summary by Crate (Actionable: UNGATED + HELD-DIRECT-CALL)\n"
    );
    let _ = writeln!(
        md,
        "| Tier | Crate | Owner | 4.33..4.34 | 4.34..4.35 | 4.35..4.36 | 4.36..4.37 | Total |"
    );
    let _ = writeln!(md, "|--:|---|---|--:|--:|--:|--:|--:|");
    for ((tier, krate), c) in &summary {
        let tot = c[0] + c[1] + c[2] + c[3];
        let _ = writeln!(
            md,
            "| T{tier} | `{krate}` | {} | {} | {} | {} | {} | **{}** |",
            lane_owner(krate),
            c[0],
            c[1],
            c[2],
            c[3],
            tot
        );
    }
    let _ = writeln!(md);

    for tier in [1u8, 2u8] {
        let tier_rows: Vec<&Row> = rows.iter().filter(|r| r.tier == tier).collect();
        if tier_rows.is_empty() {
            continue;
        }
        let title = if tier == 1 {
            "## Tier 1 — Meta / Simp / Tactic / Elab / Kernel / Env / Grind"
        } else {
            "## Tier 2 — Init / Std / Compiler / Lake / Parser / PP / Server / Data / Linter"
        };
        let _ = writeln!(md, "{title} ({} rows)\n", tier_rows.len());
        let _ = writeln!(
            md,
            "| Status | Pair | Crate | Declaration | Module (lo → hi) | Rust Port | Score | First Diff |"
        );
        let _ = writeln!(md, "|---|---|---|---|---|---|--:|---|");
        for r in &tier_rows {
            let st = match r.status {
                Status::Ungated => "**UNGATED**",
                Status::HeldDirectCall => "**HELD-DIRECT-CALL**",
                Status::ModifierOnly => "modifier-only",
                Status::Gated => "gated",
            };
            let _ = writeln!(
                md,
                "| {st} | `{}..{}` | `{}` | `{}` ({}) | `{}` ({}-{}→{}-{}) | `{}` | {} | {} |",
                r.lo.minor_str(),
                r.hi.minor_str(),
                r.krate,
                r.decl,
                r.entries,
                r.module,
                r.lo_lines.0,
                r.lo_lines.1,
                r.hi_lines.0,
                r.hi_lines.1,
                r.rust_path,
                r.diff_score,
                r.snippet
            );
            if show_diff {
                let _ = writeln!(
                    md,
                    "\n```lean\n-- {} ({})\n{}-- {} ({})\n{}```\n",
                    r.lo.minor_str(),
                    r.reason,
                    r.lo_text,
                    r.hi.minor_str(),
                    r.decl,
                    r.hi_text
                );
            }
        }
        let _ = writeln!(md);
    }

    if let Some(p) = out_file {
        std::fs::write(&p, &md).map_err(|e| format!("{}: {e}", p.display()))?;
        eprintln!(
            "version-diff: wrote {} ({} actionable rows: T1={} ungated + {} held-call, T2={} ungated + {} held-call)",
            p.display(),
            ungated_t1 + held_call_t1 + ungated_t2 + held_call_t2,
            ungated_t1,
            held_call_t1,
            ungated_t2,
            held_call_t2
        );
    } else {
        print!("{md}");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 036 FR5: Lean source normalization strips line comments, nested block comments, and
    /// docstrings while preserving string literals containing `--` or `/-`, and collapses
    /// whitespace.
    #[test]
    fn normalize_lean_source_ignores_comments_and_whitespace() {
        let a = "/-- doc comment -/\ndef foo (x : Nat) :=\n  -- line comment\n  let s := \"-- not /- a comment\"\n  x + 1\n";
        let b = "def   foo (x : Nat) := /- outer /- nested -/ still comment -/ let s := \"-- not /- a comment\" x + 1";
        assert_eq!(normalize_lean_source(a), normalize_lean_source(b));
        assert!(normalize_lean_source(a).contains("\"-- not /- a comment\""));
    }

    /// spec 036 FR5: module-system visibility/modifier sweeps (`public`, `meta`, `@[expose]`) are
    /// separated from real behavioral changes in function bodies.
    #[test]
    fn modifier_only_diffs_separate_from_behavioral_diffs() {
        let a = normalize_lean_source("@[inline] def foo (x : Nat) := x + 1");
        let b = normalize_lean_source("public meta @[expose, inline] def foo (x : Nat) := x + 1");
        assert_ne!(a, b);
        assert_eq!(strip_lean_modifiers(&a), strip_lean_modifiers(&b));

        let c = normalize_lean_source("public def foo (x : Nat) := x + 2");
        assert_ne!(strip_lean_modifiers(&a), strip_lean_modifiers(&c));
    }

    /// spec 036 FR5: a port in a raw-identifier module (`r#try`) resolves to that module's file
    /// (`try.rs`), not to its parent's (positive control: the parent `mod.rs` exists and also
    /// defines nothing named `f`, which the lookup without `r#` stripped returned).
    #[test]
    fn raw_identifier_modules_resolve_to_their_files() {
        let root = Path::new("/r");
        let parent = root.join("crates/c/src/elab/tactic/mod.rs");
        let file = root.join("crates/c/src/elab/tactic/try.rs");
        let idx = RustIndex {
            files: HashMap::from([
                (parent.clone(), "pub mod r#try;".to_owned()),
                (file.clone(), "fn f() {}".to_owned()),
            ]),
            crate_files: HashMap::from([("c".to_owned(), vec![parent, file.clone()])]),
            call_sites: HashMap::new(),
        };
        assert_eq!(
            idx.resolve_rust_fn(root, "c", "elab::tactic::r#try::exports::f"),
            Some((file, "f".to_owned()))
        );
    }

    /// spec 036 FR5: version-gate filtering is boundary-specific — a v4.37 gate does NOT mask an
    /// un-gated v4.35..v4.36 behavioral diff, while a v4.36 gate or `<=4.35` compat rule does.
    #[test]
    fn compat_and_rust_gate_filtering_is_boundary_specific() {
        let only_437 = "slean_version::if_else_ge_4_37!({ a } else { b })";
        assert!(text_has_boundary_gate(
            only_437,
            LeanMinor::V4_36,
            LeanMinor::V4_37
        ));
        assert!(!text_has_boundary_gate(
            only_437,
            LeanMinor::V4_35,
            LeanMinor::V4_36
        ));

        let with_436 = "slean_version::if_else_ge_4_36!({ new_cfg } else { old_cfg })";
        assert!(text_has_boundary_gate(
            with_436,
            LeanMinor::V4_35,
            LeanMinor::V4_36
        ));
        assert!(text_has_boundary_gate(
            "lean_types::compat::ir_decl_info_mk(a, b)",
            LeanMinor::V4_35,
            LeanMinor::V4_36
        ));
        assert!(text_has_boundary_gate(
            "// version-diff: same (takeNewEntries pure refactor)",
            LeanMinor::V4_35,
            LeanMinor::V4_36
        ));

        let rules = parse_compat_rules(
            "<=4.35 Lean.Meta.synthInstanceCore? = pending\n>=4.37 Lean.Meta.whnf = pending\n",
        );
        assert_eq!(
            compat_status(&rules, "Lean.Meta.synthInstanceCore?", LeanMinor::V4_35),
            Some(CompatRule::Held)
        );
        assert_eq!(
            compat_status(&rules, "Lean.Meta.synthInstanceCore?", LeanMinor::V4_36),
            None
        );
        assert_eq!(
            compat_status(&rules, "Lean.Meta.whnf", LeanMinor::V4_35),
            None
        );
        assert_eq!(
            compat_status(&rules, "Lean.Meta.whnf", LeanMinor::V4_37),
            Some(CompatRule::Held)
        );
    }
}
