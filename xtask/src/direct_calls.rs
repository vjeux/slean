//! `cargo xtask direct-calls` (PLAN.md Phase 2: direct Rust-to-Rust calls): a crate's calls
//! through lean-calls to declarations the crate ports itself become direct calls of the Rust
//! functions its ports.txt names. A lean-calls function is Lean's ABI: an exported entry and its
//! glue per call (the swap and check machinery included), for a function defined in this crate.

use crate::util;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

pub const USAGE: &str = "  direct-calls --crate NAME [--write]
      The crate's fully qualified calls `lean_calls::<module>::<fn>` whose Lean declaration (the
      lean-calls function's doc line) the crate's own ports.txt ports (an active line, not a
      global's) are listed with the Rust function they would call (`crate::<path>`). --write
      rewrites them, then runs `cargo check -p NAME` and reverts every rewritten line the
      compiler rejects (a signature that differs), until it builds; it reports what stayed.";

/// The lean-calls functions: (`<module path>::<fn>` under `lean_calls::`) → Lean declaration.
pub fn lean_calls_decls(root: &Path) -> BTreeMap<String, String> {
    let src = root.join("crates/lean-calls/src");
    let mut files = vec![];
    util::walk(&src, &mut files);
    let mut out = BTreeMap::new();
    for f in files
        .iter()
        .filter(|f| f.extension().is_some_and(|e| e == "rs"))
    {
        let Ok(rel) = f.strip_prefix(&src) else {
            continue;
        };
        let module = rel
            .with_extension("")
            .components()
            .map(|c| c.as_os_str().to_string_lossy().to_string())
            .filter(|c| c != "mod" && c != "lib")
            .collect::<Vec<_>>()
            .join("::");
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        out.extend(decls_of(&module, &text));
    }
    out
}

/// One lean-calls file's functions: `<module>::<fn>` → the Lean declaration its doc line names.
pub fn decls_of(module: &str, text: &str) -> Vec<(String, String)> {
    let mut out = vec![];
    let mut doc: Option<String> = None;
    for line in text.lines() {
        let t = line.trim();
        if let Some(d) = t.strip_prefix("/// `").and_then(|r| r.strip_suffix('`')) {
            doc = Some(d.to_string());
            continue;
        }
        if t.starts_with("#[") {
            continue;
        }
        if let Some(rest) = t.strip_prefix("pub fn ")
            && let Some(d) = doc.take()
        {
            let name: String = rest
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                .collect();
            let key = if module.is_empty() {
                name
            } else {
                format!("{module}::{name}")
            };
            out.push((key, d));
            continue;
        }
        doc = None;
    }
    out
}

/// A crate's active ports.txt entries: Lean declaration → Rust path (relative to the crate),
/// without its ` (via …)` note.
pub fn port_paths(text: &str) -> BTreeMap<String, String> {
    text.lines()
        .filter(|l| !l.trim_start().starts_with('#'))
        .filter_map(|l| l.split_once(" = "))
        .map(|(d, p)| {
            let p = p.split(" (via ").next().unwrap_or(p).trim();
            (d.trim().to_string(), p.to_string())
        })
        .filter(|(_, p)| !p.is_empty() && !p.starts_with("gen_constants::") && !p.contains(' '))
        .collect()
}

/// One rewrite: the file, its 1-based line, the lean-calls path and the crate path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rewrite {
    pub file: PathBuf,
    pub line: usize,
    pub from: String,
    pub to: String,
}

/// The rewrites of one source text: fully qualified `lean_calls::<key>` call sites (followed by
/// `(` or `::<`) whose declaration `ports` maps, to `crate::<path>`.
pub fn rewrites_of(
    file: &Path,
    text: &str,
    calls: &BTreeMap<String, String>,
    ports: &BTreeMap<String, String>,
) -> Vec<Rewrite> {
    let mut out = vec![];
    for (i, line) in text.lines().enumerate() {
        if line.trim_start().starts_with("use ") || line.trim_start().starts_with("//") {
            continue;
        }
        let mut at = 0;
        while let Some(p) = line[at..].find("lean_calls::") {
            let start = at + p;
            let rest = &line[start + "lean_calls::".len()..];
            let path: String = rest
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == ':')
                .collect();
            let path = path.trim_end_matches(':').to_string();
            let after = &rest[path.len()..];
            at = start + "lean_calls::".len() + path.len();
            if !(after.starts_with('(') || after.starts_with("::<")) {
                continue;
            }
            let Some(decl) = calls.get(&path) else {
                continue;
            };
            let Some(target) = ports.get(decl) else {
                continue;
            };
            out.push(Rewrite {
                file: file.to_path_buf(),
                line: i + 1,
                from: format!("lean_calls::{path}"),
                to: format!("crate::{target}"),
            });
        }
    }
    out
}

fn apply(r: &Rewrite, undo: bool) -> Result<(), String> {
    let text = std::fs::read_to_string(&r.file).map_err(|e| e.to_string())?;
    let mut lines: Vec<String> = text.lines().map(str::to_string).collect();
    let l = lines
        .get_mut(r.line - 1)
        .ok_or_else(|| format!("{}:{}: no such line", r.file.display(), r.line))?;
    let (a, b) = if undo {
        (&r.to, &r.from)
    } else {
        (&r.from, &r.to)
    };
    *l = l.replacen(a.as_str(), b, 1);
    let mut out = lines.join("\n");
    if text.ends_with('\n') {
        out.push('\n');
    }
    std::fs::write(&r.file, out).map_err(|e| e.to_string())
}

/// One span of a compiler diagnostic.
#[derive(Clone, Debug)]
struct Span {
    file: PathBuf,
    line: usize,
    byte_start: usize,
    byte_end: usize,
    primary: bool,
    label: String,
}

/// The errors `cargo check -p krate` reports: each one's spans, its children's included.
fn errors(root: &Path, krate: &str) -> Result<Vec<Vec<Span>>, String> {
    let o = std::process::Command::new("cargo")
        .args(["check", "-p", krate, "--message-format=json"])
        .current_dir(root)
        .output()
        .map_err(|e| e.to_string())?;
    fn spans_of(m: &serde_json::Value, root: &Path, out: &mut Vec<Span>) {
        for s in m["spans"].as_array().into_iter().flatten() {
            out.push(Span {
                file: root.join(s["file_name"].as_str().unwrap_or_default()),
                line: s["line_start"].as_u64().unwrap_or(0) as usize,
                byte_start: s["byte_start"].as_u64().unwrap_or(0) as usize,
                byte_end: s["byte_end"].as_u64().unwrap_or(0) as usize,
                primary: s["is_primary"].as_bool().unwrap_or(false),
                label: s["label"].as_str().unwrap_or_default().to_string(),
            });
        }
        for c in m["children"].as_array().into_iter().flatten() {
            spans_of(c, root, out);
        }
    }
    let mut out = vec![];
    for line in String::from_utf8_lossy(&o.stdout).lines() {
        let Ok(v) = serde_json::from_str::<serde_json::Value>(line) else {
            continue;
        };
        if v["reason"] != "compiler-message" || v["message"]["level"] != "error" {
            continue;
        }
        let mut spans = vec![];
        spans_of(&v["message"], root, &mut spans);
        if !spans.is_empty() {
            out.push(spans);
        }
    }
    if !o.status.success() && out.is_empty() {
        return Err(format!(
            "cargo check -p {krate} failed:\n{}",
            String::from_utf8_lossy(&o.stderr)
        ));
    }
    Ok(out)
}

/// The enums lean-calls passes as their constructor index (`u8`) and the ports take as
/// themselves: an argument rejected as `expected <name>, found u8` (or an integer) is wrapped in
/// `<path>::from_repr(…)`.
const REPR_ENUMS: [(&str, &str); 2] = [
    ("Purity", "lean_types::lean::compiler::lcnf::basic::Purity"),
    (
        "Phase",
        "lean_types::lean::compiler::lcnf::compiler_m::Phase",
    ),
];

/// The wrapper path of a primary span's label `expected `X`, found `u8`` (or `found integer`).
fn repr_wrapper(label: &str) -> Option<&'static str> {
    let found_int = label.ends_with("found `u8`") || label.ends_with("found integer");
    REPR_ENUMS
        .iter()
        .find(|(n, _)| found_int && label.starts_with(&format!("expected `{n}`")))
        .map(|(_, p)| *p)
}

/// Wraps the byte ranges `(start, end, wrapper)` of `file`'s text, last first.
fn wrap(file: &Path, mut edits: Vec<(usize, usize, &str)>) -> Result<(), String> {
    let mut text = std::fs::read_to_string(file).map_err(|e| e.to_string())?;
    edits.sort_by(|a, b| b.0.cmp(&a.0));
    edits.dedup_by_key(|e| e.0);
    for (s, e, w) in edits {
        let arg = text[s..e].to_string();
        text.replace_range(s..e, &format!("{w}::from_repr({arg})"));
    }
    std::fs::write(file, text).map_err(|e| e.to_string())
}

/// The byte range of the argument list (from `(` to its `)`) of the call through `to` on
/// 1-based `line` of `text`, skipping a turbofish; strings and characters are not parsed (the
/// codemod's rewritten calls take expressions, not literals with parentheses).
pub fn call_extent(text: &str, line: usize, to: &str) -> Option<(usize, usize)> {
    let start = text
        .split_inclusive('\n')
        .take(line - 1)
        .map(str::len)
        .sum::<usize>();
    let line_text = text[start..].lines().next()?;
    let at = start + line_text.find(to)? + to.len();
    let bytes = text.as_bytes();
    let mut i = at;
    if text[i..].starts_with("::<") {
        let mut angle = 0i32;
        while i < bytes.len() {
            match bytes[i] {
                b'<' => angle += 1,
                b'>' => {
                    angle -= 1;
                    if angle == 0 {
                        i += 1;
                        break;
                    }
                }
                _ => {}
            }
            i += 1;
        }
    }
    if bytes.get(i) != Some(&b'(') {
        return None;
    }
    let open = i;
    let mut depth = 0i32;
    while i < bytes.len() {
        match bytes[i] {
            b'(' => depth += 1,
            b')' => {
                depth -= 1;
                if depth == 0 {
                    return Some((open, i));
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut krate = None;
    let mut write = false;
    let mut args = args;
    while let Some(a) = args.next() {
        match a.as_str() {
            "--crate" => krate = Some(args.next().ok_or("--crate needs a name")?),
            "--write" => write = true,
            _ => return Err(format!("unknown argument {a}\n{USAGE}")),
        }
    }
    let krate = krate.ok_or(USAGE)?;
    let root = util::repo_root();
    let dir = root.join("crates").join(&krate);
    let ports_text = std::fs::read_to_string(dir.join("ports.txt"))
        .map_err(|e| format!("{}: {e}", dir.join("ports.txt").display()))?;
    let ports = port_paths(&ports_text);
    let calls = lean_calls_decls(&root);
    let mut files = vec![];
    util::walk(&dir.join("src"), &mut files);
    let mut all = vec![];
    for f in files
        .iter()
        .filter(|f| f.extension().is_some_and(|e| e == "rs"))
        .filter(|f| !f.components().any(|c| c.as_os_str() == "gen"))
    {
        let text = std::fs::read_to_string(f).map_err(|e| e.to_string())?;
        all.extend(rewrites_of(f, &text, &calls, &ports));
    }
    if !write {
        for r in &all {
            println!(
                "{}:{}: {} -> {}",
                r.file.strip_prefix(&root).unwrap_or(&r.file).display(),
                r.line,
                r.from,
                r.to
            );
        }
        println!(
            "direct-calls: {} call(s) of {krate}'s own ports through lean-calls",
            all.len()
        );
        return Ok(());
    }
    for r in &all {
        apply(r, false)?;
    }
    let mut kept: Vec<Rewrite> = all.clone();
    let mut wrapped = 0usize;
    // Whether a span lies in the argument list of a rewritten call.
    let inside = |kept: &[Rewrite], f: &Path, s: usize, e: usize| {
        let Ok(text) = std::fs::read_to_string(f) else {
            return false;
        };
        kept.iter().filter(|r| r.file == f).any(|r| {
            call_extent(&text, r.line, &r.to).is_some_and(|(open, close)| open < s && e <= close)
        })
    };
    loop {
        let errs = errors(&root, &krate)?;
        if errs.is_empty() {
            break;
        }
        // First the arguments to convert, inside rewritten calls.
        let mut edits: BTreeMap<PathBuf, Vec<(usize, usize, &str)>> = BTreeMap::new();
        for spans in &errs {
            if let Some(p) = spans.iter().find(|s| s.primary)
                && let Some(w) = repr_wrapper(&p.label)
                && inside(&kept, &p.file, p.byte_start, p.byte_end)
            {
                edits
                    .entry(p.file.clone())
                    .or_default()
                    .push((p.byte_start, p.byte_end, w));
            }
        }
        if !edits.is_empty() {
            for (f, es) in edits {
                wrapped += es.len();
                wrap(&f, es)?;
            }
            continue;
        }
        // Then the rewrites the remaining errors point at (any of their spans).
        let lines: BTreeSet<(PathBuf, usize)> = errs
            .iter()
            .flatten()
            .map(|s| (s.file.clone(), s.line))
            .collect();
        let (bad, good): (Vec<Rewrite>, Vec<Rewrite>) = kept
            .into_iter()
            .partition(|r| lines.contains(&(r.file.clone(), r.line)));
        kept = good;
        if bad.is_empty() {
            return Err(format!(
                "cargo check -p {krate} still fails at lines no rewrite touched: {lines:?}"
            ));
        }
        for r in &bad {
            apply(r, true)?;
        }
    }
    println!(
        "direct-calls: {} of {} call(s) rewritten, {wrapped} argument(s) converted with from_repr (the rest kept their lean-calls path: their Rust function's signature differs)",
        kept.len(),
        all.len()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// PLAN.md Phase 2 (spec 016 FR56): a lean-calls call of a declaration the crate ports is
    /// rewritten to the Rust function its ports.txt names; one of an unported declaration, a
    /// `use` line, a non-call path and a generated constant's entry are left alone.
    #[test]
    fn calls_of_own_ports_become_direct() {
        let lc = "lean_obj::import! {\n    /// `Lean.A.f`\n    #[slot]\n    pub fn f(m: &mut M, x: X) -> R = \"l_Lean_A_f\";\n    /// `Lean.A.g`\n    #[slot]\n    pub fn g(x: X) -> R = \"l_Lean_A_g\";\n    /// `Lean.A.h`\n    pub fn h() -> R = \"l_Lean_A_h\";\n}\n";
        let calls: BTreeMap<String, String> = decls_of("lean::a", lc).into_iter().collect();
        assert_eq!(
            calls.get("lean::a::f").map(String::as_str),
            Some("Lean.A.f")
        );
        assert_eq!(
            calls.get("lean::a::h").map(String::as_str),
            Some("Lean.A.h")
        );
        let ports = port_paths(
            "Lean.A.f = a::entries::f (via M)\n# unreferenced (x): Lean.A.g\nLean.A.h = gen_constants::d_h\n",
        );
        let src = "use lean_calls::lean::a::f;\nlet y = lean_calls::lean::a::f(m, x)?;\nlet z = lean_calls::lean::a::g(x);\nlet p = lean_calls::lean::a::f;\nlet q = lean_calls::lean::a::h();\n";
        let rs = rewrites_of(Path::new("x.rs"), src, &calls, &ports);
        assert_eq!(rs.len(), 1, "{rs:?}");
        assert_eq!((rs[0].line, rs[0].to.as_str()), (2, "crate::a::entries::f"));
        // A purity passed as its index is converted for the port; other mismatches are not.
        assert_eq!(
            repr_wrapper("expected `Purity`, found `u8`"),
            Some("lean_types::lean::compiler::lcnf::basic::Purity")
        );
        assert_eq!(
            repr_wrapper("expected `Phase`, found integer"),
            Some("lean_types::lean::compiler::lcnf::compiler_m::Phase")
        );
        assert_eq!(repr_wrapper("expected `Expr`, found `u8`"), None);
        // Only a rewritten call's own arguments are converted: not a match arm after it, nor
        // the arguments of a call next to it.
        let text = "let r = match crate::a::f(m, g(pu))? {\n    0 => h(pu),\n    _ => k,\n};\nlet s = crate::a::f::<T>(\n    m,\n    pu,\n);\n";
        let (open, close) = call_extent(text, 1, "crate::a::f").unwrap();
        assert_eq!(&text[open..=close], "(m, g(pu))");
        let (open, close) = call_extent(text, 5, "crate::a::f").unwrap();
        assert_eq!(&text[open..=close], "(\n    m,\n    pu,\n)");
        assert_eq!(call_extent(text, 2, "crate::a::f"), None);
    }
}
