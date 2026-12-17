//! `cargo xtask env-check` (spec 007 FR8): every `SLEAN_*` environment variable named in slean's
//! crates is one slean-config lists (a user's knob, an internal variable, or one not yet
//! migrated), and every `SLEAN_LOG` area, `SLEAN_OFF` feature, `SLEAN_TUNE` key and `SLEAN_DEBUG`
//! flag the code asks slean-config for is listed too. Pre-push runs it.
//!
//! The names are read from string literals (`"SLEAN_JIT"`) in the crates' sources, leaving out
//! their `tests/` and `benches/` directories, slean-config's own registry and the tools that only
//! pass variables to the binaries they test (slean-oracle, lean-abi-gen).
//!
//! FR10: the names the consolidation retired (slean-config's `RETIRED`) are refused anywhere in
//! crates/ (tests and tools included), xtask/src and tests/, in code or prose: a check that still
//! sets one runs without it, silently.

use std::path::{Path, PathBuf};

/// The crates whose sources are not the binary's: they pass variables to what they run.
const TOOL_CRATES: &[&str] = &["slean-oracle", "lean-abi-gen", "slean-config"];

pub fn run(_args: impl Iterator<Item = String>) -> Result<(), String> {
    let root = crate::util::repo_root();
    let found = check(&root)?;
    eprintln!(
        "env-check: {found} SLEAN_* names in the crates, all listed ({} not yet migrated: spec 007 FR8)",
        slean_config::env::LEGACY_VARS.len()
    );
    Ok(())
}

/// The number of `SLEAN_*` names found; an error naming each unlisted one.
pub fn check(root: &Path) -> Result<usize, String> {
    let mut files = vec![];
    for r in crate::util::crate_roots(&root) {
        collect(&r, &mut files);
    }
    files.sort();
    let mut errors = vec![];
    let mut found = 0;
    for f in &files {
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        let rel = f.strip_prefix(root).unwrap_or(f).display().to_string();
        for (line, problem) in problems(&text, &mut found) {
            errors.push(format!("{rel}:{line}: {problem}"));
        }
    }
    // FR10: the retired names, everywhere they could still be set.
    let mut all = vec![];
    for dir in ["crates", "engines", "ports", "xtask/src", "tests"] {
        collect_all(&root.join(dir), &mut all);
    }
    all.sort();
    for f in &all {
        let rel = f.strip_prefix(root).unwrap_or(f).display().to_string();
        if rel == "crates/slean-config/src/env.rs" || rel == "xtask/src/env_check.rs" {
            continue;
        }
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        for (line, problem) in retired_in(&text) {
            errors.push(format!("{rel}:{line}: {problem}"));
        }
    }
    if errors.is_empty() {
        Ok(found)
    } else {
        Err(format!(
            "env-check: {} unlisted name(s) (spec 007: list a new knob in slean-config's registry, under SLEAN_LOG / SLEAN_OFF / SLEAN_TUNE / SLEAN_DEBUG, or as SLEAN_INTERNAL_*):\n  {}",
            errors.len(),
            errors.join("\n  ")
        ))
    }
}

fn collect(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    for e in rd.flatten() {
        let p = e.path();
        let name = e.file_name().to_string_lossy().to_string();
        if p.is_dir() {
            if name == "tests" || name == "benches" || name == "target" || name.starts_with('.') {
                continue;
            }
            if p.parent() == Some(dir)
                && (dir.ends_with("crates") || dir.ends_with("engines") || dir.ends_with("ports"))
                && TOOL_CRATES.contains(&&*name)
            {
                continue;
            }
            collect(&p, out);
        } else if name.ends_with(".rs") {
            out.push(p);
        }
    }
}

/// Every `.rs` and `.lean` file under `dir`, tests and benches included.
fn collect_all(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    for e in rd.flatten() {
        let p = e.path();
        let name = e.file_name().to_string_lossy().to_string();
        if p.is_dir() {
            if name != "target" && !name.starts_with('.') {
                collect_all(&p, out);
            }
        } else if name.ends_with(".rs") || name.ends_with(".lean") {
            out.push(p);
        }
    }
}

/// FR10: the retired names a text uses, as whole words, with their lines.
fn retired_in(text: &str) -> Vec<(usize, String)> {
    let mut out = vec![];
    for (i, line) in text.lines().enumerate() {
        let mut rest = line;
        while let Some(at) = rest.find("SLEAN_") {
            let before = rest[..at].chars().next_back();
            let word = &rest[at..];
            let end = word
                .find(|c: char| !(c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_'))
                .unwrap_or(word.len());
            let name = &word[..end];
            rest = &word[end..];
            if before.is_some_and(|c| c.is_ascii_alphanumeric() || c == '_') {
                continue;
            }
            if slean_config::env::RETIRED.contains(&name) {
                out.push((
                    i + 1,
                    format!(
                        "`{name}` was retired by spec 007: its setting, if any, is now a SLEAN_LOG / SLEAN_OFF / SLEAN_TUNE / SLEAN_DEBUG item or SLEAN_INTERNAL_* (crates/slean-config/src/env.rs)"
                    ),
                ));
            }
        }
    }
    out
}

/// The problems of one source: an unlisted variable in a string literal, or an unlisted area,
/// feature, key or flag passed to slean-config's accessors. `found` counts the names seen.
fn problems(text: &str, found: &mut usize) -> Vec<(usize, String)> {
    use slean_config::env::{DEBUG_FLAGS, LOG_AREAS, OFF_FEATURES, TUNE_KEYS, is_known_var};
    let mut out = vec![];
    for (i, line) in text.lines().enumerate() {
        let mut rest = line;
        while let Some(at) = rest.find("\"SLEAN_") {
            let lit = &rest[at + 1..];
            let end = lit
                .find(|c: char| !(c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_'))
                .unwrap_or(lit.len());
            let name = &lit[..end];
            rest = &lit[end..];
            // a whole literal only (`"SLEAN_"` is a prefix test, `"SLEAN_PAD_{i}"` a format)
            if !rest.starts_with('"') || name == "SLEAN_" {
                continue;
            }
            *found += 1;
            if !is_known_var(name) {
                out.push((i + 1, format!("`{name}` is not a listed variable")));
            }
        }
        for (call, list, what) in [
            ("slean_config::log(\"", LOG_AREAS, "SLEAN_LOG area"),
            ("slean_config::logln!(\"", LOG_AREAS, "SLEAN_LOG area"),
            ("slean_config::off(\"", OFF_FEATURES, "SLEAN_OFF feature"),
            ("slean_config::debug(\"", DEBUG_FLAGS, "SLEAN_DEBUG flag"),
            ("slean_config::tune(\"", TUNE_KEYS, "SLEAN_TUNE key"),
        ] {
            let mut rest = line;
            while let Some(at) = rest.find(call) {
                let arg = &rest[at + call.len()..];
                let name = &arg[..arg.find('"').unwrap_or(arg.len())];
                rest = arg;
                if !list.iter().any(|x| x.name == name) {
                    out.push((i + 1, format!("`{name}` is not a listed {what}")));
                }
            }
        }
        // `slean_config::tune::<T>("key")`
        let mut rest = line;
        while let Some(at) = rest.find("slean_config::tune::<") {
            let arg = &rest[at..];
            rest = &arg[1..];
            if let Some(q) = arg.find(">(\"") {
                let a = &arg[q + 3..];
                let name = &a[..a.find('"').unwrap_or(a.len())];
                if !TUNE_KEYS.iter().any(|x| x.name == name) {
                    out.push((i + 1, format!("`{name}` is not a listed SLEAN_TUNE key")));
                }
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 007 FR10: a retired name is refused as a whole word, in code or prose; current names,
    /// longer names and names inside other words pass.
    #[test]
    fn retired_names_are_refused() {
        let bad = "cmd.env(\"SLEAN_LAKE_NATIVE\", \"0\");\n// see SLEAN_DAEMON_FAST_DEBUG";
        let p = retired_in(bad);
        assert_eq!(p.len(), 2, "{p:?}");
        assert_eq!((p[0].0, p[1].0), (1, 2));
        assert!(p[0].1.contains("SLEAN_LAKE_NATIVE"));
        let ok = "SLEAN_JIT=1 SLEAN_TUNE=jit-threshold=2 SLEAN_LAKE_NATIVE_X XSLEAN_AOT";
        assert!(retired_in(ok).is_empty(), "{:?}", retired_in(ok));
    }

    /// spec 007 FR8: a variable or area no list names is refused; listed ones, prefixes and
    /// formatted names pass (positive control).
    #[test]
    fn unlisted_names_are_refused() {
        let mut n = 0;
        let ok = "let a = std::env::var_os(\"SLEAN_JIT\"); let p = \"SLEAN_\"; let f = format!(\"SLEAN_PAD_{i}\");";
        assert!(problems(ok, &mut n).is_empty());
        assert_eq!(n, 1);
        let bad = "let a = std::env::var_os(\"SLEAN_NO_SUCH_KNOB\");\nslean_config::log(\"no-such-area\");\nslean_config::tune::<u32>(\"no-such-key\");\nslean_config::logln!(\"other-area\", \"x\");";
        let p = problems(bad, &mut n);
        assert_eq!(p.len(), 4, "{p:?}");
        assert_eq!(p[0].0, 1);
        assert!(p[0].1.contains("SLEAN_NO_SUCH_KNOB"));
        assert!(p[1].1.contains("SLEAN_LOG area"));
        assert!(p[2].1.contains("SLEAN_TUNE key"));
        assert!(p[3].1.contains("other-area"));
    }
}
