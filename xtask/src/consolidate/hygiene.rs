//! The consolidation's two mechanical clean-ups, run after the crate collapse:
//!
//! - `cargo xtask consolidate dead-code-allows [--apply]`: every `#[allow(dead_code)]` (and
//!   `dead_code` in a longer `allow` list) deleted, so that `cargo xtask dead-code --crate C --fix`
//!   then deletes what rustc finds dead (the blankets hid Phase-1 helpers).
//! - `cargo xtask consolidate deps [--apply]`: each crate's dependencies its sources never name
//!   (a merge unites the members' lists, and a dependency only one member's dead code used goes)
//!   deleted, and external dependencies declared with a version instead of `workspace = true`
//!   moved to the workspace's list.

use super::crates_apply::{DepSpec, Manifest};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// The workspace crates' directories (from `cargo metadata`).
fn crate_dirs(root: &Path) -> Result<BTreeMap<String, PathBuf>, String> {
    let ws = super::crates::workspace(root)?;
    Ok(ws.into_iter().map(|(n, k)| (n, k.dir)).collect())
}

fn rust_files(dir: &Path) -> Vec<PathBuf> {
    let mut v = vec![];
    crate::util::walk(dir, &mut v);
    v.retain(|p| {
        p.extension().is_some_and(|e| e == "rs")
            && !p.components().any(|c| c.as_os_str() == "target")
    });
    v.sort();
    v
}

/// `dead_code` taken out of one `allow` attribute line; `None` when the line has none, `Some("")`
/// when the whole attribute goes.
pub fn strip_dead_code(line: &str) -> Option<String> {
    let t = line.trim_start();
    let indent = &line[..line.len() - t.len()];
    let (open, inner_start) = if t.starts_with("#![allow(") {
        ("#![allow(", 9)
    } else if t.starts_with("#[allow(") {
        ("#[allow(", 8)
    } else {
        return None;
    };
    let close = t.find(")]")?;
    let inner = &t[inner_start..close];
    let lints: Vec<&str> = inner
        .split(',')
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .collect();
    if !lints.contains(&"dead_code") {
        return None;
    }
    let kept: Vec<&str> = lints.into_iter().filter(|l| *l != "dead_code").collect();
    let after = &t[close + 2..];
    if kept.is_empty() {
        // An attribute alone on its line goes with the line; one before code on the same line
        // leaves the code.
        let rest = after.trim();
        return Some(if rest.is_empty() {
            String::new()
        } else {
            format!("{indent}{rest}\n")
        });
    }
    Some(format!("{indent}{open}{})]{after}", kept.join(", ")))
}

pub fn run_dead_code_allows(root: &Path, apply: bool) -> Result<(), String> {
    let dirs = crate_dirs(root)?;
    let mut by_crate: BTreeMap<String, usize> = BTreeMap::new();
    let mut files_changed = 0;
    for (c, d) in &dirs {
        for f in rust_files(d) {
            if f.components().any(|x| x.as_os_str() == "gen") {
                continue;
            }
            let Ok(text) = std::fs::read_to_string(&f) else {
                continue;
            };
            let mut out = String::with_capacity(text.len());
            let mut n = 0;
            for line in text.split_inclusive('\n') {
                match strip_dead_code(line.trim_end_matches('\n')) {
                    Some(new) => {
                        n += 1;
                        if !new.is_empty() {
                            out.push_str(new.trim_end_matches('\n'));
                            out.push('\n');
                        }
                    }
                    None => out.push_str(line),
                }
            }
            if n > 0 {
                *by_crate.entry(c.clone()).or_default() += n;
                files_changed += 1;
                if apply {
                    std::fs::write(&f, out).map_err(|e| format!("{}: {e}", f.display()))?;
                }
            }
        }
    }
    let total: usize = by_crate.values().sum();
    println!(
        "consolidate dead-code-allows: {total} `dead_code` allows in {files_changed} files{}",
        if apply {
            " deleted"
        } else {
            " (dry run: --apply deletes them)"
        }
    );
    for (c, n) in &by_crate {
        println!("  {n:4}  {c}");
    }
    println!();
    println!(
        "then, for each crate above (the lints now fire): cargo xtask dead-code --crate <name> --fix"
    );
    Ok(())
}

/// The identifier code uses for a dependency key.
fn ident(key: &str) -> String {
    key.replace('-', "_")
}

pub fn run_deps(root: &Path, apply: bool) -> Result<(), String> {
    let dirs = crate_dirs(root)?;
    let ws_toml = root.join("Cargo.toml");
    let ws_text = std::fs::read_to_string(&ws_toml).map_err(|e| e.to_string())?;
    let mut ws_manifest = Manifest::parse(&ws_text);
    let ws_deps: BTreeSet<String> = ws_manifest
        .sections
        .iter()
        .filter(|s| s.header == "[workspace.dependencies]")
        .flat_map(|s| s.entries.iter().map(|e| e.key.clone()))
        .collect();
    let mut unused_total = 0;
    let mut moved_total = 0;
    let mut add_to_ws: BTreeMap<String, String> = BTreeMap::new();
    for (c, d) in &dirs {
        let mp = d.join("Cargo.toml");
        let Ok(text) = std::fs::read_to_string(&mp) else {
            continue;
        };
        let mut m = Manifest::parse(&text);
        let sources: String = rust_files(d)
            .iter()
            .filter_map(|f| std::fs::read_to_string(f).ok())
            .collect::<Vec<_>>()
            .join("\n");
        let features: String = m
            .sections
            .iter()
            .filter(|s| s.header == "[features]")
            .flat_map(|s| s.entries.iter().map(|e| e.value.clone()))
            .collect::<Vec<_>>()
            .join(" ");
        let mut changed = false;
        for s in &mut m.sections {
            let h = s.header.clone();
            let is_deps = h == "[dependencies]"
                || h == "[dev-dependencies]"
                || h == "[build-dependencies]"
                || (h.starts_with("[target.") && h.ends_with("dependencies]"));
            if !is_deps {
                continue;
            }
            let mut keep = vec![];
            for e in std::mem::take(&mut s.entries) {
                let id = ident(&e.key);
                let named = sources.match_indices(&id).any(|(i, _)| {
                    let before = sources[..i].chars().last();
                    let after = sources[i + id.len()..].chars().next();
                    !before.is_some_and(|ch| ch.is_ascii_alphanumeric() || ch == '_')
                        && !after.is_some_and(|ch| ch.is_ascii_alphanumeric() || ch == '_')
                });
                let in_features = features.contains(&format!("\"dep:{}\"", e.key))
                    || features.contains(&format!("\"{}/", e.key))
                    || features.contains(&format!("\"{}?/", e.key));
                // Crates linked for their symbols or used only by name in build scripts' output
                // (a `links` crate, a `-sys` crate) are kept: their names needn't appear.
                let link_only = e.key.ends_with("-sys") || e.key == "link-cplusplus";
                if !named && !in_features && !link_only {
                    println!(
                        "  {c}: {h} `{}` is never named in its sources: deleted",
                        e.key
                    );
                    unused_total += 1;
                    changed = true;
                    continue;
                }
                // A version instead of the workspace's.
                if let Some(spec) = DepSpec::parse(&e.value) {
                    if spec.get("path").is_none()
                        && spec.get("workspace").is_none()
                        && spec.get("version").is_some()
                    {
                        let version = spec.get("version").unwrap().to_string();
                        println!(
                            "  {c}: `{}` = {version}: moved to [workspace.dependencies]",
                            e.key
                        );
                        if !ws_deps.contains(&e.key) {
                            add_to_ws.insert(e.key.clone(), version);
                        }
                        let mut spec2 = spec.clone();
                        spec2.set("version", None);
                        spec2.set("workspace", Some("true".into()));
                        let mut e2 = e.clone();
                        e2.value = spec2.render();
                        // `{ workspace = true }` must stay a table.
                        if !e2.value.starts_with('{') {
                            e2.value = "{ workspace = true }".into();
                        }
                        keep.push(e2);
                        moved_total += 1;
                        changed = true;
                        continue;
                    }
                }
                keep.push(e);
            }
            s.entries = keep;
        }
        if changed && apply {
            std::fs::write(&mp, m.render()).map_err(|e| format!("{}: {e}", mp.display()))?;
        }
    }
    if !add_to_ws.is_empty() && apply {
        let s = ws_manifest.section_mut("[workspace.dependencies]");
        for (k, v) in &add_to_ws {
            s.entries.push(super::crates_apply::Item {
                comments: vec![],
                key: k.clone(),
                value: v.clone(),
            });
        }
        std::fs::write(&ws_toml, ws_manifest.render()).map_err(|e| e.to_string())?;
    }
    println!(
        "consolidate deps: {unused_total} unused dependencies, {moved_total} versions moved to the workspace{}",
        if apply {
            ""
        } else {
            " (dry run: --apply writes)"
        }
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The `dead_code` blankets go, other lints in the same attribute stay.
    #[test]
    fn dead_code_allows_are_stripped() {
        assert_eq!(
            strip_dead_code("    #[allow(dead_code)]"),
            Some(String::new())
        );
        assert_eq!(
            strip_dead_code("#[allow(dead_code, clippy::too_many_arguments)]"),
            Some("#[allow(clippy::too_many_arguments)]".into())
        );
        assert_eq!(
            strip_dead_code("#![allow(unused_imports, dead_code, non_snake_case)]"),
            Some("#![allow(unused_imports, non_snake_case)]".into())
        );
        assert_eq!(strip_dead_code("#[allow(unused)]"), None);
        assert_eq!(strip_dead_code("let x = 1;"), None);
    }
}
