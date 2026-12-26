//! `cargo xtask upstream-audit` (spec 036 FR5 item 1): the complete, unfiltered file-level diff of
//! two upstream Lean releases, and the audit manifest that accounts for every changed, added and
//! deleted file of it.
//!
//! Each tree is the release's pinned source tarball (spec 036 FR7: `lean_src::source_tarball_for`,
//! SHA-256 verified), read straight from the archive with every regular file and link in it —
//! `.lean`, C++, headers, CMake, manifests, build configs, scripts, tests, stage0 — and no path or
//! extension left out; or an extracted tree (`--from-tree`, `--to-tree`). A manifest line gives a
//! class to a file or to every file under a directory (`dir/`); a file's class is its most specific
//! line's.

use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::io::Read;
use std::path::{Component, Path, PathBuf};
use std::process::{Command, Stdio};

pub const USAGE: &str =
    "  upstream-audit --from <tag> --to <tag> [--manifest <path>] [--strict] [--write-missing]
                 [--from-tree <dir>] [--to-tree <dir>] [--cache-dir <dir>]
      spec 036 FR5: the complete, unfiltered file-level diff of two upstream Lean releases (each
      pinned source tarball, SHA-256 verified, every file of it; or an extracted tree), checked
      against the transition's audit manifest (default specs/036-multi-version-compat/
      upstream-audit/<from>-<to>.txt): every
      changed, added and deleted file must match a line `<class> <path>` or `<class> <dir>/`
      (classes: ported, engine-gated, test-suite, stage0-na, docs-ci-na, differences-md,
      gap-open; the most specific line wins). Exits non-zero listing every file no line covers
      and every line that covers nothing; --strict also fails while a file is `gap-open`.
      --write-missing appends the uncovered files as `gap-open` lines (a directory whose changed
      files are all uncovered as one `dir/` line). Tarballs are kept in
      ~/.cache/slean/lean-src/tarballs/ (--cache-dir).";

/// Where each transition's manifest is (`<from>-<to>.txt`).
pub const MANIFESTS: &str = "specs/036-multi-version-compat/upstream-audit";

/// How a changed upstream file is accounted for.
pub const CLASSES: &[&str] = &[
    // Its Lean source is ported (or compiled from the release's own vendored sources).
    "ported",
    // Engine behavior (kernel, runtime, IR, packaging) matched or gated for this release.
    "engine-gated",
    // An upstream test: slean-oracle's `lean-tests` corpus runs the release's own suite.
    "test-suite",
    // The bootstrap snapshot: slean builds from Rust with zero bootstrap (spec 006 FR2).
    "stage0-na",
    // Documentation, CI and maintainer scripts: not the toolchain's behavior.
    "docs-ci-na",
    // An intentional difference, recorded in DIFFERENCES.md.
    "differences-md",
    // Not accounted for yet: a known gap.
    "gap-open",
];

/// A file tree: each file's path (relative to the release root, `/`-separated) and the SHA-256
/// of its content (of `-> target` for a link).
pub type Tree = BTreeMap<String, [u8; 32]>;

/// What happened to a file between the two trees.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Change {
    Added,
    Deleted,
    Modified,
}

impl Change {
    fn letter(self) -> char {
        match self {
            Change::Added => 'A',
            Change::Deleted => 'D',
            Change::Modified => 'M',
        }
    }
}

/// Every file that differs between `from` and `to`, nothing left out.
pub fn diff(from: &Tree, to: &Tree) -> BTreeMap<String, Change> {
    let mut out = BTreeMap::new();
    for (p, h) in from {
        match to.get(p) {
            None => {
                out.insert(p.clone(), Change::Deleted);
            }
            Some(g) if g != h => {
                out.insert(p.clone(), Change::Modified);
            }
            Some(_) => {}
        }
    }
    for p in to.keys() {
        if !from.contains_key(p) {
            out.insert(p.clone(), Change::Added);
        }
    }
    out
}

/// One manifest line: a class for a file, or for every file under a directory (`dir/`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    pub class: String,
    pub path: String,
    pub line: usize,
}

/// Whether a manifest classifies the Lean sources (`src/`) as `ported`, a claim port-drift's ledger
/// backs: every ported declaration the release changed or removed is re-ported or shown to compute
/// as before. `--strict` runs `port-drift --strict` for it.
pub fn lean_sources_ported(entries: &[Entry]) -> bool {
    entries
        .iter()
        .any(|e| e.path == "src/" && e.class == "ported")
}

/// A manifest's lines (`<class> <path>`, `#` comments, blank lines); an unknown class, a line
/// without a path or a path given twice is an error.
pub fn parse_manifest(text: &str) -> Result<Vec<Entry>, String> {
    let mut out: Vec<Entry> = Vec::new();
    let mut seen = BTreeMap::new();
    for (i, raw) in text.lines().enumerate() {
        let line = raw.split(" #").next().unwrap_or(raw).trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let mut parts = line.split_whitespace();
        let (Some(class), Some(path), None) = (parts.next(), parts.next(), parts.next()) else {
            return Err(format!(
                "line {}: expected `<class> <path>`, got `{line}`",
                i + 1
            ));
        };
        if !CLASSES.contains(&class) {
            return Err(format!(
                "line {}: unknown class `{class}` (one of {})",
                i + 1,
                CLASSES.join(", ")
            ));
        }
        if let Some(first) = seen.insert(path.to_string(), i + 1) {
            return Err(format!(
                "line {}: `{path}` is already given on line {first}",
                i + 1
            ));
        }
        out.push(Entry {
            class: class.to_string(),
            path: path.to_string(),
            line: i + 1,
        });
    }
    Ok(out)
}

/// The audit of one transition.
#[derive(Debug, Default)]
pub struct Report {
    /// Each changed file covered, with its change and class.
    pub covered: BTreeMap<String, (Change, String)>,
    /// The changed files no line covers.
    pub uncovered: BTreeMap<String, Change>,
    /// The lines that cover no changed file.
    pub stale: Vec<Entry>,
}

impl Report {
    /// The covered files still `gap-open`.
    pub fn gaps(&self) -> Vec<(&String, Change)> {
        self.covered
            .iter()
            .filter(|(_, (_, c))| c == "gap-open")
            .map(|(p, (ch, _))| (p, *ch))
            .collect()
    }

    /// Whether the audit passes: every changed file covered, no stale line, and with `strict`
    /// no file `gap-open`.
    pub fn passes(&self, strict: bool) -> bool {
        self.uncovered.is_empty() && self.stale.is_empty() && !(strict && !self.gaps().is_empty())
    }
}

/// The entry covering `path`: the file's own line, else its deepest directory line.
fn covering<'e>(entries: &'e [Entry], path: &str) -> Option<&'e Entry> {
    entries
        .iter()
        .filter(|e| e.path == path || (e.path.ends_with('/') && path.starts_with(e.path.as_str())))
        .max_by_key(|e| e.path.len())
}

/// Every changed file against the manifest's lines.
pub fn audit(changes: &BTreeMap<String, Change>, entries: &[Entry]) -> Report {
    let mut report = Report::default();
    let mut used = BTreeSet::new();
    for (path, change) in changes {
        match covering(entries, path) {
            Some(e) => {
                used.insert(e.line);
                report
                    .covered
                    .insert(path.clone(), (*change, e.class.clone()));
            }
            None => {
                report.uncovered.insert(path.clone(), *change);
            }
        }
    }
    report.stale = entries
        .iter()
        .filter(|e| !used.contains(&e.line))
        .cloned()
        .collect();
    report
}

/// The `gap-open` lines for the uncovered files: a directory whose changed files are all
/// uncovered as one `dir/` line (its highest such ancestor), any other file by itself.
pub fn missing_lines(report: &Report) -> Vec<String> {
    // Per directory (`a/`, `a/b/`), its changed files and how many are uncovered.
    let mut counts: BTreeMap<String, (usize, usize)> = BTreeMap::new();
    let all = report
        .covered
        .keys()
        .map(|p| (p, false))
        .chain(report.uncovered.keys().map(|p| (p, true)));
    for (path, uncovered) in all {
        for (i, _) in path.match_indices('/') {
            let c = counts.entry(path[..=i].to_string()).or_default();
            c.0 += 1;
            c.1 += usize::from(uncovered);
        }
    }
    let mut out = BTreeSet::new();
    for path in report.uncovered.keys() {
        let dir = path
            .match_indices('/')
            .map(|(i, _)| &path[..=i])
            .find(|d| counts.get(*d).is_some_and(|(n, u)| n == u));
        out.insert(format!("gap-open {}", dir.unwrap_or(path)));
    }
    out.into_iter().collect()
}

/// The tree of a release tarball (`.tar.gz`, root `lean4-<version>/`): every regular file and
/// link; a path escaping the root, or another entry kind under it, is an error.
pub fn tarball_tree(archive: &Path, version: &str) -> Result<Tree, String> {
    let mut gzip = Command::new("gzip")
        .arg("-dc")
        .arg(archive)
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|e| format!("gzip: {e}"))?;
    let stdout = gzip.stdout.take().ok_or("gzip: no stdout")?;
    let tree = tar_tree(std::io::BufReader::with_capacity(1 << 20, stdout), version);
    let status = gzip.wait().map_err(|e| format!("gzip: {e}"))?;
    let tree = tree?;
    if !status.success() {
        return Err(format!("gzip -dc {}: {status}", archive.display()));
    }
    Ok(tree)
}

/// [`tarball_tree`] over an uncompressed tar stream.
fn tar_tree<R: Read>(reader: R, version: &str) -> Result<Tree, String> {
    let root = format!("lean4-{version}");
    let mut tar = tar::Archive::new(reader);
    let mut out = Tree::new();
    for entry in tar.entries().map_err(|e| format!("tar: {e}"))? {
        let mut entry = entry.map_err(|e| format!("tar entry: {e}"))?;
        let raw = entry
            .path()
            .map_err(|e| format!("tar entry path: {e}"))?
            .into_owned();
        let kind = entry.header().entry_type();
        // GitHub's archives carry a `pax_global_header` (the commit) beside the root.
        if kind.is_pax_global_extensions() || kind.is_pax_local_extensions() {
            continue;
        }
        let Some(rel) = relative(&raw, &root)? else {
            continue;
        };
        let mut h = Sha256::new();
        if kind.is_file() {
            let mut buf = vec![0u8; 1 << 16];
            loop {
                let n = entry
                    .read(&mut buf)
                    .map_err(|e| format!("{}: {e}", raw.display()))?;
                if n == 0 {
                    break;
                }
                h.update(&buf[..n]);
            }
        } else if kind.is_symlink() || kind.is_hard_link() {
            let target = entry
                .link_name()
                .map_err(|e| format!("{}: {e}", raw.display()))?
                .unwrap_or_default();
            h.update(format!("-> {}", target.display()).as_bytes());
        } else if kind.is_dir() {
            continue;
        } else {
            return Err(format!("{}: unexpected tar entry {kind:?}", raw.display()));
        }
        out.insert(rel, h.finalize().into());
    }
    Ok(out)
}

/// `path` relative to the archive's root directory (`None` for the root itself); a path outside
/// it, or one that escapes, is an error.
fn relative(path: &Path, root: &str) -> Result<Option<String>, String> {
    let mut comps = path.components();
    match comps.next() {
        Some(Component::Normal(r)) if r.to_str() == Some(root) => {}
        _ => return Err(format!("{}: outside the archive's {root}/", path.display())),
    }
    let mut parts = Vec::new();
    for c in comps {
        match c {
            Component::Normal(p) => parts.push(p.to_string_lossy().into_owned()),
            Component::CurDir => {}
            _ => return Err(format!("{}: escapes the archive's root", path.display())),
        }
    }
    Ok((!parts.is_empty()).then(|| parts.join("/")))
}

/// The tree of an extracted release: every file and link under `dir`.
pub fn dir_tree(dir: &Path) -> Result<Tree, String> {
    fn walk(dir: &Path, rel: &str, out: &mut Tree) -> Result<(), String> {
        let mut entries: Vec<_> = std::fs::read_dir(dir)
            .map_err(|e| format!("{}: {e}", dir.display()))?
            .flatten()
            .collect();
        entries.sort_by_key(|e| e.file_name());
        for e in entries {
            let name = e.file_name().to_string_lossy().into_owned();
            let path = e.path();
            let rel = if rel.is_empty() {
                name
            } else {
                format!("{rel}/{name}")
            };
            let ty = e
                .file_type()
                .map_err(|e| format!("{}: {e}", path.display()))?;
            let mut h = Sha256::new();
            if ty.is_symlink() {
                let target =
                    std::fs::read_link(&path).map_err(|e| format!("{}: {e}", path.display()))?;
                h.update(format!("-> {}", target.display()).as_bytes());
            } else if ty.is_dir() {
                walk(&path, &rel, out)?;
                continue;
            } else {
                h.update(std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?);
            }
            out.insert(rel, h.finalize().into());
        }
        Ok(())
    }
    let mut out = Tree::new();
    walk(dir, "", &mut out)?;
    Ok(out)
}

/// The verified tarball of release `version` in `cache` (fetched if absent), and the release's
/// exact version (its archive root's): its pin's SHA-256 must match, else nothing is kept.
fn tarball(version: &str, cache: &Path) -> Result<(PathBuf, &'static str), String> {
    let pin = crate::lean_src::source_tarball_for(version).map_err(|e| {
        format!("{e}: no pinned source tarball (spec 036 FR7); pass --from-tree/--to-tree")
    })?;
    let path = cache.join(format!("lean4-{}.tar.gz", pin.version));
    if path.exists() {
        let got = sha256_file(&path)?;
        if got == pin.sha256 {
            return Ok((path, pin.version));
        }
        eprintln!(
            "upstream-audit: {} has SHA-256 {got}, not the pinned {}: fetching it again",
            path.display(),
            pin.sha256
        );
    }
    std::fs::create_dir_all(cache).map_err(|e| format!("{}: {e}", cache.display()))?;
    let part = cache.join(format!(
        ".lean4-{}.{}.part",
        pin.version,
        std::process::id()
    ));
    eprintln!("upstream-audit: fetching {}", pin.url);
    let fetched = slean_pack::cdn::curl(Path::new("curl"), pin.url, &part, false)
        .and_then(|()| sha256_file(&part));
    match fetched {
        Ok(got) if got == pin.sha256 => {
            std::fs::rename(&part, &path).map_err(|e| format!("{}: {e}", path.display()))?;
            Ok((path, pin.version))
        }
        Ok(got) => {
            let _ = std::fs::remove_file(&part);
            Err(format!(
                "{}: SHA-256 {got}, not the pinned {}",
                pin.url, pin.sha256
            ))
        }
        Err(e) => {
            let _ = std::fs::remove_file(&part);
            Err(e)
        }
    }
}

fn sha256_file(path: &Path) -> Result<String, String> {
    let mut f = std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut h = Sha256::new();
    let mut buf = vec![0u8; 1 << 20];
    loop {
        let n = f
            .read(&mut buf)
            .map_err(|e| format!("{}: {e}", path.display()))?;
        if n == 0 {
            break;
        }
        h.update(&buf[..n]);
    }
    Ok(h.finalize().iter().map(|b| format!("{b:02x}")).collect())
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut from = None;
    let mut to = None;
    let mut manifest = None;
    let mut from_tree = None;
    let mut to_tree = None;
    let mut cache = None;
    let mut strict = false;
    let mut write_missing = false;
    let mut args = args.peekable();
    while let Some(a) = args.next() {
        let mut value = |name: &str| args.next().ok_or(format!("{name}: a value"));
        match a.as_str() {
            "--from" => from = Some(value("--from")?.trim_start_matches('v').to_string()),
            "--to" => to = Some(value("--to")?.trim_start_matches('v').to_string()),
            "--manifest" => manifest = Some(PathBuf::from(value("--manifest")?)),
            "--from-tree" => from_tree = Some(PathBuf::from(value("--from-tree")?)),
            "--to-tree" => to_tree = Some(PathBuf::from(value("--to-tree")?)),
            "--cache-dir" => cache = Some(PathBuf::from(value("--cache-dir")?)),
            "--strict" => strict = true,
            "--write-missing" => write_missing = true,
            other => return Err(format!("upstream-audit: unknown argument {other}\n{USAGE}")),
        }
    }
    let (Some(from), Some(to)) = (from, to) else {
        return Err(format!(
            "upstream-audit: --from and --to are required\n{USAGE}"
        ));
    };
    // A pinned release by its exact version (`4.35` is 4.35.0).
    let exact = |v: String| {
        crate::lean_src::source_tarball_for(&v)
            .map(|p| p.version.to_string())
            .unwrap_or(v)
    };
    let (from, to) = (exact(from), exact(to));
    let cache = match cache {
        Some(c) => c,
        None => crate::lean_src::default_cache_root()?.join("tarballs"),
    };
    let tree = |version: &str, dir: Option<PathBuf>| -> Result<Tree, String> {
        match dir {
            Some(d) => dir_tree(&d),
            None => {
                let (archive, exact) = tarball(version, &cache)?;
                tarball_tree(&archive, exact)
            }
        }
    };
    let changes = diff(&tree(&from, from_tree)?, &tree(&to, to_tree)?);
    let manifest = manifest.unwrap_or_else(|| {
        crate::util::repo_root()
            .join(MANIFESTS)
            .join(format!("{from}-{to}.txt"))
    });
    let text = std::fs::read_to_string(&manifest).unwrap_or_default();
    let entries = parse_manifest(&text).map_err(|e| format!("{}: {e}", manifest.display()))?;
    let report = audit(&changes, &entries);
    // Per class, its files' changes.
    let mut by_class: BTreeMap<&str, [usize; 3]> = BTreeMap::new();
    for (change, class) in report.covered.values() {
        by_class.entry(class.as_str()).or_default()[*change as usize] += 1;
    }
    println!(
        "upstream-audit {from} -> {to}: {} files changed ({} manifest lines, {})",
        changes.len(),
        entries.len(),
        manifest.display()
    );
    println!("| class | added | deleted | modified |\n|---|--:|--:|--:|");
    for (class, [a, d, m]) in &by_class {
        println!("| {class} | {a} | {d} | {m} |");
    }
    let uncovered = report.uncovered.len();
    if uncovered > 0 {
        println!(
            "| (uncovered) | {} | {} | {} |",
            count(&report.uncovered, Change::Added),
            count(&report.uncovered, Change::Deleted),
            count(&report.uncovered, Change::Modified)
        );
    }
    for (path, change) in &report.uncovered {
        eprintln!("uncovered: {} {path}", change.letter());
    }
    for e in &report.stale {
        eprintln!(
            "stale: line {}: {} {} covers no changed file",
            e.line, e.class, e.path
        );
    }
    let gaps = report.gaps();
    if strict {
        for (path, change) in &gaps {
            eprintln!("gap-open: {} {path}", change.letter());
        }
    }
    if write_missing && uncovered > 0 {
        let mut text = text;
        if text.is_empty() {
            text = format!(
                "# upstream-audit {from} -> {to} (spec 036 FR5): `<class> <path>` or `<class> <dir>/`\n# classes: {}\n",
                CLASSES.join(", ")
            );
        } else if !text.ends_with('\n') {
            text.push('\n');
        }
        for l in missing_lines(&report) {
            text.push_str(&l);
            text.push('\n');
        }
        if let Some(parent) = manifest.parent() {
            std::fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
        }
        std::fs::write(&manifest, text).map_err(|e| format!("{}: {e}", manifest.display()))?;
        eprintln!(
            "upstream-audit: wrote {uncovered} uncovered files as gap-open lines to {}",
            manifest.display()
        );
    }
    // A `ported src/` line stands on port-drift's ledger, which compares this branch's release.
    let drift = if strict && lean_sources_ported(&entries) {
        if to == crate::lean_src::DEFAULT_LEAN_VERSION {
            crate::port_drift::run(["--strict", "--base", &from].map(String::from).into_iter())
        } else {
            Err(format!(
                "upstream-audit: `ported src/` is checked by port-drift, which compares this branch's release ({}), not {to}",
                crate::lean_src::DEFAULT_LEAN_VERSION
            ))
        }
    } else {
        Ok(())
    };
    if report.passes(strict) {
        drift?;
        println!(
            "upstream-audit: every changed file is accounted for ({} gap-open)",
            gaps.len()
        );
        Ok(())
    } else {
        Err(format!(
            "upstream-audit {from} -> {to}: {uncovered} uncovered file(s), {} stale line(s){}",
            report.stale.len(),
            if strict {
                format!(", {} gap-open file(s) (--strict)", gaps.len())
            } else {
                String::new()
            }
        ))
    }
}

fn count(files: &BTreeMap<String, Change>, change: Change) -> usize {
    files.values().filter(|c| **c == change).count()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tree(files: &[(&str, &str)]) -> Tree {
        files
            .iter()
            .map(|(p, content)| (p.to_string(), Sha256::digest(content.as_bytes()).into()))
            .collect()
    }

    /// 4.36.0 -> 4.37.0 in miniature: a changed source, a deleted header, an added test, a stage0
    /// file, an unchanged file.
    fn transition() -> BTreeMap<String, Change> {
        let from = tree(&[
            ("src/Lean/Elab.lean", "old"),
            ("src/include/lean/lean.h", "h"),
            ("stage0/src/x.c", "c0"),
            ("README.md", "same"),
        ]);
        let to = tree(&[
            ("src/Lean/Elab.lean", "new"),
            ("tests/lean/run/1.lean", "t"),
            ("stage0/src/x.c", "c1"),
            ("README.md", "same"),
        ]);
        diff(&from, &to)
    }

    /// spec 036 FR5: every file of the two trees is compared, none filtered: changed, added and
    /// deleted files of any kind, an unchanged one left out.
    #[test]
    fn the_diff_has_every_changed_file() {
        let d = transition();
        assert_eq!(
            d.iter().map(|(p, c)| (p.as_str(), *c)).collect::<Vec<_>>(),
            [
                ("src/Lean/Elab.lean", Change::Modified),
                ("src/include/lean/lean.h", Change::Deleted),
                ("stage0/src/x.c", Change::Modified),
                ("tests/lean/run/1.lean", Change::Added),
            ]
        );
    }

    /// spec 036 FR5 (positive control): a changed file the manifest does not list fails the audit
    /// loudly, by name, and `--write-missing` would add it as `gap-open`.
    #[test]
    fn an_unlisted_changed_file_fails_the_audit() {
        let entries = parse_manifest(
            "# 4.36.0 -> 4.37.0\nported src/Lean/Elab.lean\nstage0-na stage0/\nengine-gated src/include/lean/lean.h\n",
        )
        .unwrap();
        let report = audit(&transition(), &entries);
        assert!(!report.passes(false));
        assert_eq!(
            report.uncovered.keys().collect::<Vec<_>>(),
            ["tests/lean/run/1.lean"]
        );
        assert_eq!(missing_lines(&report), ["gap-open tests/"]);
    }

    /// spec 036 FR5 (positive control): a `gap-open` file passes the plain audit but fails
    /// spec 036 FR5: the Lean sources' `ported` line is port-drift's to back, and a file-level line
    /// under `src/` is not that line.
    #[test]
    fn a_ported_lean_sources_line_needs_port_drift() {
        assert!(lean_sources_ported(
            &parse_manifest("ported src/\n").unwrap()
        ));
        let entries = parse_manifest("gap-open src/\nported src/Lean/Elab.lean\n").unwrap();
        assert!(!lean_sources_ported(&entries));
    }

    /// `--strict`.
    #[test]
    fn a_gap_open_file_fails_strict() {
        let entries = parse_manifest(
            "ported src/Lean/Elab.lean\nstage0-na stage0/\ngap-open src/include/\ntest-suite tests/\n",
        )
        .unwrap();
        let report = audit(&transition(), &entries);
        assert!(report.passes(false));
        assert!(!report.passes(true));
        assert_eq!(
            report.gaps(),
            [(&"src/include/lean/lean.h".to_string(), Change::Deleted)]
        );
    }

    /// spec 036 FR5 (positive control): a manifest accounting for every changed file passes, a
    /// file's most specific line deciding its class; a line covering nothing, an unknown class
    /// and a path given twice fail.
    #[test]
    fn a_full_manifest_passes() {
        let full = "ported src/\nengine-gated src/include/lean/lean.h\nstage0-na stage0/\ntest-suite tests/lean/\n";
        let report = audit(&transition(), &parse_manifest(full).unwrap());
        assert!(report.passes(true), "{report:?}");
        assert_eq!(report.covered["src/include/lean/lean.h"].1, "engine-gated");
        assert_eq!(report.covered["src/Lean/Elab.lean"].1, "ported");
        let stale = format!("{full}docs-ci-na doc/\n");
        let report = audit(&transition(), &parse_manifest(&stale).unwrap());
        assert!(!report.passes(false));
        assert_eq!(report.stale[0].path, "doc/");
        assert!(
            parse_manifest("portd src/\n")
                .unwrap_err()
                .contains("unknown class")
        );
        assert!(
            parse_manifest("ported src/\nstage0-na src/\n")
                .unwrap_err()
                .contains("already given")
        );
    }

    /// spec 036 FR5: a release tarball's tree is every regular file and link under its
    /// `lean4-<version>/` root, GitHub's pax header skipped; a path outside the root fails.
    #[test]
    fn tarball_trees_hold_every_file() {
        let mut b = tar::Builder::new(Vec::new());
        let mut add = |path: &str, data: &[u8]| {
            let mut h = tar::Header::new_gnu();
            h.set_size(data.len() as u64);
            h.set_mode(0o644);
            h.set_cksum();
            b.append_data(&mut h, path, data).unwrap();
        };
        add("lean4-9.9.9/src/Init.lean", b"init");
        add("lean4-9.9.9/stage0/stdlib/x.c", b"c");
        add("lean4-9.9.9/.github/workflows/ci.yml", b"ci");
        let mut link = tar::Header::new_gnu();
        link.set_entry_type(tar::EntryType::Symlink);
        link.set_size(0);
        link.set_cksum();
        b.append_link(&mut link, "lean4-9.9.9/src/link", "Init.lean")
            .unwrap();
        let bytes = b.into_inner().unwrap();
        let t = tar_tree(&bytes[..], "9.9.9").unwrap();
        assert_eq!(
            t.keys().collect::<Vec<_>>(),
            [
                ".github/workflows/ci.yml",
                "src/Init.lean",
                "src/link",
                "stage0/stdlib/x.c"
            ]
        );
        assert_eq!(
            t["src/Init.lean"],
            <[u8; 32]>::from(Sha256::digest(b"init"))
        );
        let mut b = tar::Builder::new(Vec::new());
        let mut h = tar::Header::new_gnu();
        h.set_size(1);
        h.set_cksum();
        b.append_data(&mut h, "elsewhere/x", &b"x"[..]).unwrap();
        let bytes = b.into_inner().unwrap();
        assert!(
            tar_tree(&bytes[..], "9.9.9")
                .unwrap_err()
                .contains("outside")
        );
    }

    /// spec 036 FR5: every pinned transition's audit manifest exists at [`MANIFESTS`] and parses
    /// cleanly (prevents spec reorganizations from dropping the directory `upstream-audit` reads).
    #[test]
    fn all_upstream_audit_manifests_exist() {
        let dir = crate::util::repo_root().join(MANIFESTS);
        for name in [
            "4.37.0-4.37.1.txt",
            "4.36.0-4.37.0.txt",
            "4.36.0-4.35.0.txt",
            "4.35.0-4.34.1.txt",
            "4.34.1-4.34.0.txt",
            "4.34.0-4.33.1.txt",
            "4.33.1-4.33.0.txt",
        ] {
            let p = dir.join(name);
            let text = std::fs::read_to_string(&p)
                .unwrap_or_else(|e| panic!("missing upstream-audit manifest {}: {e}", p.display()));
            let lines = parse_manifest(&text)
                .unwrap_or_else(|e| panic!("invalid manifest {}: {e}", p.display()));
            assert!(!lines.is_empty(), "empty manifest {}", p.display());
        }
    }
}
