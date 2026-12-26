//! On-demand verified fetcher for upstream Lean 4 `.lean` sources (`Init`, `Std`, `Lean`, `lake`)
//! (spec 036 FR7).
//!
//! Downloads the pinned GitHub source tarball for any supported [`LeanMinor`] via
//! [`slean_pack::cdn::curl`], verifies its SHA-256 against [`LeanMinor::source_tarball`] before
//! extracting, and unpacks only `LICENSE`, `src/Init*`, `src/Std*`, `src/Lean*`, and `src/lake/**`
//! into `~/.cache/slean/lean-src/<version>/` — with zero `elan` and zero stock `lean` binary.
//! Once verified on disk, subsequent calls stay completely offline.

use crate::util::Args;
use sha2::{Digest, Sha256};
use std::io::{BufReader, Read};
use std::path::{Component, Path, PathBuf};
use std::process::{Command, Stdio};

/// The exact Lean release this branch targets (spec 036 DEC-3, DEC-4).
pub use slean_base::lean_release::VERSION as DEFAULT_LEAN_VERSION;

/// Pinned upstream GitHub source tarball for a Lean release (spec 036 FR7, DEC-3).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SourceTarball {
    pub version: &'static str,
    pub url: &'static str,
    pub sha256: &'static str,
}

/// Pinned official GitHub source tarballs for every supported exact Lean patch release
/// (spec 036 FR7, DEC-3; kept solely in `xtask` for `upstream-audit` and branch bring-up).
pub const SOURCE_TARBALL_4_33_0: SourceTarball = SourceTarball {
    version: "4.33.0",
    url: "https://github.com/leanprover/lean4/archive/refs/tags/v4.33.0.tar.gz",
    sha256: "348d0839049a7cbb72b5e82196670e4ded6e1f8ec4610cd6c5188b2754a1f24c",
};
pub const SOURCE_TARBALL_4_33_1: SourceTarball = SourceTarball {
    version: "4.33.1",
    url: "https://github.com/leanprover/lean4/archive/refs/tags/v4.33.1.tar.gz",
    sha256: "561b500da16419aec0baeba5dc47ad11979b5bdcd30a02aafc88c3eed599b766",
};
pub const SOURCE_TARBALL_4_34_0: SourceTarball = SourceTarball {
    version: "4.34.0",
    url: "https://github.com/leanprover/lean4/archive/refs/tags/v4.34.0.tar.gz",
    sha256: "c6a2f9c57cebbe390beef82fafcb3a66274301cb9f9a70ceba0b125661533981",
};
pub const SOURCE_TARBALL_4_34_1: SourceTarball = SourceTarball {
    version: "4.34.1",
    url: "https://github.com/leanprover/lean4/archive/refs/tags/v4.34.1.tar.gz",
    sha256: "9bb0bed7bae752a281e9923163d50da4193e36480cf5f639658e2e1502294056",
};
pub const SOURCE_TARBALL_4_35_0: SourceTarball = SourceTarball {
    version: "4.35.0",
    url: "https://github.com/leanprover/lean4/archive/refs/tags/v4.35.0.tar.gz",
    sha256: "6747b099d03d3675f2716e7cf5924a16bfbf75822b13a3d36f51f933ffcc307b",
};
pub const SOURCE_TARBALL_4_36_0: SourceTarball = SourceTarball {
    version: "4.36.0",
    url: "https://github.com/leanprover/lean4/archive/refs/tags/v4.36.0.tar.gz",
    sha256: "9057b59c21958c68b2052fb0411e575f8ed5479b7f931a219b86be7833602eaf",
};
pub const SOURCE_TARBALL_4_37_0: SourceTarball = SourceTarball {
    version: "4.37.0",
    url: "https://github.com/leanprover/lean4/archive/refs/tags/v4.37.0.tar.gz",
    sha256: "6d5a6f42f3d58eefe280f51ce5364fcca54c2f677b10a37fd189606804302a9b",
};
pub const SOURCE_TARBALL_4_37_1: SourceTarball = SourceTarball {
    version: "4.37.1",
    url: "https://github.com/leanprover/lean4/archive/refs/tags/v4.37.1.tar.gz",
    sha256: "5f5bfdb0155cd36348c7f109ddd8a8600f585de61a1843c1032dcecfbeaeefed",
};

/// Every pinned exact Lean patch release tarball (spec 036 FR7, DEC-3).
pub const ALL_SOURCE_TARBALLS: [SourceTarball; 8] = [
    SOURCE_TARBALL_4_33_0,
    SOURCE_TARBALL_4_33_1,
    SOURCE_TARBALL_4_34_0,
    SOURCE_TARBALL_4_34_1,
    SOURCE_TARBALL_4_35_0,
    SOURCE_TARBALL_4_36_0,
    SOURCE_TARBALL_4_37_0,
    SOURCE_TARBALL_4_37_1,
];

/// Pinned source tarball for an exact release tag (`"4.33.0"`, `"v4.34.0"`, `"leanprover/lean4:v4.34.1"`)
/// or a minor (`"4.35"` -> its default patch) (spec 036 FR7, DEC-3).
pub fn source_tarball_for(raw: &str) -> Result<SourceTarball, String> {
    let s = raw.trim();
    let s = s.strip_prefix("leanprover/lean4:").unwrap_or(s);
    let s = s.strip_prefix('v').unwrap_or(s);
    let core = s.split('-').next().unwrap_or(s);
    if let Some(pin) = ALL_SOURCE_TARBALLS.iter().find(|t| t.version == core) {
        return Ok(*pin);
    }
    match core {
        "4.33" => Ok(SOURCE_TARBALL_4_33_1),
        "4.34" => Ok(SOURCE_TARBALL_4_34_1),
        "4.35" => Ok(SOURCE_TARBALL_4_35_0),
        "4.36" => Ok(SOURCE_TARBALL_4_36_0),
        "4.37" => Ok(SOURCE_TARBALL_4_37_0),
        _ => Err(format!(
            "unsupported Lean version `{raw}` (pinned: 4.33.0, 4.33.1, 4.34.0, 4.34.1, 4.35.0, 4.36.0, 4.37.0, 4.37.1)"
        )),
    }
}

/// The pinned tarball of the release this branch implements.
pub fn own_tarball() -> SourceTarball {
    source_tarball_for(DEFAULT_LEAN_VERSION).expect("the branch's own release is pinned")
}

/// Verified upstream `leanprover/lean4` git commit hash for an exact patch tag (`"4.33.0"`..`"4.37.1"`)
/// (spec 036 DEC-3).
#[allow(dead_code)]
pub fn githash_for(raw: &str) -> Result<&'static str, String> {
    let pin = source_tarball_for(raw)?;
    Ok(match pin.version {
        "4.33.0" => "d8b18978322de05a8f3dba51ef03cf5461676c17",
        "4.33.1" => "819816b2e0a3bf405af45ae5c7af2491d8f5bee6",
        "4.34.0" => "293d5d0c0c3f3dded4688b3ccd6a33939ac5102b",
        "4.34.1" => "5045d0056413266e57c625dcd7c365b10e377c52",
        "4.35.0" => "eb6cafb7290e8bd5f2937522d8d804f58f02bafc",
        "4.36.0" => "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9",
        "4.37.0" => "8ace68f13a4e75a6379035dc8cb6366221ca8c1d",
        "4.37.1" => "6be762c4573d467cf3159beda61a8e74cc269a36",
        other => return Err(format!("no pinned githash for Lean `{other}`")),
    })
}

pub const USAGE: &str = "  lean-src [--lean-version V] [--cache-dir DIR] [--refresh]
      Ensure upstream Lean's verified Init/Std/Lean/lake .lean sources (plus LICENSE) are
      extracted in DIR/<version>/ (default ~/.cache/slean/lean-src/<version>/) with zero elan and
      zero stock lean binary. Reuses a verified cache offline without touching the network unless
      --refresh is passed, and prints the verified directory path to stdout.
";

/// Marker file inside `<cache>/<version>/` recording the verified tarball SHA-256.
pub const STAMP_FILE: &str = ".sha256";

/// Default cache root: `$HOME/.cache/slean/lean-src`.
pub fn default_cache_root() -> Result<PathBuf, String> {
    let home = std::env::var_os("HOME").ok_or("HOME is not set (pass --cache-dir)")?;
    Ok(PathBuf::from(home).join(".cache/slean/lean-src"))
}

/// spec 036 FR7, spec 035 FR4 (vjeux, Dec 15 2026: "Can we bring everything we use to the codebase? So
/// this way we don't accidentally copy stuff over"): the default Lean version's sources are in the
/// repository, `stdlib/`, laid out as its source tarball is: `LICENSE`, `LICENSES` and `src/` (every
/// `.lean` and `.md` file of Lean's `src/`, `lean.mk.in`, and `shell/manifest.rc` and
/// `shell/app.manifest`), byte for byte the files of [`LeanMinor::source_tarball`]'s tarball
/// ([`STDLIB_DIGEST`]). They are read from there; nothing is downloaded.
pub const STDLIB: &str = "stdlib";

/// [`tree_digest`] of `stdlib/`: Lean v4.37.0's files, as its source tarball
/// ([`SOURCE_TARBALL_4_37_0`]) holds them. A vendored tree with any other byte is not Lean's.
pub const STDLIB_DIGEST: &str = "d20724ff056672d34c03eb0903861f61ccd66b9751bc9a4bd4590f332d482964";

/// The SHA-256 of a tree's files (`files`: each path relative to the tree's root, `/`-separated, and
/// its bytes), in path order: each path, a NUL byte, the length of its bytes (8 bytes, little
/// endian), then the bytes.
pub fn tree_digest(mut files: Vec<(String, Vec<u8>)>) -> String {
    files.sort_by(|a, b| a.0.cmp(&b.0));
    let mut h = Sha256::new();
    for (path, bytes) in &files {
        h.update(path.as_bytes());
        h.update([0u8]);
        h.update((bytes.len() as u64).to_le_bytes());
        h.update(bytes);
    }
    h.finalize().iter().map(|b| format!("{b:02x}")).collect()
}

/// The files under `dir` on disk, as [`tree_digest`] takes them.
pub fn files_on_disk(dir: &Path) -> Result<Vec<(String, Vec<u8>)>, String> {
    fn walk(root: &Path, dir: &Path, out: &mut Vec<(String, Vec<u8>)>) -> Result<(), String> {
        for e in std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))? {
            let p = e.map_err(|e| e.to_string())?.path();
            if p.is_dir() {
                walk(root, &p, out)?;
            } else {
                let rel = p.strip_prefix(root).map_err(|e| e.to_string())?;
                let rel = rel
                    .components()
                    .map(|c| c.as_os_str().to_string_lossy().into_owned())
                    .collect::<Vec<_>>()
                    .join("/");
                let bytes = std::fs::read(&p).map_err(|e| format!("{}: {e}", p.display()))?;
                out.push((rel, bytes));
            }
        }
        Ok(())
    }
    let mut out = Vec::new();
    walk(dir, dir, &mut out)?;
    Ok(out)
}

/// The files under `prefix/` in the commit `rev` of the repository at `repo`, as [`tree_digest`]
/// takes them (relative to `prefix`).
pub fn files_at(repo: &Path, rev: &str, prefix: &str) -> Result<Vec<(String, Vec<u8>)>, String> {
    let ls = Command::new("git")
        .args(["ls-tree", "-r", "-z", rev, "--", prefix])
        .current_dir(repo)
        .output()
        .map_err(|e| format!("git ls-tree: {e}"))?;
    if !ls.status.success() {
        return Err(format!("git ls-tree {rev} {prefix}: {}", ls.status));
    }
    let mut entries = Vec::new();
    for rec in ls.stdout.split(|b| *b == 0).filter(|r| !r.is_empty()) {
        let rec = String::from_utf8_lossy(rec);
        let (meta, path) = rec.split_once('\t').ok_or("git ls-tree: no tab")?;
        let sha = meta
            .split_whitespace()
            .nth(2)
            .ok_or("git ls-tree: no object")?;
        let rel = path
            .strip_prefix(prefix)
            .and_then(|p| p.strip_prefix('/'))
            .ok_or_else(|| format!("git ls-tree: {path} outside {prefix}"))?;
        entries.push((rel.to_string(), sha.to_string()));
    }
    let ids: Vec<String> = entries.iter().map(|(_, id)| id.clone()).collect();
    let names = entries.into_iter().map(|(rel, _)| rel);
    Ok(names.zip(objects(repo, ids)?).collect())
}

/// The contents of the objects `ids` of the repository at `repo`, in their order.
pub(crate) fn objects(repo: &Path, ids: Vec<String>) -> Result<Vec<Vec<u8>>, String> {
    use std::io::{BufRead, Write};
    let mut cat = Command::new("git")
        .args(["cat-file", "--batch"])
        .current_dir(repo)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|e| format!("git cat-file: {e}"))?;
    let mut stdin = cat.stdin.take().ok_or("git cat-file: no stdin")?;
    let n = ids.len();
    let writer = slean_base::thread::spawn(move || {
        for id in ids {
            if writeln!(stdin, "{id}").is_err() {
                break;
            }
        }
    });
    let mut out = BufReader::new(cat.stdout.take().ok_or("git cat-file: no stdout")?);
    let mut all = Vec::with_capacity(n);
    for _ in 0..n {
        let mut header = String::new();
        out.read_line(&mut header).map_err(|e| e.to_string())?;
        let size: usize = header
            .split_whitespace()
            .nth(2)
            .and_then(|n| n.parse().ok())
            .ok_or_else(|| format!("git cat-file: {}", header.trim()))?;
        let mut bytes = vec![0u8; size];
        out.read_exact(&mut bytes).map_err(|e| e.to_string())?;
        let mut nl = [0u8; 1];
        out.read_exact(&mut nl).map_err(|e| e.to_string())?;
        all.push(bytes);
    }
    let _ = writer.join();
    let _ = cat.wait();
    Ok(all)
}

/// The repository's vendored Lean sources ([`STDLIB`]), checked byte for byte: a tree with any other
/// file or byte (an edit, a build left in it) fails loudly rather than build a library or a release.
pub fn vendored() -> Result<PathBuf, String> {
    let dir = crate::util::repo_root().join(STDLIB);
    let digest = tree_digest(files_on_disk(&dir)?);
    if digest != STDLIB_DIGEST {
        return Err(format!(
            "{}: not Lean v{DEFAULT_LEAN_VERSION}'s sources byte for byte (tree digest {digest}, not {STDLIB_DIGEST}); restore it with `git checkout -- {STDLIB}` (spec 036 FR7)",
            dir.display()
        ));
    }
    Ok(dir)
}

/// Ensure this branch's verified `Init`/`Std`/`Lean`/`lake` source tree (from vendored `stdlib/`).
pub fn ensure() -> Result<PathBuf, String> {
    vendored()
}

/// Fetch and verify an exact Lean patch release tag (e.g. `"4.33.0"`, `"4.34.0"`;
/// spec 036 FR7, DEC-3) under an explicit `cache_root`.
pub fn ensure_release_in(
    version: &str,
    cache_root: &Path,
    refresh: bool,
) -> Result<PathBuf, String> {
    let pin = source_tarball_for(version)?;
    ensure_from(pin, cache_root, Path::new("curl"), refresh)
}

/// Core implementation parameterized by `SourceTarball` and `curl` binary (for offline tests).
fn ensure_from(
    pin: SourceTarball,
    cache_root: &Path,
    curl: &Path,
    refresh: bool,
) -> Result<PathBuf, String> {
    let dest = cache_root.join(pin.version);
    if !refresh && is_verified(&dest, pin.sha256) {
        return Ok(dest);
    }
    std::fs::create_dir_all(cache_root).map_err(|e| format!("{}: {e}", cache_root.display()))?;
    let pid = std::process::id();
    let part = cache_root.join(format!(".{}.{pid}.tar.gz.part", pin.version));
    let _ = std::fs::remove_file(&part);
    eprintln!("lean-src: fetching {} -> {}", pin.url, dest.display());
    if let Err(e) = slean_pack::cdn::curl(curl, pin.url, &part, true) {
        let _ = std::fs::remove_file(&part);
        return Err(e);
    }
    let got = match sha256_file(&part) {
        Ok(h) => h,
        Err(e) => {
            let _ = std::fs::remove_file(&part);
            return Err(e);
        }
    };
    if got != pin.sha256 {
        let _ = std::fs::remove_file(&part);
        return Err(format!(
            "lean-src ({}): SHA-256 mismatch for {}: expected {}, got {}",
            pin.version, pin.url, pin.sha256, got
        ));
    }
    let staging = cache_root.join(format!(".{}.{pid}.staging", pin.version));
    let _ = std::fs::remove_dir_all(&staging);
    std::fs::create_dir_all(&staging).map_err(|e| format!("{}: {e}", staging.display()))?;
    let extracted = extract_tar_gz(&part, pin.version, &staging);
    let _ = std::fs::remove_file(&part);
    if let Err(e) = extracted {
        let _ = std::fs::remove_dir_all(&staging);
        return Err(e);
    }
    if let Err(e) = std::fs::write(staging.join(STAMP_FILE), format!("{}\n", pin.sha256)) {
        let _ = std::fs::remove_dir_all(&staging);
        return Err(format!("{}: {e}", staging.join(STAMP_FILE).display()));
    }
    if !is_verified(&staging, pin.sha256) {
        let _ = std::fs::remove_dir_all(&staging);
        return Err(format!(
            "lean-src ({}): extracted tree missing LICENSE, src/Init.lean, src/Std.lean, src/Lean.lean, src/lake/Lake.lean, or src/lean.mk.in",
            pin.version
        ));
    }
    if dest.exists() {
        if !refresh && is_verified(&dest, pin.sha256) {
            // Another concurrent builder already populated the verified cache.
            let _ = std::fs::remove_dir_all(&staging);
            return Ok(dest);
        }
        let backup = cache_root.join(format!(".{}.{pid}.old", pin.version));
        let _ = std::fs::remove_dir_all(&backup);
        std::fs::rename(&dest, &backup).map_err(|e| format!("{}: {e}", dest.display()))?;
        if let Err(e) = std::fs::rename(&staging, &dest) {
            let _ = std::fs::rename(&backup, &dest);
            let _ = std::fs::remove_dir_all(&staging);
            return Err(format!("{}: {e}", dest.display()));
        }
        let _ = std::fs::remove_dir_all(&backup);
    } else if let Err(e) = std::fs::rename(&staging, &dest) {
        if !refresh && is_verified(&dest, pin.sha256) {
            let _ = std::fs::remove_dir_all(&staging);
            return Ok(dest);
        }
        let _ = std::fs::remove_dir_all(&staging);
        return Err(format!("{}: {e}", dest.display()));
    }
    Ok(dest)
}

/// Whether `dir` holds a complete, verified extraction matching `expected_sha256`.
pub fn is_verified(dir: &Path, expected_sha256: &str) -> bool {
    let stamp = std::fs::read_to_string(dir.join(STAMP_FILE)).ok();
    stamp.as_deref().map(str::trim) == Some(expected_sha256)
        && dir.join("LICENSE").is_file()
        && dir.join("src/Init.lean").is_file()
        && dir.join("src/Std.lean").is_file()
        && dir.join("src/Lean.lean").is_file()
        && dir.join("src/lake/Lake.lean").is_file()
        // spec 035 FR4: an extraction from before the release files were extracted too is extracted again.
        && dir.join("src/lean.mk.in").is_file()
        && dir.join("src/shell/manifest.rc").is_file()
}

/// Whether a relative path inside the Lean repository should be extracted for zero-elan builds
/// (`LICENSE`, `src/Init*`, `src/Std*`, `src/Lean*`, and `src/lake/**`), and for a release (spec 035 FR4)
/// `LICENSES`, `src/include/lean/**`, the `config.h`, `version.h` and `lean.mk` templates, `leanmake`
/// and every `.md` file of `src/`.
fn wanted_rel(rel: &Path) -> bool {
    let s = rel.to_string_lossy();
    s == "LICENSE"
        || s == "src/Init.lean"
        || s == "src/Init"
        || s.starts_with("src/Init/")
        || s == "src/Std.lean"
        || s == "src/Std"
        || s.starts_with("src/Std/")
        || s.starts_with("src/Lean")
        || s == "src/lake"
        || s.starts_with("src/lake/")
        // spec 035 FR4, DEC-9: what a release takes from Lean's sources rather than a stock
        // toolchain: the licenses, the hand-written headers, the templates Lean's build fills in,
        // `leanmake`, and the `.md` files Lean installs beside its sources.
        || s == "LICENSES"
        || s == "src/include"
        || s == "src/include/lean"
        || s.starts_with("src/include/lean/")
        || s == "src/config.h.in"
        || s == "src/version.h.in"
        || s == "src/lean.mk.in"
        || s == "src/bin"
        || s == "src/bin/leanmake"
        || s == "src/shell"
        || s == "src/shell/manifest.rc"
        || s == "src/shell/app.manifest"
        || (s.starts_with("src/") && s.ends_with(".md"))
}

/// Validate a tar entry path under expected top-level prefix `lean4-<version>/`, returning the
/// safe relative path beneath it (or rejecting traversal/absolute/wrong-prefix paths).
fn strip_safe_rel(entry_path: &Path, top_prefix: &str) -> Result<Option<PathBuf>, String> {
    let mut comps = entry_path.components();
    let Some(first) = comps.next() else {
        return Ok(None);
    };
    let Component::Normal(root) = first else {
        return Err(format!(
            "unsafe tar entry path (non-relative): {}",
            entry_path.display()
        ));
    };
    if root.to_str() != Some(top_prefix) {
        // GitHub tarballs also include a `pax_global_header`; ignore entries outside top_prefix
        // only if they are pure single-component metadata names, otherwise reject.
        if comps.next().is_none() {
            return Ok(None);
        }
        return Err(format!(
            "unexpected tar root in {} (expected {top_prefix}/)",
            entry_path.display()
        ));
    }
    let mut rel = PathBuf::new();
    for c in comps {
        match c {
            Component::Normal(p) => rel.push(p),
            Component::CurDir => {}
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                return Err(format!(
                    "unsafe tar entry path (traversal): {}",
                    entry_path.display()
                ));
            }
        }
    }
    if rel.as_os_str().is_empty() {
        return Ok(None);
    }
    Ok(Some(rel))
}

/// Decompress `archive` (`.tar.gz`) via `gzip -dc` and extract only `LICENSE`, `src/Init*`, and
/// `src/Std*` into `staging`.
fn extract_tar_gz(archive: &Path, version: &str, staging: &Path) -> Result<usize, String> {
    let mut gzip = Command::new("gzip")
        .args(["-dc"])
        .arg(archive)
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|e| format!("gzip: {e}"))?;
    let stdout = gzip.stdout.take().ok_or("gzip stdout unavailable")?;
    let extracted = extract_init_std(BufReader::with_capacity(1 << 20, stdout), version, staging);
    let status = gzip.wait().map_err(|e| format!("gzip: {e}"))?;
    let count = extracted?;
    if !status.success() {
        return Err(format!("gzip -dc {}: {status}", archive.display()));
    }
    Ok(count)
}

/// Extract only `LICENSE`, `src/Init.lean`, `src/Init/**`, `src/Std.lean`, and `src/Std/**` from
/// an uncompressed tar stream, rejecting unsafe paths or non-regular/non-directory entries.
fn extract_init_std<R: Read>(reader: R, version: &str, staging: &Path) -> Result<usize, String> {
    let top_prefix = format!("lean4-{version}");
    let mut tar = tar::Archive::new(reader);
    let mut files = 0usize;
    for entry in tar.entries().map_err(|e| format!("tar: {e}"))? {
        let mut entry = entry.map_err(|e| format!("tar entry: {e}"))?;
        let raw_path = entry
            .path()
            .map_err(|e| format!("tar entry path: {e}"))?
            .into_owned();
        let Some(rel) = strip_safe_rel(&raw_path, &top_prefix)? else {
            continue;
        };
        if !wanted_rel(&rel) {
            continue;
        }
        let kind = entry.header().entry_type();
        let out_path = staging.join(&rel);
        if kind.is_dir() {
            std::fs::create_dir_all(&out_path)
                .map_err(|e| format!("{}: {e}", out_path.display()))?;
        } else if kind.is_file() {
            if let Some(parent) = out_path.parent() {
                std::fs::create_dir_all(parent)
                    .map_err(|e| format!("{}: {e}", parent.display()))?;
            }
            let mut out_file = std::fs::File::create(&out_path)
                .map_err(|e| format!("{}: {e}", out_path.display()))?;
            std::io::copy(&mut entry, &mut out_file)
                .map_err(|e| format!("{}: {e}", out_path.display()))?;
            files += 1;
        } else {
            return Err(format!(
                "unsafe tar entry type ({kind:?}) for {}",
                raw_path.display()
            ));
        }
    }
    Ok(files)
}

/// Lowercase hex SHA-256 of `path`.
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
    Ok(h.finalize()
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect::<String>())
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["lean-version", "cache-dir"])?;
    args.check(&["lean-version", "cache-dir", "refresh"])?;
    let raw_version = args.value("lean-version");
    let pin = match raw_version {
        Some(v) => source_tarball_for(v)?,
        None => own_tarball(),
    };
    let cache_root = match args.value("cache-dir") {
        Some(d) => PathBuf::from(d),
        None => default_cache_root()?,
    };
    // The default version's sources are the repository's own; --cache-dir or --refresh fetches its
    // tarball still (to check `stdlib/` against it).
    let dir = if pin.version == DEFAULT_LEAN_VERSION
        && args.value("cache-dir").is_none()
        && !args.has("refresh")
    {
        vendored()?
    } else {
        ensure_release_in(pin.version, &cache_root, args.has("refresh"))?
    };
    println!("{}", dir.display());
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Write;

    fn make_tar_gz(path: &Path, entries: &[(&str, tar::EntryType, &[u8])]) {
        let mut gzip = Command::new("gzip")
            .args(["-c"])
            .stdin(Stdio::piped())
            .stdout(Stdio::from(std::fs::File::create(path).unwrap()))
            .spawn()
            .unwrap();
        {
            let mut builder = tar::Builder::new(gzip.stdin.take().unwrap());
            for (name, kind, body) in entries {
                let mut hdr = tar::Header::new_gnu();
                hdr.set_entry_type(*kind);
                hdr.set_size(if kind.is_file() { body.len() as u64 } else { 0 });
                hdr.set_mode(0o644);
                hdr.set_cksum();
                if kind.is_symlink() {
                    builder
                        .append_link(&mut hdr, name, std::str::from_utf8(body).unwrap())
                        .unwrap();
                } else {
                    builder.append_data(&mut hdr, name, *body).unwrap();
                }
            }
            builder.finish().unwrap();
        }
        assert!(gzip.wait().unwrap().success());
    }

    fn fresh_tmp(tag: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("slean-lean-src-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    /// spec 036 FR7: the vendored sources are this branch's Lean release's (v4.37.0), byte for byte
    /// (their tree's digest is the pinned one), and the default version's sources are read from
    /// them, offline.
    #[test]
    fn the_vendored_sources_are_leans_byte_for_byte() {
        let dir = vendored().unwrap();
        assert_eq!(tree_digest(files_on_disk(&dir).unwrap()), STDLIB_DIGEST);
        assert_eq!(ensure().unwrap(), dir);
        assert!(dir.join("src/lake/Lake.lean").is_file());
        assert!(!dir.join("src/include").exists(), "headers are slean-rt's");
    }

    /// spec 036 FR7: a tree's digest names each file's path and bytes, whatever their order; the
    /// same tree read from a commit has the same digest.
    #[test]
    fn a_trees_digest_is_its_paths_and_bytes() {
        let a = vec![
            ("b".to_string(), b"2".to_vec()),
            ("a".to_string(), b"1".to_vec()),
        ];
        let b = vec![
            ("a".to_string(), b"1".to_vec()),
            ("b".to_string(), b"2".to_vec()),
        ];
        assert_eq!(tree_digest(a.clone()), tree_digest(b));
        let moved = vec![
            ("a".to_string(), b"12".to_vec()),
            ("b".to_string(), b"".to_vec()),
        ];
        assert_ne!(tree_digest(a.clone()), tree_digest(moved));
        let repo = fresh_tmp("digest-git");
        let run = |args: &[&str]| {
            let st = Command::new("git")
                .args(args)
                .current_dir(&repo)
                .env("GIT_AUTHOR_NAME", "t")
                .env("GIT_AUTHOR_EMAIL", "t@t")
                .env("GIT_COMMITTER_NAME", "t")
                .env("GIT_COMMITTER_EMAIL", "t@t")
                .status()
                .unwrap();
            assert!(st.success(), "git {args:?}");
        };
        run(&["init", "-q"]);
        std::fs::create_dir_all(repo.join("v/d")).unwrap();
        std::fs::write(repo.join("v/a"), "1").unwrap();
        std::fs::write(repo.join("v/d/b"), "2").unwrap();
        std::fs::write(repo.join("outside"), "3").unwrap();
        run(&["add", "."]);
        run(&["commit", "-q", "-m", "t"]);
        let on_disk = tree_digest(files_on_disk(&repo.join("v")).unwrap());
        assert_eq!(tree_digest(files_at(&repo, "HEAD", "v").unwrap()), on_disk);
        let _ = std::fs::remove_dir_all(&repo);
    }

    /// spec 036 FR7: fetches a pinned archive via `slean_pack::cdn::curl`, verifies SHA-256, extracts
    /// only `LICENSE`, `src/Init*`, `src/Std*`, `src/Lean*`, and `src/lake/**`, and stays
    /// completely offline on cache hit.
    #[test]
    fn verified_cache_stays_offline() {
        let base = fresh_tmp("offline");
        let tgz = base.join("v4.36.0.tar.gz");
        make_tar_gz(
            &tgz,
            &[
                (
                    "lean4-4.36.0/LICENSE",
                    tar::EntryType::Regular,
                    b"Apache-2.0\n",
                ),
                (
                    "lean4-4.36.0/src/Init.lean",
                    tar::EntryType::Regular,
                    b"import Init.Prelude\n",
                ),
                (
                    "lean4-4.36.0/src/Init/Prelude.lean",
                    tar::EntryType::Regular,
                    b"prelude\n",
                ),
                (
                    "lean4-4.36.0/src/Std.lean",
                    tar::EntryType::Regular,
                    b"import Std.Basic\n",
                ),
                (
                    "lean4-4.36.0/src/Std/Basic.lean",
                    tar::EntryType::Regular,
                    b"def stdOk := 1\n",
                ),
                (
                    "lean4-4.36.0/src/Lean.lean",
                    tar::EntryType::Regular,
                    b"import Lean.CoreM\n",
                ),
                (
                    "lean4-4.36.0/src/Lean/CoreM.lean",
                    tar::EntryType::Regular,
                    b"def coreOk := 1\n",
                ),
                (
                    "lean4-4.36.0/src/lake/Lake.lean",
                    tar::EntryType::Regular,
                    b"import Lake.DSL\n",
                ),
                (
                    "lean4-4.36.0/src/lake/Lake/DSL.lean",
                    tar::EntryType::Regular,
                    b"def lakeOk := 1\n",
                ),
                (
                    "lean4-4.36.0/src/runtime/ignore.cpp",
                    tar::EntryType::Regular,
                    b"// should not be extracted\n",
                ),
                (
                    "lean4-4.36.0/src/lean.mk.in",
                    tar::EntryType::Regular,
                    b"LEAN_AR = @CMAKE_AR@\n",
                ),
                (
                    "lean4-4.36.0/src/include/lean/lean.h",
                    tar::EntryType::Regular,
                    b"#pragma once\n",
                ),
                (
                    "lean4-4.36.0/src/cmake/Modules/README.md",
                    tar::EntryType::Regular,
                    b"modules\n",
                ),
                (
                    "lean4-4.36.0/LICENSES",
                    tar::EntryType::Regular,
                    b"third parties\n",
                ),
                (
                    "lean4-4.36.0/src/shell/manifest.rc",
                    tar::EntryType::Regular,
                    b"1 24 \"app.manifest\"",
                ),
            ],
        );
        let sha = sha256_file(&tgz).unwrap();
        let url = format!("file://{}", tgz.display());
        let pin = SourceTarball {
            version: "4.36.0",
            url: Box::leak(url.into_boxed_str()),
            sha256: Box::leak(sha.into_boxed_str()),
        };
        let cache = base.join("cache");
        let dir = ensure_from(pin, &cache, Path::new("curl"), false).unwrap();
        assert_eq!(dir, cache.join("4.36.0"));
        assert_eq!(
            std::fs::read_to_string(dir.join("LICENSE")).unwrap(),
            "Apache-2.0\n"
        );
        assert!(dir.join("src/Init.lean").is_file());
        assert!(dir.join("src/Init/Prelude.lean").is_file());
        assert!(dir.join("src/Std.lean").is_file());
        assert!(dir.join("src/Std/Basic.lean").is_file());
        assert!(dir.join("src/Lean.lean").is_file());
        assert!(dir.join("src/Lean/CoreM.lean").is_file());
        assert!(dir.join("src/lake/Lake.lean").is_file());
        assert!(dir.join("src/lake/Lake/DSL.lean").is_file());
        assert!(!dir.join("src/runtime/ignore.cpp").exists());
        assert!(!dir.join("src/runtime").exists());
        // spec 035 FR4: and what a release takes from Lean's sources.
        for f in [
            "src/lean.mk.in",
            "src/include/lean/lean.h",
            "src/cmake/Modules/README.md",
            "LICENSES",
        ] {
            assert!(dir.join(f).is_file(), "{f}");
        }

        // Delete the source tarball AND pass a nonexistent curl binary: a verified cache hit MUST
        // succeed offline without touching curl or the network.
        std::fs::remove_file(&tgz).unwrap();
        let dir2 = ensure_from(pin, &cache, Path::new("/nonexistent/curl"), false).unwrap();
        assert_eq!(dir2, dir);
        let _ = std::fs::remove_dir_all(&base);
    }

    /// spec 036 FR7: every supported Lean release pins a verified GitHub source tarball URL and
    /// 64-hex SHA-256 digest (and exact commit hash).
    #[test]
    fn source_tarballs_are_pinned_for_every_minor() {
        for pin in ALL_SOURCE_TARBALLS {
            assert!(
                pin.url
                    .starts_with("https://github.com/leanprover/lean4/archive/refs/tags/v"),
                "{}",
                pin.url
            );
            assert!(pin.url.ends_with(".tar.gz"), "{}", pin.url);
            assert_eq!(pin.sha256.len(), 64, "{}", pin.version);
            assert!(
                pin.sha256
                    .bytes()
                    .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')),
                "{}",
                pin.sha256
            );
            assert_eq!(source_tarball_for(pin.version).unwrap(), pin);
            assert_eq!(githash_for(pin.version).unwrap().len(), 40);
        }
    }

    /// spec 036 FR7: a SHA-256 mismatch fails loudly naming expected vs actual digests and extracts
    /// nothing (leaving no partial cache or `.part` file behind).
    #[test]
    fn sha256_mismatch_fails_loudly_without_extracting() {
        let base = fresh_tmp("mismatch");
        let tgz = base.join("v4.36.0.tar.gz");
        make_tar_gz(
            &tgz,
            &[
                (
                    "lean4-4.36.0/LICENSE",
                    tar::EntryType::Regular,
                    b"Apache-2.0\n",
                ),
                (
                    "lean4-4.36.0/src/Init.lean",
                    tar::EntryType::Regular,
                    b"prelude\n",
                ),
                (
                    "lean4-4.36.0/src/Std.lean",
                    tar::EntryType::Regular,
                    b"import Init\n",
                ),
            ],
        );
        let actual = sha256_file(&tgz).unwrap();
        let wrong = "0000000000000000000000000000000000000000000000000000000000000000";
        let url = format!("file://{}", tgz.display());
        let pin = SourceTarball {
            version: "4.36.0",
            url: Box::leak(url.into_boxed_str()),
            sha256: wrong,
        };
        let cache = base.join("cache");
        let err = ensure_from(pin, &cache, Path::new("curl"), false).unwrap_err();
        assert!(err.contains("SHA-256 mismatch"), "{err}");
        assert!(err.contains(wrong), "{err}");
        assert!(err.contains(&actual), "{err}");
        assert!(!cache.join("4.36.0").exists());
        let leftovers: Vec<_> = std::fs::read_dir(&cache)
            .unwrap()
            .flatten()
            .map(|e| e.file_name())
            .collect();
        assert!(leftovers.is_empty(), "leftover files: {leftovers:?}");
        let _ = std::fs::remove_dir_all(&base);
    }

    /// spec 036 FR7: path traversal and symlink entries inside the extracted tree are rejected.
    #[test]
    fn unsafe_tar_entries_are_rejected() {
        let base = fresh_tmp("unsafe");
        // Path traversal rejected by `strip_safe_rel`.
        assert!(
            strip_safe_rel(
                Path::new("lean4-4.36.0/src/Init/../../evil.lean"),
                "lean4-4.36.0"
            )
            .is_err()
        );
        assert!(strip_safe_rel(Path::new("/etc/passwd"), "lean4-4.36.0").is_err());

        // Symlink inside `src/Init/` rejected by `extract_init_std`.
        let mut tar_bytes = Vec::new();
        {
            let mut b = tar::Builder::new(&mut tar_bytes);
            let mut hdr = tar::Header::new_gnu();
            hdr.set_entry_type(tar::EntryType::Symlink);
            hdr.set_size(0);
            hdr.set_mode(0o777);
            hdr.set_cksum();
            b.append_link(&mut hdr, "lean4-4.36.0/src/Init/bad.lean", "/etc/passwd")
                .unwrap();
            b.finish().unwrap();
        }
        let mut cursor = std::io::Cursor::new(Vec::new());
        cursor.write_all(&tar_bytes).unwrap();
        cursor.set_position(0);
        let stage = base.join("stage");
        std::fs::create_dir_all(&stage).unwrap();
        let err = extract_init_std(cursor, "4.36.0", &stage).unwrap_err();
        assert!(err.contains("unsafe tar entry type"), "{err}");
        let _ = std::fs::remove_dir_all(&base);
    }
}
