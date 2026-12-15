//! The description cache of `lakefile.lean` workspaces (spec 031 FR26): a `lake build` of a
//! workspace whose description (FR14, FR25) was recorded and whose inputs have not changed since
//! plans from the recorded description, without running Lake's loader in a child.
//!
//! The record holds the description and what Lake's load
//! of the workspace read that can change it: the toolchain (the sysroot, its `lean`, whether it
//! is slean's) and the running executable; the root's manifest; every package's configuration
//! file; for a `lakefile.lean`, Lake's elaborated configuration (its `.olean` and trace, which
//! Lake re-elaborates, printing what the elaboration prints, when they are missing or stale); and
//! each dependency's checked-out revision. Any difference, and any file that cannot be read, is a
//! miss: the child runs as before and its description is recorded again.
//!
//! Records live in slean's cache (spec 007 FR1: `lake-descriptions/`, one file per workspace
//! root), not in the workspace: a build writes nothing of its own there, so a no-op build writes
//! nothing at all, as Lake's does (FR9's parity; perf-corpus-lake's compfiles run caught a record
//! written in `.lake` by the no-op build whose load was the first quiet one).

use std::path::{Path, PathBuf};

/// The cache (a directory of slean's, spec 007 FR1) holding the records.
pub const CACHE: &str = "lake-descriptions";

/// The record's format: a record of another format is a miss.
const FORMAT: &str = "slean-description 2";

/// What a record is checked against: the workspace's root and the hash of the toolchain and the
/// running executable; and where records are kept.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Key {
    root: PathBuf,
    fixed: String,
    records: PathBuf,
}

/// A file's identity for the key: its size, modification time and inode.
fn stamp(p: &Path) -> Option<String> {
    use std::os::unix::fs::MetadataExt;
    let m = std::fs::metadata(p).ok()?;
    Some(format!(
        "{} {} {} {}",
        m.len(),
        m.mtime(),
        m.mtime_nsec(),
        m.ino()
    ))
}

/// The variable FR14's describing child runs with (and so everything it starts): a `lake` under
/// it has no key, so it never plans from a record.
pub const NO_RECORD: &str = "SLEAN_INTERNAL_LAKE_NO_RECORD";

/// The key of a `lake build` in `root` with the toolchain at `sysroot`, its records in slean's
/// cache; `None` when one of its parts cannot be read, without a cache directory, or under
/// [`NO_RECORD`] (no caching then).
pub fn key(root: &Path, sysroot: &Path) -> Option<Key> {
    key_with(
        root,
        sysroot,
        std::env::var_os(NO_RECORD).is_some(),
        slean_config::cache_dir(CACHE)?,
    )
}

/// [`key`] with its records in `records`.
pub fn key_in(root: &Path, sysroot: &Path, records: &Path) -> Option<Key> {
    key_with(
        root,
        sysroot,
        std::env::var_os(NO_RECORD).is_some(),
        records.to_path_buf(),
    )
}

/// [`key`], under [`NO_RECORD`] when `no_record`, its records in `records`.
fn key_with(root: &Path, sysroot: &Path, no_record: bool, records: PathBuf) -> Option<Key> {
    if no_record {
        return None;
    }
    let root = std::fs::canonicalize(root).ok()?;
    let sysroot = std::fs::canonicalize(sysroot).ok()?;
    let exe = std::env::current_exe().ok()?;
    // The environment Lake's load reads (its own `LAKE_*` variables: `LAKE_PKG_URL_MAP`'s URL
    // overrides, `LAKE_HOME`, `LAKE_NO_CACHE`, ...; elan's toolchain choice; Lean's paths).
    let mut env: Vec<String> = std::env::vars()
        .filter(|(k, _)| {
            k.starts_with("LAKE_")
                || ["ELAN_TOOLCHAIN", "LEAN_SYSROOT", "LEAN_PATH"].contains(&k.as_str())
        })
        .map(|(k, v)| format!("{k}={v}"))
        .collect();
    env.sort();
    let fixed = [
        FORMAT.to_string(),
        root.display().to_string(),
        sysroot.display().to_string(),
        stamp(&sysroot.join("bin").join("lean"))?,
        super::slean_files::writes_slean(&sysroot).to_string(),
        stamp(&exe)?,
        env.join("\n"),
    ]
    .join("\n");
    Some(Key {
        root,
        fixed: blake3::hash(fixed.as_bytes()).to_hex().to_string(),
        records,
    })
}

/// The BLAKE3 hash of a file's bytes, `"-"` when it does not exist; `None` when it cannot be read
/// otherwise.
fn file_hash(p: &Path) -> Option<String> {
    match std::fs::read(p) {
        Ok(bytes) => Some(blake3::hash(&bytes).to_hex().to_string()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Some("-".into()),
        Err(_) => None,
    }
}

/// The revision a Git checkout at `dir` has out (its `HEAD`, resolved through a loose or packed
/// reference), `"-"` for a directory that is not a checkout.
fn git_head(dir: &Path) -> Option<String> {
    let git = dir.join(".git");
    let head = match std::fs::read_to_string(git.join("HEAD")) {
        Ok(h) => h.trim().to_string(),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Some("-".into()),
        Err(_) => return None,
    };
    let Some(reference) = head.strip_prefix("ref: ") else {
        return Some(head);
    };
    if let Ok(rev) = std::fs::read_to_string(git.join(reference)) {
        return Some(format!("{reference} {}", rev.trim()));
    }
    let packed = std::fs::read_to_string(git.join("packed-refs")).unwrap_or_default();
    let rev = packed
        .lines()
        .find_map(|l| l.strip_suffix(reference)?.strip_suffix(' '))
        .unwrap_or("-");
    Some(format!("{reference} {rev}"))
}

/// What the description `text` was made from, besides the key's parts: each input's name and
/// hash, in a fixed order. `None` when the description cannot be read or one of its inputs cannot,
/// or a `lakefile.lean`'s elaborated configuration is missing (Lake would elaborate it).
///
/// Lake keeps a package's elaborated configuration in the workspace's `.lake/config/<index>/`
/// (Lean v4.36's `LoadConfig.configDir`, the index the package's position in the workspace),
/// earlier versions in the package's own `.lake/`: both are recorded.
fn inputs(root: &Path, text: &str) -> Option<Vec<(String, String)>> {
    let v: serde_json::Value = serde_json::from_str(text).ok()?;
    let mut out = vec![(
        "manifest".to_string(),
        file_hash(&root.join("lake-manifest.json"))?,
    )];
    for (i, p) in v["packages"].as_array()?.iter().enumerate() {
        let dir = PathBuf::from(p["dir"].as_str()?);
        let config = PathBuf::from(p["configFile"].as_str()?);
        out.push((config.display().to_string(), file_hash(&config)?));
        if config.extension().is_some_and(|e| e == "lean") {
            let stem = config.file_stem()?.to_string_lossy().to_string();
            let mut elaborated = false;
            for lake in [
                root.join(".lake").join("config").join(i.to_string()),
                config.parent()?.join(".lake"),
            ] {
                let olean = lake.join(format!("{stem}.olean"));
                let trace = lake.join(format!("{stem}.olean.trace"));
                let olean_stamp = stamp(&olean).unwrap_or_else(|| "-".into());
                elaborated |= olean_stamp != "-";
                out.push((olean.display().to_string(), olean_stamp));
                out.push((trace.display().to_string(), file_hash(&trace)?));
            }
            if !elaborated {
                return None;
            }
        }
        if std::fs::canonicalize(&dir).ok()? != root {
            out.push((format!("{} HEAD", dir.display()), git_head(&dir)?));
            // A dependency checked out by Git: Lake's every load compares its working tree with
            // the revision (`checkDiff`, warning about local changes) and its remote with the
            // manifest's URL (`Lake.Load.Materialize`).
            if dir.join(".git").exists() {
                out.push((format!("{} tree", dir.display()), tree_stamp(&dir)?));
                let config = dir.join(".git").join("config");
                out.push((config.display().to_string(), file_hash(&config)?));
            }
        }
    }
    Some(out)
}

/// The identities of every file of a working tree (but its `.git` and `.lake`), hashed in path
/// order; `None` when one cannot be read.
fn tree_stamp(dir: &Path) -> Option<String> {
    let mut entries = Vec::new();
    walk_tree(dir, dir, &mut entries)?;
    entries.sort();
    let mut h = blake3::Hasher::new();
    for e in &entries {
        h.update(e.as_bytes());
        h.update(b"\n");
    }
    Some(h.finalize().to_hex().to_string())
}

/// [`tree_stamp`]'s walk of `dir` (under `root`): each file's path and [`stamp`].
fn walk_tree(root: &Path, dir: &Path, out: &mut Vec<String>) -> Option<()> {
    for entry in std::fs::read_dir(dir).ok()? {
        let entry = entry.ok()?;
        let name = entry.file_name();
        if name == ".git" || (dir == root && name == ".lake") {
            continue;
        }
        let path = entry.path();
        if entry.file_type().ok()?.is_dir() {
            walk_tree(root, &path, out)?;
        } else {
            let rel = path.strip_prefix(root).ok()?.display().to_string();
            out.push(format!(
                "{rel} {}",
                stamp(&path).unwrap_or_else(|| "-".into())
            ));
        }
    }
    Some(())
}

/// The record's path for `key`: in its records' directory, named by the workspace's root.
fn record_path(key: &Key) -> PathBuf {
    let name = blake3::hash(key.root.as_os_str().as_encoded_bytes()).to_hex();
    key.records.join(format!("{}.json", &name[..32]))
}

/// The recorded description of `key`'s workspace, when the record is `key`'s and none of its
/// inputs changed since.
pub fn lookup(key: &Key) -> Option<String> {
    let text = std::fs::read_to_string(record_path(key)).ok()?;
    let r: serde_json::Value = serde_json::from_str(&text).ok()?;
    if r["key"].as_str()? != key.fixed || r["root"].as_str()? != key.root.to_str()? {
        return None;
    }
    let description = r["description"].as_str()?;
    let recorded: Vec<(String, String)> = r["inputs"]
        .as_array()?
        .iter()
        .map(|i| Some((i[0].as_str()?.to_string(), i[1].as_str()?.to_string())))
        .collect::<Option<_>>()?;
    (inputs(&key.root, description)? == recorded).then(|| description.to_string())
}

/// Records `description` (a child's `workspace.json`, without a `setup-file` header) for `key`,
/// through a temporary file renamed into place, when its load logged nothing (its `quiet`: a
/// planned record prints nothing, as Lake's load must then have) and the record holds something
/// else; a failure only loses the record.
pub fn store(key: &Key, description: &str) {
    let quiet = serde_json::from_str::<serde_json::Value>(description)
        .is_ok_and(|v| v["quiet"] == serde_json::Value::Bool(true));
    if !quiet {
        return;
    }
    let Some(inputs) = inputs(&key.root, description) else {
        return;
    };
    let record = serde_json::json!({
        "key": key.fixed,
        "root": key.root,
        "inputs": inputs.iter().map(|(n, h)| serde_json::json!([n, h])).collect::<Vec<_>>(),
        "description": description,
    })
    .to_string();
    let path = record_path(key);
    if std::fs::read(&path).is_ok_and(|old| old == record.as_bytes()) {
        return;
    }
    let _ = std::fs::create_dir_all(&key.records);
    let tmp = path.with_extension(format!("tmp.{}", std::process::id()));
    if std::fs::write(&tmp, &record).is_err() || std::fs::rename(&tmp, &path).is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR26: under FR14's describing child (its variable set) a `lake` has no key, so it
    /// never plans from a record; elsewhere the same workspace and toolchain have one.
    #[test]
    fn a_lake_under_the_describing_child_has_no_key() {
        let d = std::env::temp_dir().join(format!("slean-describe-nokey-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(d.join("sysroot/bin")).unwrap();
        std::fs::write(d.join("sysroot/bin/lean"), "lean").unwrap();
        assert!(key_with(&d, &d.join("sysroot"), false, d.join("records")).is_some());
        assert_eq!(
            key_with(&d, &d.join("sysroot"), true, d.join("records")),
            None
        );
        std::fs::remove_dir_all(&d).unwrap();
    }

    fn description(root: &Path, dep: &Path) -> String {
        serde_json::json!({
            "root": root,
            "packages": [
                {"dir": root, "configFile": root.join("lakefile.lean"), "toml": ""},
                {"dir": dep, "configFile": dep.join("lakefile.toml"), "toml": ""},
            ],
            "header": null,
            "quiet": true,
        })
        .to_string()
    }

    /// spec 031 FR26: a recorded description is found while nothing it was made from changed, and
    /// not after a configuration file, Lake's elaborated configuration, the manifest, a
    /// dependency's revision, working tree (Lake warns about its local changes on every load) or
    /// remote configuration changed, nor under another key; a description whose load logged
    /// something is not recorded; records are kept outside the workspace and an unchanged one is
    /// not written again (FR9: a no-op build writes nothing).
    #[test]
    fn a_description_is_reused_until_an_input_changes() {
        let d = std::env::temp_dir().join(format!("slean-describe-cache-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let (root, dep) = (d.join("w"), d.join("w/.lake/packages/dep"));
        std::fs::create_dir_all(root.join(".lake")).unwrap();
        std::fs::create_dir_all(dep.join(".git")).unwrap();
        std::fs::create_dir_all(dep.join("Dep")).unwrap();
        std::fs::write(root.join("lakefile.lean"), "package w").unwrap();
        std::fs::write(root.join(".lake/lakefile.olean"), "olean").unwrap();
        std::fs::write(root.join(".lake/lakefile.olean.trace"), "trace").unwrap();
        std::fs::write(root.join("lake-manifest.json"), "{}").unwrap();
        std::fs::write(dep.join("lakefile.toml"), "name = \"dep\"").unwrap();
        std::fs::write(dep.join("Dep/Basic.lean"), "def x := 1").unwrap();
        std::fs::write(dep.join(".git/HEAD"), "0123abc\n").unwrap();
        std::fs::write(dep.join(".git/config"), "[remote]").unwrap();
        let key = Key {
            root: std::fs::canonicalize(&root).unwrap(),
            fixed: "k".into(),
            records: d.join("records"),
        };
        let text = description(&key.root, &std::fs::canonicalize(&dep).unwrap());
        assert_eq!(lookup(&key), None);
        store(&key, &text.replace("\"quiet\":true", "\"quiet\":false"));
        assert_eq!(lookup(&key), None);
        store(&key, &text);
        assert_eq!(lookup(&key).as_deref(), Some(text.as_str()));
        // FR9: the record is kept outside the workspace, and recording an unchanged description
        // writes nothing.
        let mut lake: Vec<_> = std::fs::read_dir(root.join(".lake"))
            .unwrap()
            .map(|e| e.unwrap().file_name().into_string().unwrap())
            .collect();
        lake.sort();
        assert_eq!(lake, ["lakefile.olean", "lakefile.olean.trace", "packages"]);
        let written = std::fs::metadata(record_path(&key))
            .unwrap()
            .modified()
            .unwrap();
        std::thread::sleep(std::time::Duration::from_millis(20));
        store(&key, &text);
        let again = std::fs::metadata(record_path(&key))
            .unwrap()
            .modified()
            .unwrap();
        assert_eq!(written, again);
        let other = Key {
            fixed: "other".into(),
            ..key.clone()
        };
        assert_eq!(lookup(&other), None);
        let changes: [(&Path, &str, &str); 6] = [
            (&root, "lakefile.lean", "package w2"),
            (&root, ".lake/lakefile.olean.trace", "trace2"),
            (&root, "lake-manifest.json", "{\"packages\": []}"),
            (&dep, ".git/HEAD", "4567def\n"),
            (&dep, "Dep/Basic.lean", "def x := 2 -- a local change"),
            (&dep, ".git/config", "[remote \"origin\"]"),
        ];
        for (dir, file, bytes) in changes {
            store(&key, &text);
            assert!(lookup(&key).is_some(), "{file}");
            std::fs::write(dir.join(file), bytes).unwrap();
            assert_eq!(lookup(&key), None, "{file}");
        }
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 031 FR26: a dependency's revision is read through its reference, loose or packed.
    #[test]
    fn a_checkouts_revision_is_read_through_its_reference() {
        let d = std::env::temp_dir().join(format!("slean-describe-head-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(d.join(".git/refs/heads")).unwrap();
        std::fs::write(d.join(".git/HEAD"), "ref: refs/heads/main\n").unwrap();
        std::fs::write(d.join(".git/packed-refs"), "# pack\n89ab refs/heads/main\n").unwrap();
        assert_eq!(git_head(&d).unwrap(), "refs/heads/main 89ab");
        std::fs::write(d.join(".git/refs/heads/main"), "cdef\n").unwrap();
        assert_eq!(git_head(&d).unwrap(), "refs/heads/main cdef");
        assert_eq!(git_head(&d.join("none")).unwrap(), "-");
        std::fs::remove_dir_all(&d).unwrap();
    }
}
