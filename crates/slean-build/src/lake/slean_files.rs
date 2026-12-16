//! spec 038 FR2: modules held in `.slean` files, slean's native format, as Lake's builds see them
//! (slean-build's native build and slean-lake's port of Lake's own): whether a build keeps
//! modules as `.slean` files, where a module is held (as `lean` finds it, slean-db's `native`),
//! and its parts' hashes, which are the hashes of its `.olean` files' bytes, so that a native
//! build writes Lake's traces.

use super::hash::Hash;
use super::trace::TraceFile;
pub use slean_db::native::Held;
use std::collections::HashMap;
use std::path::{Path, PathBuf};

/// Whether a build keeps modules as `.slean` files (spec 038 FR2, DEC-1: the default): unless
/// `.olean` files are asked for (`SLEAN_OLEAN=1`, `--olean`).
pub fn wanted(olean_only: bool) -> bool {
    !olean_only
}

/// [`wanted`] for this process's environment.
pub fn from_env() -> bool {
    wanted(slean_db::native::olean_only())
}

/// Whether the toolchain at `sysroot` writes `.slean` files: a slean toolchain, which `cargo xtask
/// slean` and releases mark with `slean-build.json`, or one whose `lean` is this slean's own (the
/// file beside this binary: the oracle's composed toolchains). Lean's own `lean` would be asked for
/// an output it cannot write, as with `LEAN_SYSROOT` naming Lean's toolchain.
pub fn writes_slean(sysroot: &Path) -> bool {
    if sysroot.join("slean-build.json").is_file() {
        return true;
    }
    let lean_bin = if cfg!(windows) { "lean.exe" } else { "lean" };
    let own = std::env::current_exe()
        .ok()
        .and_then(|e| Some(e.parent()?.join(lean_bin)));
    own.is_some_and(|own| same_file(&own, &sysroot.join("bin").join(lean_bin)))
}

/// Whether two paths name the same file (its device and inode on Unix; canonical path on Windows).
fn same_file(a: &Path, b: &Path) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        match (std::fs::metadata(a), std::fs::metadata(b)) {
            (Ok(a), Ok(b)) => a.dev() == b.dev() && a.ino() == b.ino(),
            _ => false,
        }
    }
    #[cfg(not(unix))]
    {
        match (std::fs::canonicalize(a), std::fs::canonicalize(b)) {
            (Ok(a), Ok(b)) => a == b,
            _ => false,
        }
    }
}

/// Whether a build with the toolchain at `sysroot` keeps modules as `.slean` files: [`from_env`],
/// with a toolchain that [`writes_slean`].
pub fn from_env_for(sysroot: &Path) -> bool {
    from_env() && writes_slean(sysroot)
}

/// A content id in lowercase hexadecimal.
pub fn hex_id(id: &[u8; 16]) -> String {
    id.iter().map(|b| format!("{b:02x}")).collect()
}

/// Where the module `name` (dotted, unescaped) of the library directory `lib_dir` is held
/// natively: the directory's store, or its own `.slean` when its `.olean` does not exist (as
/// `lean` reads it), else the store of one of `dirs` holding it (a CDN install). `dirs` are the
/// search path's directories, where a delta store's base is found too.
pub fn held(lib_dir: &Path, name: &str, dirs: &[PathBuf]) -> Option<Held> {
    let search = || dirs.to_vec();
    slean_db::native::find(lib_dir, name, &search).or_else(|| {
        dirs.iter()
            .find_map(|d| slean_db::native::find_in_store(d, name, &search))
    })
}

/// The content id of the module `name` where it is held.
pub fn module_id(held: &Held, name: &str, dirs: &[PathBuf]) -> Result<[u8; 16], String> {
    let search = || dirs.to_vec();
    slean_db::native::module_id(held, name, &search)
        .ok_or_else(|| format!("{}: no module {name}", held.path().display()))
}

/// The hashes of the parts (by suffix: `.olean`, `.olean.server`, `.olean.private`, `.ir.sig`,
/// `.ir`) of the module `name` held at `held` with content id `id`: from its trace file unless
/// `rehash` or the trace does not record them for `id`; else from the store's table of them
/// (Lake's hashes of the parts' bytes, recorded when the store was written: what a rehash
/// computes); else, for a store written before the table, hashed from the decoded parts.
pub fn part_hashes(
    held: &Held,
    name: &str,
    id: impl FnOnce() -> Result<[u8; 16], String>,
    dirs: &[PathBuf],
    trace_file: &Path,
    rehash: bool,
) -> Result<HashMap<String, Hash>, String> {
    if !rehash && let Some(p) = recorded_part_hashes(trace_file, id, matches!(held, Held::Own(_)))?
    {
        return Ok(p);
    }
    if let Some(t) = slean_db::native::part_hashes(held, name) {
        return Ok(t
            .into_iter()
            .map(|(s, h)| (s.to_string(), Hash(h)))
            .collect());
    }
    // Decoding runs on a thread of its own, outside the build's workers: a decoder using rayon's
    // pool from a worker that is one of its threads may run another build job meanwhile, one that
    // waits for this one (a deadlock when the workers were rayon's: Lake's tests/lake/tests/trace,
    // a numeric trace).
    let search = || dirs.to_vec();
    let files = std::thread::scope(|s| {
        s.spawn(|| slean_db::native::module_files(held, name, &search))
            .join()
            .map_err(|_| "decoding panicked".to_string())
    })?
    .map_err(|e| format!("{}: {e}", held.path().display()))?;
    Ok(files
        .iter()
        .map(|(s, b)| (s.to_string(), Hash::of_bytes(b)))
        .collect())
}

/// The hashes of a natively held module's parts as a trace file records them (its outputs
/// descriptor: `o`, `rs`, `r`, by suffix), when it records them for the module `id` (`s`). A trace
/// without `s` is taken as it is only for a module a package's store holds (`own` false: a CDN
/// install writes the store and the traces together); a module's own `.slean` is written by a
/// build, and right after one the trace on disk is the previous build's (Lake writes the new trace
/// after computing the new artifacts), whose hashes are the old file's (Lake's
/// tests/lake/tests/rebuild: the importer was replayed with its import's old hash).
pub fn recorded_part_hashes(
    trace_file: &Path,
    id: impl FnOnce() -> Result<[u8; 16], String>,
    own: bool,
) -> Result<Option<HashMap<String, Hash>>, String> {
    let Ok(text) = std::fs::read_to_string(trace_file) else {
        return Ok(None);
    };
    // spec 031 FR85 step 2.1: a trace with no `"s"` anywhere records no content id, and for a
    // module's own `.slean` it is not taken: neither its JSON nor the module's content id is read
    // (every trace Lake writes for a module's own `.slean` is one).
    if own && !text.contains("\"s\"") {
        return Ok(None);
    }
    let Ok(tf) = TraceFile::parse(&text) else {
        return Ok(None);
    };
    let Some(o) = tf.outputs else {
        return Ok(None);
    };
    match o.get("s") {
        Some(s) => {
            let Some(s) = s.as_str() else {
                return Ok(None);
            };
            if s != format!("{}.slean", hex_id(&id()?)) {
                return Ok(None);
            }
        }
        None if own => return Ok(None),
        None => {}
    }
    let mut out = HashMap::new();
    let mut add = |v: &serde_json::Value| -> Option<()> {
        let (h, ext) = v.as_str()?.split_once('.')?;
        out.insert(format!(".{ext}"), Hash::from_hex(h)?);
        Some(())
    };
    let recorded = (|| {
        for v in o.get("o")?.as_array()? {
            add(v)?;
        }
        for k in ["rs", "r"] {
            if let Some(v) = o.get(k) {
                add(v)?;
            }
        }
        Some(())
    })();
    Ok(recorded.map(|()| out))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 038 FR2: native mode needs a slean toolchain (`slean-build.json`, or this slean's own
    /// `lean`): with Lean's, as `LEAN_SYSROOT` may name it, modules are `.olean` files.
    #[test]
    fn native_mode_needs_a_slean_toolchain() {
        let d = std::env::temp_dir().join(format!("slean-native-tc-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(d.join("bin")).unwrap();
        std::fs::write(d.join("bin").join("lean"), "").unwrap();
        assert!(!writes_slean(&d));
        std::fs::write(d.join("slean-build.json"), "{}").unwrap();
        assert!(writes_slean(&d));
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 038 FR2: native mode is the default (DEC-1), and `SLEAN_OLEAN=1` turns it off.
    #[test]
    fn native_mode_is_the_default_and_yields_to_olean() {
        assert!(wanted(false));
        assert!(!wanted(true));
    }

    /// spec 038 FR2: a natively held module's part hashes come from its trace's outputs descriptor
    /// when the trace names its content id (or names none, as a CDN install's does, for a module a
    /// store holds), and not when it names another, nor when it names none for a module's own
    /// `.slean` (after a build, the trace on disk is the previous build's).
    #[test]
    fn part_hashes_are_read_from_traces_naming_the_module() {
        let dir = std::env::temp_dir().join(format!("slean-parts-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let f = dir.join("M.trace");
        let id = [7u8; 16];
        let write = |s: Option<&str>| {
            let mut o = serde_json::json!({
                "m": true,
                "o": ["0000000000000001.olean", "0000000000000002.olean.server", "0000000000000003.olean.private"],
                "rs": "0000000000000004.ir.sig",
                "r": "0000000000000005.ir",
                "i": "0000000000000006.ilean",
            });
            if let Some(s) = s {
                o["s"] = serde_json::Value::String(s.into());
            }
            let t = serde_json::json!({"depHash": "0000000000000009", "inputs": [], "outputs": o, "log": [], "synthetic": false});
            std::fs::write(&f, t.to_string()).unwrap();
        };
        write(Some(&format!("{}.slean", hex_id(&id))));
        let p = recorded_part_hashes(&f, || Ok(id), true)
            .unwrap()
            .expect("recorded");
        assert_eq!(p.len(), 5);
        assert_eq!(
            p[".olean.private"],
            Hash::from_hex("0000000000000003").unwrap()
        );
        assert_eq!(p[".ir"], Hash::from_hex("0000000000000005").unwrap());
        // A trace without the content id: a CDN install's, taken for a module a store holds, not
        // for a module's own `.slean` (Lake's tests/lake/tests/rebuild: the previous build's trace).
        write(None);
        assert!(
            recorded_part_hashes(&f, || Ok(id), false)
                .unwrap()
                .is_some()
        );
        assert!(recorded_part_hashes(&f, || Ok(id), true).unwrap().is_none());
        // spec 031 FR85 step 2.1: a module's own `.slean` with such a trace: its content id is not
        // read.
        assert!(
            recorded_part_hashes(&f, || Err("not to be read".into()), true)
                .unwrap()
                .is_none()
        );
        write(Some(&format!("{}.slean", hex_id(&[8u8; 16]))));
        assert!(recorded_part_hashes(&f, || Ok(id), true).unwrap().is_none());
        assert!(
            recorded_part_hashes(&f, || Ok(id), false)
                .unwrap()
                .is_none()
        );
        let _ = std::fs::remove_dir_all(&dir);
    }
}
