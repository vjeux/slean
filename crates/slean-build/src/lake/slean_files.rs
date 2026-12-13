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

/// Whether a build keeps modules as `.slean` files: `SLEAN_NATIVE_SLEAN` (its value, if set) is
/// `1`, and `.olean` files are not asked for (`SLEAN_OLEAN=1`, `--olean`).
pub fn wanted(value: Option<&str>, olean_only: bool) -> bool {
    value == Some("1") && !olean_only
}

/// [`wanted`] for this process's environment.
pub fn from_env() -> bool {
    wanted(
        std::env::var("SLEAN_NATIVE_SLEAN").ok().as_deref(),
        slean_db::native::olean_only(),
    )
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
/// `rehash` or the trace does not record them for `id`, else hashed from the parts' bytes.
pub fn part_hashes(
    held: &Held,
    name: &str,
    id: &[u8; 16],
    dirs: &[PathBuf],
    trace_file: &Path,
    rehash: bool,
) -> Result<HashMap<String, Hash>, String> {
    if !rehash && let Some(p) = recorded_part_hashes(trace_file, id) {
        return Ok(p);
    }
    let search = || dirs.to_vec();
    Ok(slean_db::native::module_files(held, name, &search)
        .map_err(|e| format!("{}: {e}", held.path().display()))?
        .iter()
        .map(|(s, b)| (s.to_string(), Hash::of_bytes(b)))
        .collect())
}

/// The hashes of a natively held module's parts as a trace file records them (its outputs
/// descriptor: `o`, `rs`, `r`, by suffix), when it records them for the module `id` (`s`; a
/// trace without `s`, as a CDN install writes it, is taken as it is: its inputs matched).
pub fn recorded_part_hashes(trace_file: &Path, id: &[u8; 16]) -> Option<HashMap<String, Hash>> {
    let tf = TraceFile::read(trace_file).ok()??.ok()?;
    let o = tf.outputs?;
    if let Some(s) = o.get("s")
        && s.as_str()? != format!("{}.slean", hex_id(id))
    {
        return None;
    }
    let mut out = HashMap::new();
    let mut add = |v: &serde_json::Value| -> Option<()> {
        let (h, ext) = v.as_str()?.split_once('.')?;
        out.insert(format!(".{ext}"), Hash::from_hex(h)?);
        Some(())
    };
    for v in o.get("o")?.as_array()? {
        add(v)?;
    }
    for k in ["rs", "r"] {
        if let Some(v) = o.get(k) {
            add(v)?;
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 038 FR2: native mode is `SLEAN_NATIVE_SLEAN=1` (opt-in for now), never with
    /// `SLEAN_OLEAN=1`.
    #[test]
    fn native_mode_is_opt_in_and_yields_to_olean() {
        assert!(wanted(Some("1"), false));
        assert!(!wanted(Some("1"), true));
        assert!(!wanted(None, false));
        assert!(!wanted(Some("0"), false));
    }

    /// spec 038 FR2: a natively held module's part hashes come from its trace's outputs descriptor
    /// when the trace names its content id (or names none, as a CDN install's does), and not when
    /// it names another.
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
        let p = recorded_part_hashes(&f, &id).expect("recorded");
        assert_eq!(p.len(), 5);
        assert_eq!(
            p[".olean.private"],
            Hash::from_hex("0000000000000003").unwrap()
        );
        assert_eq!(p[".ir"], Hash::from_hex("0000000000000005").unwrap());
        write(None);
        assert!(recorded_part_hashes(&f, &id).is_some());
        write(Some(&format!("{}.slean", hex_id(&[8u8; 16]))));
        assert!(recorded_part_hashes(&f, &id).is_none());
        let _ = std::fs::remove_dir_all(&dir);
    }
}
