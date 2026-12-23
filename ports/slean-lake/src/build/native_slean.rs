//! spec 017 FR45: Lake's own module build in native mode (the default: not `SLEAN_PACK=0`), on
//! [`crate::slean_files`]: a module is built as its
//! own `.slean` and found where `lean` finds it (its library directory's store or its own
//! `.slean`, or a store of another of the workspace's library directories, as a CDN install
//! places it); its artifacts are that file, hashed as its parts (the `.olean` files' bytes), so
//! that the traces are Lake's and importers' `--setup` names the file in Lake's shape.

use crate::build::module_hash::{ModuleHash, PartHash};
use crate::config::module as md;
use crate::slean_files::{self, Held};
use lean_obj::{LString, Obj};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use slean_base::sync::OnceLock;
use std::collections::HashMap;
use std::path::{Path, PathBuf};

/// Whether this process builds natively.
pub fn enabled() -> bool {
    static E: OnceLock<bool> = OnceLock::new();
    // With this slean's `lean` only: stock Lean's cannot write `.slean` files.
    *E.get_or_init(|| toolchain_root().is_some_and(|r| slean_files::from_env_for(&r)))
}

fn path(f: &FilePath) -> PathBuf {
    PathBuf::from(f.to_string().as_str())
}

/// The toolchain whose `lean` builds the modules (asked once: spec 031 FR85 step 2.1, `held` asks for
/// every module three times a build).
fn toolchain_root() -> Option<PathBuf> {
    static ROOT: OnceLock<Option<PathBuf>> = OnceLock::new();
    ROOT.get_or_init(|| crate::config::install_path::lean_root(None))
        .clone()
}

/// Whether the modules this process builds are this slean's (spec 017 FR73): the `lean` it builds with is
/// its own ([`slean_files::is_own`]), whether that writes packs or, under `SLEAN_PACK=0`, `.olean` files.
pub fn own_lean() -> bool {
    static E: OnceLock<bool> = OnceLock::new();
    *E.get_or_init(|| toolchain_root().is_some_and(|r| slean_files::is_own(&r)))
}

/// The toolchain's library directory (where its core store, a delta's base, is).
fn toolchain_lib_dir() -> Option<PathBuf> {
    Some(toolchain_root()?.join("lib").join("lean"))
}

/// The search path's directories, as the workspace's layout gives them: the library directory
/// `lib` (`<package>/.lake/build/lib/lean`), the workspace root's and each of its packages', and
/// the toolchain's. Listed once per library directory and process (spec 031 FR85 step 2.1: a
/// build's packages do not change while it runs, and `held` asks for every module three times).
fn search_dirs(lib: &Path) -> Vec<PathBuf> {
    static DIRS: slean_base::sync::Mutex<Option<std::collections::HashMap<PathBuf, Vec<PathBuf>>>> =
        slean_base::sync::Mutex::new(None);
    let mut g = DIRS.lock().unwrap_or_else(|e| e.into_inner());
    g.get_or_insert_with(Default::default)
        .entry(lib.to_path_buf())
        .or_insert_with(|| list_search_dirs(lib))
        .clone()
}

fn list_search_dirs(lib: &Path) -> Vec<PathBuf> {
    let mut dirs = vec![lib.to_path_buf()];
    if let Some(pkg) = lib.ancestors().nth(4) {
        let in_packages = pkg
            .parent()
            .is_some_and(|p| p.ends_with(Path::new(".lake").join("packages")));
        let root = if in_packages {
            pkg.ancestors().nth(3)
        } else {
            Some(pkg)
        };
        if let Some(root) = root {
            let build = |p: &Path| p.join(".lake").join("build").join("lib").join("lean");
            dirs.push(build(root));
            let packages = root.join(".lake").join("packages");
            // spec 031 FR106: observed (a plan holds the listing).
            if let Ok(names) = slean_base::observe::read_dir_names(&packages) {
                let mut pkgs: Vec<PathBuf> =
                    names.iter().map(|n| build(&packages.join(n))).collect();
                pkgs.sort();
                dirs.extend(pkgs);
            }
        }
    }
    dirs.extend(toolchain_lib_dir());
    dirs.dedup();
    dirs
}

/// The module's dotted name, from its `.olean` path under its library directory.
fn dotted(lib: &Path, olean: &Path) -> Option<String> {
    // (spec 017 FR45: its path's components, `Fc/Arxiv/2607.27197` the key
    // `Fc.Arxiv.«2607.27197»`, never split at the `.` of a component)
    slean_base::modname::of_path(&olean.strip_prefix(lib).ok()?.with_extension(""))
}

/// Where module `m` is held natively, in native mode: the place, its dotted name and the search
/// path's directories.
pub fn held(m: &Obj) -> Option<(Held, String, Vec<PathBuf>)> {
    if !enabled() {
        return None;
    }
    let lib = path(&crate::config::package::lean_lib_dir(md::module_pkg(m)));
    let olean = path(&md::olean_file(m.clone()));
    let name = dotted(&lib, &olean)?;
    let dirs = search_dirs(&lib);
    let h = slean_files::held(&lib, &name, &dirs)?;
    Some((h, name, dirs))
}

/// spec 017 DEC-12: module `m`, whose outputs were removed, out of the package pack holding it, if one
/// does (`slean_pack::held::hide`).
pub fn hide(m: &Obj) -> std::io::Result<()> {
    let lib = path(&crate::config::package::lean_lib_dir(md::module_pkg(m)));
    let hidden = match dotted(&lib, &path(&md::olean_file(m.clone()))) {
        Some(name) => slean_files::hide(&lib, &name),
        None => Ok(()),
    };
    let mut into = BUILT_INTO.lock().unwrap_or_else(|e| e.into_inner());
    into.insert(lib);
    hidden
}

/// The packages' directories of modules that this process builds modules into ([`ended_well`]).
static BUILT_INTO: slean_base::sync::Mutex<std::collections::BTreeSet<PathBuf>> =
    slean_base::sync::Mutex::new(std::collections::BTreeSet::new());

/// spec 017 FR73: the build ended well, so what another slean made of whole packages goes where this one built modules. (Not
/// before: whoever stops the first build after an upgrade and goes back finds what was there.)
pub(super) fn ended_well() {
    let into = std::mem::take(&mut *BUILT_INTO.lock().unwrap_or_else(|e| e.into_inner()));
    for dir in into {
        slean_pack::held::remove_others(&dir);
    }
}

/// The `.slean` path `lean -o` writes module `m` to in native mode, in place of its `.olean`.
pub fn output_file(olean: &FilePath) -> FilePath {
    FilePath::mk(LString::new(
        path(olean)
            .with_extension("slean")
            .to_string_lossy()
            .as_ref(),
    ))
}

/// The files of a module built as `.olean` files, which a native build removes before writing the
/// module's `.slean` (`lean` reads a module's own `.slean` only when its `.olean` does not exist).
pub fn olean_files(olean: &FilePath) -> Vec<PathBuf> {
    let o = path(olean);
    ["olean", "olean.server", "olean.private", "ir.sig", "ir"]
        .iter()
        .flat_map(|ext| {
            let f = o.with_extension(ext);
            let h = o.with_extension(format!("{ext}.hash"));
            [f, h]
        })
        .collect()
}

/// The hashes of module `m`'s parts by suffix (`.olean`, `.olean.server`, `.olean.private`,
/// `.ir.sig`, `.ir`), held at `held`, as Lake's `u64` hashes: from its trace file when the trace
/// records them for the module's content id ([`recorded_part_hashes`]); else from the store's
/// table of them (Lake's hashes of the parts' bytes, recorded when the store was written: what a
/// rehash computes); else, for a store written before the table, hashed from the decoded parts.
pub fn part_hashes(m: &Obj, held: &Held, name: &str) -> Result<HashMap<String, PartHash>, String> {
    let trace = path(&md::trace_file(m.clone()));
    // (The module's content id is read only for a trace that records one: spec 031 FR85 step 2.1.)
    let id = || module_id(held, name);
    if let Some(p) = recorded_part_hashes(&trace, id, matches!(held, Held::Own(_)))? {
        return Ok(p);
    }
    if let Some(t) = slean_pack::held::part_hashes(held) {
        return Ok(t
            .into_iter()
            .map(|(s, h)| (s.to_string(), PartHash::new(h)))
            .collect());
    }
    // Decoding runs on a thread of its own, outside the build's workers: a decoder using rayon's
    // pool from a worker that is one of its threads may run another build job meanwhile, one that
    // waits for this one (a deadlock when the workers were rayon's: Lake's tests/lake/tests/trace,
    // a numeric trace).
    let files = slean_base::sync::scope(|s| {
        s.spawn(|| slean_pack::held::module_files(held, name))
            .join()
            .map_err(|_| "decoding panicked".to_string())
    })??;
    Ok(files
        .iter()
        .map(|(s, b)| {
            (
                s.to_string(),
                PartHash::new(crate::build::trace::of_bytes(b)),
            )
        })
        .collect())
}

/// A content id in lowercase hexadecimal.
fn hex_id(id: &[u8; 16]) -> String {
    id.iter().map(|b| format!("{b:02x}")).collect()
}

/// The content id of the module `name` where it is held.
fn module_id(held: &Held, name: &str) -> Result<[u8; 16], String> {
    slean_pack::held::module_id(held)
        .ok_or_else(|| format!("{}: no module {name}", held.path().display()))
}

/// The hashes of a natively held module's parts as a trace file records them (its outputs
/// descriptor: `o`, `rs`, `r`, by suffix), when it records them for the module `id` (`s`). A trace
/// without `s` is taken as it is only for a module a package's store holds (`own` false: a CDN
/// install writes the store and the traces together); a module's own `.slean` is written by a
/// build, and right after one the trace on disk is the previous build's (Lake writes the new trace
/// after computing the new artifacts), whose hashes are the old file's (Lake's
/// tests/lake/tests/rebuild: the importer was replayed with its import's old hash).
fn recorded_part_hashes(
    trace_file: &Path,
    id: impl FnOnce() -> Result<[u8; 16], String>,
    own: bool,
) -> Result<Option<HashMap<String, PartHash>>, String> {
    // spec 031 FR117: a module whose pack holds its records (spec 017 FR60) reads them there.
    let text = match slean_pack::lake_traces::get(trace_file) {
        Some(r) => String::from_utf8_lossy(&r.data).into_owned(),
        None => match slean_base::observe::read_to_string(trace_file) {
            Ok(text) => text,
            Err(_) => return Ok(None),
        },
    };
    // spec 031 FR85 step 2.1: a trace with no `"s"` anywhere records no content id, and for a
    // module's own `.slean` it is not taken: neither its JSON nor the module's content id is read
    // (every trace Lake writes for a module's own `.slean` is one).
    if own && !text.contains("\"s\"") {
        return Ok(None);
    }
    // `BuildMetadata.fromJson?`'s outputs: only an object (the current schema) records them.
    let Ok(serde_json::Value::Object(trace)) = serde_json::from_str::<serde_json::Value>(&text)
    else {
        return Ok(None);
    };
    let Some(o) = trace.get("outputs").filter(|o| !o.is_null()) else {
        return Ok(None);
    };
    match o.get("s") {
        Some(s) if own => {
            let Some(s) = s.as_str() else {
                return Ok(None);
            };
            if s != format!("{}.slean", hex_id(&id()?)) {
                return Ok(None);
            }
        }
        // (a module of the CDN's pack, whose trace is that of the module's own pack it was published
        // from: its content id isn't this one's)
        Some(_) => return Ok(None),
        None if own => return Ok(None),
        None => {}
    }
    let recorded = (|| {
        let others = ["rs", "r"].iter().filter_map(|k| o.get(*k));
        o.get("o")?
            .as_array()?
            .iter()
            .chain(others)
            .map(|v| PartHash::of_record(v).map(|(h, ext)| (format!(".{ext}"), h)))
            .collect()
    })();
    Ok(recorded)
}

/// spec 017 FR45: module `m`'s own `.slean`, when it is held in its own file (not in a store,
/// which a CDN install fills).
pub fn own_file(m: &Obj) -> Option<PathBuf> {
    match held(m)?.0 {
        Held::Own(p) => Some(p),
        Held::Package(_) => None,
    }
}

/// spec 031 FR60 (DIFFERENCES.md: Lake's artifact cache holds `.slean` files): the artifact cache's
/// copy, in its artifact directory `dir`, of a module held in its own `.slean`: named by the hash of
/// the whole module, so that each version of it has a file of its own, and by the slean build that
/// wrote it (spec 031 FR128), whose pack another build may not read.
pub fn cached_file(dir: &Path, module: &ModuleHash) -> PathBuf {
    dir.join(format!("{module}.{}.slean", slean_ir::jit::aot::build_id()))
}

/// `held`'s path as Lean's `FilePath`.
pub fn held_file(held: &Held) -> FilePath {
    FilePath::mk(LString::new(held.path().to_string_lossy().as_ref()))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR60: two versions of a module with one public part and other private parts are two
    /// files of the artifact cache: named by the `.olean` part alone, the second was never saved and
    /// the first was restored in its place.
    #[test]
    fn cached_slean_files_are_named_by_all_their_parts() {
        let dir = Path::new("/c/artifacts");
        let version = |private: u64| {
            let outputs = serde_json::json!({
                "m": true,
                "o": [
                    "3e6e28f822f4d526.olean",
                    "0d41fd905f605c9f.olean.server",
                    format!("{private:016x}.olean.private"),
                ],
                "rs": "a3ffc5d8d85b838c.ir.sig",
                "r": "fca1cdad70b82118.ir",
                "i": "78d3bc6922cd13a4.ilean",
            });
            cached_file(dir, &ModuleHash::of_outputs(&outputs).unwrap())
        };
        assert_eq!(
            version(0x8b05),
            dir.join(format!(
                "3e6e28f822f4d526-0d41fd905f605c9f-0000000000008b05-a3ffc5d8d85b838c-\
                 fca1cdad70b82118-78d3bc6922cd13a4.{}.slean",
                slean_ir::jit::aot::build_id()
            ))
        );
        assert_ne!(version(0x8b05), version(0x8b06));
    }

    /// spec 017 FR45: a natively held module's part hashes come from its trace's outputs descriptor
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
        assert_eq!(p[".olean.private"].lake(), 3);
        assert_eq!(p[".ir"].lake(), 5);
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
        // A module of a package's pack has no content id of its own, and is not asked for one.
        assert!(
            recorded_part_hashes(&f, || Err("no module id in package pack".into()), false)
                .unwrap()
                .is_none()
        );
        let _ = std::fs::remove_dir_all(&dir);
    }
}
