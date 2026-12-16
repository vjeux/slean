//! spec 038 FR2: Lake's own module build in native mode (the default: not `SLEAN_OLEAN=1`), as
//! slean-build's native build (its `slean_files`): a module is built as its
//! own `.slean` and found where `lean` finds it (its library directory's store or its own
//! `.slean`, or a store of another of the workspace's library directories, as a CDN install
//! places it); its artifacts are that file, hashed as its parts (the `.olean` files' bytes), so
//! that the traces are Lake's and importers' `--setup` names the file in Lake's shape.

use crate::config::module as md;
use lean_obj::{LString, Obj};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use slean_build::lake::slean_files::{self, Held};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

/// Whether this process builds natively.
pub fn enabled() -> bool {
    static E: OnceLock<bool> = OnceLock::new();
    // With a slean toolchain only: Lean's own `lean` cannot write `.slean` files.
    *E.get_or_init(|| toolchain_root().is_some_and(|r| slean_files::from_env_for(&r)))
}

fn path(f: &FilePath) -> PathBuf {
    PathBuf::from(f.to_string().as_str())
}

/// The toolchain's root: `LEAN_SYSROOT`, else the toolchain this binary is in (asked once: spec
/// 031 FR85 step 2.1, `held` asks for every module three times a build).
fn toolchain_root() -> Option<PathBuf> {
    static ROOT: OnceLock<Option<PathBuf>> = OnceLock::new();
    ROOT.get_or_init(|| match std::env::var_os("LEAN_SYSROOT") {
        Some(r) => Some(PathBuf::from(r)),
        None => Some(
            std::env::current_exe()
                .ok()?
                .parent()?
                .parent()?
                .to_path_buf(),
        ),
    })
    .clone()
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
    static DIRS: std::sync::Mutex<Option<std::collections::HashMap<PathBuf, Vec<PathBuf>>>> =
        std::sync::Mutex::new(None);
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
            if let Ok(rd) = std::fs::read_dir(root.join(".lake").join("packages")) {
                let mut pkgs: Vec<PathBuf> = rd.flatten().map(|e| build(&e.path())).collect();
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
    let rel = olean.strip_prefix(lib).ok()?.with_extension("");
    Some(
        rel.components()
            .map(|c| c.as_os_str().to_string_lossy().into_owned())
            .collect::<Vec<_>>()
            .join("."),
    )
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

/// The hashes of module `m`'s parts by suffix, held at `held` (its content id's, from its trace
/// file when it records them), as Lake's `u64` hashes.
pub fn part_hashes(
    m: &Obj,
    held: &Held,
    name: &str,
    dirs: &[PathBuf],
) -> Result<std::collections::HashMap<String, u64>, String> {
    let trace = path(&md::trace_file(m.clone()));
    // (The module's content id is read only for a trace that records one: spec 031 FR85 step 2.1.)
    let id = || slean_files::module_id(held, name, dirs);
    Ok(
        slean_files::part_hashes(held, name, id, dirs, &trace, false)?
            .into_iter()
            .map(|(k, v)| (k, v.0))
            .collect(),
    )
}

/// spec 038 FR2: module `m`'s own `.slean`, when it is held in its own file (not in a store,
/// which a CDN install or a region archive fills).
pub fn own_file(m: &Obj) -> Option<PathBuf> {
    match held(m)?.0 {
        Held::Own(p) => Some(p),
        Held::Store(_) => None,
    }
}

/// spec 038 FR2: the artifact cache's copy of a module held in its own `.slean`, in the cache's
/// artifact directory `dir`, named by its `.olean` part's hash (`<hash>.slean`), where stock Lake
/// saves the `.olean` file as `<hash>.olean`.
pub fn cached_file(dir: &Path, olean_hash: u64) -> PathBuf {
    dir.join(format!("{olean_hash:016x}.slean"))
}

/// `held`'s path as Lean's `FilePath`.
pub fn held_file(held: &Held) -> FilePath {
    FilePath::mk(LString::new(held.path().to_string_lossy().as_ref()))
}

#[cfg(test)]
mod tests {
    /// spec 031 FR60: a native module's `.slean` is cached under its `.olean` part's hash, in the
    /// cache's artifact directory, where stock Lake caches the `.olean` as `<hash>.olean`.
    #[test]
    fn cached_slean_files_are_named_by_the_olean_part_hash() {
        let dir = std::path::Path::new("/c/artifacts");
        assert_eq!(
            super::cached_file(dir, 0x0546_9c2b_3dd9_b5fc),
            dir.join("05469c2b3dd9b5fc.slean")
        );
        assert_eq!(super::cached_file(dir, 1), dir.join("0000000000000001.slean"));
    }
}
