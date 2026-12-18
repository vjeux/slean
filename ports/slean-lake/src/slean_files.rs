//! spec 017 FR45: modules held in `.slean` files, slean's native format, as Lake's builds see them
//! (slean-lake's, and the CDN's): whether a build keeps modules as `.slean` files and where a
//! module is held (as `lean` finds it, slean-db's `native`). Their parts' hashes, Lake's, are
//! slean-lake's (`build::native_slean`, spec 031 FR86).

pub use slean_db::native::Held;
use std::path::{Path, PathBuf};

/// Whether a build keeps modules as `.slean` files (spec 017 FR45, DEC-6: the default): unless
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
    if crate::plan::obs::is_file(sysroot.join("slean-build.json")) {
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
        match (crate::plan::obs::metadata(a), crate::plan::obs::metadata(b)) {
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

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR45: native mode needs a slean toolchain (`slean-build.json`, or this slean's own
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

    /// spec 017 FR45: native mode is the default (DEC-1), and `SLEAN_OLEAN=1` turns it off.
    #[test]
    fn native_mode_is_the_default_and_yields_to_olean() {
        assert!(wanted(false));
        assert!(!wanted(true));
    }
}
