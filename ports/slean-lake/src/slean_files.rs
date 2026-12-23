//! spec 017 FR45: modules held in `.slean` files, slean's packs, as Lake's builds see them
//! (slean-lake's, and the CDN's): whether a build keeps modules as `.slean` files and where a
//! module is held (as `lean` finds it, slean-pack's `held`). Their parts' hashes, Lake's, are
//! slean-lake's (`build::native_slean`, spec 031 FR86).

pub use slean_pack::held::{Held, hide};
use std::path::{Path, PathBuf};

/// Whether a build keeps modules as `.slean` files (spec 017 FR45, DEC-6: the default): unless
/// `.olean` files are asked for (`SLEAN_PACK=0`, `--olean`).
pub fn wanted(olean_only: bool) -> bool {
    !olean_only
}

/// [`wanted`] for this process's environment.
pub fn from_env() -> bool {
    wanted(slean_base::olean_only())
}

/// Whether the `lean` of the toolchain at `sysroot` is this slean's own, the file beside this program.
/// Another one (`LAKE_OVERRIDE_LEAN`), stock Lean's or another slean's, is asked for `.olean` files, and
/// what it writes is of its own release: its modules are Lake's to judge, as in stock Lake.
pub fn is_own(sysroot: &Path) -> bool {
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
/// with this slean's own ([`is_own`]).
pub fn from_env_for(sysroot: &Path) -> bool {
    from_env() && is_own(sysroot)
}

/// Where the module `name` (dotted, unescaped) of the library directory `lib_dir` is held
/// natively, as `lean` reads it (`slean_pack::held::own_by`'s order), a package pack one of the
/// directory's, else of `dirs`' (a CDN install), the search path's directories.
pub fn held(lib_dir: &Path, name: &str, dirs: &[PathBuf]) -> Option<Held> {
    slean_pack::held::find_among(lib_dir, name, dirs)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR45, spec 031 FR130: native mode needs this slean's own `lean`, which is the one beside this
    /// program by whatever path: another toolchain's modules are `.olean` files, another slean's too.
    #[test]
    fn native_mode_needs_the_lean_beside_this_program() {
        let own = std::env::current_exe().unwrap();
        let own = own
            .parent()
            .unwrap()
            .join(if cfg!(windows) { "lean.exe" } else { "lean" });
        let d = std::env::temp_dir().join(format!("slean-native-tc-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(d.join("bin")).unwrap();
        std::fs::write(&own, "").unwrap();
        std::fs::write(d.join("bin").join("lean"), "").unwrap();
        std::fs::write(d.join("slean-build.json"), "{}").unwrap();
        assert!(!is_own(&d));
        #[cfg(unix)]
        {
            std::fs::remove_file(d.join("bin").join("lean")).unwrap();
            std::os::unix::fs::symlink(&own, d.join("bin").join("lean")).unwrap();
            assert!(is_own(&d));
        }
        let _ = std::fs::remove_file(&own);
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 017 FR45: native mode is the default (DEC-1), and `SLEAN_PACK=0` turns it off.
    #[test]
    fn native_mode_is_the_default_and_yields_to_olean() {
        assert!(wanted(false));
        assert!(!wanted(true));
    }
}
