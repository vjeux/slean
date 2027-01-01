//! spec 035 FR10: Lake's library, which Lake itself names as a plugin, is slean's program by another name. `lean` loads nothing then, and a file goes on from its snapshot. On slean's toolchain.

use std::path::{Path, PathBuf};

/// A directory of the test's own, gone when it drops.
struct Dir(PathBuf);

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Lake's library in the directory `dir`, by the name that it has there.
fn lakes(dir: &Path) -> PathBuf {
    dir.join(format!("libLake_shared{}", std::env::consts::DLL_SUFFIX))
}

/// spec 035 FR10, spec 015 FR77: also where the library is another toolchain's of slean's, whose `lake` started this `lean`.
#[test]
fn a_file_with_lake_s_library_goes_on_from_its_snapshot() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-lake-as-a-plugin-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let dir = Dir(dir);
    // (on Windows a DLL of its own; elsewhere a link to the one library, which lies beside it)
    let its = toolchain.join(if cfg!(windows) { "bin" } else { "lib/lean" });
    let another = dir.0.join("another");
    std::fs::create_dir_all(&another).unwrap();
    let one = std::fs::canonicalize(lakes(&its)).unwrap();
    let copy = another.join(one.file_name().unwrap());
    std::fs::copy(&one, &copy).unwrap();
    #[cfg(unix)]
    std::os::unix::fs::symlink(copy.file_name().unwrap(), lakes(&another)).unwrap();

    let file = "import Lake\n#eval (default : Lake.LeanLibConfig `a).precompileModules\n";
    std::fs::write(dir.0.join("A.lean"), file).unwrap();
    for (whose, library) in [("this one's", lakes(&its)), ("another's", lakes(&another))] {
        let library = serde_json::to_string(&library).unwrap();
        let setup = format!(
            r#"{{"name": "A", "isModule": false, "importArts": {{}}, "dynlibs": [], "plugins": [{library}], "options": {{}}}}"#
        );
        std::fs::write(dir.0.join("setup.json"), setup).unwrap();
        for (how, says) in [("save", "saved"), ("load", "the text is the snapshot's")] {
            let ran = slean_test_env::slean_tool(&toolchain, "lean")
                .args([&format!("--incr-{how}=F"), "--setup=setup.json", "A.lean"])
                .current_dir(&dir.0)
                .env("SLEAN_LOG", "incr")
                .output()
                .unwrap();
            let (out, err) = (ran.stdout, ran.stderr);
            let (out, err) = (
                String::from_utf8(out).unwrap(),
                String::from_utf8(err).unwrap(),
            );
            assert!(ran.status.success(), "{whose}, {how}: {out}{err}");
            assert_eq!(out.trim_end(), "false", "{whose}, {how}: {err}");
            assert!(err.contains(says), "{whose}, {how}: {err}");
        }
    }
}
