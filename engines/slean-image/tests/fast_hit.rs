//! spec 011 FR26: an import image's hit without the import's walk, through the manifest its save
//! (or a hit after the walk) wrote under the import's pre-key; a changed region file or a root package
//! found in another search-path entry falls back to the walk. Run through the gated toolchain's
//! `lean` when it is built.

use std::path::{Path, PathBuf};
use std::process::Command;

fn toolchain_lean() -> Option<PathBuf> {
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/slean-toolchain/bin/lean");
    p.is_file().then_some(p)
}

/// Runs `lean args` in `dir` with the search path `search` (after the toolchain's library), the
/// image events logged to `log`: whether it succeeded and what it printed.
fn run(lean: &Path, dir: &Path, search: &[PathBuf], args: &[&str], log: &Path) -> (bool, String) {
    let lib = lean.parent().unwrap().join("../lib/lean");
    let path = std::env::join_paths(std::iter::once(lib).chain(search.iter().cloned())).unwrap();
    let out = Command::new(lean)
        .args(args)
        .current_dir(dir)
        .env("LEAN_PATH", path)
        .env("XDG_CACHE_HOME", dir.join("cache"))
        .env("SLEAN_IMAGES", "always")
        .env("SLEAN_DEBUG", "image-sync")
        .env("SLEAN_LOG", format!("image={}", log.display()))
        .output()
        .unwrap();
    (
        out.status.success(),
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr),
    )
}

/// Writes the module `Pkg` (its value `a`) and compiles it to `out/Pkg.olean`.
fn compile_pkg(lean: &Path, dir: &Path, a: u32, out: &Path) {
    let src = dir.join("src");
    std::fs::create_dir_all(&src).unwrap();
    std::fs::create_dir_all(out).unwrap();
    std::fs::write(src.join("Pkg.lean"), format!("def Pkg.a : Nat := {a}\n")).unwrap();
    let olean = out.join("Pkg.olean");
    let (ok, o) = run(
        lean,
        &src,
        &[],
        &["Pkg.lean", "-o", olean.to_str().unwrap()],
        &dir.join("compile.log"),
    );
    assert!(ok, "Pkg.lean: {o}");
}

/// spec 011 FR26: a file importing `Pkg` prints the same on every run; once an image and its
/// manifest are written, a run hits without the walk; after `Pkg.olean` changes, or once an earlier
/// search-path entry holds a `Pkg.olean` of its own, a run walks again and prints the new value.
#[test]
fn an_image_hit_skips_the_walk_until_a_file_or_a_root_changes() {
    let Some(lean) = toolchain_lean() else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-image-fast-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    // The image directory exists first: with `SLEAN_IMAGES=always` nothing else makes it.
    std::fs::create_dir_all(dir.join("cache").join("slean").join("images")).unwrap();
    let (early, lib) = (dir.join("early"), dir.join("lib"));
    std::fs::create_dir_all(&early).unwrap();
    let search = [early.clone(), lib.clone()];
    compile_pkg(&lean, &dir, 41, &lib);
    std::fs::write(
        dir.join("Use.lean"),
        "import Pkg\n#eval IO.println s!\"a {Pkg.a + 1}\"\n",
    )
    .unwrap();
    let mut n = 0;
    let mut use_once = |expected: &str| -> String {
        n += 1;
        let log = dir.join(format!("image-{n}.log"));
        let (ok, out) = run(&lean, &dir, &search, &["Use.lean"], &log);
        assert!(ok, "run {n}: {out}");
        assert_eq!(out, expected, "run {n}");
        std::fs::read_to_string(&log).unwrap_or_default()
    };
    // a miss saves the image (and its manifest), or a later hit after the walk writes the manifest
    let mut fast = false;
    for _ in 0..4 {
        if use_once("a 42\n").contains("fast-hit") {
            fast = true;
            break;
        }
    }
    assert!(fast, "no hit without the walk in four runs");
    assert!(
        use_once("a 42\n").contains("fast-hit"),
        "the next run walked"
    );
    // an earlier search-path entry now holds the root package: found there, by the walk
    compile_pkg(&lean, &dir, 60, &early);
    let log = use_once("a 61\n");
    assert!(
        !log.contains("fast-hit"),
        "a hit without the walk past a moved root: {log}"
    );
    std::fs::remove_file(early.join("Pkg.olean")).unwrap();
    use_once("a 42\n");
    // the region file changed: its identity no longer the record's
    std::thread::sleep(std::time::Duration::from_millis(20));
    compile_pkg(&lean, &dir, 50, &lib);
    let log = use_once("a 51\n");
    assert!(
        !log.contains("fast-hit"),
        "a hit without the walk past a changed file: {log}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}
