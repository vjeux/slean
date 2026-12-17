//! spec 011 FR27: an import key names each region file read in place by the digest of its bytes: a
//! fresh copy of a tree (other paths, inodes and change times) hits the image its original saved,
//! and a region file rewritten in place with its size and modification time kept (only its change
//! time moving) is another key, the old image never hit. Run through the gated toolchain's `lean`
//! when it is built.

use std::path::{Path, PathBuf};
use std::process::Command;

fn toolchain_lean() -> Option<PathBuf> {
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/slean-toolchain/bin/lean");
    p.is_file().then_some(p)
}

/// Runs `lean args` in `dir` with the search path `search` (after the toolchain's library), the
/// image cache in `cache`, the image events logged to `log`: whether it succeeded and what it
/// printed.
fn run(
    lean: &Path,
    dir: &Path,
    cache: &Path,
    search: &[PathBuf],
    args: &[&str],
    log: &Path,
) -> (bool, String) {
    let lib = lean.parent().unwrap().join("../lib/lean");
    let path = std::env::join_paths(std::iter::once(lib).chain(search.iter().cloned())).unwrap();
    let out = Command::new(lean)
        .args(args)
        .current_dir(dir)
        .env("LEAN_PATH", path)
        .env("XDG_CACHE_HOME", cache)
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

/// The `.olean` of the module `Pkg` (its value `a`), compiled in `work`.
fn pkg_olean(lean: &Path, work: &Path, cache: &Path, a: u32) -> Vec<u8> {
    let src = work.join(format!("src-{a}"));
    std::fs::create_dir_all(&src).unwrap();
    std::fs::write(src.join("Pkg.lean"), format!("def Pkg.a : Nat := {a}\n")).unwrap();
    let olean = src.join("Pkg.olean");
    let (ok, o) = run(
        lean,
        &src,
        cache,
        &[],
        &["Pkg.lean", "-o", olean.to_str().unwrap()],
        &work.join("compile.log"),
    );
    assert!(ok, "Pkg.lean: {o}");
    std::fs::read(olean).unwrap()
}

/// A project in `dir`: `lib/Pkg.olean` of `olean`'s bytes and `Use.lean` printing `Pkg.a + 1`.
fn project(dir: &Path, olean: &[u8]) {
    std::fs::create_dir_all(dir.join("lib")).unwrap();
    std::fs::write(dir.join("lib").join("Pkg.olean"), olean).unwrap();
    std::fs::write(
        dir.join("Use.lean"),
        "import Pkg\n#eval IO.println s!\"a {Pkg.a + 1}\"\n",
    )
    .unwrap();
}

/// The image events of a run's log: its lines' first words.
fn events(log: &Path) -> Vec<String> {
    std::fs::read_to_string(log)
        .unwrap_or_default()
        .lines()
        .filter_map(|l| l.split(' ').next().map(str::to_owned))
        .collect()
}

/// spec 011 FR27: a tree copied elsewhere (every file another path, inode and change time) hits
/// the image the original saved, through the walk and then without it; and its region file rewritten
/// in place with the same size and modification time (only the change time moving) misses the old
/// image and prints its new value.
#[test]
fn a_copied_tree_hits_its_originals_image_and_a_rewrite_in_place_misses() {
    let Some(lean) = toolchain_lean() else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    let work = std::env::temp_dir().join(format!("slean-image-digest-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&work);
    let cache = work.join("cache");
    // The image directory exists first: with `SLEAN_IMAGES=always` nothing else makes it.
    std::fs::create_dir_all(cache.join("slean").join("images")).unwrap();
    let (old, new) = (
        pkg_olean(&lean, &work, &cache, 41),
        pkg_olean(&lean, &work, &cache, 50),
    );
    assert_eq!(
        old.len(),
        new.len(),
        "the two values' `.olean`s differ in size"
    );
    assert_ne!(old, new);
    let (a, b) = (work.join("a"), work.join("b"));
    project(&a, &old);
    let mut n = 0;
    let mut use_in = |dir: &Path, expected: &str| -> Vec<String> {
        n += 1;
        let log = work.join(format!("image-{n}.log"));
        let (ok, out) = run(&lean, dir, &cache, &[dir.join("lib")], &["Use.lean"], &log);
        assert!(ok, "run {n}: {out}");
        assert_eq!(out, expected, "run {n}");
        events(&log)
    };
    // the original saves its image
    let mut hit = false;
    for _ in 0..4 {
        let ev = use_in(&a, "a 42\n");
        if ev.iter().any(|e| e == "hit" || e == "fast-hit") {
            hit = true;
            break;
        }
    }
    assert!(hit, "the original never hit its image");
    // the copy: its first import walks and hits the original's image (no miss, no save)
    project(&b, &old);
    let ev = use_in(&b, "a 42\n");
    assert!(
        ev.iter().any(|e| e == "hit") && !ev.iter().any(|e| e == "miss"),
        "the copy did not hit the original's image: {ev:?}"
    );
    let ev = use_in(&b, "a 42\n");
    assert!(
        ev.iter().any(|e| e == "fast-hit"),
        "the copy's next import walked: {ev:?}"
    );
    // the copy's region file rewritten in place: its size and modification time kept
    let olean = b.join("lib").join("Pkg.olean");
    let before = std::fs::metadata(&olean).unwrap();
    std::thread::sleep(std::time::Duration::from_millis(20));
    {
        use std::io::Write as _;
        let mut f = std::fs::OpenOptions::new()
            .write(true)
            .open(&olean)
            .unwrap();
        f.write_all(&new).unwrap();
        f.set_modified(before.modified().unwrap()).unwrap();
    }
    let after = std::fs::metadata(&olean).unwrap();
    assert_eq!(after.len(), before.len());
    assert_eq!(after.modified().unwrap(), before.modified().unwrap());
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt as _;
        assert_eq!((after.dev(), after.ino()), (before.dev(), before.ino()));
    }
    let ev = use_in(&b, "a 51\n");
    assert!(
        !ev.iter().any(|e| e == "hit" || e == "fast-hit"),
        "an image of the old bytes was hit: {ev:?}"
    );
    let _ = std::fs::remove_dir_all(&work);
}
