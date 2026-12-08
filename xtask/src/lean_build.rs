//! `cargo xtask lean-deps` and `cargo xtask lean-build`: build the reference Lean v4.36.0 from
//! source with clang. Its stage-1 build directory provides the C that Lean's compiler generated
//! for Lean's own libraries (input of `cargo xtask stdlib`) and Lean's C++ libraries that slean
//! links until they are replaced.
//!
//! Network access (git clones, source tarballs) uses the environment of the `cargo xtask`
//! command, so proxies are set on that command line when needed.

use crate::util::{self, Args};
use std::path::{Path, PathBuf};
use std::process::Command;

pub const LEAN_TAG: &str = "v4.36.0";
const LEAN_REPO: &str = "https://github.com/leanprover/lean4";
/// Source tarballs: unpacked directory name and download URLs, tried in order.
const GMP: (&str, &[&str]) = (
    "gmp-6.3.0",
    &[
        "https://gmplib.org/download/gmp/gmp-6.3.0.tar.xz",
        "https://ftp.gnu.org/gnu/gmp/gmp-6.3.0.tar.xz",
    ],
);
const LIBUV: (&str, &[&str]) = (
    "libuv-1.48.0",
    &["https://github.com/libuv/libuv/archive/refs/tags/v1.48.0.tar.gz"],
);

pub const USAGE: &str = "  lean-deps [--prefix DIR] [--jobs N]
      Build GMP and libuv (static, PIC, clang) into DIR (default target/lean-deps): the
      libraries Lean's CMake build needs, for machines without their development packages.
  lean-build [--src DIR] [--deps DIR] [--patches DIR] [--jobs N] [--cmake-arg ARG]...
      Clone Lean v4.36.0 into DIR (default target/lean4) if missing, apply the patches in
      --patches (*.patch, sorted; skipped when already applied), and build it with
      `cmake --preset release` and clang. --deps (default target/lean-deps, if present) is
      added to PKG_CONFIG_PATH and CMAKE_PREFIX_PATH. Each --cmake-arg is passed to the
      configure step, e.g. for a profiling build with frame pointers:
      --cmake-arg '-DLEAN_EXTRA_CXX_FLAGS=-fno-omit-frame-pointer'
      --cmake-arg '-DLEANC_EXTRA_CC_FLAGS=-fno-omit-frame-pointer'.
      The result is DIR/build/release/stage1.
";

fn run_cmd(cmd: &mut Command) -> Result<(), String> {
    let desc = format!("{cmd:?}");
    let status = cmd.status().map_err(|e| format!("{desc}: {e}"))?;
    if status.success() {
        Ok(())
    } else {
        Err(format!("{desc} failed with {status}"))
    }
}

/// Downloads the first of `urls` that works into `dir` and unpacks it; returns the unpacked
/// directory `dir/name`.
fn fetch_tarball(dir: &Path, name: &str, urls: &[&str]) -> Result<PathBuf, String> {
    let src = dir.join(name);
    if src.exists() {
        return Ok(src);
    }
    std::fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    let file = dir.join(urls[0].rsplit('/').next().unwrap());
    if !file.exists() {
        let mut errors = Vec::new();
        for url in urls {
            match run_cmd(
                Command::new("curl")
                    .args(["-fsSL", "-o"])
                    .arg(&file)
                    .arg(url),
            ) {
                Ok(()) => break,
                Err(e) => {
                    let _ = std::fs::remove_file(&file);
                    errors.push(e);
                }
            }
        }
        if !file.exists() {
            return Err(errors.join("\n"));
        }
    }
    run_cmd(Command::new("tar").arg("-xf").arg(&file).arg("-C").arg(dir))?;
    if !src.exists() {
        return Err(format!(
            "{}: did not unpack to {}",
            file.display(),
            src.display()
        ));
    }
    Ok(src)
}

pub fn deps(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["prefix", "jobs"])?;
    args.check(&["prefix", "jobs"])?;
    let root = util::repo_root();
    let prefix = args
        .value("prefix")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("target/lean-deps"));
    let jobs = util::jobs(&args).to_string();
    let work = prefix.join("src");

    if !prefix.join("lib/libgmp.a").exists() {
        let gmp = fetch_tarball(&work, GMP.0, GMP.1)?;
        run_cmd(
            Command::new("./configure")
                .current_dir(&gmp)
                .arg(format!("--prefix={}", prefix.display()))
                .args(["--enable-static", "--disable-shared", "--with-pic"])
                .env("CC", "clang"),
        )?;
        run_cmd(Command::new("make").current_dir(&gmp).args(["-j", &jobs]))?;
        run_cmd(Command::new("make").current_dir(&gmp).arg("install"))?;
    }
    let uv_installed = ["lib", "lib64"]
        .iter()
        .any(|l| prefix.join(l).join("libuv.a").exists());
    if !uv_installed {
        let uv = fetch_tarball(&work, LIBUV.0, LIBUV.1)?;
        run_cmd(
            Command::new("cmake")
                .current_dir(&uv)
                .args([
                    "-S",
                    ".",
                    "-B",
                    "build",
                    "-DCMAKE_BUILD_TYPE=Release",
                    "-DBUILD_TESTING=OFF",
                ])
                .args([
                    "-DLIBUV_BUILD_SHARED=OFF",
                    "-DCMAKE_POSITION_INDEPENDENT_CODE=ON",
                    "-DCMAKE_C_COMPILER=clang",
                ])
                .arg(format!("-DCMAKE_INSTALL_PREFIX={}", prefix.display())),
        )?;
        run_cmd(
            Command::new("cmake")
                .current_dir(&uv)
                .args(["--build", "build", "-j", &jobs]),
        )?;
        run_cmd(
            Command::new("cmake")
                .current_dir(&uv)
                .args(["--install", "build"]),
        )?;
    }
    // A static-only libuv installs `libuv-static.pc`; Lean's CMake looks up `libuv`.
    for lib in ["lib", "lib64"] {
        let pc = prefix.join(lib).join("pkgconfig");
        if pc.join("libuv-static.pc").exists() && !pc.join("libuv.pc").exists() {
            std::fs::copy(pc.join("libuv-static.pc"), pc.join("libuv.pc"))
                .map_err(|e| e.to_string())?;
        }
    }
    eprintln!("lean-deps: GMP and libuv installed in {}", prefix.display());
    Ok(())
}

pub fn build(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["src", "deps", "patches", "jobs", "cmake-arg"])?;
    args.check(&["src", "deps", "patches", "jobs", "cmake-arg"])?;
    let root = util::repo_root();
    let src = args
        .value("src")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("target/lean4"));
    let deps = args.value("deps").map(PathBuf::from).or_else(|| {
        let d = root.join("target/lean-deps");
        d.exists().then_some(d)
    });
    let jobs = util::jobs(&args).to_string();

    if !src.join("src/Init/Prelude.lean").exists() {
        run_cmd(
            Command::new("git")
                .args(["clone", "--depth", "1", "--branch", LEAN_TAG, LEAN_REPO])
                .arg(&src),
        )?;
    }
    if let Some(dir) = args.value("patches") {
        apply_patches(&src, Path::new(dir))?;
    }
    let mut env: Vec<(&str, String)> = Vec::new();
    if let Some(d) = &deps {
        let pc = format!(
            "{}:{}",
            d.join("lib/pkgconfig").display(),
            d.join("lib64/pkgconfig").display()
        );
        env.push(("PKG_CONFIG_PATH", pc));
        env.push(("CMAKE_PREFIX_PATH", d.display().to_string()));
    }
    let mut configure = Command::new("cmake");
    configure.current_dir(&src).args([
        "--preset",
        "release",
        "-DCMAKE_C_COMPILER=clang",
        "-DCMAKE_CXX_COMPILER=clang++",
    ]);
    for (k, v) in &args.flags {
        if k == "cmake-arg" {
            configure.arg(v.as_deref().unwrap_or_default());
        }
    }
    let mut make = Command::new("make");
    make.current_dir(&src)
        .args(["-j", &jobs, "-C", "build/release"]);
    for (k, v) in &env {
        configure.env(k, v);
        make.env(k, v);
    }
    run_cmd(&mut configure)?;
    run_cmd(&mut make)?;
    eprintln!("lean-build: {}", src.join("build/release/stage1").display());
    Ok(())
}

/// A patch: its file name and contents.
type Patch = (String, Vec<u8>);

/// Brings the working tree of the Lean sources `src` to exactly the patches in `dir`, applied in
/// name order (each is made on top of the ones before it), without committing: Lean embeds `git
/// rev-parse HEAD` as its githash, and keeping the tag's hash lets the build load Mathlib's
/// prebuilt .olean files.
///
/// The set applied last is recorded in the tree's git directory (`slean-lean-patches/`: copies
/// of the patches and their order), updated after each step. The recorded patches after the
/// longest prefix shared with `dir` are reverted, last first, and the rest of `dir` applied, so
/// a patch amended in place, or one dropped or inserted in the middle, is picked up; changes to
/// the tree outside the patches are kept. A recorded patch that no longer reverts (the tree was
/// edited where it applies) is an error, and nothing is reset. A tree without a record is taken
/// to hold a prefix of `dir`: up to the last patch that reverts cleanly.
fn apply_patches(src: &Path, dir: &Path) -> Result<(), String> {
    let mut files = Vec::new();
    util::walk(dir, &mut files);
    files.retain(|p| p.extension().is_some_and(|e| e == "patch"));
    files.sort();
    let mut new: Vec<Patch> = Vec::new();
    for f in &files {
        let name = f.file_name().unwrap().to_string_lossy().into_owned();
        let bytes = std::fs::read(f).map_err(|e| format!("{}: {e}", f.display()))?;
        new.push((name, bytes));
    }
    let out = Command::new("git")
        .current_dir(src)
        .args(["rev-parse", "--absolute-git-dir"])
        .output()
        .map_err(|e| e.to_string())?;
    if !out.status.success() {
        return Err(format!("{}: not a git tree", src.display()));
    }
    let record =
        PathBuf::from(String::from_utf8_lossy(&out.stdout).trim()).join("slean-lean-patches");
    let git_apply = |args: &[&str], patch: &Path| -> Result<bool, String> {
        Ok(Command::new("git")
            .current_dir(src)
            .arg("apply")
            .args(args)
            .arg(patch)
            .output()
            .map_err(|e| e.to_string())?
            .status
            .success())
    };
    let mut applied: Vec<Patch> = match read_record(&record)? {
        Some(old) => {
            let common = old.iter().zip(&new).take_while(|(a, b)| a == b).count();
            let mut applied = old;
            while applied.len() > common {
                let (name, _) = applied.last().unwrap();
                let copy = record.join(name);
                if !git_apply(&["--reverse"], &copy)? {
                    return Err(format!(
                        "lean-build: {name} is recorded as applied in {} but no longer reverts \
                         (edited where it applies?); nothing was changed beyond this point",
                        src.display()
                    ));
                }
                eprintln!("lean-build: reverted {name} (changed or removed)");
                applied.pop();
                write_record(&record, &applied)?;
            }
            applied
        }
        None => {
            // The patches form a stack, so a patch that touches the same lines as a later one
            // only reverts once the later one is gone: the applied prefix ends at the last
            // patch that reverts.
            let mut prefix = 0;
            for (i, f) in files.iter().enumerate().rev() {
                if git_apply(
                    &["--reverse", "--check"],
                    &std::fs::canonicalize(f).unwrap(),
                )? {
                    prefix = i + 1;
                    break;
                }
            }
            new[..prefix].to_vec()
        }
    };
    for (name, _) in &applied {
        eprintln!("lean-build: {name} already applied");
    }
    for (i, f) in files.iter().enumerate().skip(applied.len()) {
        run_cmd(
            Command::new("git")
                .current_dir(src)
                .arg("apply")
                .arg(std::fs::canonicalize(f).map_err(|e| format!("{}: {e}", f.display()))?),
        )?;
        applied.push(new[i].clone());
        write_record(&record, &applied)?;
    }
    write_record(&record, &applied)
}

/// The patch set recorded by [`apply_patches`], if any.
fn read_record(record: &Path) -> Result<Option<Vec<Patch>>, String> {
    let Ok(order) = std::fs::read_to_string(record.join("order")) else {
        return Ok(None);
    };
    let mut patches = Vec::new();
    for name in order.lines().filter(|l| !l.is_empty()) {
        let bytes = std::fs::read(record.join(name))
            .map_err(|e| format!("{}: {e}", record.join(name).display()))?;
        patches.push((name.to_string(), bytes));
    }
    Ok(Some(patches))
}

fn write_record(record: &Path, applied: &[Patch]) -> Result<(), String> {
    std::fs::create_dir_all(record).map_err(|e| format!("{}: {e}", record.display()))?;
    let mut order = String::new();
    for (name, bytes) in applied {
        std::fs::write(record.join(name), bytes).map_err(|e| e.to_string())?;
        order.push_str(name);
        order.push('\n');
    }
    std::fs::write(record.join("order"), order).map_err(|e| e.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn git(dir: &Path, args: &[&str]) -> String {
        let out = Command::new("git")
            .current_dir(dir)
            .args(["-c", "user.name=t", "-c", "user.email=t@t"])
            .args(args)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "git {args:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).into_owned()
    }

    /// A patch of `file` from `from` to `to` (the whole file's lines).
    fn make_patch(repo: &Path, file: &str, from: &str, to: &str) -> String {
        std::fs::write(repo.join(file), from).unwrap();
        git(repo, &["add", "-A"]);
        git(repo, &["commit", "-q", "--allow-empty", "-m", "from"]);
        std::fs::write(repo.join(file), to).unwrap();
        let p = git(repo, &["diff", "--text"]);
        git(repo, &["checkout", "-q", "--", file]);
        p
    }

    #[test]
    fn patch_sets_follow_amended_and_reordered_patches() {
        let base =
            std::env::temp_dir().join(format!("slean-lean-build-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let (src, scratch, dir) = (base.join("src"), base.join("scratch"), base.join("patches"));
        for d in [&src, &scratch, &dir] {
            std::fs::create_dir_all(d).unwrap();
            git(d, &["init", "-q"]);
        }
        let v0 = "1\n2\n3\n4\n5\n6\n7\n8\n";
        let v1 = "1\n2a\n3\n4\n5\n6\n7\n8\n";
        let v2 = "1\n2a\n3b\n4\n5\n6\n7\n8\n";
        let v2x = "1\n2a\n3c\n4\n5\n6\n7\n8\n";
        std::fs::write(src.join("a.txt"), v0).unwrap();
        git(&src, &["add", "-A"]);
        git(&src, &["commit", "-q", "-m", "base"]);
        // 0002 touches the line next to 0001's: it only reverts on top of 0001.
        std::fs::write(
            dir.join("0001-a.patch"),
            make_patch(&scratch, "a.txt", v0, v1),
        )
        .unwrap();
        std::fs::write(
            dir.join("0002-b.patch"),
            make_patch(&scratch, "a.txt", v1, v2),
        )
        .unwrap();
        // Unrelated edits to the tree survive.
        std::fs::write(src.join("other.txt"), "mine\n").unwrap();

        apply_patches(&src, &dir).unwrap();
        assert_eq!(std::fs::read_to_string(src.join("a.txt")).unwrap(), v2);
        apply_patches(&src, &dir).unwrap();
        assert_eq!(std::fs::read_to_string(src.join("a.txt")).unwrap(), v2);

        // 0002 amended in place, and a new 0003.
        std::fs::write(
            dir.join("0002-b.patch"),
            make_patch(&scratch, "a.txt", v1, v2x),
        )
        .unwrap();
        let v3 = "1\n2a\n3c\n4\n5\n6\n7\n8d\n";
        std::fs::write(
            dir.join("0003-c.patch"),
            make_patch(&scratch, "a.txt", v2x, v3),
        )
        .unwrap();
        apply_patches(&src, &dir).unwrap();
        assert_eq!(std::fs::read_to_string(src.join("a.txt")).unwrap(), v3);
        assert_eq!(
            std::fs::read_to_string(src.join("other.txt")).unwrap(),
            "mine\n"
        );

        // 0003 dropped.
        std::fs::remove_file(dir.join("0003-c.patch")).unwrap();
        apply_patches(&src, &dir).unwrap();
        assert_eq!(std::fs::read_to_string(src.join("a.txt")).unwrap(), v2x);

        // The tree edited where 0002 applies: amending 0002 again is refused, nothing reset.
        let edited = "1\n2a\n3z\n4\n5\n6\n7\n8\n";
        std::fs::write(src.join("a.txt"), edited).unwrap();
        std::fs::write(
            dir.join("0002-b.patch"),
            make_patch(&scratch, "a.txt", v1, v2),
        )
        .unwrap();
        assert!(apply_patches(&src, &dir).is_err());
        assert_eq!(std::fs::read_to_string(src.join("a.txt")).unwrap(), edited);
        let _ = std::fs::remove_dir_all(&base);
    }
}
