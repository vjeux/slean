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
        let mut patches = Vec::new();
        util::walk(Path::new(dir), &mut patches);
        patches.retain(|p| p.extension().is_some_and(|e| e == "patch"));
        patches.sort();
        let patches = patches
            .iter()
            .map(|p| std::fs::canonicalize(p).map_err(|e| format!("{}: {e}", p.display())))
            .collect::<Result<Vec<_>, _>>()?;
        let reverts = |p: &Path| -> Result<bool, String> {
            Ok(Command::new("git")
                .current_dir(&src)
                .args(["apply", "--reverse", "--check"])
                .arg(p)
                .output()
                .map_err(|e| e.to_string())?
                .status
                .success())
        };
        // The patches form a stack, each made on top of the previous ones, so a patch that
        // touches the same lines as a later one only reverts once the later one is gone: the
        // applied prefix ends at the last patch that reverts.
        let mut applied = 0;
        for (i, p) in patches.iter().enumerate().rev() {
            if reverts(p)? {
                applied = i + 1;
                break;
            }
        }
        for (i, p) in patches.iter().enumerate() {
            if i < applied {
                eprintln!("lean-build: {} already applied", p.display());
            } else {
                // Applied to the working tree only: Lean embeds `git rev-parse HEAD` as its
                // githash, and keeping the tag's hash lets the build load Mathlib's prebuilt
                // .olean files.
                run_cmd(Command::new("git").current_dir(&src).arg("apply").arg(p))?;
            }
        }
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
