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

#[allow(dead_code)]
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
/// v4.37's runtime uses libuv 1.53.0's API (`UV_ENOEXEC`; its CMake pins v1.53.0).
const LIBUV_4_37: (&str, &[&str]) = (
    "libuv-1.53.0",
    &["https://github.com/libuv/libuv/archive/refs/tags/v1.53.0.tar.gz"],
);

/// The libuv `minor`'s build needs.
fn libuv_for(minor: slean_version::LeanMinor) -> (&'static str, &'static [&'static str]) {
    if minor >= slean_version::LeanMinor::V4_37 {
        LIBUV_4_37
    } else {
        LIBUV
    }
}

/// `lean-deps`' default prefix for `minor`: target/lean-deps, or target/lean-deps-4.37 from
/// v4.37 (its libuv).
fn deps_dir_for(minor: slean_version::LeanMinor) -> PathBuf {
    let root = util::repo_root();
    if minor >= slean_version::LeanMinor::V4_37 {
        root.join(format!("target/lean-deps-{}", minor.minor_str()))
    } else {
        root.join("target/lean-deps")
    }
}

pub const USAGE: &str = "  lean-deps [--prefix DIR] [--jobs N] [--lean-version V]
      Build GMP and libuv (static, PIC, clang) into DIR (default target/lean-deps): the
      libraries Lean's CMake build needs, for machines without their development packages.
      From v4.37 (libuv 1.53.0 instead of 1.48.0) the default DIR is target/lean-deps-<minor>,
      which `lean-build --lean-version` then uses.
  lean-build [--src DIR] [--deps DIR] [--jobs N] [--lean-version V]
      [--cmake-arg ARG]...
      Clone upstream Lean (default v4.36.0) into DIR (default target/lean4) if missing, and
      build it with `cmake --preset release` and clang. --deps (default target/lean-deps, if
      present) is added to PKG_CONFIG_PATH and CMAKE_PREFIX_PATH. Each --cmake-arg is passed
      to the configure step, e.g. for a profiling build with frame pointers:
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
            match slean_cdn::curl(Path::new("curl"), url, &file, false) {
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

/// macOS (spec 035 FR7): GMP's and libuv's objects target the stock toolchain's floor, 11.0, as Lean's
/// build does ([`build`]), unless MACOSX_DEPLOYMENT_TARGET says otherwise. Otherwise clang targets
/// the running macOS, and the link warns "built for newer 'macOS' version (15.0) than being linked
/// (11.0)" for each of their objects (a macos-15 runner, Dec 14).
fn deployment_target(cmd: &mut Command) -> &mut Command {
    if cfg!(target_vendor = "apple") && std::env::var_os("MACOSX_DEPLOYMENT_TARGET").is_none() {
        cmd.env("MACOSX_DEPLOYMENT_TARGET", "11.0");
    }
    cmd
}

pub fn deps(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["prefix", "jobs", "lean-version"])?;
    args.check(&["prefix", "jobs", "lean-version"])?;
    let minor = match args.value("lean-version") {
        Some(v) => slean_version::LeanMinor::parse(v)?,
        None => slean_version::LeanMinor::V4_36,
    };
    let prefix = args
        .value("prefix")
        .map(PathBuf::from)
        .unwrap_or_else(|| deps_dir_for(minor));
    let jobs = util::jobs(&args).to_string();
    let work = prefix.join("src");

    if !prefix.join("lib/libgmp.a").exists() {
        let gmp = fetch_tarball(&work, GMP.0, GMP.1)?;
        run_cmd(deployment_target(
            Command::new("./configure")
                .current_dir(&gmp)
                .arg(format!("--prefix={}", prefix.display()))
                .args(["--enable-static", "--disable-shared", "--with-pic"])
                .env("CC", "clang"),
        ))?;
        run_cmd(deployment_target(
            Command::new("make").current_dir(&gmp).args(["-j", &jobs]),
        ))?;
        run_cmd(deployment_target(
            Command::new("make").current_dir(&gmp).arg("install"),
        ))?;
    }
    let uv_installed = ["lib", "lib64"]
        .iter()
        .any(|l| prefix.join(l).join("libuv.a").exists());
    if !uv_installed {
        let uv = fetch_tarball(&work, libuv_for(minor).0, libuv_for(minor).1)?;
        run_cmd(deployment_target(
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
        ))?;
        run_cmd(deployment_target(
            Command::new("cmake")
                .current_dir(&uv)
                .args(["--build", "build", "-j", &jobs]),
        ))?;
        run_cmd(
            Command::new("cmake")
                .current_dir(&uv)
                .args(["--install", "build"]),
        )?;
    }
    // A static-only libuv installs `libuv-static.pc`; Lean's CMake looks up `libuv`. Its
    // `-l:libuv.a` is GNU ld's (a library by file name); Apple's ld64 has no such flag, and the
    // static library is the only one installed, so `-luv` finds it (spec 035 FR7).
    for lib in ["lib", "lib64"] {
        let pc = prefix.join(lib).join("pkgconfig");
        let (from, to) = (pc.join("libuv-static.pc"), pc.join("libuv.pc"));
        if !from.exists() {
            continue;
        }
        if !to.exists() {
            std::fs::copy(&from, &to).map_err(|e| e.to_string())?;
        }
        if cfg!(target_vendor = "apple") {
            let text = std::fs::read_to_string(&to).map_err(|e| e.to_string())?;
            if text.contains("-l:libuv.a") {
                std::fs::write(&to, text.replace("-l:libuv.a", "-luv"))
                    .map_err(|e| e.to_string())?;
            }
        }
    }
    eprintln!("lean-deps: GMP and libuv installed in {}", prefix.display());
    Ok(())
}

pub fn build(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["src", "deps", "jobs", "cmake-arg", "lean-version"])?;
    args.check(&[
        "src",
        "deps",
        "jobs",
        "cmake-arg",
        "lean-version",
        "print-cache-key",
        "check-cache",
        "prune-stage1-objs",
    ])?;
    let minor = match args.value("lean-version") {
        Some(v) => slean_version::LeanMinor::parse(v)?,
        None => slean_version::LeanMinor::V4_36,
    };
    let tag = match args.value("lean-version") {
        // A pre-release (`4.37.0-rc2`) names its own tag.
        Some(v) if v.contains('-') => format!("v{}", v.trim().trim_start_matches('v')),
        _ => format!("v{}", minor.default_version_str()),
    };
    let root = util::repo_root();
    let src = args.value("src").map(PathBuf::from).unwrap_or_else(|| {
        if minor.is_default() {
            root.join("target/lean4")
        } else {
            root.join(format!("target/lean4-{}", minor.minor_str()))
        }
    });
    let expected_key = stage1_cache_key(&tag, minor);
    if args.has("print-cache-key") {
        println!("{expected_key}");
        return Ok(());
    }
    let stage1 = src.join("build/release/stage1");
    if args.has("check-cache") {
        return if stage1_cache_valid(&src, &expected_key) {
            eprintln!("lean-build: cached stage1 stamp OK ({expected_key})");
            Ok(())
        } else {
            Err(format!(
                "lean-build: no valid cached stage1 at {} for key {expected_key}",
                stage1.display()
            ))
        };
    }
    if stage1_cache_valid(&src, &expected_key) {
        eprintln!(
            "lean-build: cached stage1 stamp OK ({expected_key}), skipping build: {}",
            stage1.display()
        );
        return Ok(());
    }
    if stage1.exists() && stage1.join(STAGE1_STAMP).exists() {
        eprintln!(
            "lean-build: stage1 stamp mismatch — clearing stale {}",
            stage1.display()
        );
        let _ = std::fs::remove_dir_all(&stage1);
    }
    let deps = args.value("deps").map(PathBuf::from).or_else(|| {
        let d = deps_dir_for(minor);
        d.exists().then_some(d)
    });
    let jobs = util::jobs(&args).to_string();

    if !src.join("src/Init/Prelude.lean").exists() {
        run_cmd(
            Command::new("git")
                .args(["clone", "--depth", "1", "--branch", &tag, LEAN_REPO])
                .arg(&src),
        )?;
    } else {
        // spec 031 FR16: an existing checkout created before lean-patches/ was removed may still
        // hold modified/untracked patched source files; reset it back to pristine upstream HEAD
        // while keeping gitignored `build/` intact so incremental CMake builds stay fast.
        reset_to_pristine_tree(&src)?;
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
    // macOS: the stock toolchain's floor (`minos 11.0`), also slean's C and Rust's (stdlib.rs
    // MACOS_MIN). clang reads it from the environment for every compile, CaDiCaL's own build
    // included, and CMake when it first configures; otherwise they target the running macOS. A
    // build directory configured without it keeps its objects until rebuilt from scratch.
    if cfg!(target_vendor = "apple") && std::env::var_os("MACOSX_DEPLOYMENT_TARGET").is_none() {
        env.push(("MACOSX_DEPLOYMENT_TARGET", "11.0".to_string()));
    }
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
    let stage1 = src.join("build/release/stage1");
    if args.has("prune-stage1-objs") {
        prune_stage1_temp_objs(&stage1.join("lib/temp"));
    }
    std::fs::write(stage1.join(STAGE1_STAMP), format!("{expected_key}\n"))
        .map_err(|e| format!("{}: {e}", stage1.join(STAGE1_STAMP).display()))?;
    eprintln!("lean-build: {}", stage1.display());
    Ok(())
}

/// Stamp file written into `build/release/stage1` recording the exact cache key that built it
/// (spec 035 DEC-7): a restored CI cache whose stamp is missing or differs is never trusted.
pub const STAGE1_STAMP: &str = ".slean-stage1-stamp";

fn compiler_first_line(bin: &str) -> String {
    Command::new(bin)
        .arg("--version")
        .output()
        .ok()
        .filter(|o| o.status.success())
        .and_then(|o| {
            String::from_utf8_lossy(&o.stdout)
                .lines()
                .next()
                .map(|l| l.trim().to_string())
        })
        .unwrap_or_else(|| "unknown".into())
}

/// Deterministic cache key for a `lean-build` stage-1 output, covering OS, arch, exact `tag`,
/// `clang`/`clang++` version strings, `lean-deps` versions (GMP + libuv), and this file's content
/// hash (spec 035 DEC-7).
pub fn stage1_cache_key(tag: &str, minor: slean_version::LeanMinor) -> String {
    stage1_cache_key_with(
        std::env::consts::OS,
        std::env::consts::ARCH,
        tag,
        &compiler_first_line("clang"),
        &compiler_first_line("clang++"),
        GMP.0,
        libuv_for(minor).0,
        include_str!("lean_build.rs"),
    )
}

#[allow(clippy::too_many_arguments)]
fn stage1_cache_key_with(
    os: &str,
    arch: &str,
    tag: &str,
    cc_ver: &str,
    cxx_ver: &str,
    gmp_ver: &str,
    libuv_ver: &str,
    script: &str,
) -> String {
    use sha2::{Digest, Sha256};
    let mut h = Sha256::new();
    for part in [os, arch, tag, cc_ver, cxx_ver, gmp_ver, libuv_ver, script] {
        h.update((part.len() as u64).to_le_bytes());
        h.update(part.as_bytes());
    }
    let hex: String = h.finalize()[..12]
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    format!("lean4-stage1-{os}-{arch}-{tag}-{hex}")
}

/// True iff `src`'s stage-1 directory carries a matching [`STAGE1_STAMP`] alongside its required
/// generated C (`Init.c`), `.olean` (`Init.olean`), and `tests/elab` training directory.
fn stage1_cache_valid(src: &Path, expected_key: &str) -> bool {
    let stage1 = src.join("build/release/stage1");
    let Ok(got) = std::fs::read_to_string(stage1.join(STAGE1_STAMP)) else {
        return false;
    };
    got.trim() == expected_key
        && stage1.join("lib/temp/Init.c").is_file()
        && stage1.join("lib/lean/Init.olean").is_file()
        && src.join("tests/elab").is_dir()
}

/// Removes `.o` files under `stage1/lib/temp` (leaving generated `.c` files intact) so a cached
/// stage-1 directory stays compact for `actions/cache`.
fn prune_stage1_temp_objs(temp_dir: &Path) {
    let mut files = Vec::new();
    util::walk(temp_dir, &mut files);
    for p in files {
        if p.extension().is_some_and(|e| e == "o") {
            let _ = std::fs::remove_file(&p);
        }
    }
}

/// Reset a dirty Lean git checkout back to pristine `HEAD` (clearing modified tracked files,
/// non-ignored untracked files such as leftover Phase-1 `lean-patches/` additions, and any legacy
/// `.git/slean-lean-patches/` record) while leaving gitignored `build/` untouched. Returns
/// `Ok(true)` if the working tree was dirty and reset, `Ok(false)` if already clean.
fn reset_to_pristine_tree(src: &Path) -> Result<bool, String> {
    let git_dir_out = Command::new("git")
        .current_dir(src)
        .args(["rev-parse", "--absolute-git-dir"])
        .output()
        .map_err(|e| format!("git rev-parse {}: {e}", src.display()))?;
    if !git_dir_out.status.success() {
        return Ok(false);
    }
    let git_dir = PathBuf::from(String::from_utf8_lossy(&git_dir_out.stdout).trim());
    let legacy_record = git_dir.join("slean-lean-patches");
    if legacy_record.exists() {
        let _ = std::fs::remove_dir_all(&legacy_record);
    }
    let status = Command::new("git")
        .current_dir(src)
        .args(["status", "--porcelain", "--untracked-files=normal"])
        .output()
        .map_err(|e| format!("git status {}: {e}", src.display()))?;
    if !status.status.success() {
        return Err(format!(
            "git status {}: {}",
            src.display(),
            String::from_utf8_lossy(&status.stderr).trim()
        ));
    }
    let dirty: Vec<&str> = std::str::from_utf8(&status.stdout)
        .unwrap_or_default()
        .lines()
        .filter(|l| !l.trim().is_empty())
        .collect();
    if dirty.is_empty() {
        return Ok(false);
    }
    eprintln!(
        "lean-build: resetting dirty {} back to pristine HEAD ({} path(s): {})",
        src.display(),
        dirty.len(),
        dirty.iter().take(5).copied().collect::<Vec<_>>().join(", ")
    );
    run_cmd(
        Command::new("git")
            .current_dir(src)
            .args(["checkout", "--force", "HEAD", "--", "."]),
    )?;
    run_cmd(Command::new("git").current_dir(src).args(["clean", "-fd"]))?;
    Ok(true)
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
            "git {:?}: {}",
            args,
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).into_owned()
    }

    /// spec 031 FR16: `lean-build` resets an existing dirty Lean checkout (modified tracked files,
    /// untracked leftover patch files, and legacy `.git/slean-lean-patches/`) back to pristine
    /// `HEAD` while preserving gitignored `build/`, and is a no-op on a clean checkout.
    #[test]
    fn dirty_lean_checkout_is_reset_preserving_build_dir() {
        let base = std::env::temp_dir().join(format!("slean-lean-reset-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(base.join("src")).unwrap();
        git(&base, &["init", "-q"]);
        std::fs::write(base.join(".gitignore"), "build/\n").unwrap();
        std::fs::write(base.join("src/A.lean"), "upstream\n").unwrap();
        git(&base, &["add", ".gitignore", "src/A.lean"]);
        git(&base, &["commit", "-q", "-m", "base"]);

        // Clean checkout: positive control (no-op).
        assert!(!reset_to_pristine_tree(&base).unwrap());

        // Simulate a leftover Phase-1 patched checkout plus an existing gitignored build dir.
        let legacy = PathBuf::from(git(&base, &["rev-parse", "--absolute-git-dir"]).trim())
            .join("slean-lean-patches");
        std::fs::create_dir_all(&legacy).unwrap();
        std::fs::write(legacy.join("0071.patch"), "old").unwrap();
        std::fs::write(base.join("src/A.lean"), "patched\n").unwrap();
        std::fs::write(base.join("src/Leftover.lean"), "untracked\n").unwrap();
        std::fs::create_dir_all(base.join("build/release/stage1")).unwrap();
        std::fs::write(base.join("build/release/stage1/keep.txt"), "keep\n").unwrap();

        assert!(reset_to_pristine_tree(&base).unwrap());
        assert_eq!(
            std::fs::read_to_string(base.join("src/A.lean")).unwrap(),
            "upstream\n"
        );
        assert!(!base.join("src/Leftover.lean").exists());
        assert!(!legacy.exists());
        assert_eq!(
            std::fs::read_to_string(base.join("build/release/stage1/keep.txt")).unwrap(),
            "keep\n"
        );
        assert!(!reset_to_pristine_tree(&base).unwrap());
        let _ = std::fs::remove_dir_all(&base);
    }

    /// spec 035 FR7: on macOS, lean-deps' GMP and libuv builds target the stock toolchain's floor
    /// (11.0) unless MACOSX_DEPLOYMENT_TARGET says otherwise; elsewhere they get no such variable.
    #[test]
    fn macos_deps_target_the_stock_floor() {
        let mut c = Command::new("true");
        deployment_target(&mut c);
        let got = c
            .get_envs()
            .find(|(k, _)| *k == "MACOSX_DEPLOYMENT_TARGET")
            .and_then(|(_, v)| v.map(|v| v.to_os_string()));
        if cfg!(target_vendor = "apple") && std::env::var_os("MACOSX_DEPLOYMENT_TARGET").is_none() {
            assert_eq!(got.as_deref(), Some(std::ffi::OsStr::new("11.0")));
        } else {
            assert_eq!(got, None);
        }
    }

    /// spec 035 DEC-7: stage-1 cache keys change when compiler, OS/arch, Lean tag, or lean-deps
    /// versions change, and `stage1_cache_valid` refuses missing or mismatched stamps.
    #[test]
    fn stage1_cache_stamp_rejects_mismatched_compiler_or_version() {
        let k1 = stage1_cache_key_with(
            "linux",
            "x86_64",
            "v4.35.0",
            "clang 23.1",
            "clang++ 23.1",
            "gmp-6.3.0",
            "libuv-1.48.0",
            "s1",
        );
        let k_cc = stage1_cache_key_with(
            "linux",
            "x86_64",
            "v4.35.0",
            "clang 23.2",
            "clang++ 23.1",
            "gmp-6.3.0",
            "libuv-1.48.0",
            "s1",
        );
        let k_tag = stage1_cache_key_with(
            "linux",
            "x86_64",
            "v4.37.0",
            "clang 23.1",
            "clang++ 23.1",
            "gmp-6.3.0",
            "libuv-1.48.0",
            "s1",
        );
        let k_dep = stage1_cache_key_with(
            "linux",
            "x86_64",
            "v4.35.0",
            "clang 23.1",
            "clang++ 23.1",
            "gmp-6.3.0",
            "libuv-1.53.0",
            "s1",
        );
        assert_ne!(k1, k_cc);
        assert_ne!(k1, k_tag);
        assert_ne!(k1, k_dep);

        let base = std::env::temp_dir().join(format!("slean-stage1-stamp-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let s1 = base.join("build/release/stage1");
        std::fs::create_dir_all(s1.join("lib/temp")).unwrap();
        std::fs::create_dir_all(s1.join("lib/lean")).unwrap();
        std::fs::create_dir_all(base.join("tests/elab")).unwrap();
        std::fs::write(s1.join("lib/temp/Init.c"), "").unwrap();
        std::fs::write(s1.join("lib/temp/Init.o"), "obj").unwrap();
        std::fs::write(s1.join("lib/lean/Init.olean"), "").unwrap();
        assert!(!stage1_cache_valid(&base, &k1), "missing stamp rejected");
        std::fs::write(s1.join(STAGE1_STAMP), format!("{k_cc}\n")).unwrap();
        assert!(
            !stage1_cache_valid(&base, &k1),
            "stale compiler stamp rejected"
        );
        std::fs::write(s1.join(STAGE1_STAMP), format!("{k1}\n")).unwrap();
        assert!(stage1_cache_valid(&base, &k1), "matching stamp accepted");
        prune_stage1_temp_objs(&s1.join("lib/temp"));
        assert!(!s1.join("lib/temp/Init.o").exists());
        assert!(s1.join("lib/temp/Init.c").is_file());
        let _ = std::fs::remove_dir_all(&base);
    }
}
