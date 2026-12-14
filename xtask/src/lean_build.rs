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
  lean-build [--src DIR] [--deps DIR] [--patches DIR | --no-patches] [--recording] [--jobs N]
      [--cmake-arg ARG]...
      Clone Lean v4.36.0 into DIR (default target/lean4) if missing, bring its working tree
      to the patches in --patches (default lean-patches/: DIR/*.patch, sorted, the patches
      slean's link needs; --no-patches builds stock Lean), and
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
        let uv = fetch_tarball(&work, libuv_for(minor).0, libuv_for(minor).1)?;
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
    let args = Args::parse(
        args,
        &[
            "src",
            "deps",
            "patches",
            "jobs",
            "cmake-arg",
            "lean-version",
        ],
    )?;
    args.check(&[
        "src",
        "deps",
        "patches",
        "no-patches",
        "jobs",
        "cmake-arg",
        "lean-version",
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
    }
    let patch_dir = match (args.has("no-patches"), args.value("patches")) {
        (true, _) => None,
        (false, Some(d)) => Some(PathBuf::from(d)),
        (false, None) => Some(patches_dir_for(minor)),
    };
    let applied = match &patch_dir {
        Some(dir) => read_patch_set(dir)?,
        None => Vec::new(),
    };
    if let Some(dir) = patch_dir {
        apply_patches(&src, &dir)?;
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
    // spec 035 FR7: lean-patches/0060 calls slean's kernel heartbeat hook through a weak
    // reference, which ELF leaves null when nothing defines it. Apple's ld64 refuses an
    // undefined symbol in a dylib unless told it may be looked up at load time (`-U`), where a
    // weak reference left undefined is null as well. Only libleanshared links the runtime.
    if cfg!(target_vendor = "apple") {
        configure.arg("-DLEANSHARED_LINKER_FLAGS=-Wl,-U,_slean_kernel_reset_heartbeat");
    }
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
    std::fs::write(stage1.join(PATCH_RECORD), patch_record(&applied))
        .map_err(|e| format!("{}: {e}", stage1.display()))?;
    eprintln!("lean-build: {}", stage1.display());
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
/// of the patches and their order), updated after each step, and trusted only when the files the
/// patches touch are exactly what applying the record to `HEAD` gives. Then the recorded patches
/// after the longest prefix shared with `dir` are reverted, last first, and the rest of `dir`
/// applied, so a patch amended in place, or one dropped or inserted in the middle, is picked up;
/// changes to the tree outside the patches are kept. Without a trusted record, every patch (of
/// `dir` or of the record) that reverts is reverted, last first, until the patched files are back
/// to `HEAD`; when no known version explains what is left (a renumbered or regenerated set), the
/// files the patches touch are restored to `HEAD` (and the ones they create removed), with a
/// message naming them. Then `dir` is applied from scratch.
fn apply_patches(src: &Path, dir: &Path) -> Result<(), String> {
    let new = read_patch_set(dir)?;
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
    let work = record.join("work");
    std::fs::create_dir_all(&work).map_err(|e| format!("{}: {e}", work.display()))?;
    // `git apply` of a patch given by contents, through a file in the record's work directory.
    let git_apply = |args: &[&str], patch: &Patch| -> Result<bool, String> {
        let path = work.join(stored_name(&patch.0));
        std::fs::write(&path, &patch.1).map_err(|e| e.to_string())?;
        Ok(Command::new("git")
            .current_dir(src)
            .arg("apply")
            .args(args)
            .arg(&path)
            .output()
            .map_err(|e| e.to_string())?
            .status
            .success())
    };
    let recorded = read_record(&record)?;
    let trusted = match &recorded {
        Some(old) => {
            let ok = tree_matches(src, &work, old)?;
            if !ok {
                eprintln!(
                    "lean-build: the patched files do not match the recorded patch set; \
                     finding what is applied"
                );
            }
            ok
        }
        None => false,
    };
    let mut applied: Vec<Patch> = if trusted {
        let old = recorded.unwrap();
        let common = old.iter().zip(&new).take_while(|(a, b)| a == b).count();
        let mut applied = old;
        while applied.len() > common {
            let last = applied.last().unwrap().clone();
            if !git_apply(&["--reverse"], &last)? {
                return Err(format!(
                    "lean-build: {} is recorded as applied in {} but does not revert",
                    last.0,
                    src.display()
                ));
            }
            eprintln!("lean-build: reverted {} (changed or removed)", last.0);
            applied.pop();
            write_record(&record, &applied)?;
        }
        applied
    } else {
        // Every version of every patch we know, by name, last first; per name the recorded
        // version before the current one.
        let mut candidates: Vec<Patch> = new.clone();
        for p in recorded.iter().flatten() {
            if !candidates.contains(p) {
                candidates.push(p.clone());
            }
        }
        candidates.sort_by(|a, b| {
            b.0.cmp(&a.0)
                .then_with(|| new.contains(a).cmp(&new.contains(b)))
        });
        // Patches applied out of order only revert in some orders: sweep until nothing reverts.
        loop {
            let mut progress = false;
            for p in &candidates {
                if git_apply(&["--reverse", "--check"], p)? {
                    git_apply(&["--reverse"], p)?;
                    eprintln!("lean-build: reverted {}", p.0);
                    progress = true;
                }
            }
            if !progress {
                break;
            }
        }
        let paths = touched_paths(&candidates);
        let clean = Command::new("git")
            .current_dir(src)
            .args(["diff", "--quiet", "HEAD", "--"])
            .args(&paths)
            .status()
            .map_err(|e| e.to_string())?
            .success();
        // Files the patches create must be gone too (`git diff` does not see untracked files).
        let leftovers = paths.iter().any(|p| {
            src.join(p).exists()
                && Command::new("git")
                    .current_dir(src)
                    .args(["ls-files", "--error-unmatch", "--"])
                    .arg(p)
                    .output()
                    .is_ok_and(|o| !o.status.success())
        });
        if !clean || leftovers {
            // Changes no known version of the patches explains (a renumbered or regenerated
            // set): the files the patches touch go back to HEAD, created ones are removed.
            let tracked: Vec<&String> = paths
                .iter()
                .filter(|p| {
                    Command::new("git")
                        .current_dir(src)
                        .args(["ls-files", "--error-unmatch", "--"])
                        .arg(p)
                        .output()
                        .is_ok_and(|o| o.status.success())
                })
                .collect();
            run_cmd(
                Command::new("git")
                    .current_dir(src)
                    .args(["checkout", "HEAD", "--"])
                    .args(&tracked),
            )?;
            for p in paths.iter().filter(|p| !tracked.contains(p)) {
                let _ = std::fs::remove_file(src.join(p));
            }
            eprintln!(
                "lean-build: no known version of the patches explains the changes in {}; \
                 restored the {} files the patches touch to HEAD: {}",
                src.display(),
                paths.len(),
                paths.join(" ")
            );
        }
        write_record(&record, &[])?;
        Vec::new()
    };
    for (name, _) in &applied {
        eprintln!("lean-build: {name} already applied");
    }
    for p in new.iter().skip(applied.len()) {
        if !git_apply(&[], p)? {
            return Err(format!(
                "lean-build: {} does not apply in {}",
                p.0,
                src.display()
            ));
        }
        applied.push(p.clone());
        write_record(&record, &applied)?;
    }
    write_record(&record, &applied)
}

/// The paths a set of patches touches (`diff --git a/<path> b/<path>` lines).
fn touched_paths(patches: &[Patch]) -> Vec<String> {
    let mut paths = std::collections::BTreeSet::new();
    for (_, bytes) in patches {
        for line in String::from_utf8_lossy(bytes).lines() {
            if let Some(rest) = line.strip_prefix("diff --git a/")
                && let Some((a, _)) = rest.split_once(" b/")
            {
                paths.insert(a.to_string());
            }
        }
    }
    paths.into_iter().collect()
}

/// Whether the files `patches` touch are, in the working tree, exactly what applying them in
/// order to `HEAD` gives (computed in a scratch index, without touching the tree).
fn tree_matches(src: &Path, work: &Path, patches: &[Patch]) -> Result<bool, String> {
    let index = work.join("index");
    let _ = std::fs::remove_file(&index);
    let git = |args: &[&str]| -> Result<bool, String> {
        Ok(Command::new("git")
            .current_dir(src)
            .env("GIT_INDEX_FILE", &index)
            .args(args)
            .output()
            .map_err(|e| e.to_string())?
            .status
            .success())
    };
    if !git(&["read-tree", "HEAD"])? {
        return Err(format!("{}: git read-tree HEAD failed", src.display()));
    }
    for (name, bytes) in patches {
        let path = work.join(stored_name(name));
        std::fs::write(&path, bytes).map_err(|e| e.to_string())?;
        if !git(&["apply", "--cached", &path.to_string_lossy()])? {
            return Ok(false);
        }
    }
    let mut args = vec!["diff", "--quiet", "--"];
    let paths = touched_paths(patches);
    args.extend(paths.iter().map(String::as_str));
    let same = git(&args)?;
    let _ = std::fs::remove_file(&index);
    Ok(same)
}

/// The file a patch named `name` is stored under in the record and its work directory, which are
/// flat (a name with a directory, as the deleted `recording/` set's had, gets `__` for `/`).
fn stored_name(name: &str) -> String {
    name.replace('/', "__")
}

/// The patches slean links (`dir/*.patch`), in name order.
fn read_patch_set(dir: &Path) -> Result<Vec<Patch>, String> {
    let list = |d: &Path| -> Vec<PathBuf> {
        let mut v: Vec<PathBuf> = std::fs::read_dir(d)
            .map(|rd| rd.flatten().map(|e| e.path()).collect())
            .unwrap_or_default();
        v.retain(|p| p.is_file() && p.extension().is_some_and(|e| e == "patch"));
        v.sort();
        v
    };
    let files = list(dir);
    let mut set: Vec<Patch> = Vec::new();
    for f in &files {
        let name = f
            .strip_prefix(dir)
            .unwrap_or(f)
            .to_string_lossy()
            .into_owned();
        let bytes = std::fs::read(f).map_err(|e| format!("{}: {e}", f.display()))?;
        set.push((name, bytes));
    }
    Ok(set)
}

/// The file in a Lean build directory (`stage1`) and in slean's toolchain that names the
/// lean-patches set the build was made with (spec 031 FR16).
pub const PATCH_RECORD: &str = "slean-lean-patches.txt";

/// A patch set's record: a fingerprint of the names and contents (FNV-1a, in order), then the
/// names, one per line.
fn patch_record(set: &[Patch]) -> String {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for (name, bytes) in set {
        for b in name
            .bytes()
            .chain([0])
            .chain(bytes.iter().copied())
            .chain([0])
        {
            h ^= b as u64;
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        }
    }
    let mut r = format!("{h:016x}\n");
    for (name, _) in set {
        r.push_str(name);
        r.push('\n');
    }
    r
}

/// Refuses a Lean build or toolchain at `dir` whose recorded lean-patches set is not `expected`
/// (the tree's): a stale build links a Lean that lacks what slean's Rust expects of it.
fn check_patch_record_against(dir: &Path, expected: &str) -> Result<(), String> {
    let first = |s: &str| s.lines().next().unwrap_or("").to_string();
    match std::fs::read_to_string(dir.join(PATCH_RECORD)) {
        Ok(r) if r == expected => Ok(()),
        Ok(r) => Err(format!(
            "{} was built with lean-patches {} but the tree has {}: run `cargo xtask lean-build` \
             (then `cargo xtask slean`)",
            dir.display(),
            first(&r),
            first(expected)
        )),
        Err(_) => Err(format!(
            "{} records no lean-patches set ({PATCH_RECORD}; it predates the record): run \
             `cargo xtask lean-build` (then `cargo xtask slean`)",
            dir.display()
        )),
    }
}

/// Directory of `lean-patches` for `minor`: `lean-patches/<minor>` when present for non-default
/// versions, else `lean-patches/` (spec 036 FR3).
pub fn patches_dir_for(minor: slean_version::LeanMinor) -> PathBuf {
    let root = util::repo_root();
    if !minor.is_default() {
        let ver_dir = root.join("lean-patches").join(minor.minor_str());
        if ver_dir.is_dir() {
            return ver_dir;
        }
    }
    root.join("lean-patches")
}

/// [`check_patch_record_against`] the patch set for `minor` (spec 036 FR3).
pub fn check_patch_record_for(dir: &Path, minor: slean_version::LeanMinor) -> Result<(), String> {
    let set = read_patch_set(&patches_dir_for(minor))?;
    check_patch_record_against(dir, &patch_record(&set))
}

/// [`check_patch_record_against`] the tree's default set (`lean-patches/*.patch`).
#[allow(dead_code)]
pub fn check_patch_record(dir: &Path) -> Result<(), String> {
    check_patch_record_for(dir, slean_version::LeanMinor::V4_36)
}

/// The record a Lean build made with the patches in `patches` carries ([`PATCH_RECORD`]).
#[cfg(test)]
pub(crate) fn patch_record_of(patches: &Path) -> Result<String, String> {
    Ok(patch_record(&read_patch_set(patches)?))
}

/// spec 004 FR19: whether the Lean build at `build` was made with another lean-patches set than
/// the patches in `patches` (a tree's `lean-patches/`): the lander then rebuilds Lean before it
/// regenerates (perf-daemon, Dec 13: a branch adding a declaration through lean-patches/0071
/// bounced because the lander's build predated the patch).
pub fn stale_build(build: &Path, patches: &Path) -> bool {
    read_patch_set(patches)
        .map(|set| check_patch_record_against(build, &patch_record(&set)).is_err())
        .unwrap_or(false)
}

/// The patch set recorded by [`apply_patches`], if any.
fn read_record(record: &Path) -> Result<Option<Vec<Patch>>, String> {
    let Ok(order) = std::fs::read_to_string(record.join("order")) else {
        return Ok(None);
    };
    let mut patches = Vec::new();
    for name in order.lines().filter(|l| !l.is_empty()) {
        let file = record.join(stored_name(name));
        let bytes = std::fs::read(&file).map_err(|e| format!("{}: {e}", file.display()))?;
        patches.push((name.to_string(), bytes));
    }
    Ok(Some(patches))
}

fn write_record(record: &Path, applied: &[Patch]) -> Result<(), String> {
    std::fs::create_dir_all(record).map_err(|e| format!("{}: {e}", record.display()))?;
    let mut order = String::new();
    for (name, bytes) in applied {
        std::fs::write(record.join(stored_name(name)), bytes).map_err(|e| e.to_string())?;
        order.push_str(name);
        order.push('\n');
    }
    std::fs::write(record.join("order"), order).map_err(|e| e.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn set(patches: &[(&str, &str)]) -> Vec<Patch> {
        patches
            .iter()
            .map(|(n, b)| (n.to_string(), b.as_bytes().to_vec()))
            .collect()
    }

    /// spec 031 FR16: a patch set's record changes with any patch's name, contents or order.
    #[test]
    fn patch_records_follow_every_patch() {
        let base = patch_record(&set(&[("0001-a.patch", "x"), ("0002-b.patch", "y")]));
        assert_eq!(
            base,
            patch_record(&set(&[("0001-a.patch", "x"), ("0002-b.patch", "y")]))
        );
        for other in [
            set(&[("0001-a.patch", "x"), ("0002-b.patch", "z")]),
            set(&[("0001-a.patch", "x"), ("0003-b.patch", "y")]),
            set(&[("0002-b.patch", "y"), ("0001-a.patch", "x")]),
            set(&[("0001-a.patch", "x")]),
        ] {
            assert_ne!(base, patch_record(&other));
        }
        assert!(base.ends_with("0001-a.patch\n0002-b.patch\n"));
    }

    /// spec 004 FR19: the lander rebuilds Lean when its build records another lean-patches set
    /// than the union's files (a changed patch), and not when they agree (positive control).
    #[test]
    fn the_lander_rebuilds_lean_for_changed_patches() {
        let base = std::env::temp_dir().join(format!("slean-stale-build-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let (build, patches) = (base.join("stage1"), base.join("lean-patches"));
        std::fs::create_dir_all(&build).unwrap();
        std::fs::create_dir_all(&patches).unwrap();
        std::fs::write(patches.join("0071-lake.patch"), "old").unwrap();
        std::fs::write(
            build.join(PATCH_RECORD),
            patch_record(&set(&[("0071-lake.patch", "old")])),
        )
        .unwrap();
        assert!(!stale_build(&build, &patches));
        std::fs::write(patches.join("0071-lake.patch"), "new: Workspace.sleanProbe").unwrap();
        assert!(stale_build(&build, &patches));
        let _ = std::fs::remove_dir_all(&base);
    }

    /// spec 031 FR16: a Lean build or toolchain whose recorded set is not the tree's, or that
    /// records none, is refused with the command that rebuilds it.
    #[test]
    fn stale_lean_builds_are_refused() {
        let dir = std::env::temp_dir().join(format!("slean-patch-record-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let tree = patch_record(&set(&[("0071-lake-slean-describe.patch", "new")]));
        let err = check_patch_record_against(&dir, &tree).unwrap_err();
        assert!(err.contains("cargo xtask lean-build"), "{err}");
        std::fs::write(
            dir.join(PATCH_RECORD),
            patch_record(&set(&[("0070-x.patch", "old")])),
        )
        .unwrap();
        let err = check_patch_record_against(&dir, &tree).unwrap_err();
        assert!(err.contains("cargo xtask lean-build"), "{err}");
        std::fs::write(dir.join(PATCH_RECORD), &tree).unwrap();
        assert!(check_patch_record_against(&dir, &tree).is_ok());
        let _ = std::fs::remove_dir_all(&dir);
    }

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

        // A tree with a gap: 0001 and 0003 applied, not 0002 (0003 touches other lines), and no
        // record. 0003 reverting must not make 0002 count as applied.
        std::fs::write(
            dir.join("0003-c.patch"),
            make_patch(&scratch, "a.txt", v2x, v3),
        )
        .unwrap();
        let gap = "1\n2a\n3\n4\n5\n6\n7\n8d\n";
        let record = PathBuf::from(git(&src, &["rev-parse", "--absolute-git-dir"]).trim())
            .join("slean-lean-patches");
        std::fs::write(src.join("a.txt"), gap).unwrap();
        std::fs::remove_dir_all(&record).unwrap();
        apply_patches(&src, &dir).unwrap();
        assert_eq!(std::fs::read_to_string(src.join("a.txt")).unwrap(), v3);
        // The same gap under a record that claims all three: the record is not trusted.
        std::fs::write(src.join("a.txt"), gap).unwrap();
        apply_patches(&src, &dir).unwrap();
        assert_eq!(std::fs::read_to_string(src.join("a.txt")).unwrap(), v3);
        std::fs::remove_file(dir.join("0003-c.patch")).unwrap();
        apply_patches(&src, &dir).unwrap();
        assert_eq!(std::fs::read_to_string(src.join("a.txt")).unwrap(), v2x);

        // The tree edited where 0002 applies, so that no known version reverts: the patched
        // files go back to HEAD and the set is applied from scratch.
        let edited = "1\n2a\n3z\n4\n5\n6\n7\n8\n";
        std::fs::write(src.join("a.txt"), edited).unwrap();
        std::fs::write(
            dir.join("0002-b.patch"),
            make_patch(&scratch, "a.txt", v1, v2),
        )
        .unwrap();
        apply_patches(&src, &dir).unwrap();
        assert_eq!(std::fs::read_to_string(src.join("a.txt")).unwrap(), v2);
        assert_eq!(
            std::fs::read_to_string(src.join("other.txt")).unwrap(),
            "mine\n"
        );
        let _ = std::fs::remove_dir_all(&base);
    }
}
