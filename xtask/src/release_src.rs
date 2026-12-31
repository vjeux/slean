//! spec 035 FR4, DEC-9: the files a release takes from Lean's own source tarball (pinned and
//! verified by `lean_src`) rather than from a stock toolchain. Lean's install copies some of them
//! from its sources: `src/lean` (every `.lean` and `.md` file of its `src/`, for go-to-definition
//! into the core), `bin/leanmake`, `LICENSE`, `LICENSES` and the headers Lean writes by hand
//! (`include/lean/lean.h`, `lean_gmp.h`, `lean_libuv.h`). Its build fills in the others from
//! templates (`include/lean/config.h`, `version.h`, `share/lean/lean.mk`), and so does this module,
//! the way Lean's release build does, with one exception: `lean.mk` names the toolchain's own
//! `llvm-ar` (`leanmake` puts the toolchain's `bin` first on the path) where Lean's names the
//! `llvm-ar` of its build machine.

use crate::release::Platform;
use std::path::{Path, PathBuf};

/// The headers Lean's install copies from `src/include/lean` (spec 035 FR4).
const HEADERS: [&str; 3] = ["lean.h", "lean_gmp.h", "lean_libuv.h"];

/// The release paths this module writes; whatever a stock copy put there is removed first.
const OWNED: [&str; 10] = [
    "src/lean",
    "share/lean/lean.mk",
    "LICENSE",
    "LICENSES",
    "bin/leanmake",
    "include/lean/config.h",
    "include/lean/version.h",
    "include/lean/lean.h",
    "include/lean/lean_gmp.h",
    "include/lean/lean_libuv.h",
];

/// `template` with every `@NAME@` of `vars` replaced; a placeholder left over is an error, so a
/// Lean version whose templates grew one fails the build rather than shipping it unfilled.
pub(crate) fn fill(template: &str, vars: &[(&str, &str)]) -> Result<String, String> {
    let mut out = template.to_string();
    for (name, value) in vars {
        out = out.replace(&format!("@{name}@"), value);
    }
    let bytes = out.as_bytes();
    for (i, b) in bytes.iter().enumerate() {
        if *b != b'@' {
            continue;
        }
        let name: Vec<u8> = bytes[i + 1..]
            .iter()
            .take_while(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || **c == b'_')
            .copied()
            .collect();
        if !name.is_empty() && bytes.get(i + 1 + name.len()) == Some(&b'@') {
            return Err(format!(
                "a template's @{}@ has no value (spec 035 FR4)",
                String::from_utf8_lossy(&name)
            ));
        }
    }
    Ok(out)
}

/// The LLVM triple Lean's release build records for `platform` (`LEAN_PLATFORM_TARGET`).
fn platform_target(platform: Platform) -> &'static str {
    match platform {
        Platform::Linux => "x86_64-unknown-linux-gnu",
        Platform::LinuxAarch64 => "aarch64-unknown-linux-gnu",
        Platform::DarwinAarch64 => slean_base::lean_release::MAC_TARGET,
        Platform::Darwin => "x86_64-apple-darwin",
        Platform::Windows => "x86_64-w64-windows-gnu",
    }
}

/// Portable `include/lean/version.h` for slean's own header set (`SLEAN_HEADERS`), parameterized
/// by `lean` (`"4.36.0"`, `"4.37.0"`, `"4.34.0"`, …) rather than hard-coding minor `36`
/// (`spec 035 FR4`, `spec 036 FR3`).
pub fn slean_version_h(lean: &str) -> Result<String, String> {
    let (core, desc) = lean.split_once('-').unwrap_or((lean, ""));
    let parts: Vec<&str> = core.split('.').collect();
    let [major, minor, patch] = parts[..] else {
        return Err(format!("{lean}: not a Lean version"));
    };
    let mac = slean_base::lean_release::MAC_TARGET;
    Ok(format!(
        "/* slean: Lean v{lean}'s generated `version.h` (from `src/version.h.in`). */\n\
#pragma once\n\
#define LEAN_VERSION_MAJOR {major}\n\
#define LEAN_VERSION_MINOR {minor}\n\
#define LEAN_VERSION_PATCH {patch}\n\
#define LEAN_VERSION_IS_RELEASE 1\n\
\n\
// Additional version description like \"nightly-2018-03-11\"\n\
#define LEAN_SPECIAL_VERSION_DESC \"{desc}\"\n\
\n\
#define LEAN_VERSION_STRING \"{lean}\"\n\
\n\
#if defined(__x86_64__) && defined(__linux__)\n\
#define LEAN_PLATFORM_TARGET \"x86_64-unknown-linux-gnu\"\n\
#elif defined(__aarch64__) && defined(__linux__)\n\
#define LEAN_PLATFORM_TARGET \"aarch64-unknown-linux-gnu\"\n\
#elif defined(__aarch64__) && defined(__APPLE__)\n\
#define LEAN_PLATFORM_TARGET \"{mac}\"\n\
#elif defined(__x86_64__) && defined(__APPLE__)\n\
#define LEAN_PLATFORM_TARGET \"x86_64-apple-darwin\"\n\
#elif defined(_WIN32) && defined(__x86_64__)\n\
#define LEAN_PLATFORM_TARGET \"x86_64-w64-windows-gnu\"\n\
#else\n\
#error \"slean: unsupported platform\"\n\
#endif\n\
\n\
#define LEAN_MANUAL_ROOT \"https://lean-lang.org/doc/reference/{lean}/\"\n"
    ))
}

/// `src/version.h.in` filled in as Lean's release build does for `lean` (`4.36.0`, or `4.37.0-rc2`
/// with its special description) on `platform`.
pub fn version_h(template: &str, lean: &str, platform: Platform) -> Result<String, String> {
    let (core, desc) = lean.split_once('-').unwrap_or((lean, ""));
    let parts: Vec<&str> = core.split('.').collect();
    let [major, minor, patch] = parts[..] else {
        return Err(format!("{lean}: not a Lean version"));
    };
    let manual = format!("https://lean-lang.org/doc/reference/{lean}/");
    fill(
        template,
        &[
            ("LEAN_VERSION_MAJOR", major),
            ("LEAN_VERSION_MINOR", minor),
            ("LEAN_VERSION_PATCH", patch),
            ("LEAN_VERSION_IS_RELEASE", "1"),
            ("LEAN_SPECIAL_VERSION_DESC", desc),
            ("LEAN_VERSION_STRING", lean),
            ("LEAN_PLATFORM_TARGET", platform_target(platform)),
            ("LEAN_MANUAL_ROOT", &manual),
        ],
    )
}

/// `src/config.h.in` filled in as Lean's release build does: mimalloc on, not stage 0, and (Lean
/// v4.34 and before) no lazy reference counting.
pub fn config_h(template: &str) -> Result<String, String> {
    fill(
        template,
        &[
            ("LEAN_MIMALLOC", "#define LEAN_MIMALLOC"),
            ("LEAN_LAZY_RC", ""),
            ("LEAN_IS_STAGE0", "#define LEAN_IS_STAGE0 0"),
        ],
    )
}

/// `src/lean.mk.in` filled in as Lean's release build does on `platform` (`src/CMakeLists.txt`:
/// `LEAN_EXTRA_MAKE_OPTS` is `-DwarningAsError=true`, then `LEAN_EXTRA_OPTS`, which macOS's
/// multithreaded build gives a bigger thread stack), except that `LEAN_AR` is the toolchain's own
/// `llvm-ar`, found on the path `leanmake` sets, rather than a path of Lean's build machine.
pub fn lean_mk(template: &str, platform: Platform) -> Result<String, String> {
    let mut extra = " -Dinterpreter.prefer_native=false -Dpp.rawOnError=true".to_string();
    if matches!(platform, Platform::Darwin | Platform::DarwinAarch64) {
        extra.push_str(" -s40000");
    }
    let make_opts = format!(" -DwarningAsError=true {extra}");
    let (separator, system) = match platform {
        Platform::Linux | Platform::LinuxAarch64 => (":", "Linux"),
        Platform::Darwin | Platform::DarwinAarch64 => (":", "Darwin"),
        Platform::Windows => (";", "Windows"),
    };
    fill(
        template,
        &[
            ("CMAKE_AR", "llvm-ar"),
            ("LEAN_EXTRA_MAKE_OPTS", &make_opts),
            ("LEAN_PATH_SEPARATOR", separator),
            ("CMAKE_SYSTEM_NAME", system),
        ],
    )
}

/// The files of Lean's `src/` its install copies into `src/lean`: every `.lean` and `.md` file
/// (`install(DIRECTORY src/ FILES_MATCHING PATTERN "*.lean" PATTERN "*.md")`), relative to `src/`.
pub fn source_files(src: &Path) -> Result<Vec<PathBuf>, String> {
    fn walk(root: &Path, dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
        let entries = std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        for entry in entries {
            let entry = entry.map_err(|e| format!("{}: {e}", dir.display()))?;
            let path = entry.path();
            let kind = entry
                .file_type()
                .map_err(|e| format!("{}: {e}", path.display()))?;
            if kind.is_dir() {
                walk(root, &path, out)?;
            } else if kind.is_file() && path.extension().is_some_and(|x| x == "lean" || x == "md") {
                out.push(path.strip_prefix(root).unwrap_or(&path).to_path_buf());
            }
        }
        Ok(())
    }
    let mut out = Vec::new();
    walk(src, src, &mut out)?;
    out.sort();
    Ok(out)
}

fn copy(from: &Path, to: &Path) -> Result<(), String> {
    if let Some(parent) = to.parent() {
        std::fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    }
    std::fs::copy(from, to).map_err(|e| format!("{}: {e}", from.display()))?;
    Ok(())
}

fn write(to: &Path, text: &str) -> Result<(), String> {
    write_bytes(to, text.as_bytes())
}

fn write_bytes(to: &Path, text: &[u8]) -> Result<(), String> {
    if let Some(parent) = to.parent() {
        std::fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    }
    std::fs::write(to, text).map_err(|e| format!("{}: {e}", to.display()))
}

/// spec 035 FR4, DEC-9: slean's own headers, which a release of the default Lean version carries as its
/// `include/lean` (`engines/slean-rt/include/lean`, what slean's own C is compiled against): `lean.h`,
/// Lean v4.37.0's object layout (the branch's release), tags and inline functions allocating through slean-rt, with no
/// mimalloc, its `config.h` and `version.h`, and Lean's `lean_gmp.h` and `lean_libuv.h` as they are.
/// The other Lean versions' releases take Lean's, filled in from its sources.
pub const SLEAN_HEADERS: [(&str, &[u8]); 5] = [
    (
        "lean.h",
        include_bytes!("../../engines/slean-rt/include/lean/lean.h"),
    ),
    (
        "config.h",
        include_bytes!("../../engines/slean-rt/include/lean/config.h"),
    ),
    (
        "version.h",
        include_bytes!("../../engines/slean-rt/include/lean/version.h"),
    ),
    (
        "lean_gmp.h",
        include_bytes!("../../engines/slean-rt/include/lean/lean_gmp.h"),
    ),
    (
        "lean_libuv.h",
        include_bytes!("../../engines/slean-rt/include/lean/lean_libuv.h"),
    ),
];

fn read(path: &Path) -> Result<String, String> {
    std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))
}

/// spec 035 FR4, DEC-9: writes into `stage` (a release's toolchain directory) what it takes from
/// `source`, a verified extraction of Lean `lean`'s source tarball (`lean_src::ensure`), in place of
/// whatever a stock copy put there; returns how many files `src/lean` holds.
pub fn install(
    source: &Path,
    stage: &Path,
    lean: &str,
    platform: Platform,
) -> Result<usize, String> {
    // The default Lean version's `leanmake` is slean's own tool, staged with its binaries.
    let default = lean == crate::release::LEAN_VERSION;
    for rel in OWNED.iter().filter(|r| !(default && **r == "bin/leanmake")) {
        let path = stage.join(rel);
        if path.is_dir() {
            std::fs::remove_dir_all(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        } else if path.symlink_metadata().is_ok() {
            std::fs::remove_file(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        }
    }
    let src = source.join("src");
    let files = source_files(&src)?;
    for rel in &files {
        copy(&src.join(rel), &stage.join("src/lean").join(rel))?;
    }
    for rel in ["LICENSE", "LICENSES"] {
        copy(&source.join(rel), &stage.join(rel))?;
    }
    if !default {
        let leanmake = stage.join("bin/leanmake");
        copy(&src.join("bin/leanmake"), &leanmake)?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            std::fs::set_permissions(&leanmake, std::fs::Permissions::from_mode(0o755))
                .map_err(|e| format!("{}: {e}", leanmake.display()))?;
        }
    }
    if default {
        let dir = stage.join("include/lean");
        std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        for (name, bytes) in SLEAN_HEADERS {
            let to = dir.join(name);
            if name == "version.h" {
                write(&to, &slean_version_h(lean)?)?;
            } else {
                std::fs::write(&to, bytes).map_err(|e| format!("{}: {e}", to.display()))?;
            }
        }
        // slean's Lean header includes no mimalloc: a stock copy's (Windows') header goes too.
        let mimalloc = stage.join("include/lean/mimalloc.h");
        if mimalloc.symlink_metadata().is_ok() {
            std::fs::remove_file(&mimalloc).map_err(|e| format!("{}: {e}", mimalloc.display()))?;
        }
    } else {
        for h in HEADERS {
            copy(
                &src.join("include/lean").join(h),
                &stage.join("include/lean").join(h),
            )?;
        }
        write(
            &stage.join("include/lean/config.h"),
            &config_h(&read(&src.join("config.h.in"))?)?,
        )?;
        write(
            &stage.join("include/lean/version.h"),
            &version_h(&read(&src.join("version.h.in"))?, lean, platform)?,
        )?;
    }
    write(
        &stage.join("share/lean/lean.mk"),
        &lean_mk(&read(&src.join("lean.mk.in"))?, platform)?,
    )?;
    Ok(files.len())
}

/// spec 035 FR4, DEC-9: an upstream release asset a release carries, pinned by SHA-256: the
/// archive at `url`, and in it the file `member`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Asset {
    pub url: &'static str,
    pub sha256: &'static str,
    pub member: &'static str,
}

/// `asset`'s archive, fetched (with curl) and verified into `cache`, or found there verified.
fn fetch_archive(asset: &Asset, cache: &Path) -> Result<PathBuf, String> {
    let dir = cache.join(asset.sha256);
    let name = asset.url.rsplit('/').next().unwrap_or("asset");
    let archive = dir.join(name);
    let verified = |p: &Path| -> bool {
        std::fs::read(p).is_ok_and(|b| {
            use sha2::Digest;
            crate::release::hex(&sha2::Sha256::digest(&b)) == asset.sha256
        })
    };
    if !verified(&archive) {
        std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        let part = dir.join(format!("{name}.part.{}", std::process::id()));
        slean_pack::cdn::curl(Path::new("curl"), asset.url, &part, false)?;
        if !verified(&part) {
            let _ = std::fs::remove_file(&part);
            return Err(format!(
                "spec 035 FR4: {} does not have its pinned SHA-256 {}",
                asset.url, asset.sha256
            ));
        }
        std::fs::rename(&part, &archive).map_err(|e| format!("{}: {e}", archive.display()))?;
    }
    Ok(archive)
}

/// Where the pinned assets of other projects are kept: `~/.cache/slean/release-deps` (`HOME`, or on
/// Windows `USERPROFILE` when no `HOME` is set).
pub(crate) fn deps_cache() -> Result<PathBuf, String> {
    let home = std::env::var_os("HOME")
        .or_else(|| std::env::var_os("USERPROFILE"))
        .ok_or("neither HOME nor USERPROFILE is set")?;
    Ok(PathBuf::from(home).join(".cache/slean/release-deps"))
}

/// `asset`'s archive, fetched and verified, from the cache of what releases need.
pub(crate) fn fetched(asset: &Asset) -> Result<PathBuf, String> {
    fetch_archive(asset, &deps_cache()?)
}

/// spec 035 FR4, FR11, DEC-9: LLVM-MinGW's UCRT release for x86_64 (mstorsjo/llvm-mingw, LLVM
/// 23.1.8), pinned, the one the release workflow builds slean with (`release llvm-mingw`): the C
/// compiler, linker and archiver a Windows release bundles, the MinGW-w64 C runtime and import
/// libraries they link with, and clang's headers and builtins, in place of the stock toolchain's
/// (which Lean's build takes from leanprover/lean-llvm and MSYS2's clang64).
pub struct Bundle {
    pub url: &'static str,
    pub sha256: &'static str,
    /// The archive's top-level directory.
    pub root: &'static str,
}

pub const LLVM_MINGW: Bundle = Bundle {
    url: "https://github.com/mstorsjo/llvm-mingw/releases/download/20261215/llvm-mingw-20261215-ucrt-x86_64.zip",
    sha256: "3a8a99a53ba23f48e8f9c41214e3170a97aeb1b0b7d9dd2eb4e2c514669a2797",
    root: "llvm-mingw-20261215-ucrt-x86_64",
};

/// spec 035 FR11: LLVM-MinGW's runtime DLLs, which slean's own Windows binaries load (`lean.exe` and
/// the tools linked to it, the DLLs of FR10: Rust's gnullvm target links libunwind, its C++ libc++)
/// and the compiler's too: a Windows toolchain's `bin` carries them beside the binaries, where
/// Windows finds a program's DLLs (the same bytes as the target's `x86_64-w64-mingw32/bin` copies).
pub const MINGW_RUNTIME: [&str; 3] = ["libc++.dll", "libunwind.dll", "libwinpthread-1.dll"];

/// LLVM-MinGW's binaries a Windows release carries (`from`, `to`) besides [`MINGW_RUNTIME`]: the
/// driver, linker and archiver and the other DLLs they load (their import tables: libclang-cpp,
/// libLLVM-23), and the driver's configuration files, which clang reads from its own directory for
/// its default target (x86_64-w64-windows-gnu): LLVM-MinGW's runtime, unwinder, C++ library and
/// linker (`-rtlib=compiler-rt -unwindlib=libunwind -stdlib=libc++ -fuse-ld=lld`). Without them it
/// links MinGW's libgcc (`-lgcc -lgcc_eh`), which LLVM-MinGW has none of.
const MINGW_BIN: [(&str, &str); 8] = [
    ("bin/clang-23.exe", "bin/clang.exe"),
    ("bin/ld.lld.exe", "bin/ld.lld.exe"),
    ("bin/llvm-ar.exe", "bin/llvm-ar.exe"),
    ("bin/libclang-cpp.dll", "bin/libclang-cpp.dll"),
    ("bin/libLLVM-23.dll", "bin/libLLVM-23.dll"),
    (
        "bin/x86_64-w64-windows-gnu.cfg",
        "bin/x86_64-w64-windows-gnu.cfg",
    ),
    (
        "bin/x86_64-pc-windows-gnu.cfg",
        "bin/x86_64-pc-windows-gnu.cfg",
    ),
    (MINGW_CONFIG, MINGW_CONFIG),
];

/// The driver's configuration file that the others of [`MINGW_BIN`] read, too.
const MINGW_CONFIG: &str = "bin/mingw32-common.cfg";

/// spec 035 FR11: what that says besides: the linker looks in the toolchain's own `lib`, last of all. The driver takes the directory of a MinGW whose `gcc`
/// is on the `PATH` for its system's, unless it's told one, and has the C library's headers from there, as official Lean's; but gcc's MinGW has no `libunwind`. (`$`: behind what the command line says,
/// and only where something is linked. The directory as an argument of its own, since it may have a comma in its name.)
const MINGW_LOOKS_HERE: &str = "$-Xlinker\n$-L<CFGDIR>/../lib\n";

/// spec 035 FR11: copies [`MINGW_RUNTIME`] from the extracted LLVM-MinGW `root` ([`llvm_mingw`]) into
/// `bin`, a Windows toolchain's or release's, so that its binaries run with nothing else on `PATH`;
/// returns how many it wrote.
pub fn install_mingw_runtime(root: &Path, bin: &Path) -> Result<usize, String> {
    for dll in MINGW_RUNTIME {
        copy(&root.join("bin").join(dll), &bin.join(dll))?;
    }
    Ok(MINGW_RUNTIME.len())
}

/// LLVM-MinGW's `x86_64-w64-mingw32/lib` files a Windows release carries in `lib`, where leanc's
/// `--sysroot ROOT -L ROOT/lib` finds them: the C runtime's objects and every library slean's link
/// lines name or MinGW's driver adds (the stock release's, without GMP, libuv and OpenSSL, which
/// slean links none of, and with `libntdll.a` and `libsynchronization.a`, FR11).
const MINGW_LIBS: [&str; 31] = [
    "crt2.o",
    "crtbegin.o",
    "crtend.o",
    "dllcrt2.o",
    "libadvapi32.a",
    "libbcrypt.a",
    "libc++.a",
    "libc++abi.a",
    "libcrypt32.a",
    "libdbghelp.a",
    "libgdi32.a",
    "libicu.a",
    "libiphlpapi.a",
    "libkernel32.a",
    "libm.a",
    "libmingw32.a",
    "libmingwex.a",
    "libmoldname.a",
    "libmsvcrt.a",
    "libntdll.a",
    "libole32.a",
    "libpsapi.a",
    "libpthread.a",
    "libpthread.dll.a",
    "libshell32.a",
    "libsynchronization.a",
    "libucrtbase.a",
    "libunwind.a",
    "libuser32.a",
    "libuserenv.a",
    "libws2_32.a",
];

/// clang's compiler-rt builtins, where clang looks for them beside its `bin`.
const MINGW_BUILTINS: &str = "lib/clang/23/lib/windows/libclang_rt.builtins-x86_64.a";

/// clang's headers `lean.h` includes (Lean's `script/prepare-llvm-mingw.sh`:
/// `{std*,__std*,limits,float,__float*}.h`), found in this directory of LLVM-MinGW.
const MINGW_HEADERS: &str = "lib/clang/23/include";

/// `include/clang/windows.h`: the one Windows declaration `lean.h` needs, as Lean's
/// `script/prepare-llvm-mingw.sh` writes it (Lean v4.36.0, Apache 2.0).
const WINDOWS_H: &str = "
// https://docs.microsoft.com/en-us/windows/win32/api/errhandlingapi/nf-errhandlingapi-seterrormode
#define SEM_FAILCRITICALERRORS 0x0001
__declspec(dllimport) __stdcall unsigned int SetErrorMode(unsigned int uMode);
// https://docs.microsoft.com/en-us/windows/console/setconsoleoutputcp
#define CP_UTF8 65001
__declspec(dllimport) __stdcall int SetConsoleOutputCP(unsigned int wCodePageID);
";

/// Whether `name` is one of the headers Lean's script copies from clang's.
fn wanted_header(name: &str) -> bool {
    let Some(stem) = name.strip_suffix(".h") else {
        return false;
    };
    stem.starts_with("std")
        || stem.starts_with("__std")
        || stem == "limits"
        || stem == "float"
        || stem.starts_with("__float")
}

/// spec 035 FR4, FR11, DEC-9: a Windows `stage`'s C toolchain from LLVM-MinGW, extracted at `root`
/// (its top-level directory): what a stock copy bundled is removed (the compiler, linker,
/// archiver and their DLLs, zlib, every file of `lib` itself, clang's headers and runtime, and the
/// third-party tools stock Lean bundles) and LLVM-MinGW's files go in its place. Returns how many
/// files were written.
pub fn layout_llvm_mingw(root: &Path, stage: &Path) -> Result<usize, String> {
    let io = |p: &Path, e: std::io::Error| format!("{}: {e}", p.display());
    for b in [
        "clang.exe",
        "ld.lld.exe",
        "lld.exe",
        "llvm-ar.exe",
        "libc++.dll",
        "libclang-cpp.dll",
        "libLLVM-23.dll",
        "zlib1.dll",
        "lean4lean.exe",
        "nanoda_bin.exe",
        "con-leche.exe",
        "con-ron.exe",
        "leanchecker-paranoid.exe",
    ] {
        let p = stage.join("bin").join(b);
        if p.symlink_metadata().is_ok() {
            std::fs::remove_file(&p).map_err(|e| io(&p, e))?;
        }
    }
    for d in ["include/clang", "lib/clang"] {
        let p = stage.join(d);
        if p.exists() {
            std::fs::remove_dir_all(&p).map_err(|e| io(&p, e))?;
        }
    }
    let lib = stage.join("lib");
    if lib.is_dir() {
        for e in std::fs::read_dir(&lib).map_err(|e| io(&lib, e))? {
            let p = e.map_err(|e| io(&lib, e))?.path();
            if !p.is_dir() {
                std::fs::remove_file(&p).map_err(|e| io(&p, e))?;
            }
        }
    }
    let mut written = 0;
    for (from, to) in MINGW_BIN {
        copy(&root.join(from), &stage.join(to))?;
        written += 1;
    }
    let config = stage.join(MINGW_CONFIG);
    let says = std::fs::read_to_string(&config).map_err(|e| io(&config, e))?;
    write(&config, &format!("{}\n{MINGW_LOOKS_HERE}", says.trim_end()))?;
    written += install_mingw_runtime(root, &stage.join("bin"))?;
    for l in MINGW_LIBS {
        copy(
            &root.join("x86_64-w64-mingw32/lib").join(l),
            &stage.join("lib").join(l),
        )?;
        written += 1;
    }
    copy(&root.join(MINGW_BUILTINS), &stage.join(MINGW_BUILTINS))?;
    written += 1;
    let headers = root.join(MINGW_HEADERS);
    let mut names: Vec<String> = std::fs::read_dir(&headers)
        .map_err(|e| io(&headers, e))?
        .filter_map(|e| e.ok())
        .filter(|e| e.path().is_file())
        .map(|e| e.file_name().to_string_lossy().to_string())
        .filter(|n| wanted_header(n))
        .collect();
    names.sort();
    if !names.iter().any(|n| n == "stdint.h") {
        return Err(format!(
            "{}: no stdint.h (spec 035 FR11)",
            headers.display()
        ));
    }
    for n in &names {
        copy(&headers.join(n), &stage.join("include/clang").join(n))?;
        written += 1;
    }
    write(&stage.join("include/clang/windows.h"), WINDOWS_H)?;
    Ok(written + 1)
}

/// Extracts `members` (paths in the archive; a directory's whole contents) of the zip `archive`
/// into `out`: with Windows' own `tar` (bsdtar, which reads zip; not a POSIX shell's GNU tar), or
/// `unzip` elsewhere.
pub(crate) fn extract_zip(archive: &Path, out: &Path, members: &[String]) -> Result<(), String> {
    std::fs::create_dir_all(out).map_err(|e| format!("{}: {e}", out.display()))?;
    let mut cmd = if cfg!(windows) {
        let sys = std::env::var("SystemRoot").unwrap_or_else(|_| r"C:\Windows".into());
        let mut c = std::process::Command::new(format!(r"{sys}\System32\tar.exe"));
        c.arg("-xf").arg(archive).arg("-C").arg(out).args(members);
        c
    } else {
        let mut c = std::process::Command::new("unzip");
        c.args(["-q", "-o"]).arg(archive);
        // A member whose last component has no extension is a directory: its contents.
        c.args(members.iter().map(|m| {
            if m.rsplit('/').next().is_some_and(|last| last.contains('.')) {
                m.clone()
            } else {
                format!("{m}/*")
            }
        }));
        c.arg("-d").arg(out);
        c
    };
    let st = cmd
        .status()
        .map_err(|e| format!("extracting {}: {e}", archive.display()))?;
    if !st.success() {
        return Err(format!("extracting {}: {st}", archive.display()));
    }
    Ok(())
}

/// spec 035 FR4, FR11, DEC-9: LLVM-MinGW fetched (pinned, cached under
/// `~/.cache/slean/release-deps`) and extracted; returns its top-level directory.
pub fn llvm_mingw() -> Result<PathBuf, String> {
    let cache = deps_cache()?;
    let b = &LLVM_MINGW;
    let asset = Asset {
        url: b.url,
        sha256: b.sha256,
        member: "",
    };
    let archive = fetch_archive(&asset, &cache)?;
    let out = archive.with_extension("x");
    let root = out.join(b.root);
    // An extraction from before a member was taken is extracted again.
    let complete = root.join(MINGW_BUILTINS).is_file()
        && MINGW_RUNTIME
            .iter()
            .all(|d| root.join("bin").join(d).is_file())
        && MINGW_BIN.iter().all(|(f, _)| root.join(f).is_file());
    if !complete {
        let mut members: Vec<String> = MINGW_BIN
            .iter()
            .map(|(f, _)| f.to_string())
            .chain(MINGW_RUNTIME.iter().map(|d| format!("bin/{d}")))
            .chain(
                MINGW_LIBS
                    .iter()
                    .map(|l| format!("x86_64-w64-mingw32/lib/{l}")),
            )
            .chain([MINGW_BUILTINS.to_string(), MINGW_HEADERS.to_string()])
            .collect();
        for m in members.iter_mut() {
            *m = format!("{}/{m}", b.root);
        }
        extract_zip(&archive, &out, &members)?;
    }
    Ok(root)
}

/// spec 035 FR42: [`LLVM_MINGW`] whole, its headers and libraries for a program for Windows that is made elsewhere, in `dir`.
pub(crate) fn unpack_llvm_mingw(dir: &Path) -> Result<(), String> {
    let b = &LLVM_MINGW;
    let archive = fetched(&Asset {
        url: b.url,
        sha256: b.sha256,
        member: "",
    })?;
    extract_zip(&archive, dir, &[])?;
    let io = |p: &Path, e: std::io::Error| format!("{}: {e}", p.display());
    let root = dir.join(b.root);
    for entry in std::fs::read_dir(&root).map_err(|e| io(&root, e))? {
        let from = entry.map_err(|e| io(&root, e))?.path();
        // (its programs are Windows', and a kit has its own in `bin`)
        if from.file_name().is_some_and(|n| n == "bin") {
            continue;
        }
        let to = dir.join(from.file_name().unwrap_or_default());
        std::fs::rename(&from, &to).map_err(|e| io(&from, e))?;
    }
    std::fs::remove_dir_all(&root).map_err(|e| io(&root, e))
}

/// spec 035 FR11, DEC-9: a Windows toolchain's (or release's) C toolchain in `dir`, from the pinned
/// LLVM-MinGW ([`llvm_mingw`], [`layout_llvm_mingw`]: the compiler, linker and archiver, the C
/// runtime and libraries, the runtime DLLs slean's binaries load), and the executables' manifest
/// library built from Lean's `src/shell` in `lean_source` ([`build_manifest_lib`]): what `leanc` and
/// Lake link a program with on Windows, with nothing from a stock release. Returns how many files
/// the layout wrote.
pub fn install_windows_c_toolchain(dir: &Path, lean_source: &Path) -> Result<usize, String> {
    let mingw = llvm_mingw()?;
    let n = layout_llvm_mingw(&mingw, dir)?;
    build_manifest_lib(dir, lean_source)?;
    Ok(n)
}

/// spec 035 FR11, DEC-9: `release llvm-mingw --out DIR`: [`LLVM_MINGW`] fetched (pinned) and extracted
/// whole into `out`; returns its `bin` directory (for `$GITHUB_PATH`), so the release workflow builds
/// slean for Windows with the LLVM-MinGW a Windows release bundles.
pub fn llvm_mingw_bin(out: &Path) -> Result<PathBuf, String> {
    let b = &LLVM_MINGW;
    let asset = Asset {
        url: b.url,
        sha256: b.sha256,
        member: "",
    };
    let archive = fetch_archive(&asset, &deps_cache()?)?;
    let root = out.join(b.root);
    if !root.join("bin/clang.exe").is_file() {
        extract_zip(&archive, out, &[])?;
    }
    if !root.join("bin/clang.exe").is_file() {
        return Err(format!(
            "{}: no bin/clang.exe (spec 035 FR11)",
            root.display()
        ));
    }
    Ok(root.join("bin"))
}

/// spec 035 FR11: the object file with the manifest that each of Lean's programs for Windows has: that it speaks UTF-8 where a program's functions
/// take the system's own letters (C code's `fopen`), and is made for the systems that there are. Lean's `src/shell/app.manifest`, as its `manifest.rc` names that: the
/// program's own (`CREATEPROCESS_MANIFEST_RESOURCE_ID`, `RT_MANIFEST`).
pub fn write_manifest_object(lean_source: &Path, obj: &Path) -> Result<(), String> {
    let shell = lean_source.join("src/shell");
    let read = |name: &str| {
        let path = shell.join(name);
        std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))
    };
    let names = read("manifest.rc")?;
    let said: Vec<&str> = names.split(' ').filter(|w| !w.is_empty()).collect();
    let is_it = |w: &&str| !w.starts_with("/*") && !w.ends_with("*/") && !w.contains('_');
    let said: Vec<&str> = said.into_iter().filter(is_it).map(str::trim).collect();
    if said != ["1", "24", "\"app.manifest\""] {
        return Err(format!("src/shell/manifest.rc isn't what it was: {names}"));
    }
    write_bytes(obj, &manifest_object(read("app.manifest")?.as_bytes()))
}

/// spec 035 FR11, DEC-9: `lib/lean/libleanmanifest.a`, which every Windows executable that leanc links gets ([`write_manifest_object`]). In place of a stock copy's.
pub fn build_manifest_lib(stage: &Path, lean_source: &Path) -> Result<(), String> {
    let tmp = stage.with_extension("manifest");
    let _ = std::fs::remove_dir_all(&tmp);
    let obj = tmp.join("manifest.o");
    write_manifest_object(lean_source, &obj)?;
    let lib = stage.join(crate::shared_lib::MANIFEST);
    let _ = std::fs::remove_file(&lib);
    let mut ar = std::process::Command::new("llvm-ar");
    let status = ar.arg("rcs").arg(&lib).arg(&obj).status();
    let status = status.map_err(|e| format!("llvm-ar: {e}"))?;
    if !status.success() {
        return Err(format!("llvm-ar rcs {}: {status}", lib.display()));
    }
    let _ = std::fs::remove_dir_all(&tmp);
    Ok(())
}

/// The object file that a resource compiler makes of the manifest `text`: a directory of one type, one name and one language
/// (American English), and the text, which the directory names by its place in the program.
fn manifest_object(text: &[u8]) -> Vec<u8> {
    const RT_MANIFEST: u32 = 24;
    const LANGUAGE: u32 = 0x409;
    const IS_A_DIRECTORY: u32 = 1 << 31;
    const HEAD: usize = 20 + 2 * 40;
    const DIRECTORY: usize = 3 * 24 + 16;
    const RELOCATION: usize = 10;
    let padded = text.len().next_multiple_of(8);
    let mut b: Vec<u8> = Vec::new();
    let words = |b: &mut Vec<u8>, of: &[u32]| b.extend(of.iter().flat_map(|w| w.to_le_bytes()));
    let halves = |b: &mut Vec<u8>, of: &[u16]| b.extend(of.iter().flat_map(|w| w.to_le_bytes()));
    let of = |n: usize| n as u32; // fits: a manifest's size
    let data = HEAD + DIRECTORY + RELOCATION + 2;
    // the file's head: x86-64, two sections, two symbols
    halves(&mut b, &[0x8664, 2]);
    words(&mut b, &[0, of(data + padded), 2]);
    halves(&mut b, &[0, 0]);
    // each section's: initialized data that is read
    for (name, size, at, relocations) in [
        (*b".rsrc$01", DIRECTORY, HEAD, 1u16),
        (*b".rsrc$02", padded, data, 0),
    ] {
        b.extend(name);
        let relocation = if relocations == 0 {
            0
        } else {
            HEAD + DIRECTORY
        };
        words(&mut b, &[0, 0, of(size), of(at), of(relocation), 0]);
        halves(&mut b, &[relocations, 0]);
        words(&mut b, &[0x4000_0040]);
    }
    // a type, its names, that one's languages: each a head and one entry
    for (id, to) in [
        (RT_MANIFEST, 24 | IS_A_DIRECTORY),
        (1, 48 | IS_A_DIRECTORY),
        (LANGUAGE, 72),
    ] {
        words(&mut b, &[0, 0, 0]);
        halves(&mut b, &[0, 1]);
        words(&mut b, &[id, to]);
    }
    words(&mut b, &[0, of(text.len()), 0, 0]);
    // the first of those is the text's place in the program: that of the second symbol
    words(&mut b, &[72, 1]);
    halves(&mut b, &[3, 0]);
    b.extend(text);
    b.resize(data + padded, 0);
    // the symbols, each at the start of its section, and an empty table of long names
    for (name, section) in [(*b".rsrc$01", 1u16), (*b"$R000000", 2)] {
        b.extend(name);
        words(&mut b, &[0]);
        halves(&mut b, &[section, 0]);
        b.extend([3, 0]);
    }
    words(&mut b, &[4]);
    b
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 035 FR11, FR42: the manifest's object file is one that a linker for Windows takes: the resource is a program's own
    /// manifest, and its place is asked of the linker. (These are the bytes that llvm-windres 23 writes, but for a symbol that
    /// says nothing, `@feat.00`.)
    #[test]
    fn the_manifest_is_a_program_s_resource() {
        use object::read::{Object as _, ObjectSection as _, ObjectSymbol as _};
        let text = b"<assembly/>";
        let bytes = manifest_object(text);
        let file = object::File::parse(&*bytes).unwrap();
        assert_eq!(file.architecture(), object::Architecture::X86_64);
        let section = |name: &str| file.section_by_name(name).unwrap();
        let directory = section(".rsrc$01");
        let data = directory.data().unwrap();
        let word = |at: usize| u32::from_le_bytes(data[at..at + 4].try_into().unwrap());
        assert_eq!([word(16), word(40), word(64)], [24, 1, 0x409]);
        assert_eq!(
            [word(20), word(44), word(68)],
            [(1 << 31) + 24, (1 << 31) + 48, 72]
        );
        assert_eq!((data.len(), word(72), word(76)), (88, 0, 11));
        let relocations: Vec<_> = directory.relocations().collect();
        let [(72, place)] = &relocations[..] else {
            panic!("{relocations:?}")
        };
        let object::RelocationTarget::Symbol(of) = place.target() else {
            panic!("{place:?}")
        };
        let symbol = file.symbol_by_index(of).unwrap();
        assert_eq!(
            (symbol.address(), symbol.section_index()),
            (0, Some(section(".rsrc$02").index()))
        );
        assert_eq!(
            section(".rsrc$02").data().unwrap(),
            b"<assembly/>\0\0\0\0\0"
        );
    }

    /// spec 035 FR4, FR11, DEC-9: a Windows release's C toolchain is LLVM-MinGW's: its driver (as
    /// `clang.exe`), linker, archiver and their DLLs, the C runtime's objects and the libraries in
    /// `lib`, clang's builtins and the headers Lean's script picks (no others), and Lean's
    /// `windows.h`. The stock copy's compiler, lld, zlib, every file of `lib` itself, clang's old
    /// headers and the third-party tools go; slean's tools, `lib/lean` and `include/lean` stay.
    #[test]
    fn a_windows_release_takes_its_c_toolchain_from_llvm_mingw() {
        let base = std::env::temp_dir().join(format!("slean-mingw-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let (root, stage) = (base.join("llvm-mingw"), base.join("stage"));
        for (from, _) in MINGW_BIN {
            write(&root.join(from), from).unwrap();
        }
        for d in MINGW_RUNTIME {
            write(&root.join("bin").join(d), d).unwrap();
        }
        for l in MINGW_LIBS {
            write(&root.join("x86_64-w64-mingw32/lib").join(l), l).unwrap();
        }
        write(&root.join(MINGW_BUILTINS), "builtins").unwrap();
        for h in [
            "stdint.h",
            "stddef.h",
            "__stddef_size_t.h",
            "limits.h",
            "float.h",
            "__float_float.h",
            "immintrin.h",
            "arm_neon.h",
        ] {
            write(&root.join(MINGW_HEADERS).join(h), h).unwrap();
        }
        for f in [
            "bin/clang.exe",
            "bin/lld.exe",
            "bin/zlib1.dll",
            "bin/lean4lean.exe",
            "bin/lean.exe",
            "lib/libgmp.a",
            "lib/libkernel32.a",
            "lib/lean/libInit.a",
            "include/clang/old.h",
            "include/lean/lean.h",
        ] {
            write(&stage.join(f), "stock").unwrap();
        }
        let n = layout_llvm_mingw(&root, &stage).unwrap();
        assert_eq!(
            n,
            MINGW_BIN.len() + MINGW_RUNTIME.len() + MINGW_LIBS.len() + 1 + 6 + 1
        );
        // The runtime DLLs slean's binaries load are in `bin`, beside them.
        for d in MINGW_RUNTIME {
            assert_eq!(
                std::fs::read_to_string(stage.join("bin").join(d))
                    .ok()
                    .as_deref(),
                Some(d)
            );
        }
        let read = |f: &str| std::fs::read_to_string(stage.join(f)).ok();
        assert_eq!(read("bin/clang.exe").as_deref(), Some("bin/clang-23.exe"));
        // The driver's configuration for its default target, beside it (no libgcc).
        assert_eq!(
            read("bin/x86_64-w64-windows-gnu.cfg").as_deref(),
            Some("bin/x86_64-w64-windows-gnu.cfg")
        );
        assert_eq!(
            read("bin/mingw32-common.cfg").as_deref(),
            Some("bin/mingw32-common.cfg\n$-Xlinker\n$-L<CFGDIR>/../lib\n")
        );
        assert_eq!(read("lib/libkernel32.a").as_deref(), Some("libkernel32.a"));
        assert_eq!(read("lib/libntdll.a").as_deref(), Some("libntdll.a"));
        assert_eq!(read(MINGW_BUILTINS).as_deref(), Some("builtins"));
        assert_eq!(
            read("include/clang/__float_float.h").as_deref(),
            Some("__float_float.h")
        );
        assert_eq!(read("include/clang/windows.h").as_deref(), Some(WINDOWS_H));
        for gone in [
            "bin/lld.exe",
            "bin/zlib1.dll",
            "bin/lean4lean.exe",
            "lib/libgmp.a",
            "include/clang/old.h",
            "include/clang/immintrin.h",
            "include/clang/arm_neon.h",
        ] {
            assert!(read(gone).is_none(), "{gone}");
        }
        for kept in ["bin/lean.exe", "lib/lean/libInit.a", "include/lean/lean.h"] {
            assert_eq!(read(kept).as_deref(), Some("stock"), "{kept}");
        }
        std::fs::remove_file(root.join(MINGW_HEADERS).join("stdint.h")).unwrap();
        assert!(layout_llvm_mingw(&root, &stage).is_err(), "no stdint.h");
        let _ = std::fs::remove_dir_all(&base);
    }

    /// spec 035 FR4: Lean v4.37.0's `version.h.in` and `config.h.in` filled in for Linux are the
    /// files of Lean's own v4.37.0 Linux release, byte for byte; a release candidate gets its special
    /// description, and a placeholder the module does not know fails.
    #[test]
    fn headers_are_filled_in_as_leans_release_build_does() {
        let version_in = "#pragma once\n#define LEAN_VERSION_MAJOR @LEAN_VERSION_MAJOR@\n#define LEAN_VERSION_MINOR @LEAN_VERSION_MINOR@\n#define LEAN_VERSION_PATCH @LEAN_VERSION_PATCH@\n#define LEAN_VERSION_IS_RELEASE @LEAN_VERSION_IS_RELEASE@\n\n// Additional version description like \"nightly-2018-03-11\"\n#define LEAN_SPECIAL_VERSION_DESC \"@LEAN_SPECIAL_VERSION_DESC@\"\n\n#define LEAN_VERSION_STRING \"@LEAN_VERSION_STRING@\"\n\n#define LEAN_PLATFORM_TARGET \"@LEAN_PLATFORM_TARGET@\"\n\n#define LEAN_MANUAL_ROOT \"@LEAN_MANUAL_ROOT@\"\n";
        let stock = "#pragma once\n#define LEAN_VERSION_MAJOR 4\n#define LEAN_VERSION_MINOR 37\n#define LEAN_VERSION_PATCH 0\n#define LEAN_VERSION_IS_RELEASE 1\n\n// Additional version description like \"nightly-2018-03-11\"\n#define LEAN_SPECIAL_VERSION_DESC \"\"\n\n#define LEAN_VERSION_STRING \"4.37.0\"\n\n#define LEAN_PLATFORM_TARGET \"x86_64-unknown-linux-gnu\"\n\n#define LEAN_MANUAL_ROOT \"https://lean-lang.org/doc/reference/4.37.0/\"\n";
        assert_eq!(
            version_h(version_in, "4.37.0", Platform::Linux).unwrap(),
            stock
        );
        let rc = version_h(version_in, "4.37.0-rc2", Platform::DarwinAarch64).unwrap();
        assert!(
            rc.contains("#define LEAN_SPECIAL_VERSION_DESC \"rc2\"\n"),
            "{rc}"
        );
        assert!(
            rc.contains("#define LEAN_VERSION_STRING \"4.37.0-rc2\"\n"),
            "{rc}"
        );
        assert!(rc.contains("\"arm64-apple-darwin2"), "{rc}");
        assert!(version_h(version_in, "4.37", Platform::Linux).is_err());
        let config_in =
            "#pragma once\n#include <lean/version.h>\n\n@LEAN_MIMALLOC@\n@LEAN_IS_STAGE0@\n";
        assert_eq!(
            config_h(config_in).unwrap(),
            "#pragma once\n#include <lean/version.h>\n\n#define LEAN_MIMALLOC\n#define LEAN_IS_STAGE0 0\n"
        );
        // Lean v4.34's template, with its lazy reference counting left undefined.
        assert_eq!(
            config_h("@LEAN_MIMALLOC@\n@LEAN_LAZY_RC@\n@LEAN_IS_STAGE0@\n").unwrap(),
            "#define LEAN_MIMALLOC\n\n#define LEAN_IS_STAGE0 0\n"
        );
        assert!(config_h("@LEAN_SOMETHING_NEW@\n").is_err());
    }

    /// spec 035 FR4: `lean.mk` gets Lean's release options and its platform's separator and system
    /// name, with the toolchain's own `llvm-ar` rather than a build machine's; make's own `@` and `$@`
    /// are not placeholders.
    #[test]
    fn lean_mk_is_filled_in_with_no_build_machine_path() {
        let template = "LEAN_AR = @CMAKE_AR@\nLEAN_OPTS += @LEAN_EXTRA_MAKE_OPTS@\nexport LEAN_PATH += @LEAN_PATH_SEPARATOR@$(OLEAN_OUT)\nifeq (@CMAKE_SYSTEM_NAME@, Windows)\n\t@rm -f $@\n\t@$(LEAN_AR) rcs $@ @$@.in\n";
        let linux = lean_mk(template, Platform::Linux).unwrap();
        assert_eq!(
            linux,
            "LEAN_AR = llvm-ar\nLEAN_OPTS +=  -DwarningAsError=true  -Dinterpreter.prefer_native=false -Dpp.rawOnError=true\nexport LEAN_PATH += :$(OLEAN_OUT)\nifeq (Linux, Windows)\n\t@rm -f $@\n\t@$(LEAN_AR) rcs $@ @$@.in\n"
        );
        let mac = lean_mk(template, Platform::DarwinAarch64).unwrap();
        assert!(mac.contains("-Dpp.rawOnError=true -s40000\n"), "{mac}");
        assert!(mac.contains("ifeq (Darwin, Windows)"), "{mac}");
        let windows = lean_mk(template, Platform::Windows).unwrap();
        assert!(windows.contains("LEAN_PATH += ;$(OLEAN_OUT)"), "{windows}");
        assert!(windows.contains("ifeq (Windows, Windows)"), "{windows}");
    }

    /// spec 035 FR4, DEC-9: a release of the default Lean version carries slean's own headers
    /// ([`SLEAN_HEADERS`]) byte for byte, no mimalloc header (a stock copy's goes) and slean's own
    /// `leanmake`; another version's headers and `leanmake` are Lean's own, from its sources.
    #[test]
    fn the_default_versions_headers_are_sleans_own_with_no_mimalloc() {
        let base = std::env::temp_dir().join(format!("slean-release-hdr-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let (source, stage) = (base.join("src-tree"), base.join("stage"));
        let src = source.join("src");
        for f in ["LICENSE", "LICENSES"] {
            write(&source.join(f), "license").unwrap();
        }
        for f in ["Init.lean", "bin/leanmake"] {
            write(&src.join(f), "x").unwrap();
        }
        for h in HEADERS {
            write(&src.join("include/lean").join(h), &format!("lean's {h}")).unwrap();
        }
        write(
            &src.join("config.h.in"),
            "@LEAN_MIMALLOC@\n@LEAN_IS_STAGE0@\n",
        )
        .unwrap();
        write(
            &src.join("version.h.in"),
            "@LEAN_VERSION_MAJOR@.@LEAN_VERSION_MINOR@.@LEAN_VERSION_PATCH@ \
             @LEAN_VERSION_IS_RELEASE@ @LEAN_SPECIAL_VERSION_DESC@ @LEAN_VERSION_STRING@ \
             @LEAN_PLATFORM_TARGET@ @LEAN_MANUAL_ROOT@\n",
        )
        .unwrap();
        write(&src.join("lean.mk.in"), "LEAN_AR = @CMAKE_AR@\n").unwrap();
        write(&stage.join("include/lean/mimalloc.h"), "stock").unwrap();
        write(&stage.join("bin/leanmake"), "slean's").unwrap();
        install(
            &source,
            &stage,
            crate::release::LEAN_VERSION,
            Platform::Linux,
        )
        .unwrap();
        for (name, bytes) in SLEAN_HEADERS {
            assert_eq!(
                std::fs::read(stage.join("include/lean").join(name)).unwrap(),
                bytes
            );
        }
        // spec 036 FR3: `slean_version_h` of the branch's release (`slean_base::lean_release`) is the
        // checked-in header byte for byte, and another release's names that release.
        assert_eq!(
            slean_version_h(slean_base::lean_release::VERSION)
                .unwrap()
                .as_bytes(),
            SLEAN_HEADERS[2].1
        );
        let v35 = slean_version_h("4.35.0").unwrap();
        assert!(v35.contains("#define LEAN_VERSION_MINOR 35"), "{v35}");
        assert!(
            v35.contains("#define LEAN_VERSION_STRING \"4.35.0\""),
            "{v35}"
        );
        assert!(
            v35.contains(
                "#define LEAN_MANUAL_ROOT \"https://lean-lang.org/doc/reference/4.35.0/\""
            ),
            "{v35}"
        );
        let text = |i: usize| String::from_utf8_lossy(SLEAN_HEADERS[i].1).to_string();
        assert!(!text(0).contains("#include <lean/mimalloc.h>"));
        assert!(!text(1).contains("LEAN_MIMALLOC"));
        assert!(!stage.join("include/lean/mimalloc.h").exists());
        assert_eq!(
            std::fs::read_to_string(stage.join("bin/leanmake")).unwrap(),
            "slean's",
            "the default version's leanmake is slean's tool"
        );
        let other = base.join("stage-4.35");
        write(&other.join("include/lean/mimalloc.h"), "stock").unwrap();
        install(&source, &other, "4.35.0", Platform::Linux).unwrap();
        assert_eq!(
            std::fs::read_to_string(other.join("include/lean/lean.h")).unwrap(),
            "lean's lean.h"
        );
        assert!(
            std::fs::read_to_string(other.join("include/lean/config.h"))
                .unwrap()
                .contains("#define LEAN_MIMALLOC")
        );
        assert_eq!(
            std::fs::read_to_string(other.join("bin/leanmake")).unwrap(),
            "x"
        );
        assert!(
            other.join("include/lean/mimalloc.h").exists(),
            "the stock copy's stays"
        );
        let _ = std::fs::remove_dir_all(&base);
    }

    /// spec 035 FR4: `src/lean` is every `.lean` and `.md` file of Lean's `src/`, nothing else.
    #[test]
    fn src_lean_is_the_lean_and_md_files_of_leans_src() {
        let dir = std::env::temp_dir().join(format!("slean-release-src-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        for f in [
            "Init.lean",
            "Init/Core.lean",
            "lake/README.md",
            "cmake/Modules/README.md",
            "runtime/object.cpp",
            "include/lean/lean.h",
            "lean.mk.in",
        ] {
            write(&dir.join(f), "x").unwrap();
        }
        let files = source_files(&dir).unwrap();
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!(
            files,
            [
                "Init/Core.lean",
                "Init.lean",
                "cmake/Modules/README.md",
                "lake/README.md"
            ]
            .map(PathBuf::from)
        );
    }
}
