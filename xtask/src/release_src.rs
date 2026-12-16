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
        Platform::DarwinAarch64 => "arm64-apple-darwin",
        Platform::Darwin => "x86_64-apple-darwin",
        Platform::Windows => "x86_64-w64-windows-gnu",
    }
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
    if let Some(parent) = to.parent() {
        std::fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    }
    std::fs::write(to, text).map_err(|e| format!("{}: {e}", to.display()))
}

/// spec 035 FR4, DEC-9: slean's own headers, which a release of the default Lean version carries as its
/// `include/lean` (`crates/slean-rt/include/lean`, what slean's own C is compiled against): `lean.h`,
/// Lean v4.36.0's object layout, tags and inline functions allocating through slean-rt, with no
/// mimalloc, its `config.h` and `version.h`, and Lean's `lean_gmp.h` and `lean_libuv.h` as they are.
/// The other Lean versions' releases take Lean's, filled in from its sources.
pub const SLEAN_HEADERS: [(&str, &[u8]); 5] = [
    (
        "lean.h",
        include_bytes!("../../crates/slean-rt/include/lean/lean.h"),
    ),
    (
        "config.h",
        include_bytes!("../../crates/slean-rt/include/lean/config.h"),
    ),
    (
        "version.h",
        include_bytes!("../../crates/slean-rt/include/lean/version.h"),
    ),
    (
        "lean_gmp.h",
        include_bytes!("../../crates/slean-rt/include/lean/lean_gmp.h"),
    ),
    (
        "lean_libuv.h",
        include_bytes!("../../crates/slean-rt/include/lean/lean_libuv.h"),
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
            std::fs::write(&to, bytes).map_err(|e| format!("{}: {e}", to.display()))?;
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

/// An [`Asset`] and where it goes in a release (`to`, relative), executable or not.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Placed {
    pub asset: Asset,
    pub to: &'static str,
    pub executable: bool,
}

/// leantar v0.1.20 (digama0/leangz's release), the version Lean v4.33 to v4.36's builds download
/// (`LEANTAR_VERSION`), for `platform`.
fn leantar_0_1_20(platform: Platform) -> Asset {
    match platform {
        Platform::Linux => Asset {
            url: "https://github.com/digama0/leangz/releases/download/v0.1.20/leantar-v0.1.20-x86_64-unknown-linux-musl.tar.gz",
            sha256: "1789878731efbd6eb56515dbe511f7836547defde237cf5e4b29e78eaedaeb86",
            member: "leantar-v0.1.20-x86_64-unknown-linux-musl/leantar",
        },
        Platform::LinuxAarch64 => Asset {
            url: "https://github.com/digama0/leangz/releases/download/v0.1.20/leantar-v0.1.20-aarch64-unknown-linux-musl.tar.gz",
            sha256: "aa84767faad11c42cdd2462321c7d3667a8e17e3f03fed54324261eb4cb5daff",
            member: "leantar-v0.1.20-aarch64-unknown-linux-musl/leantar",
        },
        Platform::Darwin => Asset {
            url: "https://github.com/digama0/leangz/releases/download/v0.1.20/leantar-v0.1.20-x86_64-apple-darwin.tar.gz",
            sha256: "c4fd3b4fcf15dee4744f4e2e4ae4d77826bd6814e609a9f9445eda3f3c6a6ff8",
            member: "leantar-v0.1.20-x86_64-apple-darwin/leantar",
        },
        Platform::DarwinAarch64 => Asset {
            url: "https://github.com/digama0/leangz/releases/download/v0.1.20/leantar-v0.1.20-aarch64-apple-darwin.tar.gz",
            sha256: "8729d67038b3444b778609a13c26187f512bf89c76ebfd4a607370300cba3ddb",
            member: "leantar-v0.1.20-aarch64-apple-darwin/leantar",
        },
        Platform::Windows => Asset {
            url: "https://github.com/digama0/leangz/releases/download/v0.1.20/leantar-v0.1.20-x86_64-pc-windows-msvc.zip",
            sha256: "7bb21a0a8d152da25863ad53039edddf5fd656b9d7be298b221f4565027f8cc7",
            member: "leantar-v0.1.20-x86_64-pc-windows-msvc/leantar.exe",
        },
    }
}

/// spec 035 FR4, DEC-9: what a release of Lean `lean` on `platform` takes from another project's
/// release, as Lean's own build does (its `CMakeLists.txt`): `leantar`, the same bytes as that Lean
/// release's own (checked against v4.33.1 to v4.36.0's Linux releases). Lean v4.37.0's leantar (0.1.21
/// by its banner) is not leangz's v0.1.21 release, so v4.37 takes none: its release's, or slean's own
/// once it has one. No mimalloc: the default Lean version's releases carry slean's own headers
/// ([`SLEAN_HEADERS`]), which include none, and the others keep their stock copy's.
pub fn third_party(lean: &str, platform: Platform) -> Result<Vec<Placed>, String> {
    let minor = slean_version::LeanMinor::parse(lean)?;
    let mut out = Vec::new();
    if minor != slean_version::LeanMinor::V4_37 {
        out.push(Placed {
            asset: leantar_0_1_20(platform),
            to: if platform == Platform::Windows {
                "bin/leantar.exe"
            } else {
                "bin/leantar"
            },
            executable: true,
        });
    }
    Ok(out)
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
        slean_cdn::curl(Path::new("curl"), asset.url, &part, false)?;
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

/// `asset`'s member, from its archive ([`fetch_archive`]) extracted beside it: a zip with
/// [`extract_zip`], a tarball with `tar`.
fn fetch(asset: &Asset, cache: &Path) -> Result<PathBuf, String> {
    let archive = fetch_archive(asset, cache)?;
    let out = archive.with_file_name("x");
    let member = out.join(asset.member);
    if !member.is_file() {
        if asset.url.ends_with(".zip") {
            extract_zip(&archive, &out, &[asset.member.to_string()])?;
        } else {
            std::fs::create_dir_all(&out).map_err(|e| format!("{}: {e}", out.display()))?;
            let st = std::process::Command::new("tar")
                .arg("-xf")
                .arg(&archive)
                .arg("-C")
                .arg(&out)
                .arg(asset.member)
                .status()
                .map_err(|e| format!("tar: {e}"))?;
            if !st.success() {
                return Err(format!(
                    "tar -xf {} {}: {st}",
                    archive.display(),
                    asset.member
                ));
            }
        }
        if !member.is_file() {
            return Err(format!(
                "{}: no {} (spec 035 FR4)",
                archive.display(),
                asset.member
            ));
        }
    }
    Ok(member)
}

/// Where the pinned assets of other projects are kept: `~/.cache/slean/release-deps` (`HOME`, or on
/// Windows `USERPROFILE` when no `HOME` is set).
fn deps_cache() -> Result<PathBuf, String> {
    let home = std::env::var_os("HOME")
        .or_else(|| std::env::var_os("USERPROFILE"))
        .ok_or("neither HOME nor USERPROFILE is set")?;
    Ok(PathBuf::from(home).join(".cache/slean/release-deps"))
}

/// spec 035 FR4, DEC-9: writes into `stage` what a release of Lean `lean` on `platform` takes from
/// other projects' releases ([`third_party`]), in place of a stock copy's; cached under
/// `~/.cache/slean/release-deps`. Returns what it wrote.
pub fn install_third_party(
    stage: &Path,
    lean: &str,
    platform: Platform,
) -> Result<Vec<&'static str>, String> {
    let cache = deps_cache()?;
    let mut wrote = Vec::new();
    for p in third_party(lean, platform)? {
        let from = fetch(&p.asset, &cache)?;
        let to = stage.join(p.to);
        let _ = std::fs::remove_file(&to);
        copy(&from, &to)?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = if p.executable { 0o755 } else { 0o644 };
            std::fs::set_permissions(&to, std::fs::Permissions::from_mode(mode))
                .map_err(|e| format!("{}: {e}", to.display()))?;
        }
        wrote.push(p.to);
    }
    Ok(wrote)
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

/// LLVM-MinGW's binaries a Windows release carries (`from`, `to`): the driver, linker and archiver
/// and the DLLs they load (their import tables: libc++, libclang-cpp, libLLVM-23, libunwind).
const MINGW_BIN: [(&str, &str); 7] = [
    ("bin/clang-23.exe", "bin/clang.exe"),
    ("bin/ld.lld.exe", "bin/ld.lld.exe"),
    ("bin/llvm-ar.exe", "bin/llvm-ar.exe"),
    ("bin/libc++.dll", "bin/libc++.dll"),
    ("bin/libclang-cpp.dll", "bin/libclang-cpp.dll"),
    ("bin/libLLVM-23.dll", "bin/libLLVM-23.dll"),
    ("bin/libunwind.dll", "bin/libunwind.dll"),
];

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

/// The tools of LLVM-MinGW a Windows release build runs and does not ship (the manifest library's
/// resource compiler).
const MINGW_BUILD_TOOLS: [&str; 2] = ["bin/llvm-windres.exe", "bin/llvm-rc.exe"];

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
fn extract_zip(archive: &Path, out: &Path, members: &[String]) -> Result<(), String> {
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
    if !root.join(MINGW_BUILTINS).is_file() {
        let mut members: Vec<String> = MINGW_BIN
            .iter()
            .map(|(f, _)| f.to_string())
            .chain(MINGW_BUILD_TOOLS.iter().map(|f| f.to_string()))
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

/// spec 035 FR11, DEC-9: `lib/lean/libleanmanifest.a`, the manifest resource every Windows
/// executable leanc links gets (its UTF-8 code page), built as Lean's build does from its sources
/// (`src/shell/manifest.rc`, `app.manifest`) with LLVM-MinGW's resource compiler and archiver, in
/// place of a stock copy's.
pub fn build_manifest_lib(stage: &Path, lean_source: &Path, mingw: &Path) -> Result<(), String> {
    let shell = lean_source.join("src/shell");
    let tmp = stage.with_extension("manifest");
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).map_err(|e| format!("{}: {e}", tmp.display()))?;
    let obj = tmp.join("manifest.o");
    let run = |exe: &Path, args: &[&std::ffi::OsStr], cwd: &Path| -> Result<(), String> {
        let st = std::process::Command::new(exe)
            .args(args)
            .current_dir(cwd)
            .status()
            .map_err(|e| format!("{}: {e}", exe.display()))?;
        if st.success() {
            Ok(())
        } else {
            Err(format!("{}: {st}", exe.display()))
        }
    };
    run(
        &mingw.join("bin/llvm-windres.exe"),
        &[
            "--no-preprocess".as_ref(),
            "--target=x86_64-w64-mingw32".as_ref(),
            "-O".as_ref(),
            "coff".as_ref(),
            "-i".as_ref(),
            "manifest.rc".as_ref(),
            "-o".as_ref(),
            obj.as_os_str(),
        ],
        &shell,
    )?;
    let lib = stage.join("lib/lean/libleanmanifest.a");
    let _ = std::fs::remove_file(&lib);
    run(
        &mingw.join("bin/llvm-ar.exe"),
        &["rcs".as_ref(), lib.as_os_str(), obj.as_os_str()],
        &tmp,
    )?;
    let _ = std::fs::remove_dir_all(&tmp);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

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
        assert_eq!(n, MINGW_BIN.len() + MINGW_LIBS.len() + 1 + 6 + 1);
        let read = |f: &str| std::fs::read_to_string(stage.join(f)).ok();
        assert_eq!(read("bin/clang.exe").as_deref(), Some("bin/clang-23.exe"));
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

    /// spec 035 FR4, DEC-9: the upstream assets a release carries are the ones Lean's own build
    /// downloads, pinned: leantar v0.1.20 for each platform but on v4.37 (whose leantar is not leangz's
    /// release), and nothing of mimalloc's.
    #[test]
    fn third_party_assets_are_leans_own_pinned() {
        let platforms = [
            Platform::Linux,
            Platform::LinuxAarch64,
            Platform::Darwin,
            Platform::DarwinAarch64,
            Platform::Windows,
        ];
        for lean in ["4.33.1", "4.34.1", "4.35.0", "4.36.0", "4.37.0"] {
            for p in platforms {
                let assets = third_party(lean, p).unwrap();
                assert!(
                    assets.iter().all(|a| !a.asset.url.contains("mimalloc")),
                    "{lean}"
                );
                let leantar = assets.iter().find(|a| a.to.starts_with("bin/leantar"));
                assert_eq!(leantar.is_some(), lean != "4.37.0", "{lean} {p:?}");
                if let Some(l) = leantar {
                    assert!(l.asset.url.starts_with(
                        "https://github.com/digama0/leangz/releases/download/v0.1.20/"
                    ));
                    assert_eq!(l.asset.sha256.len(), 64);
                    assert!(l.executable);
                    assert_eq!(p == Platform::Windows, l.to.ends_with(".exe"));
                }
            }
        }
        assert!(third_party("4.32.0", Platform::Linux).is_err());
    }

    /// spec 035 FR4: Lean v4.36.0's `version.h.in` and `config.h.in` filled in for Linux are the
    /// files of Lean's own v4.36.0 Linux release, byte for byte; a release candidate gets its special
    /// description, and a placeholder the module does not know fails.
    #[test]
    fn headers_are_filled_in_as_leans_release_build_does() {
        let version_in = "#pragma once\n#define LEAN_VERSION_MAJOR @LEAN_VERSION_MAJOR@\n#define LEAN_VERSION_MINOR @LEAN_VERSION_MINOR@\n#define LEAN_VERSION_PATCH @LEAN_VERSION_PATCH@\n#define LEAN_VERSION_IS_RELEASE @LEAN_VERSION_IS_RELEASE@\n\n// Additional version description like \"nightly-2018-03-11\"\n#define LEAN_SPECIAL_VERSION_DESC \"@LEAN_SPECIAL_VERSION_DESC@\"\n\n#define LEAN_VERSION_STRING \"@LEAN_VERSION_STRING@\"\n\n#define LEAN_PLATFORM_TARGET \"@LEAN_PLATFORM_TARGET@\"\n\n#define LEAN_MANUAL_ROOT \"@LEAN_MANUAL_ROOT@\"\n";
        let stock = "#pragma once\n#define LEAN_VERSION_MAJOR 4\n#define LEAN_VERSION_MINOR 36\n#define LEAN_VERSION_PATCH 0\n#define LEAN_VERSION_IS_RELEASE 1\n\n// Additional version description like \"nightly-2018-03-11\"\n#define LEAN_SPECIAL_VERSION_DESC \"\"\n\n#define LEAN_VERSION_STRING \"4.36.0\"\n\n#define LEAN_PLATFORM_TARGET \"x86_64-unknown-linux-gnu\"\n\n#define LEAN_MANUAL_ROOT \"https://lean-lang.org/doc/reference/4.36.0/\"\n";
        assert_eq!(
            version_h(version_in, "4.36.0", Platform::Linux).unwrap(),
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
        assert!(rc.contains("\"arm64-apple-darwin\""), "{rc}");
        assert!(version_h(version_in, "4.36", Platform::Linux).is_err());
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
