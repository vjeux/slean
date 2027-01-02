//! spec 035 FR42: what compiles and links for another platform on this machine, for a build that `--platform` names one of: the
//! clang and lld of rustc's LLVM on the path, which know every system, and that platform's headers and libraries, each from where
//! it's published, pinned by its SHA-256. For macOS there are none to take: what a program links with there is asked for by name
//! alone ([`MACOS_NAMES`]), and the C and C++ that slean's crates bring comes compiled, from a Mac ([`c_libraries_key`]).

use crate::platform::{Platform, is_elsewhere, made_for};
use crate::release_src::{Asset, fetched};
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::Command;

/// This program is the compiler, the linker and, for macOS, the archiver of a build for another platform, by these names, in the
/// directory `bin` of that platform's kit.
const CC: &str = "slean-kit-cc";
const CXX: &str = "slean-kit-cxx";
/// (rustc takes a program whose name ends as a linker's does for one, and not for a compiler that links.)
const LINKER: &str = "slean-kit-link";
const ARCHIVER: &str = "slean-kit-ar";

/// A package of Ubuntu's for another processor than x86-64, by its path in the archive's `pool`.
macro_rules! package {
    ($path:literal, $sha256:literal) => {
        Asset {
            url: concat!("http://ports.ubuntu.com/ubuntu-ports/pool/", $path),
            sha256: $sha256,
            member: "",
        }
    };
}

/// Ubuntu 22.04's packages for ARM's Linux that a program is compiled and linked with: glibc 2.35, as in the image that releases
/// are built in (FR28), and GCC's libraries.
const ARM_LINUX: [Asset; 9] = [
    package!(
        "main/g/glibc/libc6_2.35-0ubuntu3_arm64.deb",
        "b1206b51690a810efc701e1d311e0ac5fd9a9f0f8e216585362512d805d261af"
    ),
    package!(
        "main/g/glibc/libc6-dev_2.35-0ubuntu3_arm64.deb",
        "2f254d6e843e413d549f407362885171c285f08383bb7e9392da855810ff78fd"
    ),
    package!(
        "main/libx/libxcrypt/libcrypt-dev_4.4.27-1_arm64.deb",
        "17805b64d386655edca4aafbf01e6b89bd3b9a35cde7a31da964dd766ad9c5b6"
    ),
    package!(
        "main/libx/libxcrypt/libcrypt1_4.4.27-1_arm64.deb",
        "fb5f8d59de95bbb118a635e83e2a92077e13c6d297980dae3119df057bf88111"
    ),
    package!(
        "main/g/gcc-11/libgcc-11-dev_11.2.0-19ubuntu1_arm64.deb",
        "ce742ecc7426fb2dd0bfc86365a7419a5c7e2aaed9c3faad9e400a1f1f7e89b1"
    ),
    package!(
        "main/g/gcc-12/libgcc-s1_12-20220319-1ubuntu1_arm64.deb",
        "b6e9a39b0ef3302053734e3a5e52ef12151566bb42d625feab7a502b3071c13b"
    ),
    package!(
        "main/g/gcc-11/libstdc++-11-dev_11.2.0-19ubuntu1_arm64.deb",
        "4ee878910f92c6ecf70ad61cb4377502713dbb2315bba855d18c5ea751f9ec77"
    ),
    package!(
        "main/g/gcc-12/libstdc++6_12-20220319-1ubuntu1_arm64.deb",
        "d9903f1cf4e3c0a74e0bd2f7c65e673c104833cfaaab370d3f2114ffd06728f3"
    ),
    package!(
        "main/l/linux/linux-libc-dev_5.15.0-25.25_arm64.deb",
        "ffbdfcd181d87b92c108cb49ca20e152c0688825b5a1aac9ecbc63391b348aeb"
    ),
];

/// What runs ARM Linux's programs here: one program without libraries, in Debian's package of it.
const EMULATOR: Asset = Asset {
    url: "http://deb.debian.org/debian/pool/main/q/qemu/qemu-user_10.0.13+ds-0+deb13u1_amd64.deb",
    sha256: "ca6ede739327a20ae5a3498230c8a3a9a072c586e131bc6bcc1201eb1725e336",
    member: "",
};

/// What runs Windows' programs here: wine, built for any x86-64 Linux.
const WINE: Asset = Asset {
    url: "https://github.com/Kron4ek/Wine-Builds/releases/download/11.23/wine-11.23-amd64-wow64.tar.xz",
    sha256: "9f5cda8a0f5f8ca0e08337fd133952ae49f0eddf9f63a6879ccec47cdfcc294d",
    member: "",
};

/// Its directory in there.
const WINE_ROOT: &str = "wine-11.23-amd64-wow64";

/// curl's own build for Windows. Windows has a `curl.exe` in its system directory, which slean's installer downloads with; wine's has none.
const CURL: Asset = Asset {
    url: "https://curl.se/windows/dl-8.24.0_4/curl-8.24.0_4-win64-mingw.zip",
    sha256: "0dde57adcdb805c3eb0a1200d944527c19c16bddc84c5465ce3efdad7b4e4064",
    member: "curl-8.24.0_4-win64-mingw/bin/curl.exe",
};

/// The names that slean's programs ask macOS for: a line for each, `<library> <name>`, with `x86_64` or `arm64` behind it where
/// only one processor's have it. A name that isn't there stops the link: whoever adds it has looked up that macOS 11 has it.
pub const MACOS_NAMES: &str = "xtask/data/macos_names.txt";

/// The libraries that those are of, with where a program finds each and the version that it's linked against (macOS 15.5's).
const MACOS_LIBRARIES: [(&str, &str, &str); 2] = [
    ("libSystem", "/usr/lib/libSystem.B.dylib", "1351"),
    ("libc++", "/usr/lib/libc++.1.dylib", "1900.180"),
];

/// The oldest macOS that a program runs on, and the one whose SDK it says it's built with, as Apple's linker writes them.
const MACOS_VERSIONS: &str = "-Wl,-platform_version,macos,11.0,15.5";

/// The crates that bring C or C++ to a slean for macOS, each of which makes a library of it, or more.
const C_CRATES: &[&str] = &["blake3", "cadical-sys", "cxx", "link-cplusplus", "zstd-sys"];

/// And those of slean's own. (Where CaDiCaL is version 3, as Lean 4.37.0's is, slean's bridge to it is one.)
const OWN_C_CRATES: &[&str] = &["slean-cadical"];

/// The directory of `platform`'s kit in the tree at `root`.
fn directory(root: &Path, platform: Platform) -> PathBuf {
    root.join("target/kit").join(platform.informal())
}

/// The variable by which cargo is told the linker for `platform`.
pub fn linker_variable(platform: Platform) -> String {
    let triple = platform.triple().replace('-', "_").to_uppercase();
    format!("CARGO_TARGET_{triple}_LINKER")
}

/// The variables of a cargo run that builds for [`made_for`]: none on that platform itself, which has its own compiler.
pub fn variables() -> Result<Vec<(String, OsString)>, String> {
    let platform = made_for();
    let mut all: Vec<(String, OsString)> = Vec::new();
    if !is_elsewhere() {
        return Ok(all);
    }
    let root = crate::util::repo_root();
    let (kit, c_libraries) = lay_out(&root, platform)?;
    let triple = platform.triple().replace('-', "_");
    let tool = |name: &str| kit.join("bin").join(name).into_os_string();
    all.push((format!("CC_{triple}"), tool(CC)));
    all.push((format!("CXX_{triple}"), tool(CXX)));
    all.push((linker_variable(platform), tool(LINKER)));
    if platform.is_mac() {
        // (a build script runs again when what it's told to compile with has changed: with the key, when the libraries have)
        let flags = format!("-DSLEAN_C_LIBRARIES={c_libraries}");
        all.push((format!("CFLAGS_{triple}"), flags.clone().into()));
        all.push((format!("CXXFLAGS_{triple}"), flags.into()));
        all.push((format!("AR_{triple}"), tool(ARCHIVER)));
    } else {
        all.push((format!("AR_{triple}"), "llvm-ar".into()));
    }
    all.extend(crate::platform::told().map(|(name, value)| (name.into(), value.into())));
    Ok(all)
}

/// The compiler of C for [`made_for`]: for macOS, of C that includes nothing.
pub fn compiler() -> Result<PathBuf, String> {
    let platform = made_for();
    let (kit, _) = lay_out(&crate::util::repo_root(), platform)?;
    let tool = if platform.is_mac() { LINKER } else { CC };
    Ok(kit.join("bin").join(tool))
}

/// The kit for `platform`, laid out in the tree at `root` unless it's there: its directory, and for a Mac the key of its C
/// libraries ([`c_libraries_key`]). (Two builds for one platform, side by side, both ask for it: the second waits.)
fn lay_out(root: &Path, platform: Platform) -> Result<(PathBuf, String), String> {
    has_linker("clang", platform)?;
    let kit = directory(root, platform);
    let io = |p: &Path, e: std::io::Error| format!("{}: {e}", p.display());
    let lock = kit.with_extension("lock");
    std::fs::create_dir_all(root.join("target/kit")).map_err(|e| io(&lock, e))?;
    let held = std::fs::File::create(&lock).and_then(|file| file.lock().map(|()| file));
    let _held = held.map_err(|e| io(&lock, e))?;
    let names = std::fs::read_to_string(root.join(MACOS_NAMES)).unwrap_or_default();
    let c_libraries = match platform.is_mac() {
        true => c_libraries_key(root)?,
        false => String::new(),
    };
    let of: Vec<String> = match platform {
        Platform::LinuxAarch64 => ARM_LINUX.iter().map(|a| a.sha256.into()).collect(),
        Platform::Windows => vec![crate::release_src::LLVM_MINGW.sha256.into()],
        // (and what compiled them: a trial's libraries have the same key as the ones that a Mac makes)
        Platform::Darwin | Platform::DarwinAarch64 => {
            let by = kept_c_libraries(&c_libraries)?.join(platform.triple());
            let by = std::fs::read_to_string(by.join(COMPILED_BY)).unwrap_or_default();
            vec![names.clone(), c_libraries.clone(), by]
        }
        Platform::Linux => return Err("--platform linux: only x86-64's Linux builds for it".into()),
    };
    let laid = kit.join("of");
    let of = of.join("\n");
    if std::fs::read_to_string(&laid).ok().as_deref() != Some(&of) {
        let _ = std::fs::remove_dir_all(&kit);
        std::fs::create_dir_all(&kit).map_err(|e| io(&kit, e))?;
        match platform {
            Platform::LinuxAarch64 => {
                for package in &ARM_LINUX {
                    unpack_package(&fetched(package)?, &kit)?;
                }
                links_within(&kit, &kit)?;
            }
            Platform::Windows => crate::release_src::unpack_llvm_mingw(&kit)?,
            _ => {
                write_macos_libraries(&names, platform, &kit)?;
                take_c_libraries(&c_libraries, platform, &kit)?;
            }
        }
        std::fs::write(&laid, &of).map_err(|e| io(&laid, e))?;
    }
    // (another build of this program may have been there)
    let bin = kit.join("bin");
    std::fs::create_dir_all(&bin).map_err(|e| io(&bin, e))?;
    let this = std::env::current_exe().map_err(|e| format!("current executable: {e}"))?;
    for tool in [CC, CXX, LINKER, ARCHIVER] {
        let link = bin.join(tool);
        if std::fs::read_link(&link).ok().as_deref() != Some(&*this) {
            let _ = std::fs::remove_file(&link);
            crate::util::symlink_any(&this, &link).map_err(|e| io(&link, e))?;
        }
    }
    Ok((kit, c_libraries))
}

/// Whether `clang` finds what it links with for `platform`: lld, by the name that it goes by there. (Where it doesn't, everything is
/// compiled first, for a quarter of an hour, and the build ends at the link.)
fn has_linker(clang: &str, platform: Platform) -> Result<(), String> {
    let lld = if platform.is_mac() {
        "ld64.lld"
    } else {
        "ld.lld"
    };
    let found = first_line(clang, &[&format!("-print-prog-name={lld}")])?;
    // (a name alone where there's none)
    match Path::new(&found).is_file() {
        true => Ok(()),
        false => Err(format!(
            "--platform {}: {clang} finds no `{lld}`: that name has to lead to the `lld` beside it (spec 035 FR42)",
            platform.informal()
        )),
    }
}

/// Whether all that a build for `platform` needs beside the sources is on this machine, or can be had: its kit is laid out.
pub fn is_there(root: &Path, platform: Platform) -> Result<(), String> {
    lay_out(root, platform).map(drop)
}

/// The directory `name` beside the kits, with what `unpack` takes out of `asset`, unless that's there.
fn unpacked(
    root: &Path,
    name: &str,
    asset: &Asset,
    unpack: impl Fn(&Path, &Path) -> Result<(), String>,
) -> Result<PathBuf, String> {
    let dir = root.join("target/kit").join(name);
    let of = dir.join("of");
    if std::fs::read_to_string(&of).ok().as_deref() != Some(asset.sha256) {
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        unpack(&fetched(asset)?, &dir)?;
        std::fs::write(&of, asset.sha256).map_err(|e| format!("{}: {e}", of.display()))?;
    }
    Ok(dir)
}

/// The command, in words, that runs ARM Linux's programs here with the libraries of that platform's kit.
pub fn emulator(root: &Path) -> Result<String, String> {
    let dir = unpacked(root, "emulator", &EMULATOR, unpack_package)?;
    let (kit, _) = lay_out(root, Platform::LinuxAarch64)?;
    let program = dir.join("usr/bin/qemu-aarch64");
    Ok(format!("{} -L {}", program.display(), kit.display()))
}

/// The directories of wine and of the `curl.exe` that its Windows gets, fetched unless they're there.
pub fn wine(root: &Path) -> Result<(PathBuf, PathBuf), String> {
    let wine = unpacked(root, "wine", &WINE, untar)?;
    let curl = unpacked(root, "curl", &CURL, |from, to| {
        crate::release_src::extract_zip(from, to, &[CURL.member.to_string()])
    })?;
    Ok((wine, curl))
}

/// A run of wine's `program` with the Windows that lies in `windows`, and nothing of this machine's that only Linux can read: the full check says to each check
/// where stock Lean is, and that Windows has none there.
fn of_wine(program: &Path, windows: &Path) -> Command {
    let mut run = Command::new(program);
    run.env("WINEPREFIX", windows)
        .env("WINEDEBUG", "-all")
        .env_remove(slean_test_env::STOCK_AT)
        // (it asks to install .NET and a browser otherwise)
        .env("WINEDLLOVERRIDES", "mscoree=;mshtml=")
        .env("DISPLAY", "");
    run
}

/// Has the xtask for Windows that lies beside `archive` check that one here, in wine, with a Windows made for it alone.
pub fn verify_in_wine(root: &Path, archive: &Path) -> Result<(), String> {
    let archive =
        std::path::absolute(archive).map_err(|e| format!("{}: {e}", archive.display()))?;
    let name = archive.file_name().and_then(|n| n.to_str());
    let (Some(dir), Some(name)) = (archive.parent(), name) else {
        return Err(format!("{}: no archive", archive.display()));
    };
    let (wine, curl) = wine(root)?;
    let bin = wine.join(WINE_ROOT).join("bin");
    let windows = wine.join(format!("windows-{}", std::process::id()));
    let has_curl = || {
        let system = windows.join("drive_c/windows/system32");
        let copied = std::fs::copy(curl.join(CURL.member), system.join("curl.exe"));
        copied.map_err(|e| format!("{}: {e}", system.display()))
    };
    let path = std::env::var_os("PATH").unwrap_or_default();
    let path = std::iter::once(bin.clone()).chain(std::env::split_paths(&path));
    let path = std::env::join_paths(path).map_err(|e| format!("PATH: {e}"))?;
    let runs = |program: &str, args: &[&str]| {
        let mut run = of_wine(&bin.join(program), &windows);
        let run = run.args(args).current_dir(dir).env("PATH", &path);
        let ended = run.status().map_err(|e| format!("{program}: {e}"))?;
        match ended.success() {
            true => Ok(()),
            false => Err(format!("{program} {args:?}: {ended}")),
        }
    };
    let xtask = crate::elsewhere::xtask_name(Platform::Windows);
    let check = [
        &*xtask,
        "release",
        "verify",
        "--no-hide",
        "--emulated",
        name,
    ];
    let done = runs("wine", &["wineboot", "-i"])
        .and_then(|()| has_curl())
        .and_then(|_| runs("wine", &check));
    // (what still runs of its Windows ends with it)
    let _ = runs("wineserver", &["-k"]);
    let _ = std::fs::remove_dir_all(&windows);
    done
}

/// Unpacks the tar file `from` into the directory `to`, its files the user's own: in a container root may not give them to the users that
/// the archive names.
pub(crate) fn untar(from: &Path, to: &Path) -> Result<(), String> {
    let mut tar = Command::new("tar");
    tar.args(["--no-same-owner", "-xf"])
        .arg(from)
        .arg("-C")
        .arg(to);
    match tar.status().map_err(|e| format!("tar: {e}"))?.success() {
        true => Ok(()),
        false => Err(format!("{}: tar couldn't unpack it", from.display())),
    }
}

/// Unpacks the files of the Debian package `package` into `root`.
fn unpack_package(package: &Path, root: &Path) -> Result<(), String> {
    let why = |e: &dyn std::fmt::Display| format!("{}: {e}", package.display());
    let bytes = std::fs::read(package).map_err(|e| why(&e))?;
    let archive = object::read::archive::ArchiveFile::parse(&*bytes).map_err(|e| why(&e))?;
    for member in archive.members() {
        let member = member.map_err(|e| why(&e))?;
        let name = String::from_utf8_lossy(member.name()).into_owned();
        if !name.starts_with("data.tar") {
            continue;
        }
        let data = root.join(&name);
        let files = member.data(&*bytes).map_err(|e| why(&e))?;
        std::fs::write(&data, files).map_err(|e| why(&e))?;
        let unpacked = untar(&data, root);
        let _ = std::fs::remove_file(&data);
        return unpacked.map_err(|e| why(&e));
    }
    Err(why(&"no data.tar in it"))
}

/// Makes each link in `dir` that names a place from the root of a file system lead there in `root`.
fn links_within(root: &Path, dir: &Path) -> Result<(), String> {
    let io = |p: &Path, e: std::io::Error| format!("{}: {e}", p.display());
    for entry in std::fs::read_dir(dir).map_err(|e| io(dir, e))? {
        let path = entry.map_err(|e| io(dir, e))?.path();
        if let Ok(to) = std::fs::read_link(&path) {
            if let Ok(to) = to.strip_prefix("/") {
                std::fs::remove_file(&path).map_err(|e| io(&path, e))?;
                crate::util::symlink_any(&root.join(to), &path).map_err(|e| io(&path, e))?;
            }
        } else if path.is_dir() {
            links_within(root, &path)?;
        }
    }
    Ok(())
}

/// The processor of `platform` as Apple calls it.
fn apples(platform: Platform) -> &'static str {
    match platform.system().1 {
        "aarch64" => "arm64",
        arch => arch,
    }
}

/// The names in `names`, the text of [`MACOS_NAMES`], that `platform`'s libraries have, each behind its library.
fn names_of_macos(names: &str, platform: Platform) -> Result<Vec<(&str, &str)>, String> {
    let is_one = |of: &str| MACOS_LIBRARIES.iter().any(|(l, ..)| *l == of);
    let mut its = Vec::new();
    for line in names
        .lines()
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
    {
        let words: Vec<&str> = line.split(' ').collect();
        match words[..] {
            [of, name] if is_one(of) => its.push((of, name)),
            [of, name, only] if is_one(of) && only == apples(platform) => its.push((of, name)),
            [of, _, "x86_64" | "arm64"] if is_one(of) => {}
            _ => return Err(format!("{MACOS_NAMES}: not a library and a name: {line}")),
        }
    }
    Ok(its)
}

/// The names that a program for [`made_for`], a Mac, finds in macOS' own libraries, as C has them, each with whether that's the C library.
pub fn in_macos_libraries() -> Result<Vec<(String, bool)>, String> {
    let file = crate::util::repo_root().join(MACOS_NAMES);
    let names = std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
    let its = names_of_macos(&names, made_for())?.into_iter();
    let bare = |name: &str| name.strip_prefix('_').unwrap_or(name).to_string();
    Ok(its
        .map(|(of, name)| (bare(name), of == "libSystem"))
        .collect())
}

/// Writes into `kit` what lld reads of each of [`MACOS_LIBRARIES`]: the names in it by `names` ([`MACOS_NAMES`]).
fn write_macos_libraries(names: &str, platform: Platform, kit: &Path) -> Result<(), String> {
    let arch = apples(platform);
    let all = names_of_macos(names, platform)?;
    for (library, at, version) in MACOS_LIBRARIES {
        let its = all.iter().filter(|(of, _)| *of == library);
        let its: Vec<String> = its.map(|(_, name)| format!("'{name}'")).collect();
        let text = format!(
            "--- !tapi-tbd\ntbd-version: 4\ntargets: [ {arch}-macos ]\ninstall-name: '{at}'\ncurrent-version: {version}\n\
             compatibility-version: 1\nexports:\n  - targets: [ {arch}-macos ]\n    symbols: [ {} ]\n...\n",
            its.join(", ")
        );
        let file = kit.join(format!("{library}.tbd"));
        std::fs::write(&file, text).map_err(|e| format!("{}: {e}", file.display()))?;
    }
    // (macOS has all of these in the one)
    for name in ["libc", "libm", "libdl", "libpthread", "libiconv"] {
        let link = kit.join(format!("{name}.tbd"));
        crate::util::symlink_any(Path::new("libSystem.tbd"), &link)
            .map_err(|e| format!("{}: {e}", link.display()))?;
    }
    Ok(())
}

/// The tool that this process was started as, if it's one of a kit's, with that kit and its platform.
pub fn started_as() -> Option<(&'static str, PathBuf, Platform)> {
    let at = PathBuf::from(std::env::args_os().next()?);
    let name = at.file_name()?;
    let tool = [CC, CXX, LINKER, ARCHIVER]
        .into_iter()
        .find(|tool| name == *tool)?;
    let kit = at.parent()?.parent()?;
    let platform = Platform::parse(kit.file_name()?.to_str()?)?;
    Some((tool, kit.to_path_buf(), platform))
}

/// Does what the tool `tool` of the kit at `kit` is asked for.
pub fn tool_main(tool: &str, kit: &Path, platform: Platform) -> ! {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let compiles = args.iter().any(|a| a == "-c");
    let done = if tool == ARCHIVER {
        c_library(kit, &args)
    } else if platform.is_mac() && tool != LINKER && compiles {
        nothing_compiled(&args)
    } else {
        let mut clang = Command::new(if tool == CXX { "clang++" } else { "clang" });
        clang.args(clangs(tool, kit, platform, args));
        let status = clang.status().map_err(|e| format!("clang: {e}"));
        status.map(|s| s.code().unwrap_or(1))
    };
    std::process::exit(done.unwrap_or_else(|e| {
        eprintln!("{tool}: {e}");
        1
    }))
}

/// What clang is given where `tool` of the kit at `kit` was given `args`.
fn clangs(tool: &str, kit: &Path, platform: Platform, args: Vec<String>) -> Vec<String> {
    let at = |rest: &str| kit.join(rest).display().to_string();
    let links = tool == LINKER;
    let mut all: Vec<String> = Vec::new();
    match platform {
        Platform::Linux => {}
        Platform::LinuxAarch64 => all.extend([
            "--target=aarch64-linux-gnu".into(),
            format!("--sysroot={}", kit.display()),
            format!("--gcc-toolchain={}", at("usr")),
        ]),
        Platform::Windows => {
            all.extend([
                "--target=x86_64-w64-mingw32".into(),
                format!("--sysroot={}", kit.display()),
                format!("-resource-dir={}", at("lib/clang/23")),
                "-rtlib=compiler-rt".into(),
                "-unwindlib=libunwind".into(),
                "-Wno-unused-command-line-argument".into(),
            ]);
            if links {
                all.push(format!("-L{}", at("x86_64-w64-mingw32/lib")));
            }
            if tool == CXX {
                let headers = at("include/c++/v1");
                all.extend(
                    ["-nostdinc++", "-stdlib=libc++", "-isystem", &headers].map(String::from),
                );
            }
            all.extend(["-isystem".into(), at("include")]);
        }
        Platform::Darwin | Platform::DarwinAarch64 => {
            all.push(format!("--target={}-apple-macos11", apples(platform)));
            all.push("-Wno-unused-command-line-argument".into());
            if links {
                all.extend(["-nostdlib", MACOS_VERSIONS, "-Wl,-adhoc_codesign"].map(String::from));
                all.push(format!("-L{}", kit.display()));
            }
        }
    }
    if links {
        all.push("-fuse-ld=lld".into());
        // (as Ubuntu's own compiler asks for it: slean's caches go by the id of its program)
        let id = (platform == Platform::LinuxAarch64).then(|| "-Wl,--build-id".into());
        all.extend(id);
    }
    // (beside rustc's LLVM is a C++ library that's for this machine alone)
    all.extend(args.into_iter().map(|a| match (platform, a.as_str()) {
        (Platform::LinuxAarch64, "-stdlib=libc++") => "-stdlib=libstdc++".into(),
        (Platform::LinuxAarch64, "-lc++") => "-lstdc++".into(),
        _ => a,
    }));
    all
}

/// For macOS: an empty file in the place of what `args` have compiled. Its library comes whole ([`c_library`]).
fn nothing_compiled(args: &[String]) -> Result<i32, String> {
    let out = args.iter().position(|a| a == "-o");
    let out = out.and_then(|i| args.get(i + 1));
    let out = out.ok_or("a compiler's call that names no output")?;
    std::fs::write(out, "").map_err(|e| format!("{out}: {e}"))?;
    Ok(0)
}

/// For macOS: the library that `args` have an archive made of, as a Mac has compiled it.
fn c_library(kit: &Path, args: &[String]) -> Result<i32, String> {
    let library = args.iter().find(|a| a.ends_with(".a"));
    let library = Path::new(library.ok_or("an archiver's call that names no archive")?);
    let name = library.file_name().unwrap_or_default();
    let compiled = kit.join("c").join(name);
    std::fs::copy(&compiled, library).map_err(|e| {
        format!(
            "{}: {e} (`cargo xtask release c-libraries` makes it on a Mac, spec 035 FR42)",
            compiled.display()
        )
    })?;
    Ok(0)
}

/// The entries of `lock` (`Cargo.lock`'s packages) that the crates `names` are, or need in any way: what generates and compiles
/// their C is among them. (Of slean's own crates only those of `names`: what they need of slean's compiles no C for them.)
fn needed<'l>(lock: &'l [toml::Value], names: &[&str]) -> Vec<&'l toml::Value> {
    let name = |p: &'l toml::Value| p.get("name").and_then(|n| n.as_str()).unwrap_or_default();
    let mut found: Vec<&str> = Vec::new();
    let mut open: Vec<String> = names.iter().map(|n| n.to_string()).collect();
    while let Some(next) = open.pop() {
        for package in lock.iter().filter(|p| name(p) == next) {
            let of_ours = package.get("source").is_none() && !names.contains(&name(package));
            if of_ours || found.contains(&name(package)) {
                continue;
            }
            found.push(name(package));
            let its = package.get("dependencies").and_then(|d| d.as_array());
            // (a version stands behind the name of a crate that is there in several)
            let its = its.into_iter().flatten().filter_map(|d| d.as_str());
            open.extend(its.filter_map(|d| d.split(' ').next().map(String::from)));
        }
    }
    lock.iter().filter(|p| found.contains(&name(p))).collect()
}

/// The files that the build script of the crate at `dir` says it goes by.
fn goes_by(dir: &Path) -> Result<Vec<PathBuf>, String> {
    let script = dir.join("build.rs");
    let text = std::fs::read_to_string(&script);
    let text = text.map_err(|e| format!("{}: {e}", script.display()))?;
    let after = text.split("cargo:rerun-if-changed=").skip(1);
    let files = after.filter_map(|rest| rest.split('"').next());
    Ok(files.map(|file| dir.join(file)).collect())
}

/// What stands for all that the C and C++ of slean's crates is compiled from for macOS: these crates and all that they need, each
/// with its version and checksum, or, of slean's own, what its build script goes by; the features that slean has of them, how the
/// release profile compiles, and the oldest macOS.
pub fn c_libraries_key(root: &Path) -> Result<String, String> {
    let metadata = Command::new(std::env::var("CARGO").unwrap_or_else(|_| "cargo".into()))
        .args(["metadata", "--format-version", "1", "--locked"])
        .args(["--filter-platform", Platform::DarwinAarch64.triple()])
        .current_dir(root)
        .output()
        .map_err(|e| format!("cargo metadata: {e}"))?;
    if !metadata.status.success() {
        let said = String::from_utf8_lossy(&metadata.stderr);
        return Err(format!("cargo metadata: {}: {said}", metadata.status));
    }
    let metadata: serde_json::Value =
        serde_json::from_slice(&metadata.stdout).map_err(|e| format!("cargo metadata: {e}"))?;
    let of = |list: &serde_json::Value| list.as_array().cloned().unwrap_or_default();
    let read = |file: &str| {
        let text = std::fs::read_to_string(root.join(file)).map_err(|e| format!("{file}: {e}"))?;
        text.parse::<toml::Table>()
            .map_err(|e| format!("{file}: {e}"))
    };
    let lock = read("Cargo.lock")?;
    let locked = lock.get("package").and_then(|p| p.as_array());
    let mut text = format!("{MACOS_VERSIONS}\n");
    let crates = [C_CRATES, OWN_C_CRATES].concat();
    for package in needed(locked.map_or(&[], Vec::as_slice), &crates) {
        text.push_str(&format!("{package}\n"));
    }
    for name in crates {
        let node = of(&metadata["packages"])
            .into_iter()
            .find(|p| p["name"] == name)
            .ok_or_else(|| format!("no crate of slean's needs {name}"))?;
        let features = of(&metadata["resolve"]["nodes"])
            .into_iter()
            .find(|n| n["id"] == node["id"])
            .map(|n| n["features"].to_string());
        text.push_str(&format!("{name} {}\n", features.unwrap_or_default()));
        let manifest = node["manifest_path"].as_str().unwrap_or_default();
        if OWN_C_CRATES.contains(&name) {
            for file in goes_by(Path::new(manifest).parent().unwrap_or(root))? {
                let its = std::fs::read_to_string(&file);
                text.push_str(&its.map_err(|e| format!("{}: {e}", file.display()))?);
            }
        }
    }
    let profile = read("Cargo.toml")?
        .get("profile")
        .and_then(|p| p.get("release").cloned());
    text.push_str(&profile.map(|p| p.to_string()).unwrap_or_default());
    use sha2::Digest as _;
    Ok(crate::release::hex(&sha2::Sha256::digest(&text))[..16].to_string())
}

/// Where the libraries of the key `key` are kept on this machine: a directory for each of the two targets.
fn kept_c_libraries(key: &str) -> Result<PathBuf, String> {
    Ok(crate::release_src::deps_cache()?.join(format!("c-libraries-{key}")))
}

/// Beside them: what compiled them, as that says of itself.
const COMPILED_BY: &str = "compiled-by";

/// What compiled the C and C++ in a program that is built for macOS here in the tree at `root`; `None`: this machine did, as for
/// every other platform.
pub fn c_libraries_by(root: &Path) -> Result<Option<String>, String> {
    if !is_elsewhere() || !made_for().is_mac() {
        return Ok(None);
    }
    let file = directory(root, made_for()).join("c").join(COMPILED_BY);
    let by = std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
    Ok(Some(by.trim().to_string()))
}

/// Puts the libraries of the key `key` that a Mac compiled for `platform` into its kit.
fn take_c_libraries(key: &str, platform: Platform, kit: &Path) -> Result<(), String> {
    let kept = kept_c_libraries(key)?.join(platform.triple());
    let to = kit.join("c");
    let io = |p: &Path, e: std::io::Error| format!("{}: {e}", p.display());
    let of = std::fs::read_dir(&kept).map_err(|e| {
        format!(
            "{} (`cargo xtask release elsewhere c-libraries` has a Mac make `c-libraries-{key}`: put that there, spec 035 FR42)",
            io(&kept, e)
        )
    })?;
    std::fs::create_dir_all(&to).map_err(|e| io(&to, e))?;
    for file in of {
        let file = file.map_err(|e| io(&kept, e))?;
        std::fs::copy(file.path(), to.join(file.file_name())).map_err(|e| io(&file.path(), e))?;
    }
    Ok(())
}

/// The first line that `program` prints with `args`.
fn first_line(program: &str, args: &[&str]) -> Result<String, String> {
    let said = Command::new(program).args(args).output();
    let said = said.map_err(|e| format!("{program}: {e}"))?;
    let said = String::from_utf8_lossy(&said.stdout);
    Ok(said.lines().next().unwrap_or_default().trim().to_string())
}

/// The libraries that the build scripts of `crates` make for `platform`, of all their C and C++, with `flags`.
fn libraries_of(
    root: &Path,
    crates: &[&str],
    platform: Platform,
    flags: &str,
) -> Result<Vec<PathBuf>, String> {
    if crates.is_empty() {
        return Ok(Vec::new());
    }
    let target = root.join("target/c-libraries");
    let mut cargo = Command::new(std::env::var("CARGO").unwrap_or_else(|_| "cargo".into()));
    // (build scripts run for `check` as they do for `build`)
    cargo.args(["check", "--release", "--locked"]);
    cargo.args(["--target", platform.triple()]);
    cargo.args(crates.iter().flat_map(|name| ["-p", name]));
    cargo
        .env("CARGO_TARGET_DIR", &target)
        .env("CFLAGS", flags)
        .env("CXXFLAGS", flags)
        .env("MACOSX_DEPLOYMENT_TARGET", "11.0");
    let status = cargo.current_dir(root).status();
    let status = status.map_err(|e| format!("cargo: {e}"))?;
    if !status.success() {
        return Err(format!("cargo check of {}: {status}", crates.join(", ")));
    }
    let build = target.join(platform.triple()).join("release/build");
    let mut all = Vec::new();
    for name in crates {
        let its = libraries_in(&build, name);
        if its.is_empty() {
            return Err(format!("{}: no library of {name}'s", build.display()));
        }
        all.extend(its);
    }
    Ok(all)
}

/// The libraries that the build script of the crate `name` left in cargo's directory `build`: in `<name>-<hash>/out`, or, since
/// cargo 1.100, in `<name>/<hash>/out`.
fn libraries_in(build: &Path, name: &str) -> Vec<PathBuf> {
    let mut files = Vec::new();
    crate::util::walk(build, &mut files);
    let is_its = |file: &PathBuf| {
        let mut parts = file.strip_prefix(build).into_iter().flat_map(Path::iter);
        let first = parts.next().and_then(|d| d.to_str()).unwrap_or_default();
        let hash = first.strip_prefix(name).map(|h| h.trim_start_matches('-'));
        let is_hash = |h: &str| h.bytes().all(|b| b.is_ascii_hexdigit());
        file.extension().is_some_and(|e| e == "a") && hash.is_some_and(is_hash)
    };
    files.retain(is_its);
    files.sort();
    files
}

/// `cargo xtask release c-libraries [--out DIR]`, on a Mac: compiles the C and C++ of slean's crates for both processors, by
/// Apple's compiler and with its SDK, into `out/c-libraries-<key>`, for [`take_c_libraries`]. Without `out` it only says the key.
pub fn compile_c_libraries(root: &Path, out: Option<&Path>) -> Result<(), String> {
    let key = c_libraries_key(root)?;
    let Some(out) = out else {
        println!("{key}");
        return Ok(());
    };
    if !cfg!(target_vendor = "apple") {
        return Err("release c-libraries: Apple's SDK is on a Mac alone (spec 035 FR42)".into());
    }
    let io = |p: &Path, e: std::io::Error| format!("{}: {e}", p.display());
    let maps = crate::release::c_prefix_maps(&crate::release::path_maps(root));
    let sdk = first_line("xcrun", &["--sdk", "macosx", "--show-sdk-version"])?;
    let by = format!("{}, SDK {sdk}", first_line("cc", &["--version"])?);
    for platform in [Platform::DarwinAarch64, Platform::Darwin] {
        let to = out
            .join(format!("c-libraries-{key}"))
            .join(platform.triple());
        std::fs::create_dir_all(&to).map_err(|e| io(&to, e))?;
        let mut names = std::collections::BTreeSet::new();
        // (slean's own apart: where cargo is given one of them, it knows only the crates that this one needs)
        for crates in [C_CRATES, OWN_C_CRATES] {
            for file in libraries_of(root, crates, platform, maps.trim())? {
                let name = file.file_name().unwrap_or_default();
                if !names.insert(name.to_os_string()) {
                    return Err(format!("{}: a second one of that name", file.display()));
                }
                std::fs::copy(&file, to.join(name)).map_err(|e| io(&file, e))?;
            }
        }
        let said = to.join(COMPILED_BY);
        std::fs::write(&said, format!("{by}\n")).map_err(|e| io(&said, e))?;
        println!("{}: {names:?} by {by}", to.display());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn told(tool: &str, platform: Platform, args: &[&str]) -> String {
        let args = args.iter().map(|a| a.to_string()).collect();
        clangs(tool, Path::new("/kit"), platform, args).join(" ")
    }

    /// spec 035 FR42: clang compiles and links for the platform with its headers and libraries, and none of this machine's; what
    /// it was asked for comes behind that, but for the C++ library beside rustc's LLVM.
    #[test]
    fn a_kit_s_clang_is_told_its_platform() {
        let arm = told(LINKER, Platform::LinuxAarch64, &["a.o", "-lc++", "-lm"]);
        assert!(
            arm.starts_with("--target=aarch64-linux-gnu --sysroot=/kit "),
            "{arm}"
        );
        assert!(
            arm.ends_with(" -fuse-ld=lld -Wl,--build-id a.o -lstdc++ -lm"),
            "{arm}"
        );
        let windows = told(CXX, Platform::Windows, &["-c", "a.cc"]);
        assert!(windows.contains("-nostdinc++") && windows.contains("/kit/include/c++/v1"));
        assert!(
            !windows.contains("fuse-ld") && windows.ends_with(" -c a.cc"),
            "{windows}"
        );
        for (platform, arch) in [
            (Platform::Darwin, "x86_64"),
            (Platform::DarwinAarch64, "arm64"),
        ] {
            let mac = told(LINKER, platform, &["a.o"]);
            assert!(
                mac.starts_with(&format!("--target={arch}-apple-macos11 ")),
                "{mac}"
            );
            for has in ["-nostdlib", "macos,11.0,15.5", "-adhoc_codesign", "-L/kit"] {
                assert!(mac.contains(has), "{has}: {mac}");
            }
        }
        assert_eq!(
            linker_variable(Platform::DarwinAarch64),
            "CARGO_TARGET_AARCH64_APPLE_DARWIN_LINKER"
        );
    }

    /// spec 035 FR42: a machine whose clang has no linker for macOS is told so before anything is compiled.
    #[cfg(unix)]
    #[test]
    fn a_missing_linker_is_told_first() {
        let dir = std::env::temp_dir().join(format!("slean-kit-linker-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let clang = dir.join("clang");
        // (as clang answers: the program's path, or its name alone)
        let says = "#!/bin/sh\np=\"$(dirname \"$0\")/${1#-print-prog-name=}\"\n[ -f \"$p\" ] && echo \"$p\" || echo \"${1#*=}\"\n";
        slean_test_env::script(&clang, says);
        let has = |platform| has_linker(clang.to_str().unwrap(), platform);
        std::fs::write(dir.join("ld.lld"), "").unwrap();
        assert_eq!(has(Platform::LinuxAarch64), Ok(()));
        assert_eq!(has(Platform::Windows), Ok(()));
        assert!(has(Platform::Darwin).unwrap_err().contains("no `ld64.lld`"));
        std::fs::write(dir.join("ld64.lld"), "").unwrap();
        assert_eq!(has(Platform::DarwinAarch64), Ok(()));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 035 FR42: lld finds the listed names, each in its library, those of the other processor not; and the list that is there
    /// is one.
    #[test]
    fn a_program_for_macos_finds_the_names_that_are_listed() {
        let kit = std::env::temp_dir().join(format!("slean-kit-names-{}", std::process::id()));
        let names = "# why\nlibSystem _stat arm64\nlibSystem _stat$INODE64 x86_64\nlibSystem _read\nlibc++ __Znwm\n";
        for (platform, has, lacks) in [
            (Platform::Darwin, "'_stat$INODE64'", "'_stat'"),
            (Platform::DarwinAarch64, "'_stat'", "'_stat$INODE64'"),
        ] {
            let _ = std::fs::remove_dir_all(&kit);
            std::fs::create_dir_all(&kit).unwrap();
            write_macos_libraries(names, platform, &kit).unwrap();
            let read = |name: &str| std::fs::read_to_string(kit.join(name)).unwrap();
            let system = read("libSystem.tbd");
            assert!(system.contains(has) && !system.contains(lacks) && system.contains("'_read'"));
            assert!(!system.contains("__Znwm") && read("libc++.tbd").contains("'__Znwm'"));
            assert_eq!(read("libm.tbd"), system);
            let _ = std::fs::remove_file(kit.join("libm.tbd"));
            assert!(write_macos_libraries("libfoo _f\n", platform, &kit).is_err());
        }
        let _ = std::fs::remove_dir_all(&kit);
        std::fs::create_dir_all(&kit).unwrap();
        let ours = std::fs::read_to_string(crate::util::repo_root().join(MACOS_NAMES)).unwrap();
        write_macos_libraries(&ours, Platform::Darwin, &kit).unwrap();
        let lines: Vec<&str> = ours.lines().filter(|l| !l.starts_with('#')).collect();
        assert!(lines.is_sorted() && lines.len() > 300);
        let _ = std::fs::remove_dir_all(&kit);
    }

    /// spec 004 FR57, spec 035 FR42: a Windows in wine isn't told where this machine has stock Lean, and has its own registry.
    #[test]
    fn wine_hears_nothing_of_this_machines_lean() {
        let run = of_wine(Path::new("/w/bin/wine"), Path::new("/w/windows-1"));
        let said = |name: &str| {
            let mut all = run.get_envs();
            let its = all.find(|(n, _)| *n == name);
            its.map(|(_, value)| value.map(|v| v.to_string_lossy().into_owned()))
        };
        assert_eq!(said(slean_test_env::STOCK_AT), Some(None));
        assert_eq!(said("WINEPREFIX"), Some(Some("/w/windows-1".into())));
    }

    /// spec 035 FR42: a Mac's libraries are made again when a crate that generates their C, or compiles it, is another one.
    #[test]
    fn the_key_of_a_mac_s_libraries_has_what_compiles_them() {
        let lock = std::fs::read_to_string(crate::util::repo_root().join("Cargo.lock")).unwrap();
        let lock = lock.parse::<toml::Table>().unwrap();
        let lock = lock["package"].as_array().unwrap();
        let names: Vec<&str> = needed(lock, C_CRATES)
            .iter()
            .map(|p| p["name"].as_str().unwrap())
            .collect();
        for has in C_CRATES.iter().chain(&["cc", "cxx-build"]) {
            assert!(names.contains(has), "{has}: {names:?}");
        }
        assert!(!names.contains(&"rayon"), "{names:?}");
        // one of slean's own: what it needs of others is asked, what it needs of slean's isn't
        let own = needed(lock, &["slean-cadical"]);
        let own: Vec<&str> = own.iter().map(|p| p["name"].as_str().unwrap()).collect();
        assert!(own.contains(&"slean-cadical") && own.contains(&"cadical-sys"));
        assert!(!own.contains(&"slean-base") && !own.contains(&"lean-obj"));
        let files = goes_by(&crate::util::repo_root().join("engines/slean-cadical")).unwrap();
        let is_there = |file: &PathBuf| file.is_file();
        assert!(files.len() >= 2 && files.iter().all(is_there), "{files:?}");
    }

    /// spec 035 FR42: which libraries are a crate's, by where its build script left them, in cargo's old way and in its new one.
    #[test]
    fn a_crate_s_libraries_are_found_where_cargo_has_them() {
        let dir = std::env::temp_dir().join(format!("slean-kit-build-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        for file in [
            "cxx/5c93e7786f130dd7/out/libcxxbridge1.a",
            "cxx/5c93e7786f130dd7/out/cxx.o",
            "cxx-gen/0123456789abcdef/out/libother.a",
            "zstd-sys-5c93e7786f130dd7/out/libzstd.a",
        ] {
            let file = dir.join(file);
            std::fs::create_dir_all(file.parent().unwrap()).unwrap();
            std::fs::write(file, "").unwrap();
        }
        let names = |of: &str| {
            let files = libraries_in(&dir, of);
            let names = files.iter().filter_map(|f| f.file_name()?.to_str());
            names.map(String::from).collect::<Vec<_>>()
        };
        assert_eq!(names("cxx"), ["libcxxbridge1.a"]);
        assert_eq!(names("zstd-sys"), ["libzstd.a"]);
        assert_eq!(names("zstd"), Vec::<String>::new());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 035 FR42: for macOS nothing is compiled here: a compiler's call leaves an empty file, and an archiver's the library that
    /// a Mac has made, or an error that says how to get it.
    #[test]
    fn a_mac_s_libraries_take_the_place_of_what_would_be_compiled() {
        let dir = std::env::temp_dir().join(format!("slean-kit-c-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("c")).unwrap();
        let at = |name: &str| dir.join(name).display().to_string();
        let args = |of: &[&str]| of.iter().map(|a| a.to_string()).collect::<Vec<_>>();
        assert_eq!(
            nothing_compiled(&args(&["-O3", "-c", "a.c", "-o", &at("a.o")])),
            Ok(0)
        );
        assert_eq!(std::fs::read(dir.join("a.o")).unwrap(), b"");
        let archived = args(&["cq", &at("libzstd.a"), &at("a.o")]);
        let why = c_library(&dir, &archived).unwrap_err();
        assert!(why.contains("c-libraries"), "{why}");
        std::fs::write(dir.join("c/libzstd.a"), "a Mac's").unwrap();
        assert_eq!(c_library(&dir, &archived), Ok(0));
        assert_eq!(std::fs::read(dir.join("libzstd.a")).unwrap(), b"a Mac's");
        let _ = std::fs::remove_dir_all(&dir);
    }
}
