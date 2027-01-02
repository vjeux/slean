//! `cargo xtask release` (spec 035): slean's release archives, the toolchains `elan` installs as
//! `vjeux/slean:v4.37.0-slean.<major>.<minor>.<patch>`, built and verified on our own machines
//! (or by the manual `release` workflow on GitHub's runners, DEC-7) and published only from ours.
//!
//! `build` stages a self-contained toolchain and writes it as a `.tar.zst` archive with its
//! `.sha256` file, and never runs `gh` (FR1). `verify` checks an archive against elan 4.5.0's own
//! rules (`elan-dist/src/component/package.rs`, `manifestation.rs`), unpacks it the way elan does
//! into a fresh directory, and runs smoke checks there with the build machine's home and build
//! tree hidden (FR3-FR5). `publish` plans its `gh` calls from the release's state on GitHub and
//! refuses any that would change a published release or replace an asset (FR2, FR6).

pub use crate::platform::Platform;
use crate::platform::{is_elsewhere, made_for};
use crate::util::{self, Args};
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use std::ffi::OsStr;
use std::io::{BufReader, BufWriter, Read, Seek, SeekFrom, Write};
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

pub const USAGE: &str =
    "  release build --tag v<lean>-slean.X.Y.Z [--profile pgo|release] [--toolchain DIR] [--stock DIR]
                [--platform P] [--pgo-profile FILE | --pgo-profile-url URL] [--out DIR] [--jobs N]
      Packages slean for elan (spec 035), taking nothing of a stock release (DEC-9): slean's lean,
      lake, leanc, leanchecker, leanexport and leanir (symbol tables stripped), Lean's sources,
      licenses and headers from the vendored stdlib/, Lean's core built from its sources by slean
      as one package pack (lib/lean/core.slean), every file materialized (no hard links, no
      symlink leaving its directory), and slean-release.json, written as
      OUT/slean-<lean>-slean.X.Y.Z-<elan target>.tar.zst and its .sha256 (OUT: target/slean-release).
      The binaries come from --toolchain (a release-profile toolchain built with
      --library-from-source), else from a build run here (`xtask slean --pgo`, or `--lto` for
      --profile release, with --library-from-source) with the build machine's paths remapped out of
      them. --pgo-profile FILE builds the PGO binaries with that merged profile (`xtask slean
      --pgo-use FILE`), skipping the instrumented build and its training (FR29: one that another
      machine trained on the same sources); --pgo-profile-url URL downloads it first (the release
      workflow's `pgo_profile_url`). Refused: binaries optimized with a profile of other sources.
      --stock DIR names a stock release the core is compared with byte for byte (the manifest's
      core_compared_with). --platform P packs a toolchain that was built here for another platform
      (`xtask slean --platform P`, FR42). Never runs gh.
  release xtask --platform P --out DIR
      This program for another platform, in DIR, where `pack-training` and `build --platform` put it, too: it takes as long to compile
      as an archive to pack, and can be there before (spec 035 FR42).
  release pack-training TOOLCHAIN --platform P --elab-tests DIR --out DIR [--jobs N]
      Packs an instrumented toolchain (`xtask slean --platform P --pgo-generate`) with Lean's tests/elab into
      DIR/train-P.tar.zst, and compiles this program for P beside it: what a machine of that platform trains it with
      (`release elsewhere train`; by hand there: `xtask-P release train train-P.tar.zst --out RAW`; FR42).
  release train TOOLCHAIN --elab-tests DIR --out RAW [--run-with COMMAND] [--jobs N]
      Trains an instrumented toolchain (`xtask slean --platform P --pgo-generate`) where its programs run: with an
      emulator here (--run-with 'qemu-aarch64 -L target/kit/linux_aarch64'), or on a Mac, which needs nothing but this
      program, the toolchain and Lean's tests/elab (FR42). Its counts go to RAW.
  release profile RAW --out FILE
      Merges those counts into the profile that `xtask slean --platform P --pgo-use FILE` takes, of this tree's sources.
  release c-libraries [--out DIR]
      On a Mac: compiles the C and C++ of slean's crates for both of its processors, with Apple's SDK, into
      DIR/c-libraries-<key> (FR42). Without --out: the key of what this tree has, for which a build for macOS wants them in
      ~/.cache/slean/release-deps.
  release verify ARCHIVE [--keep] [--no-hide] [--emulated]
      Checks ARCHIVE the way elan 4.5.0 installs it: its .sha256 file, its name against elan's
      asset matcher, zstd windows within elan's decoder limit, one top-level directory, no hard
      link, no symlink leaving its directory. Unpacks it into a fresh temporary directory, checks
      the toolchain (slean's binaries, the helper tools, Init, headers, run paths, no build-machine
      path), and runs the smoke checks (lean --version, elaborating a file, lake --version, a lake
      build of a library and an executable, the executable, leanchecker, leanc) with the build
      machine's home and checkout hidden (a private mount namespace; --no-hide: a clean
      environment only). Writes ARCHIVE.verified.json, which publish --attach requires. --emulated: a look beforehand at
      another platform's archive (FR42): Windows' in wine, by the xtask-windows.exe beside it; ARM Linux's by an emulator that
      the kernel starts for its programs. No step is barred for what it takes, and nothing is written that the archive could be
      attached with.
  release ask --tag TAG [--commit REV] [--main REV] [--notes FILE]
      All that `publish --finalize` would refuse the release of TAG at REV (HEAD) for by what's in this clone, each check, random number,
      soundness fix and named issue at once (FR34 to FR36): for the hours before there's a draft. Nothing is asked of GitHub.
  release publish --tag TAG [--repo OWNER/NAME] [--main REV] (--draft [--commit REV] [--notes FILE] |
                  --attach ARCHIVE | --finalize [--platforms linux,darwin_aarch64] [--gate FILE] |
                  --attach-late ARCHIVE,BOOTSTRAPPER [--repair REV] | --notes FILE) [--dry-run]
      Drives TAG's GitHub release through gh, refusing whatever would change a published release
      or replace an asset: --draft creates the draft at REV (default HEAD, on origin/main, or
      on origin/lean-<version>, the branch of TAG's Lean version, or on the release's own branch,
      origin/lean-<version>-slean.<major>.<minor>), with FILE's release notes
      (Markdown: what changed since the previous release, written from `git log --oneline
      <previous tag>..REV`) under \"What's new\"; --notes FILE alone puts them in an existing
      release's notes, in place of the ones it has (FR31);
      --attach uploads a verified, clean archive of the draft's commit for a platform it lacks and
      records its SHA-256 in the notes; --finalize uploads SHA256SUMS and publishes the draft as
      the latest release once every platform is attached, refusing a draft with no release notes,
      or on whose commit the full check (or, since one below it that it was right on, its landing's checks) was not right
      by the records in target/full-check (FR34), or whose Linux archive has not passed the release gate (a release-gate.yml run, or --gate
      FILE, the verdict of one that ran here, FR34), or whose commit lacks one of main's
      soundness fixes (FR35). --draft and --notes refuse
      notes naming an issue the release's commit does not fix (FR36). --main REV: where main was when
      the release was cut (default: origin/main as it is); the fixes that the release must have are
      those of REV, and what main got since holds nothing up. --attach-late gives a published release
      a platform it lacks (an archive of its commit, verified and clean, with its bootstrapper):
      it uploads them, adds their lines to the notes' checksums and replaces SHA256SUMS with a
      superset of its lines, then checks GitHub's digests. --repair REV: that platform needed a
      repair of its own, and its archive is built from REV, a later commit than the release's on
      one of origin's branches; the notes have to name it (--notes, before). --dry-run prints the
      writes instead.
  release llvm --out DIR
      Downloads LLVM's own Linux release of rustc's LLVM version into DIR and prints its bin
      directory: the clang a Linux PGO build needs (one profile format for Rust and C) on a
      machine without one, such as GitHub's runners in the release workflow (DEC-7).
  release llvm-mingw --out DIR
      Downloads the LLVM-MinGW release a Windows release bundles (pinned) into DIR and prints its
      bin directory, so the release workflow builds slean for Windows with the same toolchain
      (FR11).
";

pub const LEAN_VERSION: &str = slean_base::lean_release::VERSION;
pub const DEFAULT_REPO: &str = slean_base::releases::REPO;
pub const SLEAN_BINARIES: [&str; 6] = [
    "lean",
    "lake",
    "leanc",
    "leanchecker",
    "leanexport",
    "leanir",
];
/// The stock helper tools an archive must carry (spec 035 FR4): the linker is `ld64.lld` in the
/// macOS releases, `ld.lld` in the Linux ones.
pub const HELPER_TOOLS: [&str; 5] = [
    "clang",
    if cfg!(target_os = "macos") {
        "ld64.lld"
    } else {
        "ld.lld"
    },
    "llvm-ar",
    "leantar",
    "leanmake",
];
/// spec 035 FR4, DEC-9: the helper tools of an archive that bundles no C compiler: slean's Linux and
/// macOS releases of the default Lean version, whose `leanc` and Lake run the host's (`cc`).
pub const UNBUNDLED_HELPER_TOOLS: [&str; 2] = ["leantar", "leanmake"];

/// How a release from a toolchain is assembled (spec 035 FR4, FR10, DEC-9).
#[derive(Debug, PartialEq)]
struct Assembly {
    /// It bundles a C compiler: LLVM-MinGW's on Windows (FR11); elsewhere `leanc` and Lake run the
    /// host's, as Lean's own builds without a bundled LLVM do (Lake's `LeanInstall.get`).
    bundled_cc: bool,
}

/// spec 035 FR4, FR10, DEC-9: how a release from `toolchain` on `platform` is assembled. It takes
/// nothing from a stock toolchain: the toolchain links with slean's own libraries
/// ([`links_are_sleans`]) and carries slean's own core, built from Lean's sources (`xtask slean
/// --library-from-source`), and the release bundles a C compiler on Windows alone (LLVM-MinGW's,
/// FR11). Any other toolchain is refused, never packaged from a stock copy.
fn assembly(toolchain: &Path, platform: Platform) -> Result<Assembly, String> {
    let sleans = links_are_sleans(toolchain);
    let from_source = toolchain
        .join("lib/lean")
        .join(crate::library_src::FROM_SOURCE)
        .is_file();
    if !sleans {
        return Err(format!(
            "{}: links with stock Lean's libraries, not slean's own: build the toolchain with `xtask \
             slean --library-from-source` (a release takes nothing from a stock toolchain, spec 035 \
             FR4, DEC-9)",
            toolchain.display()
        ));
    }
    if !from_source {
        return Err(format!(
            "{}: links with slean's own libraries, but its Lean library is not one slean built from \
             source: build the toolchain with `xtask slean --library-from-source` (a release of it takes \
             nothing from a stock toolchain, spec 035 FR4, DEC-9)",
            toolchain.display()
        ));
    }
    // Windows bundles LLVM-MinGW's C toolchain (FR11), never a stock copy's.
    Ok(Assembly {
        bundled_cc: platform == Platform::Windows,
    })
}

/// spec 035 FR11: of [`crate::shared_lib::STOCK_LIBS`], what a Windows release builds itself from Lean's sources
/// (`release_src::build_manifest_lib`: every executable's manifest, which leanc links on Windows), so
/// that it is no stock file there.
const BUILT_FROM_LEANS_SOURCES: [&str; 1] = ["lib/lean/libleanmanifest.a"];

/// Whether `rel`, one of [`crate::shared_lib::STOCK_LIBS`], is a stock file in a toolchain or release for
/// `windows` (a Windows one builds [`BUILT_FROM_LEANS_SOURCES`] itself).
fn is_stock_lib(rel: &str, windows: bool) -> bool {
    !(windows && BUILT_FROM_LEANS_SOURCES.contains(&rel))
}

/// spec 035 FR28: the newest glibc a Linux archive's programs and libraries may need: Ubuntu
/// 22.04's (glibc 2.35), the oldest distribution the release supports, which its Linux builds run
/// on (an archive built on Ubuntu 24.04 needed `GLIBC_2.39`, and its installer warned on 22.04).
pub const GLIBC_PORTABLE: [u32; 3] = [2, 35, 0];

/// A glibc symbol version's number (`2.2.5`, `2.34`), padded to three parts; `None` for another
/// name (`GLIBC_PRIVATE`'s `PRIVATE`).
pub(crate) fn glibc_version(v: &str) -> Option<[u32; 3]> {
    let mut out = [0u32; 3];
    let mut parts = v.split('.');
    for slot in &mut out {
        match parts.next() {
            Some(p) => *slot = p.parse().ok()?,
            None => break,
        }
    }
    parts.next().is_none().then_some(out)
}

/// spec 035 FR28: the newest `GLIBC_` symbol version the ELF file `bytes` needs (its
/// `SHT_GNU_VERNEED` entries); `None` for a file that is no 64-bit ELF or needs none.
pub fn glibc_needed(bytes: &[u8]) -> Result<Option<[u32; 3]>, String> {
    use object::read::elf::ElfFile64;
    let Ok(file) = ElfFile64::<object::Endianness>::parse(bytes) else {
        return Ok(None);
    };
    let endian = file.endian();
    let sections = file.elf_section_table();
    let err = |e: object::read::Error| e.to_string();
    let Some((mut needs, link)) = sections.gnu_verneed(endian, bytes).map_err(err)? else {
        return Ok(None);
    };
    let strings = sections.strings(endian, bytes, link).map_err(err)?;
    let mut newest = None;
    while let Some((_, mut auxs)) = needs.next().map_err(err)? {
        while let Some(aux) = auxs.next().map_err(err)? {
            let name = aux.name(endian, strings).map_err(err)?;
            let v = std::str::from_utf8(name)
                .ok()
                .and_then(|n| n.strip_prefix("GLIBC_"))
                .and_then(glibc_version);
            newest = newest.max(v);
        }
    }
    Ok(newest)
}

/// spec 035 FR28: that no ELF file of the unpacked Linux toolchain `dir` needs a glibc newer than
/// [`GLIBC_PORTABLE`]: the files that do, each with the version it needs.
fn glibc_is_portable(dir: &Path) -> Result<(), String> {
    let mut newer = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        for e in sorted_entries(&d).map_err(|e| format!("{}: {e}", d.display()))? {
            let p = e.path();
            let Ok(meta) = std::fs::symlink_metadata(&p) else {
                continue;
            };
            if meta.is_dir() {
                stack.push(p);
                continue;
            }
            if !meta.is_file() {
                continue;
            }
            let bytes = std::fs::read(&p).map_err(|e| format!("{}: {e}", p.display()))?;
            if !bytes.starts_with(b"\x7fELF") {
                continue;
            }
            if let Some(v) = glibc_needed(&bytes).map_err(|e| format!("{}: {e}", p.display()))?
                && v > GLIBC_PORTABLE
            {
                let rel = p.strip_prefix(dir).unwrap_or(&p).display().to_string();
                newer.push(format!("{rel} needs GLIBC_{}.{}.{}", v[0], v[1], v[2]));
            }
        }
    }
    if newer.is_empty() {
        return Ok(());
    }
    Err(format!(
        "spec 035 FR28: needs a glibc newer than {}.{}: {}",
        GLIBC_PORTABLE[0],
        GLIBC_PORTABLE[1],
        newer.join(", ")
    ))
}

/// spec 035 FR10 (Windows): that the unpacked toolchain `dir` holds none of stock Lean's static libraries
/// ([`crate::shared_lib::STOCK_LIBS`]) and at least one DLL of slean's in `bin` (it exports the
/// binary's entry point), and that each import library in `lib/lean` has its DLL in `bin`.
fn windows_libs_are_sleans(dir: &Path) -> Result<(), String> {
    let left: Vec<&str> = crate::shared_lib::STOCK_LIBS
        .iter()
        .copied()
        .filter(|l| is_stock_lib(l, true) && dir.join(l).symlink_metadata().is_ok())
        .collect();
    if !left.is_empty() {
        return Err(format!(
            "spec 035 FR10: stock Lean's {} in an archive with no stock toolchain",
            left.join(", ")
        ));
    }
    let mut dlls = BTreeSet::new();
    for e in sorted_entries(&dir.join("bin"))? {
        let name = e.file_name().to_string_lossy().to_string();
        if name.to_ascii_lowercase().ends_with(".dll") && crate::shared_lib::is_sleans(&e.path())? {
            dlls.insert(name);
        }
    }
    if dlls.is_empty() {
        return Err("spec 035 FR10: no DLL of slean's in bin".into());
    }
    for e in sorted_entries(&dir.join("lib/lean"))? {
        let name = e.file_name().to_string_lossy().to_string();
        if let Some(stem) = name.strip_suffix(".dll.a") {
            if !dlls.contains(&format!("{stem}.dll")) {
                return Err(format!(
                    "spec 035 FR10: lib/lean/{name} imports bin/{stem}.dll, which is not slean's"
                ));
            }
        }
    }
    let small = Path::new("lib/lean").join(crate::win_dll::SMALL);
    let small = small.join(crate::win_dll::BENEATH);
    match dir.join(&small).is_file() {
        true => Ok(()),
        false => Err(format!("spec 035 FR10: no {}", small.display())),
    }
}

/// spec 035 FR10 (Windows): that the unpacked toolchain `dir` holds the whole set: each DLL of
/// [`crate::shared_lib::WINDOWS_DLLS`] in `bin`, where the toolchain's Lake looks for Lean's
/// libraries (`Lake.leanSharedDynlibs`, `libleanshared_3.dll` among them since v4.37), and each
/// import library a program links in `lib/lean`.
fn windows_set_is_complete(dir: &Path) -> Result<(), String> {
    let dlls = crate::shared_lib::WINDOWS_DLLS.map(|dll| format!("bin/{dll}"));
    let libs = crate::shared_lib::windows_import_libs().map(|lib| format!("lib/lean/{lib}"));
    let missing: Vec<String> = (dlls.into_iter().chain(libs))
        .filter(|rel| !dir.join(rel).is_file())
        .collect();
    if missing.is_empty() {
        Ok(())
    } else {
        Err(format!(
            "spec 035 FR10: no {} of slean's DLL set",
            missing.join(", ")
        ))
    }
}

/// spec 035 FR10 (Windows): copies into the release `stage` the toolchain's DLLs that are slean's (each
/// exports the binary's entry point: the one that holds the code, and those by the names of official Lean's) into `bin`, its import libraries
/// (`lib/lean/*.dll.a`) into `lib/lean`, and there the small one that `lean.exe` loads ([`crate::win_dll`]); returns
/// how many DLLs. A toolchain with none fails: its release would link nothing.
fn stage_windows_libs(toolchain: &Path, stage: &Path) -> Result<usize, String> {
    let io = |p: &Path, e: std::io::Error| format!("{}: {e}", p.display());
    let mut dlls = 0;
    for e in sorted_entries(&toolchain.join("bin"))? {
        let p = e.path();
        let dll = p.extension().is_some_and(|x| x.eq_ignore_ascii_case("dll"));
        if dll && crate::shared_lib::is_sleans(&p)? {
            let to = stage.join("bin").join(e.file_name());
            let _ = std::fs::remove_file(&to);
            std::fs::copy(&p, &to).map_err(|e| io(&p, e))?;
            dlls += 1;
        }
    }
    if dlls == 0 {
        return Err(format!(
            "spec 035 FR10: {} holds no DLL of slean's in bin",
            toolchain.display()
        ));
    }
    for e in sorted_entries(&toolchain.join("lib/lean"))? {
        if e.file_name().to_string_lossy().ends_with(".dll.a") {
            let to = stage.join("lib/lean").join(e.file_name());
            let _ = std::fs::remove_file(&to);
            std::fs::copy(e.path(), &to).map_err(|err| io(&e.path(), err))?;
        }
    }
    let small = Path::new("lib/lean").join(crate::win_dll::SMALL);
    std::fs::create_dir_all(stage.join(&small)).map_err(|e| io(&stage.join(&small), e))?;
    let small = small.join(crate::win_dll::BENEATH);
    std::fs::copy(toolchain.join(&small), stage.join(&small))
        .map_err(|e| io(&toolchain.join(&small), e))?;
    Ok(dlls)
}

/// spec 035 FR4, DEC-9: [`bundles_c_compiler`] as predicted before a toolchain is built; once it is,
/// a release asks the toolchain ([`assembly`]).
pub fn bundles_c_compiler(lean: &str, platform: Platform) -> bool {
    platform == Platform::Windows || lean != LEAN_VERSION
}

/// spec 035 FR4, FR10: whether `toolchain` links the programs leanc and Lake build against slean's own
/// libraries alone: it has slean's static runtime and none of stock Lean's ([`crate::shared_lib::STOCK_LIBS`]
/// in `lib/lean`), as `xtask slean` leaves the toolchain of a Lean version whose stock libraries
/// slean replaces. Such a Linux or macOS release bundles no C compiler.
pub fn links_are_sleans(toolchain: &Path) -> bool {
    toolchain
        .join("lib/lean")
        .join(crate::shared_lib::RT_STATIC)
        .is_file()
        && crate::shared_lib::STOCK_LIBS
            .iter()
            .filter(|l| l.starts_with("lib/lean/") && is_stock_lib(l, made_for().is_windows()))
            .all(|l| !toolchain.join(l).exists())
}

pub use slean_base::releases::MANIFEST;
pub const SUMS: &str = "SHA256SUMS";
/// The largest zstd window elan's decoder accepts: the zstd crate's default limit
/// (`ZSTD_WINDOWLOG_LIMIT_DEFAULT`, 2^27 bytes).
pub const ELAN_MAX_WINDOW: u64 = 1 << 27;
const SUMS_BEGIN: &str = "<!-- slean-release-sha256 -->";
const SUMS_END: &str = "<!-- /slean-release-sha256 -->";
const NOTES_BEGIN: &str = "<!-- slean-release-notes -->";
const NOTES_END: &str = "<!-- /slean-release-notes -->";
/// Libraries a toolchain binary may take from the system: glibc's and the C/C++ runtimes.
const SYSTEM_LIBS: [&str; 11] = [
    "libc.so.6",
    "libm.so.6",
    "libdl.so.2",
    "libpthread.so.0",
    "librt.so.1",
    "libutil.so.1",
    "libresolv.so.2",
    "ld-linux-x86-64.so.2",
    "ld-linux-aarch64.so.1",
    "libgcc_s.so.1",
    "libstdc++.so.6",
];

/// spec 035 FR2, spec 036 FR6: the branches a release's commit may be on: origin/main, and its Lean
/// version's branch (`origin/lean-<version>`, main merged into it with its version's changes; a
/// release candidate's is its release's; main's own version has one while a release of it holds
/// less than main). And the release's own (`origin/lean-<version>-slean.<major>.<minor>`), where its
/// last commits lie once the others have gone on (1.29.0 of Lean 4.36.0).
fn release_homes(tag: &Tag) -> [String; 3] {
    let release = tag.lean.split("-rc").next().unwrap_or(&tag.lean);
    let [major, minor, _] = tag.version;
    [
        "origin/main".to_string(),
        format!("origin/lean-{release}"),
        format!("origin/lean-{release}-slean.{major}.{minor}"),
    ]
}

/// The commit `rev` that a platform's archive, which comes late, is built from in place of the release's own commit `of`,
/// because that platform needed a repair (spec 035 FR6): a later one that is on a branch of origin's.
fn repaired_at(root: &Path, of: &str, rev: &str) -> Result<String, String> {
    let commit = format!("{rev}^{{commit}}");
    let commit = git(root, &["rev-parse", "--verify", &commit])?;
    if commit == of || git(root, &["merge-base", "--is-ancestor", of, &commit]).is_err() {
        return Err(format!(
            "--repair {rev}: {commit} doesn't come after the release's commit, {of}"
        ));
    }
    if !crate::checks::is_published(root, &commit) {
        return Err(format!(
            "--repair {rev}: {commit} is on no branch of origin's that's published: an archive names a published commit"
        ));
    }
    Ok(commit)
}

/// A release tag, `v<lean version>-slean.<major>.<minor>.<patch>` (spec 035 FR2, DEC-1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tag {
    pub lean: String,
    /// slean's own version: major, minor, patch.
    pub version: [u32; 3],
}

impl Tag {
    pub fn parse(s: &str) -> Result<Tag, String> {
        let bad = || {
            format!(
                "{s}: a release tag is v<lean version>-slean.<major>.<minor>.<patch>, e.g. v{LEAN_VERSION}-slean.1.0.0 (spec 035 FR2)"
            )
        };
        let release = slean_base::releases::Release::of_tag(s).ok_or_else(bad)?;
        let mut version = [0; 3];
        for (number, text) in version.iter_mut().zip(release.number.split('.')) {
            *number = text.parse().map_err(|_| bad())?;
        }
        Ok(Tag {
            lean: release.lean.to_string(),
            version,
        })
    }
    /// slean's version, `<major>.<minor>.<patch>`.
    pub fn slean_version(&self) -> String {
        let [a, b, c] = self.version;
        format!("{a}.{b}.{c}")
    }
    pub fn name(&self) -> String {
        format!("v{}-slean.{}", self.lean, self.slean_version())
    }
    pub fn stem(&self, p: Platform) -> String {
        format!(
            "slean-{}-slean.{}-{}",
            self.lean,
            self.slean_version(),
            p.informal()
        )
    }
    pub fn archive(&self, p: Platform) -> String {
        format!("{}.tar.zst", self.stem(p))
    }
}

/// spec 035 FR9: the bootstrapper of platform `p` (spec 035 FR19), `slean-install-<platform>` (on
/// Windows `slean-install-windows-x86_64.exe` so it keeps `.exe` without containing elan's
/// `"windows."` archive needle, spec 035 FR3).
pub fn bootstrapper_name(p: Platform) -> String {
    match p {
        Platform::Windows => "slean-install-windows-x86_64.exe".into(),
        _ => format!("slean-install-{}", p.informal()),
    }
}

/// The platform a bootstrapper's name names.
pub fn parse_bootstrapper_name(name: &str) -> Option<Platform> {
    if name == "slean-install-windows-x86_64.exe" {
        return Some(Platform::Windows);
    }
    let p = Platform::parse(name.strip_prefix("slean-install-")?)?;
    (bootstrapper_name(p) == name).then_some(p)
}

/// spec 035 FR8: `import Lean` by the toolchain that the bootstrapper installed at `installed`, and that it leaves the library's one file, `lib/lean/core.slean`, as it
/// is: that's read as it came. The verify step's note ("" for a toolchain that has no such file).
fn bootstrapped_core_is_read(installed: &Path, cache_home: &Path) -> Result<String, String> {
    let core = installed.join("lib/lean").join(slean_pack::install::CORE);
    if !core.is_file() {
        return Ok(String::new());
    }
    let s = core.display();
    let stamp = |p: &Path| {
        std::fs::metadata(p)
            .and_then(|m| Ok((m.len(), m.modified()?)))
            .ok()
    };
    let before = stamp(&core);
    let dir = cache_home.join("smoke");
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let file = dir.join("ImportLean.lean");
    std::fs::write(&file, "import Lean\n").map_err(|e| format!("{}: {e}", file.display()))?;
    let t = Instant::now();
    let lean_bin = if cfg!(windows) {
        "bin/lean.exe"
    } else {
        "bin/lean"
    };
    let o = Command::new(installed.join(lean_bin))
        .arg(&file)
        .env("XDG_CACHE_HOME", cache_home)
        .output()
        .map_err(|e| format!("{}: {e}", installed.display()))?;
    let secs = t.elapsed().as_secs_f64();
    if !o.status.success() {
        return Err(format!(
            "`lean` on `import Lean` after the bootstrapper failed: {}",
            String::from_utf8_lossy(&o.stderr).trim()
        ));
    }
    if stamp(&core) != before {
        return Err(format!(
            "`lean` on `import Lean` after the bootstrapper changed {s} (spec 035 FR8)"
        ));
    }
    Ok(format!("; `import Lean` then took {secs:.1} s"))
}

pub fn parse_archive_name(name: &str) -> Option<(Tag, Platform)> {
    let rest = name.strip_suffix(".tar.zst")?.strip_prefix("slean-")?;
    let (version, platform) = rest.rsplit_once('-')?;
    let tag = Tag::parse(&format!("v{version}")).ok()?;
    let p = Platform::parse(platform)?;
    (tag.archive(p) == name).then_some((tag, p))
}

// elan 4.5.0's path and symlink rules and its unpacking, shared with the bootstrapper (spec 035
// FR7), so that `release verify` checks the code users run.
#[cfg(test)]
use slean_install::strip_first_dir;
pub use slean_install::{is_plain_name, symlink_is_contained, unpack_like_elan};

/// The asset elan on `p` downloads: the first whose name contains `<informal target>.`.
pub fn elan_pick(assets: &[String], p: Platform) -> Option<&str> {
    assets
        .iter()
        .find(|a| a.contains(&p.needle()))
        .map(|a| a.as_str())
}

/// spec 035 FR3: elan cannot pick the wrong asset: per platform, at most one name contains its
/// needle, and that one is the platform's archive.
pub fn check_asset_names(tag: &Tag, assets: &[String]) -> Result<(), String> {
    for p in Platform::ALL {
        let matching: Vec<&String> = assets.iter().filter(|a| a.contains(&p.needle())).collect();
        if matching.len() > 1 || matching.first().is_some_and(|a| **a != tag.archive(p)) {
            return Err(format!(
                "elan on {} would choose among {matching:?}: only {} may contain {:?} (spec 035 FR3)",
                p.informal(),
                tag.archive(p),
                p.needle()
            ));
        }
    }
    Ok(())
}

/// The window size of each zstd frame (RFC 8878 3.1.1); skippable frames are skipped.
pub fn zstd_frames<R: Read + Seek>(r: &mut R) -> Result<Vec<u64>, String> {
    let e = |e: std::io::Error| format!("zstd frame: {e}");
    let mut windows = Vec::new();
    loop {
        let mut magic = [0u8; 4];
        match r.read(&mut magic[..1]).map_err(e)? {
            0 => return Ok(windows),
            _ => r.read_exact(&mut magic[1..]).map_err(e)?,
        }
        let magic = u32::from_le_bytes(magic);
        if magic & 0xFFFF_FFF0 == 0x184D_2A50 {
            let mut size = [0u8; 4];
            r.read_exact(&mut size).map_err(e)?;
            r.seek(SeekFrom::Current(u32::from_le_bytes(size) as i64))
                .map_err(e)?;
            continue;
        }
        if magic != 0xFD2F_B528 {
            return Err(format!("not a zstd frame (magic {magic:#010x})"));
        }
        let mut b = [0u8; 1];
        r.read_exact(&mut b).map_err(e)?;
        let fhd = b[0];
        let single = fhd & 0x20 != 0;
        let mut window = 0u64;
        if !single {
            r.read_exact(&mut b).map_err(e)?;
            let log = 10 + (b[0] >> 3) as u32;
            let base = 1u64 << log;
            window = base + (base / 8) * (b[0] & 7) as u64;
        }
        let dict = [0i64, 1, 2, 4][(fhd & 3) as usize];
        r.seek(SeekFrom::Current(dict)).map_err(e)?;
        let fcs_len = match fhd >> 6 {
            0 => usize::from(single),
            1 => 2,
            2 => 4,
            _ => 8,
        };
        let mut fcs = [0u8; 8];
        r.read_exact(&mut fcs[..fcs_len]).map_err(e)?;
        let mut size = u64::from_le_bytes(fcs);
        if fcs_len == 2 {
            size += 256;
        }
        if single {
            window = size;
        }
        loop {
            let mut bh = [0u8; 4];
            r.read_exact(&mut bh[..3]).map_err(e)?;
            let bh = u32::from_le_bytes(bh);
            let len = match (bh >> 1) & 3 {
                1 => 1,
                3 => return Err("zstd frame: reserved block type".into()),
                _ => (bh >> 3) as i64,
            };
            r.seek(SeekFrom::Current(len)).map_err(e)?;
            if bh & 1 != 0 {
                break;
            }
        }
        if fhd & 4 != 0 {
            r.seek(SeekFrom::Current(4)).map_err(e)?;
        }
        windows.push(window);
    }
}

pub fn check_zstd_windows(windows: &[u64]) -> Result<(), String> {
    if windows.is_empty() {
        return Err("no zstd frame".into());
    }
    match windows.iter().find(|w| **w > ELAN_MAX_WINDOW) {
        Some(w) => Err(format!(
            "a zstd window of {w} bytes: elan's decoder takes at most {ELAN_MAX_WINDOW} (spec 035 FR3)"
        )),
        None => Ok(()),
    }
}

pub(crate) fn header(kind: tar::EntryType, mode: u32, size: u64, mtime: u64) -> tar::Header {
    let mut h = tar::Header::new_gnu();
    h.set_entry_type(kind);
    h.set_mode(mode);
    h.set_size(size);
    h.set_mtime(mtime);
    h.set_uid(0);
    h.set_gid(0);
    h
}

fn io(p: &Path) -> impl Fn(std::io::Error) -> String + '_ {
    move |e| format!("{}: {e}", p.display())
}

pub(crate) fn sorted_entries(dir: &Path) -> Result<Vec<std::fs::DirEntry>, String> {
    let mut v = std::fs::read_dir(dir)
        .and_then(|it| it.collect::<Result<Vec<_>, _>>())
        .map_err(|e| format!("{}: {e}", dir.display()))?;
    v.sort_by_key(|e| e.file_name());
    Ok(v)
}

/// Writes `stage` as a tar stream under the one directory `stem`: sorted, owner 0, one mtime,
/// files as files (never hard links), symlinks only to their own directory or below (FR3).
pub fn write_tar<W: Write>(w: W, stage: &Path, stem: &str, mtime: u64) -> Result<W, String> {
    fn add<W: Write>(
        b: &mut tar::Builder<W>,
        dir: &Path,
        name: &Path,
        mtime: u64,
    ) -> Result<(), String> {
        #[cfg(unix)]
        let mode = std::fs::metadata(dir)
            .map_err(io(dir))?
            .permissions()
            .mode()
            & 0o777;
        #[cfg(not(unix))]
        let mode = 0o755u32;
        b.append_data(
            &mut header(tar::EntryType::Directory, mode, 0, mtime),
            name,
            std::io::empty(),
        )
        .map_err(io(dir))?;
        for e in sorted_entries(dir)? {
            let (path, n) = (e.path(), name.join(e.file_name()));
            let md = std::fs::symlink_metadata(&path).map_err(io(&path))?;
            if md.file_type().is_symlink() {
                let target = std::fs::read_link(&path).map_err(io(&path))?;
                if !symlink_is_contained(&target) {
                    return Err(format!(
                        "{}: a symlink to {} leaves its directory (spec 035 FR3)",
                        path.display(),
                        target.display()
                    ));
                }
                b.append_link(
                    &mut header(tar::EntryType::Symlink, 0o777, 0, mtime),
                    &n,
                    &target,
                )
                .map_err(io(&path))?;
            } else if md.is_dir() {
                add(b, &path, &n, mtime)?;
            } else if md.is_file() {
                #[cfg(unix)]
                let fmode = md.permissions().mode() & 0o777;
                #[cfg(not(unix))]
                let fmode = if path.extension().is_some_and(|e| e == "exe" || e == "dll") {
                    0o755u32
                } else {
                    0o644u32
                };
                let mut h = header(tar::EntryType::Regular, fmode, md.len(), mtime);
                let f = std::fs::File::open(&path).map_err(io(&path))?;
                b.append_data(&mut h, &n, BufReader::with_capacity(1 << 20, f))
                    .map_err(io(&path))?;
            } else {
                return Err(format!(
                    "{}: not a file, directory or symlink",
                    path.display()
                ));
            }
        }
        Ok(())
    }
    let mut b = tar::Builder::new(w);
    add(&mut b, stage, Path::new(stem), mtime)?;
    b.into_inner().map_err(|e| format!("tar: {e}"))
}

pub fn sha256_file(path: &Path) -> Result<String, String> {
    let mut f = std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut h = Sha256::new();
    let mut buf = vec![0u8; 1 << 20];
    loop {
        let n = f
            .read(&mut buf)
            .map_err(|e| format!("{}: {e}", path.display()))?;
        if n == 0 {
            break;
        }
        h.update(&buf[..n]);
    }
    Ok(hex(&h.finalize()))
}

pub(crate) fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn sidecar(archive: &Path, suffix: &str) -> PathBuf {
    let mut s = archive.as_os_str().to_owned();
    s.push(suffix);
    PathBuf::from(s)
}

pub(crate) fn git(root: &Path, args: &[&str]) -> Result<String, String> {
    let o = Command::new("git")
        .args(args)
        .current_dir(root)
        .output()
        .map_err(|e| format!("git: {e}"))?;
    if !o.status.success() {
        return Err(format!(
            "git {}: {}",
            args.join(" "),
            String::from_utf8_lossy(&o.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&o.stdout).trim().to_string())
}

fn home() -> Option<PathBuf> {
    std::env::var_os("HOME")
        .map(PathBuf::from)
        .filter(|h| h.parent().is_some())
}

fn cargo_home() -> Option<PathBuf> {
    std::env::var_os("CARGO_HOME")
        .map(PathBuf::from)
        .or_else(|| home().map(|h| h.join(".cargo")))
}

/// The build machine's own directories (FR4, FR5): this checkout, `$HOME` (elan's toolchains,
/// cargo's registry), `$CARGO_HOME`, `$RUSTUP_HOME`, `$ELAN_HOME`; outermost only.
fn machine_dirs() -> Vec<PathBuf> {
    let dirs = own_dirs();
    let mut out: Vec<PathBuf> = Vec::new();
    for d in &dirs {
        if !dirs.iter().any(|o| o != d && d.starts_with(o)) && !out.contains(d) {
            out.push(d.clone());
        }
    }
    out
}

/// This checkout, the home directory, and those of cargo, rustup and elan, wherever each lies.
fn own_dirs() -> Vec<PathBuf> {
    let mut dirs: Vec<PathBuf> = vec![util::repo_root()];
    dirs.extend(home());
    dirs.extend(cargo_home());
    for v in ["RUSTUP_HOME", "ELAN_HOME"] {
        dirs.extend(std::env::var_os(v).map(PathBuf::from));
    }
    dirs.into_iter()
        .filter_map(|d| std::fs::canonicalize(d).ok())
        .collect()
}

/// What a file has in it that names something in the directory `dir` of this machine's. `/root` is every machine's, and stands in
/// slean's own code, where any other constant may stand behind it: of that one only what's hidden in it, as caches are.
fn needle(dir: &Path) -> String {
    match dir == Path::new("/root") {
        true => "/root/.".to_string(),
        false => format!("{}/", dir.display()),
    }
}

fn build(args: &Args) -> Result<(), String> {
    let tag = Tag::parse(
        args.value("tag")
            .ok_or("release build: --tag v<lean>-slean.X.Y.Z is required")?,
    )?;
    if let Some(name) = args.value("platform") {
        crate::platform::make_for(name)?;
    }
    let platform = made_for();
    let profile = args.value("profile").unwrap_or("pgo");
    if profile != "pgo" && profile != "release" {
        return Err(format!("--profile {profile}: expected pgo or release"));
    }
    let root = util::repo_root();
    let toolchain = match args.value("toolchain") {
        Some(d) => PathBuf::from(d),
        // spec 035 DEC-9: built over no stock release, its library built from the sources.
        None => {
            let pgo_profile = match (args.value("pgo-profile"), args.value("pgo-profile-url")) {
                (Some(_), Some(_)) => {
                    return Err(
                        "release build: --pgo-profile or --pgo-profile-url, not both".into(),
                    );
                }
                (None, Some(url)) => {
                    // Refused before the download with --profile release.
                    pgo_profile_arg(profile, None)?;
                    if profile != "pgo" {
                        return Err(format!(
                            "release build: --pgo-profile-url needs --profile pgo, not {profile}"
                        ));
                    }
                    let file = fetch_pgo_profile(&root, &profile_url_for(url, platform))?;
                    pgo_profile_arg(profile, file.to_str())?
                }
                (file, None) => pgo_profile_arg(profile, file)?,
            };
            build_toolchain(
                &root,
                profile,
                &tag.lean,
                args.value("jobs"),
                pgo_profile.as_deref(),
            )?
        }
    };
    let stamp = check_toolchain(&toolchain)?;
    let trained = trained_as_released(profile, &stamp);
    trained.map_err(|why| format!("{}: {why}", toolchain.display()))?;
    let Assembly { bundled_cc } = assembly(&toolchain, platform)?;
    // `--stock` only names a release the core is compared with byte for byte.
    let stock = crate::util::stock_option(&args, &tag.lean)?;
    let stock_version = match &stock {
        Some(s) => Some(check_stock(s, &tag.lean)?),
        None => None,
    };
    let out = args
        .value("out")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("target/slean-release"));
    let stem = tag.stem(platform);
    let stage = out.join(&stem);
    if stage.exists() {
        std::fs::remove_dir_all(&stage).map_err(|e| format!("{}: {e}", stage.display()))?;
    }
    std::fs::create_dir_all(&stage).map_err(|e| format!("{}: {e}", stage.display()))?;
    let t0 = Instant::now();
    for d in ["bin", "lib/lean"] {
        std::fs::create_dir_all(stage.join(d))
            .map_err(|e| format!("{}: {e}", stage.join(d).display()))?;
    }
    // spec 035 FR51: slean's library in parts, for programs that run without it
    let parts = Path::new("lib/lean").join(slean_ir::parts::FILE);
    let copied = std::fs::copy(toolchain.join(&parts), stage.join(&parts));
    copied.map_err(|e| format!("{}: {e}", toolchain.join(&parts).display()))?;
    for b in slean_tools(&toolchain)? {
        stage_tool(&toolchain.join("bin").join(&b), &stage.join("bin").join(&b))?;
    }
    // spec 035 FR10: slean's libraries in place of stock Lean's (Linux and macOS): the
    // toolchain's, which `cargo xtask slean` installed, checked to be slean's own (its static
    // runtime for the default Lean version, whose link flags name it; the other versions keep the
    // stock static ones).
    if matches!(
        platform,
        Platform::Linux | Platform::LinuxAarch64 | Platform::Darwin | Platform::DarwinAarch64
    ) {
        let lib = toolchain.join("lib").join("lean");
        let shared = lib.join(crate::shared_lib::soname());
        let rt = lib.join(crate::shared_lib::RT_STATIC);
        let default_version = tag.lean == LEAN_VERSION;
        if (default_version && !rt.is_file()) || !crate::shared_lib::is_sleans(&shared)? {
            return Err(format!(
                "spec 035 FR10: {} has stock Lean's libraries (built before slean's own): rebuild it",
                toolchain.display()
            ));
        }
        let rt = default_version.then_some(rt.as_path());
        // (stripped as the programs are: a name in it is found by its table of dynamic symbols)
        let stripped = out.join(crate::shared_lib::soname());
        strip_binary(&shared, &stripped)?;
        crate::shared_lib::replace_stock_libs(&stage, &stripped, rt)?;
        std::fs::remove_file(&stripped).map_err(|e| format!("{}: {e}", stripped.display()))?;
        // spec 015 FR18: and by its names alone, for a user's libraries
        if platform.is_mac() {
            for file in crate::mac_doors::files() {
                let (from, to) = (toolchain.join(&file), stage.join(&file));
                let dir = to.parent().ok_or("a file without a directory")?;
                std::fs::create_dir_all(dir)
                    .and_then(|()| std::fs::copy(&from, &to))
                    .map_err(|e| format!("{}: {e}", from.display()))?;
                crate::macho::check_signature(&to)?;
            }
        }
    } else if platform == Platform::Windows && tag.lean == LEAN_VERSION {
        // spec 035 FR11: slean's static runtime, so that the Windows release links native executables
        // with no Visual Studio installation (LLVM-MinGW's `libntdll.a` and `libsynchronization.a`
        // come with its C toolchain, below).
        let rt_src = toolchain
            .join("lib/lean")
            .join(crate::shared_lib::RT_STATIC);
        if !rt_src.is_file() {
            return Err(format!(
                "spec 035 FR11: {} lacks lib/lean/{}: rebuild it",
                toolchain.display(),
                crate::shared_lib::RT_STATIC
            ));
        }
        std::fs::copy(
            &rt_src,
            stage.join("lib/lean").join(crate::shared_lib::RT_STATIC),
        )
        .map_err(|e| format!("{}: {e}", rt_src.display()))?;
        // spec 035 FR10 (Windows): a toolchain of slean's own libraries gives the release its DLLs (in
        // `bin`, where Lake finds them) and their import libraries (in `lib/lean`): every DLL of the
        // toolchain that is slean's (it exports the binary's entry point), and every import library.
        let n = stage_windows_libs(&toolchain, &stage)?;
        eprintln!("release: slean's {n} DLLs and their import libraries (spec 035 FR10)");
    }
    for r in [util::BUILD_STAMP, "slean-profile.txt"] {
        if toolchain.join(r).is_file() {
            std::fs::copy(toolchain.join(r), stage.join(r)).map_err(|e| format!("{r}: {e}"))?;
        }
    }
    // spec 035 FR4, DEC-9: a Linux or macOS release bundles no C compiler: `leanc` and Lake run the
    // host's.
    eprintln!("release: assembled with no stock toolchain (spec 035 DEC-9)");
    // spec 035 FR4, DEC-9: Lean's sources, licenses, headers and `leanmake` come from this
    // branch's vendored `stdlib/`, byte for byte its pinned source tarball.
    if tag.lean != crate::lean_src::DEFAULT_LEAN_VERSION {
        return Err(format!(
            "spec 035 FR4, spec 036 DEC-4: this branch targets Lean v{} (got tag v{})",
            crate::lean_src::DEFAULT_LEAN_VERSION,
            tag.lean
        ));
    }
    let lean_source = crate::lean_src::ensure()?;
    let sources = crate::release_src::install(&lean_source, &stage, &tag.lean, platform)?;
    eprintln!(
        "release: Lean v{}'s {sources} source files and licenses from the repository's stdlib/ (its source tarball's files, tree digest {}), slean's own headers and leanmake",
        tag.lean,
        &crate::lean_src::STDLIB_DIGEST[..16]
    );
    // spec 035 FR4, FR11, DEC-9: a Windows release's C toolchain from LLVM-MinGW's pinned release,
    // and its executables' manifest library built from Lean's sources, not the stock copy's.
    if platform == Platform::Windows && tag.lean == LEAN_VERSION {
        let n = crate::release_src::install_windows_c_toolchain(&stage, &lean_source)?;
        eprintln!(
            "release: the C toolchain, {n} files, from {} (pinned), and lib/lean/libleanmanifest.a from Lean's src/shell",
            crate::release_src::LLVM_MINGW.root
        );
    }
    // spec 035 FR4, DEC-9: the toolchain's library, which slean built from Lean's sources
    // (`xtask slean --library-from-source`), gives the release its core, every module's `.slean`
    // and `.ilean`.
    let n = core_from_source(&toolchain.join("lib/lean"), &stage.join("lib/lean"))?;
    eprintln!("release: Lean's core, {n} modules built from its sources by slean");
    // spec 035 FR8, spec 017 DEC-15: the Lean core as one file, `lib/lean/core.slean`, read as it is: no module
    // file in lib/lean.
    let c = core_pack(
        &stage,
        stock.as_ref().map(|s| s.join("lib/lean")).as_deref(),
    )?;
    if let Some((same, differ)) = &c.identical {
        eprintln!(
            "release: Lean core from source: {same} of {} modules byte for byte the stock release's{}",
            c.modules,
            if differ.is_empty() {
                String::new()
            } else {
                format!("; not: {}", differ.join(", "))
            }
        );
    }
    eprintln!(
        "release: Lean core: {} modules ({} MB of module files) in {} ({} MB)",
        c.modules,
        c.files / 1_000_000,
        slean_pack::install::CORE,
        c.bytes / 1_000_000
    );
    let core = serde_json::json!({
        "modules": c.modules,
        "bytes": c.bytes,
    });
    let short = stamp["commit"].as_str().unwrap_or_default();
    let commit = git(
        &root,
        &["rev-parse", "--verify", &format!("{short}^{{commit}}")],
    )?;
    let source = stamp["source"].as_str().unwrap_or_default();
    let uncommitted = git(
        &root,
        &[
            "status",
            "--porcelain",
            "--",
            "crates",
            "engines",
            "ports",
            "Cargo.toml",
            "Cargo.lock",
        ],
    )?;
    // spec 035 FR42: Apple's compiler made the C libraries of a program for macOS, or its archive is a trial.
    let c_libraries = crate::kit::c_libraries_by(&root)?;
    let is_apples = |by: &String| by.starts_with("Apple clang");
    let clean = util::source_key(&root)? == source
        && uncommitted.is_empty()
        && c_libraries.iter().all(is_apples);
    let manifest = serde_json::json!({
        "tag": tag.name(),
        "lean_version": tag.lean,
        "platform": platform.informal(),
        "os": platform.system().0,
        "arch": platform.system().1,
        "profile": profile,
        "commit": commit,
        "source": source,
        "trained_on": stamp[util::TRAINED_ON],
        "c_libraries": c_libraries,
        "clean": clean,
        // The release takes nothing from `--stock`, which only names the release its core was
        // compared with byte for byte.
        "core_compared_with": stock_version.clone(),
        "lean_source": crate::lean_src::own_tarball().sha256,
        "bundled_cc": bundled_cc,
        "core_pack": core,
    });
    std::fs::write(stage.join(MANIFEST), format!("{manifest:#}\n")).map_err(|e| e.to_string())?;
    check_tree(&stage, platform, bundled_cc)?;
    // spec 035 FR4, FR42: what `release verify` reads of the files, read here as well: another machine doesn't know this one's
    // paths.
    if is_elsewhere() {
        let (_, notes) = check_unpacked(&stage, &tag, platform)?;
        notes.iter().for_each(|note| eprintln!("release: {note}"));
    }
    let archive = out.join(tag.archive(platform));
    let mtime = git(&root, &["show", "-s", "--format=%ct", &commit])?
        .parse()
        .unwrap_or(0);
    // (threads of one `zstd -19`)
    let jobs = util::jobs(args, 128 * slean_oracle::room::MIB).min(24);
    let part = sidecar(&archive, ".part");
    let mut zstd = Command::new("zstd")
        .args(["-19", &format!("-T{jobs}"), "-q", "-f", "-o"])
        .arg(&part)
        .stdin(Stdio::piped())
        .spawn()
        .map_err(|e| format!("zstd: {e}"))?;
    let written = write_tar(
        BufWriter::with_capacity(1 << 20, zstd.stdin.take().unwrap()),
        &stage,
        &stem,
        mtime,
    )
    .and_then(|w| w.into_inner().map(drop).map_err(|e| format!("zstd: {e}")));
    let st = zstd.wait().map_err(|e| e.to_string())?;
    written?;
    if !st.success() {
        return Err(format!("zstd: {st}"));
    }
    std::fs::rename(&part, &archive).map_err(|e| e.to_string())?;
    let sha = sha256_file(&archive)?;
    let name = tag.archive(platform);
    std::fs::write(sidecar(&archive, ".sha256"), format!("{sha}  {name}\n"))
        .map_err(|e| e.to_string())?;
    std::fs::remove_dir_all(&stage).map_err(|e| e.to_string())?;
    // spec 035 FR42: what checks the archive on a machine of its platform.
    if is_elsewhere() {
        build_xtask(&root, &out, platform)?;
        if platform.is_windows() {
            build_starter_test(&root, &out, platform)?;
        }
    }
    // spec 035 FR52: and what its threads are tested with there.
    if crate::orders::is_for(platform) {
        build_orders(&root, &out, platform)?;
    }
    // spec 035 FR9: the platform's bootstrapper (spec 035 FR19), beside the archive.
    let boot = build_bootstrapper(&root, &out, platform)?;
    eprintln!(
        "release: {} ({} KB)",
        boot.display(),
        std::fs::metadata(&boot).map(|m| m.len() >> 10).unwrap_or(0)
    );
    let size = std::fs::metadata(&archive).map(|m| m.len()).unwrap_or(0);
    println!(
        "{} ({} MB, sha256 {sha}, commit {commit}{}) in {:.0} s",
        archive.display(),
        size >> 20,
        if clean {
            ""
        } else {
            ", NOT CLEAN: built from other sources than this tree's"
        },
        t0.elapsed().as_secs_f64()
    );
    Ok(())
}

/// Builds the release binaries here, with the build machine's paths remapped out of them (FR4):
/// panic locations otherwise name `$CARGO_HOME`'s registry and this checkout's build scripts, and
/// the C and C++ that build scripts compile (the cxx bridge of CaDiCaL's bindings, zstd, BLAKE3)
/// name their sources through `__FILE__` and debug info.
fn build_toolchain(
    root: &Path,
    profile: &str,
    lean: &str,
    jobs: Option<&str>,
    pgo_profile: Option<&Path>,
) -> Result<PathBuf, String> {
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    // spec 036 FR2, FR6: another Lean version than the default is `xtask slean --lean-version`'s.
    let mut cmd = Command::new(exe);
    cmd.args(slean_build_args(
        profile,
        pgo_profile,
        std::env::var_os("GITHUB_ACTIONS").is_some(),
    ));
    if lean != LEAN_VERSION {
        cmd.args(["--lean-version", lean]);
    }
    // spec 035 FR4, DEC-9, spec 004 FR31: the toolchain takes nothing from a stock release (slean's
    // own link, headers, sources and libraries) and carries the library slean builds again from
    // Lean's sources, each module's `.slean`, which the release packs into its core: the release
    // takes nothing from stock Lean on any platform (the release workflow installs no elan).
    cmd.arg("--library-from-source");
    if let Some(j) = jobs {
        cmd.args(["--jobs", j]);
    }
    names_no_path_here(&mut cmd, root);
    let st = cmd.current_dir(root).status().map_err(|e| e.to_string())?;
    if !st.success() {
        return Err(format!("xtask slean ({profile}): {st}"));
    }
    // multi-version's layout (Dec 13): another Lean minor than the default builds into
    // `target/slean-(pgo-)toolchain-<major.minor>`; its point releases and candidates share it.
    let dir = if profile == "pgo" {
        "target/slean-pgo-toolchain"
    } else {
        "target/slean-toolchain"
    };
    Ok(if lean == LEAN_VERSION {
        root.join(dir)
    } else {
        root.join(format!("{dir}-{}", lean_minor(lean)))
    })
}

/// spec 035 FR29: `--pgo-profile FILE`, a merged PGO profile for a `--profile pgo` build: the file,
/// which must exist; none without the flag. Refused with `--profile release`, which takes none.
fn pgo_profile_arg(profile: &str, file: Option<&str>) -> Result<Option<PathBuf>, String> {
    let Some(f) = file else {
        return Ok(None);
    };
    if profile != "pgo" {
        return Err(format!(
            "release build: --pgo-profile needs --profile pgo, not {profile}"
        ));
    }
    let p = PathBuf::from(f);
    if !p.is_file() {
        return Err(format!("release build: --pgo-profile {f}: no such file"));
    }
    Ok(Some(p))
}

/// An indexed LLVM profile (`llvm-profdata merge`'s output) starts with these bytes.
const PROFDATA_MAGIC: [u8; 8] = [0xff, b'l', b'p', b'r', b'o', b'f', b'i', 0x81];

/// spec 035 FR29: whether `bytes` are an indexed LLVM profile (an error page a server sent for the
/// profile is not one).
fn is_profdata(bytes: &[u8]) -> bool {
    bytes.starts_with(&PROFDATA_MAGIC)
}

/// spec 035 FR29: a profile URL for `platform`'s build: `{platform}` in `url` names it (each
/// platform's own profile, `slean-pgo-profile-<tag>-<platform>`), else one profile for all.
fn profile_url_for(url: &str, platform: Platform) -> String {
    url.replace("{platform}", platform.informal())
}

/// spec 035 FR29: `--pgo-profile-url URL`, downloaded to `target/pgo/given.profdata` and checked
/// to be an indexed LLVM profile.
fn fetch_pgo_profile(root: &Path, url: &str) -> Result<PathBuf, String> {
    let dir = root.join("target/pgo");
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let file = dir.join("given.profdata");
    let _ = std::fs::remove_file(&file);
    let fetched = Command::new("curl")
        .args(["-fsSL", "--retry", "3", "-o"])
        .arg(&file)
        .arg(url)
        .status()
        .map_err(|e| format!("curl: {e}"))?;
    if !fetched.success() {
        return Err(format!(
            "release build: --pgo-profile-url {url}: curl {fetched}"
        ));
    }
    let mut head = [0u8; 8];
    let n = std::fs::File::open(&file)
        .and_then(|mut f| f.read(&mut head))
        .map_err(|e| format!("{}: {e}", file.display()))?;
    if !is_profdata(&head[..n]) {
        return Err(format!(
            "release build: --pgo-profile-url {url}: not an indexed LLVM profile"
        ));
    }
    eprintln!("release: PGO profile from {url} (spec 035 FR29)");
    Ok(file)
}

/// How `release build` asks `xtask slean` for its binaries: `--pgo` (the instrumented build, its
/// training and the optimized build; the instrumented build's directories pruned on CI, DEC-7),
/// or with a profile at hand `--pgo-use FILE` alone (spec 035 FR29), or `--lto` for `--profile
/// release`.
fn slean_build_args(
    profile: &str,
    pgo_profile: Option<&Path>,
    on_ci: bool,
) -> Vec<std::ffi::OsString> {
    let mut a: Vec<std::ffi::OsString> = vec!["slean".into()];
    match (profile, pgo_profile) {
        ("pgo", Some(p)) => {
            a.push("--pgo-use".into());
            a.push(p.into());
        }
        ("pgo", None) => {
            a.push("--pgo".into());
            if on_ci {
                a.push("--prune-pgo-gen".into());
            }
        }
        _ => a.push("--lto".into()),
    }
    a
}

/// This machine's directories that a build of the tree at `root` names files in, and what they are called in what a release has.
pub(crate) fn path_maps(root: &Path) -> Vec<(PathBuf, String)> {
    let cargo = cargo_home().map(|c| (c, "/cargo".to_string()));
    let ours = [(root.to_path_buf(), "/slean".to_string())];
    cargo
        .into_iter()
        .chain(own_library_s())
        .chain(ours)
        .collect()
}

/// Where Rust has the sources of its own library on this machine, and what the compiler calls them where it hasn't: with the
/// component `rust-src` there (`session-stress --tsan` needs it), code of that library which a program makes for itself names these files.
fn own_library_s() -> Option<(PathBuf, String)> {
    let said = |args: &[&str]| {
        let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
        let said = Command::new(rustc).args(args).output().ok()?;
        String::from_utf8(said.stdout).ok()
    };
    let sources = Path::new(said(&["--print", "sysroot"])?.trim()).join("lib/rustlib/src/rust");
    let commit = said(&["-vV"])?;
    let commit = commit
        .lines()
        .find_map(|l| l.strip_prefix("commit-hash: "))?;
    sources
        .is_dir()
        .then(|| (sources, format!("/rustc/{commit}")))
}

/// Has the build `cmd` of the tree at `root` leave this machine's directories out of what it makes (FR4).
pub(crate) fn names_no_path_here(cmd: &mut Command, root: &Path) {
    let maps = path_maps(root);
    let mut flags = crate::util::base_rustflags();
    for (from, to) in &maps {
        flags.push_str(&format!(" --remap-path-prefix={}={to}", from.display()));
    }
    cmd.env("RUSTFLAGS", flags.trim());
    for var in ["CFLAGS", "CXXFLAGS"] {
        let mut c = std::env::var(var).unwrap_or_default();
        c.push_str(&c_prefix_maps(&maps));
        cmd.env(var, c.trim());
    }
}

/// The C and C++ compilers' spelling of `maps` (FR4): `-ffile-prefix-map`, which GCC and clang apply
/// to `__FILE__` and to debug info alike.
pub(crate) fn c_prefix_maps(maps: &[(PathBuf, String)]) -> String {
    maps.iter()
        .map(|(from, to)| format!(" -ffile-prefix-map={}={to}", from.display()))
        .collect()
}

/// A Lean version's minor, `4.37` for `4.37.0-rc2`.
fn lean_minor(lean: &str) -> String {
    lean.split('.').take(2).collect::<Vec<_>>().join(".")
}

/// spec 035 FR29: refuses binaries (`stamp`, their toolchain's build stamp) that `profile` doesn't say right: `pgo` ones are
/// optimized with a profile that was trained on their own sources, or on what's as good ([`crate::same_but_release::is_trained_for`]),
/// `release` ones with none.
fn trained_as_released(profile: &str, stamp: &serde_json::Value) -> Result<(), String> {
    let on = &stamp[util::TRAINED_ON];
    let root = util::repo_root();
    let is_for = |of: &str, own: &str| crate::same_but_release::is_trained_for(&root, of, own);
    match profile {
        "pgo" if matches!((on.as_str(), stamp["source"].as_str()), (Some(of), Some(own)) if is_for(of, own)) => {
            Ok(())
        }
        "pgo" => Err(format!(
            "its binaries are optimized with a profile of the sources {on}, and are made of {}: train one of these (`xtask \
             slean --pgo`), which makes them up to 5% faster (spec 035 FR29)",
            stamp["source"]
        )),
        _ if on.is_null() => Ok(()),
        _ => Err(format!(
            "its binaries are optimized with a profile, and not of --profile {profile}"
        )),
    }
}

/// A complete `cargo xtask slean` build (its stamp, spec 040 FR19) of the release profile.
fn check_toolchain(dir: &Path) -> Result<serde_json::Value, String> {
    let stamp = std::fs::read_to_string(dir.join(util::BUILD_STAMP)).map_err(|_| {
        format!(
            "{}: no build stamp: its build failed or never ran",
            dir.display()
        )
    })?;
    let profile = std::fs::read_to_string(dir.join("slean-profile.txt")).unwrap_or_default();
    if profile.trim() != "release" {
        return Err(format!(
            "{}: a `{}` build; a release carries release-profile binaries (`xtask slean --pgo`, spec 035 FR4)",
            dir.display(),
            profile.trim()
        ));
    }
    for b in SLEAN_BINARIES {
        let name = made_for().program(b);
        if !dir.join("bin").join(&name).is_file() {
            return Err(format!("{}: no bin/{name}", dir.display()));
        }
    }
    serde_json::from_str(&stamp).map_err(|e| e.to_string())
}

/// Stock Lean v`lean` as elan installs it (`leanprover--lean4---v<lean>`), if elan has it.
fn official_toolchain(lean: &str) -> Option<PathBuf> {
    let elan = std::env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .or_else(|| {
            std::env::var_os("HOME")
                .or_else(|| std::env::var_os("USERPROFILE"))
                .map(|h| PathBuf::from(h).join(".elan"))
        })?;
    let dir = elan.join(format!("toolchains/leanprover--lean4---v{lean}"));
    let lean_bin = if cfg!(windows) {
        "bin/lean.exe"
    } else {
        "bin/lean"
    };
    dir.join(lean_bin).exists().then_some(dir)
}

/// The Lean version of a staged or unpacked toolchain, from its manifest (the default's before
/// one is written).
fn manifest_lean_version(tc: &Path) -> String {
    std::fs::read_to_string(tc.join(MANIFEST))
        .ok()
        .and_then(|t| serde_json::from_str::<serde_json::Value>(&t).ok())
        .and_then(|m| m["lean_version"].as_str().map(str::to_string))
        .unwrap_or_else(|| LEAN_VERSION.to_string())
}

fn check_stock(dir: &Path, lean: &str) -> Result<String, String> {
    let lean_bin = if cfg!(windows) {
        "bin/lean.exe"
    } else {
        "bin/lean"
    };
    let o = Command::new(dir.join(lean_bin))
        .arg("--version")
        .output()
        .map_err(|e| format!("{}: {e}", dir.display()))?;
    let v = String::from_utf8_lossy(&o.stdout).trim().to_string();
    if !v.contains(&format!("version {lean},")) {
        return Err(format!("{}: not Lean v{lean} ({v})", dir.display()));
    }
    // A stock toolchain holds none of slean's Lean-core files: a core pack, or an old toolchain's
    // store, copied into it, would be staged as the release's own (perf-sat, Dec 13: an archive with
    // the store and no module files, whose first run then found no Init.olean).
    let lib = dir.join("lib/lean");
    let foreign: Vec<&str> = [slean_pack::install::CORE, ".store.slean"]
        .into_iter()
        .filter(|f| lib.join(f).exists())
        .collect();
    if !foreign.is_empty() {
        return Err(format!(
            "{}: not a stock toolchain: its lib/lean holds slean's {} (spec 035 FR4)",
            dir.display(),
            foreign.join(", ")
        ));
    }
    Ok(v)
}

/// slean's own tools in the toolchain's `bin`: its six (spec 035 FR4) and the multi-call binary's
/// other tools (slean's `repl`, its `cadical`: spec 028 DEC-3).
fn slean_tools(toolchain: &Path) -> Result<Vec<String>, String> {
    let mut tools: BTreeSet<String> = SLEAN_BINARIES
        .iter()
        .map(|s| made_for().program(s))
        .collect();
    for e in sorted_entries(&toolchain.join("bin"))? {
        let name = e.file_name().to_string_lossy().to_string();
        let multicall = crate::stdlib::MULTICALL_TOOLS
            .iter()
            .any(|t| made_for().program(t) == name);
        if multicall && !name.ends_with(".tmp") {
            tools.insert(name);
        }
    }
    Ok(tools.into_iter().collect())
}

/// One of slean's tools into the stage: a link to a file beside it (`lake -> lean`, the multi-call
/// binary) as the same link, a binary stripped (and re-signed on Apple), any other link
/// materialized as the binary it names.
fn stage_tool(src: &Path, dst: &Path) -> Result<(), String> {
    let _ = std::fs::remove_file(dst);
    if let Ok(target) = std::fs::read_link(src)
        && symlink_is_contained(&target)
    {
        return crate::util::symlink_any(&target, dst)
            .map_err(|e| format!("{}: {e}", dst.display()));
    }
    strip_binary(src, dst)
}

/// spec 035 FR42: this program compiled for `platform`, stripped, in `out`: what runs there for a release.
fn build_xtask(root: &Path, out: &Path, platform: Platform) -> Result<PathBuf, String> {
    let built = build_for(root, platform, "xtask", "xtask")?;
    let to = out.join(crate::elsewhere::xtask_name(platform));
    strip_binary(&built, &to)?;
    Ok(to)
}

/// spec 035 FR38, FR42: slean-start's test compiled for Windows, in `out`: `release user-check` runs it there.
fn build_starter_test(root: &Path, out: &Path, platform: Platform) -> Result<(), String> {
    let (mut cargo, _) = cargo_for(root, platform)?;
    cargo.args(["test", "--release", "-p", "slean-start", "--test", "start"]);
    cargo.args(["--no-run", "--target", platform.triple()]);
    let made = cargo
        .arg("--message-format=json-render-diagnostics")
        .output();
    let made = made.map_err(|e| format!("cargo test -p slean-start --no-run: {e}"))?;
    let program = String::from_utf8_lossy(&made.stdout)
        .lines()
        .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
        .find_map(|said| {
            said["executable"]
                .as_str()
                .filter(|_| said["target"]["name"] == "start")
                .map(PathBuf::from)
        });
    let Some(program) = program.filter(|_| made.status.success()) else {
        return Err(format!(
            "cargo test -p slean-start --no-run: {}: {}",
            made.status,
            String::from_utf8_lossy(&made.stderr)
        ));
    };
    strip_binary(
        &program,
        &out.join(crate::elsewhere::starter_test_name(platform)),
    )
}

/// spec 035 FR52: the tests of what threads read of one another without a lock, compiled for an ARM platform, in `out`: `release verify` runs them there.
fn build_orders(root: &Path, out: &Path, platform: Platform) -> Result<(), String> {
    crate::orders::build(out, platform, || Ok(cargo_for(root, platform)?.0))
}

/// Cargo, to compile for `platform` in the tree at `root`, and the directory that it does so in.
fn cargo_for(root: &Path, platform: Platform) -> Result<(Command, PathBuf), String> {
    let target = match is_elsewhere() {
        true => crate::stdlib::elsewhere_target(root),
        false => std::env::var_os("CARGO_TARGET_DIR")
            .map(PathBuf::from)
            .unwrap_or_else(|| root.join("target")),
    };
    let mut cargo = Command::new("cargo");
    cargo.current_dir(root).env("CARGO_TARGET_DIR", &target);
    cargo.envs(crate::kit::variables()?);
    if platform.is_mac() && std::env::var_os("MACOSX_DEPLOYMENT_TARGET").is_none() {
        cargo.env("MACOSX_DEPLOYMENT_TARGET", "11.0");
    }
    Ok((cargo, target))
}

/// spec 035 FR9: `slean-install` built (release profile) and written stripped (signed again on
/// Apple Silicon) beside the archives as the platform's bootstrapper, with its `.sha256`.
fn build_bootstrapper(root: &Path, out: &Path, platform: Platform) -> Result<PathBuf, String> {
    let built = build_for(root, platform, "slean-install", "release")?;
    let name = bootstrapper_name(platform);
    let dst = out.join(&name);
    strip_binary(&built, &dst)?;
    let sha = sha256_file(&dst)?;
    std::fs::write(sidecar(&dst, ".sha256"), format!("{sha}  {name}\n"))
        .map_err(|e| e.to_string())?;
    if std::fs::metadata(&dst).map(|m| m.len()).unwrap_or(u64::MAX) > 50 << 20 {
        return Err(format!("{name}: over 50 MB (spec 035 FR19)"));
    }
    Ok(dst)
}

/// The program `package` compiled for `platform` with the profile `profile`: where cargo left it.
fn build_for(
    root: &Path,
    platform: Platform,
    package: &str,
    profile: &str,
) -> Result<PathBuf, String> {
    let (mut cargo, target) = cargo_for(root, platform)?;
    cargo.args(["build", "--profile", profile, "-p", package]);
    let names_target = platform.is_windows() || is_elsewhere();
    if names_target {
        cargo.args(["--target", platform.triple()]);
    }
    let st = cargo
        .status()
        .map_err(|e| format!("cargo build -p {package}: {e}"))?;
    if !st.success() {
        return Err(format!("cargo build -p {package}: {st}"));
    }
    let of = match names_target {
        true => target.join(platform.triple()),
        false => target,
    };
    Ok(of.join(profile).join(platform.program(package)))
}

/// slean's binary or library without its symbol table and debug information (813 → 562 MB for `lean`,
/// Dec 12); the dynamic symbol table it resolves Lean's originals through stays.
fn strip_binary(src: &Path, dst: &Path) -> Result<(), String> {
    let platform = made_for();
    let strip = if platform.is_windows() || is_elsewhere() {
        "llvm-strip"
    } else if platform.is_mac() {
        "/usr/bin/strip"
    } else {
        "strip"
    };
    let mut cmd = Command::new(strip);
    cmd.arg(if platform.is_mac() {
        "-x"
    } else {
        "--strip-all"
    });
    let o = cmd
        .arg("-o")
        .arg(dst)
        .arg(src)
        .output()
        .map_err(|e| format!("{strip}: {e}"))?;
    if !o.status.success() {
        return Err(format!(
            "strip {}: {}",
            src.display(),
            String::from_utf8_lossy(&o.stderr)
        ));
    }
    // Apple Silicon runs only signed code, and stripping voids the linker's ad-hoc signature:
    // sign the stripped binary again, ad hoc (spec 035 FR7). (llvm-strip has done it.)
    if platform.is_mac() && !is_elsewhere() {
        let o = Command::new("codesign")
            .args(["--force", "--sign", "-"])
            .arg(dst)
            .output()
            .map_err(|e| format!("codesign: {e}"))?;
        if !o.status.success() {
            return Err(format!(
                "codesign {}: {}",
                dst.display(),
                String::from_utf8_lossy(&o.stderr)
            ));
        }
    }
    if platform.is_mac() {
        crate::macho::check_signature(dst)?;
    }
    #[cfg(unix)]
    {
        std::fs::set_permissions(dst, std::fs::Permissions::from_mode(0o755))
            .map_err(|e| e.to_string())?;
    }
    Ok(())
}

fn walk_all(dir: &Path, rel: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    for e in sorted_entries(dir)? {
        let r = rel.join(e.file_name());
        let ft = e.file_type().map_err(|e| e.to_string())?;
        out.push(r.clone());
        if ft.is_dir() {
            walk_all(&e.path(), &r, out)?;
        }
    }
    Ok(())
}

/// spec 035 FR3, FR4: a toolchain directory as an archive carries it.
fn check_tree(dir: &Path, platform: Platform, bundled_cc: bool) -> Result<(), String> {
    let mut all = Vec::new();
    walk_all(dir, Path::new(""), &mut all)?;
    for rel in &all {
        if !rel.components().all(is_plain_name) {
            return Err(format!("{}: a name elan refuses", rel.display()));
        }
        let p = dir.join(rel);
        if let Ok(t) = std::fs::read_link(&p) {
            if platform == Platform::Windows {
                return Err(format!(
                    "{}: a symlink to {} in a Windows archive, which a standard user can neither \
                     install with elan nor unpack (os error 1314; spec 035 FR38)",
                    rel.display(),
                    t.display()
                ));
            }
            if !symlink_is_contained(&t) {
                return Err(format!(
                    "{}: a symlink to {} leaves its directory (spec 035 FR3)",
                    rel.display(),
                    t.display()
                ));
            }
        }
    }
    let exe_ok = |m: &std::fs::Metadata| {
        #[cfg(unix)]
        {
            m.is_file() && m.permissions().mode() & 0o111 != 0
        }
        #[cfg(not(unix))]
        {
            m.is_file()
        }
    };
    let helpers: &[&str] = if bundled_cc {
        &HELPER_TOOLS
    } else {
        &UNBUNDLED_HELPER_TOOLS
    };
    for b in SLEAN_BINARIES.iter().chain(helpers.iter()) {
        // `leanmake` is a shell script without `.exe` in stock Windows Lean releases, and slean's own
        // tool (`leanmake.exe`, spec 035 FR4) in a release with nothing from stock.
        let bin_name = if platform.is_windows()
            && (*b != "leanmake" || dir.join("bin/leanmake.exe").exists())
        {
            format!("{b}.exe")
        } else {
            (*b).to_string()
        };
        let p = dir.join("bin").join(&bin_name);
        let md = std::fs::symlink_metadata(&p)
            .map_err(|_| format!("no bin/{bin_name} (spec 035 FR4)"))?;
        // A tool may be a link to the multi-call binary beside it (`lake -> lean`).
        let target_ok = || {
            std::fs::read_link(&p).is_ok_and(|t| symlink_is_contained(&t))
                && std::fs::metadata(&p).is_ok_and(|m| exe_ok(&m))
        };
        let file_ok = exe_ok(&md);
        if !(file_ok || md.file_type().is_symlink() && target_ok()) {
            return Err(format!(
                "bin/{bin_name}: not an executable file or a link to one beside it (spec 035 FR4)"
            ));
        }
    }
    // A toolchain whose Lean core is a package pack (FR8; spec 017 FR53) has no `.olean` files for
    // it: `lib/lean/core.slean` stands for them.
    let lib = dir.join("lib/lean");
    let core = lib.join(slean_pack::install::CORE).is_file();
    for f in [
        "lib/lean/Init.olean",
        "lib/lean/Std.olean",
        "include/lean/lean.h",
        "LICENSE",
        MANIFEST,
    ] {
        if core && f.ends_with(".olean") {
            continue;
        }
        if !dir.join(f).is_file() {
            return Err(format!("no {f} (spec 035 FR4)"));
        }
    }
    if core && let Some(empty) = empty_directory(&lib) {
        return Err(format!(
            "{}: an empty directory, left where the core pack took the modules' files (spec 035 FR8)",
            empty.display()
        ));
    }
    Ok(())
}

/// What [`core_pack`] did.
pub(crate) struct CorePack {
    pub(crate) modules: usize,
    /// The bytes of the modules' files that the library's one file replaces.
    pub(crate) files: u64,
    /// That one's bytes.
    pub(crate) bytes: u64,
    /// A core built from source, against a stock release's: the modules whose every part is the
    /// release's byte for byte, and those that are not.
    pub(crate) identical: Option<(usize, Vec<String>)>,
}

/// spec 035 FR8, spec 017 FR53: replaces `stage`'s Lean core, the modules' own `.slean` files
/// of a library that slean built from source, with one file, `lib/lean/core.slean`, which is the same in an archive, on a user's disk, and where
/// `lean` reads it. The modules' `.ilean` files go into it
/// ([`core_ileans`], spec 017 FR62), and other files stay. The modules' packs are merged as they are, one open at a time
/// (the merge of the core has 1.7 GB at its peak: Dec 29, 2026). That the file serves every module is `release verify`'s import
/// of it, the merge's own test (FR53) that every module's files come back. With `reference` (a stock release's
/// `lib/lean`), it reports which of the modules are the release's byte for byte.
pub(crate) fn core_pack(stage: &Path, reference: Option<&Path>) -> Result<CorePack, String> {
    let at = |e: &dyn std::fmt::Display| format!("Lean core pack: {e}");
    let lib = stage.join("lib/lean");
    let modules = native_modules(&lib)?;
    if modules.is_empty() {
        return Err(at(&format!("no module's `.slean` in {}", lib.display())));
    }
    let mut ileans = core_ileans(&lib, &modules)?;
    // The files that it replaces: the modules' own, and their `.ilean`s (the language server reads them in the pack).
    let its_ileans = ileans
        .keys()
        .map(|key| lib.join(key))
        .filter(|f| f.is_file());
    let replaced: Vec<PathBuf> = modules.iter().cloned().chain(its_ileans).collect();
    let identical = reference.map(|r| identical_modules(&lib, &modules, r));
    let identical = identical.transpose()?;
    let mut files = 0;
    let mut failed = None;
    let packs = modules.iter().map_while(|m| {
        files += m.metadata().map_or(0, |f| f.len());
        let pack = slean_pack::install::open(m)
            .map_err(|e| failed = Some(e))
            .ok()?;
        let ilean = ilean_key(&lib, m).ok().and_then(|key| ileans.remove(&key));
        let package = None;
        Some(slean_pack::merge::Module {
            pack,
            package,
            ilean,
        })
    });
    let made = slean_pack::merge::of(packs);
    // (a pack that can't be opened ends the list: that's the reason then, whatever the merge says of the rest)
    if let Some(e) = failed {
        return Err(at(&e));
    }
    let made = made.map_err(|e| at(&e))?;
    if let Some(key) = ileans.keys().next() {
        return Err(at(&format!("{key}: no module of the library")));
    }
    let core = lib.join(slean_pack::install::CORE);
    std::fs::write(&core, &made).map_err(|e| format!("{}: {e}", core.display()))?;
    remove_files(&lib, &replaced)?;
    Ok(CorePack {
        modules: modules.len(),
        files,
        bytes: made.len() as u64,
        identical,
    })
}

/// A directory in `dir`, or `dir` itself, with nothing in it.
fn empty_directory(dir: &Path) -> Option<PathBuf> {
    let all: Vec<_> = std::fs::read_dir(dir).ok()?.flatten().collect();
    if all.is_empty() {
        return Some(dir.to_path_buf());
    }
    let dirs = all
        .iter()
        .filter(|e| e.file_type().is_ok_and(|t| t.is_dir()));
    dirs.map(|e| e.path()).find_map(|d| empty_directory(&d))
}

/// Removes `files`, which are in `lib`, and the directories below it that have nothing else in them: `lake` looks into every directory of a
/// library that it imports from, each time that it starts, and its plan of a build would have to list them (spec 031 FR109).
fn remove_files(lib: &Path, files: &[PathBuf]) -> Result<(), String> {
    for f in files {
        std::fs::remove_file(f).map_err(|e| format!("{}: {e}", f.display()))?;
        // (from the innermost out, up to the first that has something)
        for dir in f.ancestors().skip(1).take_while(|d| *d != lib) {
            if std::fs::remove_dir(dir).is_err() {
                break;
            }
        }
    }
    Ok(())
}

/// Of the `modules` in `lib`, each in its own `.slean`: how many have every part (each of Lean's, present or absent) byte
/// for byte `reference`'s, and those that do not.
fn identical_modules(
    lib: &Path,
    modules: &[PathBuf],
    reference: &Path,
) -> Result<(usize, Vec<String>), String> {
    let mut same = 0;
    let mut differ = Vec::new();
    for m in modules {
        let stem = m
            .strip_prefix(lib)
            .map_err(|e| e.to_string())?
            .with_extension("");
        let name = slean_base::modname::of_path(&stem).ok_or("no module")?;
        let ours = slean_pack::held::module_files(&slean_pack::held::Held::Own(m.clone()))?;
        let ok = slean_base::part::Part::LEVELS.iter().all(|part| {
            let theirs = std::fs::read(part.at(reference.join(&stem)));
            ours.iter().find(|p| p.0 == *part).map(|p| &p.1) == theirs.ok().as_ref()
        });
        if ok {
            same += 1;
        } else {
            differ.push(name.to_string());
        }
    }
    Ok((same, differ))
}

/// spec 035 FR4, DEC-9: the per-module `.slean` files of a toolchain's `lib/lean` (a library built
/// from source), the store file aside; sorted.
fn native_modules(lib: &Path) -> Result<Vec<PathBuf>, String> {
    let mut files = Vec::new();
    util::walk(lib, &mut files);
    let mut out: Vec<PathBuf> = files
        .into_iter()
        .filter(|f| {
            f.extension().is_some_and(|x| x == "slean")
                && f.file_name()
                    .is_some_and(|n| n != slean_pack::install::CORE)
        })
        .collect();
    out.sort();
    Ok(out)
}

/// spec 017 FR62, spec 035 FR8: what [`core_pack`] writes into a core pack beyond its modules'
/// parts: since 2, their `.ilean` files in its `Ilean` section. A toolchain's core cached under an
/// older layout (`dev_core`'s key holds this) is built again: 3 since the native `binop%` gives a
/// numeral operand the expected type (spec 023 FR114), which a core built before compiled otherwise
/// (`Lean.Core.State.nextMacroScope`'s default, `@OfNat.ofNat Nat 1 _` for Lean's `MacroScope`); 4
/// since the native elaborator leaves a term to Lean's when universe constraints postponed before
/// it would be solved inside it (`Std.WP.WPMonad.le_wp_monadLift_ExceptT_apply`'s universe
/// `max (max u_1 u_3) u_4`, which a core built before held as `max u_4 u_1 u_3`); 5 since a
/// numeral's instance is synthesized at once when its type has metavariables and a `fun` argument
/// unfolds its expected type with them (spec 023 FR114); 6 since that holds after an argument the
/// expected type was propagated at (Lake's `recFetchMemoize`); 7 since a `binop%` numeral operand's
/// instance stays pending as Lean leaves it (the core's hygienic names, `FileMap.toPosition`'s
/// matcher among them); 8 since the elaborator synthesizes an instance argument at the current
/// `synthPendingDepth`, as Lean's `synthesizeInstMVarCore` does (an instance whose application
/// resolves two levels of pending instances answers first); 9 since the native elaborator solves
/// the postponed universe constraints at each `universeConstraintsCheckpoint` Lean's elaborator
/// runs (an application's end, `∀`, a `let` before its body), which orders some universes'
/// `max` as Lean does (`max v u` where a core built before held `max u v`); 10 since an
/// application's instance argument its end cannot synthesize stays pending for Lean, as Lean leaves
/// it (`Std.Data.Internal.Cut`'s `instIsStrictCutCompare`, which a core built before named
/// `instIsStrictCutCompareOfTransOrd`); 11 since one elaborator elaborates every term (spec 023
/// FR114), which orders some modules' extra module uses as Lean does (`Init.Data.Array.DecidableEq`).
pub(crate) const CORE_PACK_LAYOUT: u32 = 11;

/// The path below `lib` of the `.ilean` of the module whose file is `p`, as it's in its library's list.
fn ilean_key(lib: &Path, p: &Path) -> Result<String, String> {
    let p = p.with_extension("ilean");
    let of = p.strip_prefix(lib).map_err(|e| e.to_string())?.components();
    let parts: Vec<_> = of.map(|c| c.as_os_str().to_string_lossy()).collect();
    Ok(parts.join("/"))
}

/// spec 017 FR62, spec 035 FR8: the `.ilean` files of the core in `lib` (a toolchain's `lib/lean`),
/// keyed by their paths there (`Init/Prelude.ilean`): each one there as a file of its own (a stock
/// core's, or one written beside its module), and each one a module pack of `natives` holds whose
/// module has no file of its own.
fn core_ileans(
    lib: &Path,
    natives: &[PathBuf],
) -> Result<std::collections::BTreeMap<String, Vec<u8>>, String> {
    let mut out = std::collections::BTreeMap::new();
    let mut files = Vec::new();
    util::walk(lib, &mut files);
    for f in files
        .iter()
        .filter(|f| f.extension().is_some_and(|x| x == "ilean"))
    {
        out.insert(
            ilean_key(lib, f)?,
            std::fs::read(f).map_err(|e| format!("{}: {e}", f.display()))?,
        );
    }
    for m in natives {
        let k = ilean_key(lib, m)?;
        if !out.contains_key(&k)
            && let Some(bytes) = slean_pack::ilean::of_module_pack(m)
        {
            out.insert(k, bytes);
        }
    }
    Ok(out)
}

/// spec 035 FR4, DEC-9: the module files of stock Lean's core in `stage_lib` (a stock copy's)
/// replaced by `toolchain_lib`'s, built from Lean's sources: each module's `.slean` and `.ilean` in
/// place of its `.olean`, `.olean.server`, `.olean.private`, `.ir`, `.ir.sig` and `.ilean`. A module
/// built in native mode keeps its `.ilean` in its `.slean` (spec 017 FR62) and writes no file of its
/// own: the release's `.ilean` is then the one the `.slean` holds, written beside its module, and
/// [`core_pack`] then keeps it in the core pack's `Ilean` section (spec 017 FR62), where the
/// language server reads it.
/// Fails when a stock module is left, or a module has no `.ilean`; returns the modules.
fn core_from_source(toolchain_lib: &Path, stage_lib: &Path) -> Result<usize, String> {
    let natives = native_modules(toolchain_lib)?;
    for m in &natives {
        let rel = m.strip_prefix(toolchain_lib).map_err(|e| e.to_string())?;
        let stem = stage_lib.join(rel.with_extension(""));
        for ext in [
            ".olean",
            ".olean.server",
            ".olean.private",
            ".ir",
            ".ir.sig",
            ".ilean",
        ] {
            let _ = std::fs::remove_file(format!("{}{ext}", stem.display()));
        }
        let from = |ext: &str| PathBuf::from(format!("{}{ext}", m.with_extension("").display()));
        let to = |ext: &str| PathBuf::from(format!("{}{ext}", stem.display()));
        if let Some(parent) = to(".slean").parent() {
            std::fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
        }
        std::fs::copy(from(".slean"), to(".slean"))
            .map_err(|e| format!("{}: {e}", from(".slean").display()))?;
        let ilean = match std::fs::read(from(".ilean")) {
            Ok(bytes) => bytes,
            // spec 017 FR62: held by the module's `.slean`.
            Err(_) => slean_pack::ilean::get(&from(".ilean")).ok_or_else(|| {
                format!(
                    "{}: no .ilean, neither a file nor in {}",
                    from(".ilean").display(),
                    from(".slean").display()
                )
            })?,
        };
        std::fs::write(to(".ilean"), ilean)
            .map_err(|e| format!("{}: {e}", to(".ilean").display()))?;
    }
    // spec 035 FR4: the static archives users' programs link, built with the library.
    for a in crate::library_src::STATIC_ARCHIVES {
        let (from, to) = (toolchain_lib.join(a), stage_lib.join(a));
        if !from.is_file() {
            return Err(format!(
                "spec 035 FR4: {} lacks lib/lean/{a}, which a library built from source has: rebuild it",
                toolchain_lib.display()
            ));
        }
        let _ = std::fs::remove_file(&to);
        std::fs::copy(&from, &to).map_err(|e| format!("{}: {e}", from.display()))?;
    }
    let mut left = Vec::new();
    let mut files = Vec::new();
    util::walk(stage_lib, &mut files);
    for f in &files {
        if f.extension().is_some_and(|x| x == "olean") {
            left.push(f.strip_prefix(stage_lib).unwrap_or(f).display().to_string());
        }
    }
    if !left.is_empty() {
        left.sort();
        return Err(format!(
            "spec 035 FR4: {} of stock Lean's core modules are not in the library built from source (first: {})",
            left.len(),
            left[0]
        ));
    }
    Ok(natives.len())
}

/// spec 035 FR4: an ELF file's run paths and needed libraries. Returns notes, or an error for a
/// run path into this machine's own directories or a library neither the system's nor the
/// toolchain's.
fn check_elf(path: &Path, rel: &Path, libs: &BTreeSet<String>) -> Result<Vec<String>, String> {
    use object::read::elf::{Dyn, FileHeader};
    let mut magic = [0u8; 4];
    let is_elf = std::fs::File::open(path)
        .and_then(|mut f| f.read_exact(&mut magic))
        .is_ok()
        && &magic == b"\x7fELF";
    if !is_elf {
        return Ok(vec![]);
    }
    let data = std::fs::read(path).map_err(|e| e.to_string())?;
    let err = |e: object::read::Error| format!("{}: {e}", rel.display());
    let h = object::elf::FileHeader64::<object::Endianness>::parse(&*data).map_err(err)?;
    let endian = h.endian().map_err(err)?;
    let sections = h.sections(endian, &*data).map_err(err)?;
    let Some((dynamic, link)) = sections.dynamic(endian, &*data).map_err(err)? else {
        return Ok(vec![]);
    };
    let strings = sections.strings(endian, &*data, link).map_err(err)?;
    let mut notes = Vec::new();
    for d in dynamic {
        let tag = d.tag(endian);
        if ![
            object::elf::DT_NEEDED,
            object::elf::DT_RPATH,
            object::elf::DT_RUNPATH,
        ]
        .contains(&tag)
        {
            continue;
        }
        let s = String::from_utf8_lossy(d.string(endian, strings).map_err(err)?).to_string();
        if tag == object::elf::DT_NEEDED {
            if !SYSTEM_LIBS.contains(&s.as_str()) && !libs.contains(&s) {
                return Err(format!(
                    "{}: needs {s}, neither the system's nor in the toolchain (spec 035 FR4)",
                    rel.display()
                ));
            }
            continue;
        }
        for entry in s
            .split(':')
            .filter(|e| !e.is_empty() && !e.starts_with("$ORIGIN"))
        {
            let p = Path::new(entry);
            if p.exists() || machine_dirs().iter().any(|d| p.starts_with(d)) {
                return Err(format!(
                    "{}: run path {entry} names this machine's directory (spec 035 FR4)",
                    rel.display()
                ));
            }
            notes.push(format!("{}: run path {entry} (absent here)", rel.display()));
        }
    }
    // The Linux floor of slean's own binaries (spec 035 FR4): the newest glibc and libstdc++
    // symbol versions they need from the system.
    let is_slean = rel.parent() == Some(Path::new("bin"))
        && SLEAN_BINARIES
            .iter()
            .any(|b| rel.file_name() == Some(OsStr::new(b)));
    if is_slean
        && let Some((mut needs, link)) = sections.gnu_verneed(endian, &*data).map_err(err)?
    {
        let strings = sections.strings(endian, &*data, link).map_err(err)?;
        let mut newest: std::collections::BTreeMap<&str, Vec<u32>> = Default::default();
        while let Some((_, mut aux)) = needs.next().map_err(err)? {
            while let Some(a) = aux.next().map_err(err)? {
                let name =
                    String::from_utf8_lossy(a.name(endian, strings).map_err(err)?).to_string();
                for prefix in ["GLIBC_", "GLIBCXX_"] {
                    let version: Option<Vec<u32>> = name
                        .strip_prefix(prefix)
                        .and_then(|v| v.split('.').map(|n| n.parse().ok()).collect());
                    if let Some(v) = version
                        && newest.get(prefix).is_none_or(|old| *old < v)
                    {
                        newest.insert(prefix, v);
                    }
                }
            }
        }
        let floor: Vec<String> = newest
            .iter()
            .map(|(p, v)| {
                let v: Vec<String> = v.iter().map(|n| n.to_string()).collect();
                format!("{p}{}", v.join("."))
            })
            .collect();
        notes.push(format!(
            "{}: needs {} from the system",
            rel.display(),
            floor.join(", ")
        ));
    }
    Ok(notes)
}

fn check_unpacked(
    dir: &Path,
    tag: &Tag,
    platform: Platform,
) -> Result<(serde_json::Value, Vec<String>), String> {
    check_unpacked_with(dir, tag, platform, official_toolchain(&tag.lean).as_deref())
}

/// Whether `data`, the archive's file `rel`, is byte for byte the stock toolchain's file there: one
/// the archive carries verbatim (DEC-5), whose paths are those of the machine Lean's own release
/// was built on.
fn same_as_stock(stock: Option<&Path>, rel: &Path, data: &[u8]) -> bool {
    stock.is_some_and(|s| std::fs::read(s.join(rel)).is_ok_and(|b| b == data))
}

/// The text at `at` in `data` up to a NUL or a newline, at most 160 bytes: a path a binary holds.
fn held_string(data: &[u8], at: usize) -> &[u8] {
    let end = data[at..]
        .iter()
        .position(|b| *b == 0 || *b == b'\n')
        .map_or(data.len(), |e| at + e.min(160));
    &data[at..end]
}

/// Whether `s` is one of the stock toolchain's paths (`lean_paths`), allowing other bytes packed
/// directly against a stock path in `.rodata`, where literals have no separating NUL: a non-path
/// message (aarch64 Linux packed `.../src/library/llvm.cpp'unreachable' code was reached`), or path
/// characters of the next literal, whatever ends them (x86_64 Linux on Ubuntu 22.04 packed
/// `.../src/library/llvm.cppV\xef\xbf..\x01`, Dec 21; aarch64 Linux
/// `.../src/library/llvm.cpplean::unreachable_reached'unreachable' code was reached`, Dec 27). A
/// longer path, a run holding `/`, is not the stock one.
fn is_stock_path(s: &[u8], lean_paths: &BTreeSet<Vec<u8>>) -> bool {
    let path_char = |b: &&u8| b.is_ascii_alphanumeric() || matches!(b, b'/' | b'_' | b'-' | b'.');
    lean_paths.iter().any(|p| {
        s.strip_prefix(p.as_slice())
            .is_some_and(|rest| rest.iter().take_while(path_char).all(|b| *b != b'/'))
    })
}

/// spec 035 FR4: the first path into one of `needles` (this machine's directories) that `data`
/// holds, with the directory it names, other than the paths the stock toolchain's own binaries hold
/// (`lean_paths`, [`stock_paths`]).
fn machine_path<'a>(
    data: &[u8],
    needles: &'a [String],
    lean_paths: &BTreeSet<Vec<u8>>,
) -> Option<(&'a str, String)> {
    for n in needles {
        for at in memchr::memmem::find_iter(data, n.as_bytes()) {
            let s = held_string(data, at);
            if !is_stock_path(s, lean_paths) {
                return Some((n.as_str(), String::from_utf8_lossy(s).into_owned()));
            }
        }
    }
    None
}

/// The files of Lean's sources whose `__FILE__`, as Lean's release builds name it (GitHub's runners
/// check leanprover/lean4 out at `$HOME/work/lean4/lean4`), slean's binaries hold byte for byte
/// (slean-rt-core's `RELEASE_LLVM_CPP`: llvm.cpp's `unreachable` report, and, on the branches of
/// the Lean versions whose interpreter asserts so, slean-ir's `RELEASE_IR_INTERPRETER_CPP`:
/// ir_interpreter.cpp's assertion banner, as stock Lean prints them).
const LEAN_RELEASE_FILES: [&str; 2] = ["src/library/ir_interpreter.cpp", "src/library/llvm.cpp"];

/// spec 035 FR4: [`LEAN_RELEASE_FILES`] under each of `needles` (this machine's directories) as Lean's
/// CI checkout there: they name the machine Lean's release was built on, a runner whose home the
/// release workflow's shares, not this build, whose checkout is elsewhere. With no stock toolchain
/// to read them from ([`stock_paths`]), these are the paths slean's binaries hold on purpose.
fn leans_release_paths(needles: &[String]) -> BTreeSet<Vec<u8>> {
    let ours = util::repo_root();
    needles
        .iter()
        .filter(|n| !ours.starts_with(format!("{n}work/lean4/lean4")))
        .flat_map(|n| {
            LEAN_RELEASE_FILES
                .iter()
                .map(move |f| format!("{n}work/lean4/lean4/{f}").into_bytes())
        })
        .collect()
}

/// spec 035 FR4: the paths into `needles` that the stock toolchain's binaries hold (its `bin` and
/// its `.a`, `.so` and `.dylib` libraries). They name the machine Lean's release was built on:
/// GitHub's runners, whose home is ours in the release workflow (DEC-7), and slean's binaries hold
/// them through the stock objects they link (`$HOME/work/lean4/lean4/src/library/llvm.cpp` on a
/// Linux runner, Dec 15), so they are not this machine's.
fn stock_paths(stock: Option<&Path>, needles: &[String]) -> BTreeSet<Vec<u8>> {
    let mut out = BTreeSet::new();
    let Some(stock) = stock else {
        return out;
    };
    let mut all = Vec::new();
    if walk_all(stock, Path::new(""), &mut all).is_err() {
        return out;
    }
    for rel in all {
        let library = matches!(
            rel.extension().and_then(|e| e.to_str()),
            Some("a" | "so" | "dylib")
        );
        let p = stock.join(&rel);
        if !(rel.starts_with("bin") || library)
            || !std::fs::symlink_metadata(&p).is_ok_and(|m| m.is_file())
        {
            continue;
        }
        let Ok(data) = std::fs::read(&p) else {
            continue;
        };
        for n in needles {
            for at in memchr::memmem::find_iter(&data, n.as_bytes()) {
                out.insert(held_string(&data, at).to_vec());
            }
        }
    }
    out
}

/// [`check_unpacked`] against `stock`, the stock toolchain the archive was made from, when found.
fn check_unpacked_with(
    dir: &Path,
    tag: &Tag,
    platform: Platform,
    stock: Option<&Path>,
) -> Result<(serde_json::Value, Vec<String>), String> {
    let text = std::fs::read_to_string(dir.join(MANIFEST)).map_err(|e| e.to_string())?;
    let m: serde_json::Value =
        serde_json::from_str(&text).map_err(|e| format!("{MANIFEST}: {e}"))?;
    // Whether the archive bundles a C compiler, as its manifest records (an archive from before the
    // field: as its Lean version and platform did then).
    check_tree(
        dir,
        platform,
        m["bundled_cc"]
            .as_bool()
            .unwrap_or_else(|| bundles_c_compiler(&tag.lean, platform)),
    )?;
    // spec 035 FR10 (Windows): an archive links with slean's own DLLs alone: none of stock Lean's
    // static libraries, a DLL of slean's in `bin`, and every DLL of the set where Lake looks for
    // it, with its import library.
    if platform == Platform::Windows {
        windows_libs_are_sleans(dir)?;
        windows_set_is_complete(dir)?;
    }
    // spec 035 FR28: a Linux archive runs on Ubuntu 22.04's glibc.
    if matches!(platform, Platform::Linux | Platform::LinuxAarch64) {
        glibc_is_portable(dir)?;
    }
    crate::whole_library::check_parts(dir)?;
    // spec 015 FR94: and the programs built with it on every CPU of x86-64.
    if platform == Platform::Linux {
        crate::any_cpu::check_library(dir)?;
    }
    if m["tag"] != tag.name()
        || m["platform"] != platform.informal()
        || m["lean_version"] != tag.lean.as_str()
    {
        return Err(format!(
            "{MANIFEST} names {} {}, the archive {} {}",
            m["tag"],
            m["platform"],
            tag.name(),
            platform.informal()
        ));
    }
    let mut libs = BTreeSet::new();
    for sub in ["lib", "lib/lean"] {
        for e in sorted_entries(&dir.join(sub)).unwrap_or_default() {
            libs.insert(e.file_name().to_string_lossy().to_string());
        }
    }
    let mut notes = Vec::new();
    let mut all = Vec::new();
    walk_all(dir, Path::new(""), &mut all)?;
    let needles: Vec<String> = own_dirs().iter().map(|d| needle(d)).collect();
    let mut lean_paths = stock_paths(stock, &needles);
    lean_paths.extend(leans_release_paths(&needles));
    for rel in &all {
        let p = dir.join(rel);
        let md = std::fs::symlink_metadata(&p).map_err(|e| e.to_string())?;
        if !md.is_file() || !(rel.starts_with("bin") || rel.starts_with("lib")) {
            continue;
        }
        if cfg!(target_os = "linux") {
            notes.extend(check_elf(&p, rel, &libs)?);
        }
    }
    names_no_directory_of(dir, &all, stock, &needles, &lean_paths)?;
    Ok((m, notes))
}

/// spec 035 FR4: no program and no library among `files` of the toolchain at `dir` holds a path into one of `needles`, this machine's
/// directories, but for `lean_paths`. (Only the programs were looked at: `libslean_rt_static.a` named cargo's directory in every archive
/// up to 1.12.0, and the Macs' `libleanshared.dylib` each object file that it was linked from.)
fn names_no_directory_of(
    dir: &Path,
    files: &[PathBuf],
    stock: Option<&Path>,
    needles: &[String],
    lean_paths: &BTreeSet<Vec<u8>>,
) -> Result<(), String> {
    let of_ours = |rel: &&PathBuf| rel.starts_with("bin") || rel.starts_with("lib");
    for rel in files.iter().filter(of_ours) {
        let p = dir.join(rel);
        if !std::fs::symlink_metadata(&p).is_ok_and(|m| m.is_file()) {
            continue;
        }
        let data = std::fs::read(&p).map_err(|e| format!("{}: {e}", p.display()))?;
        // A stock file names the machine Lean's release was built on, which is not this one even
        // when the names agree: Lean's darwin build runs on GitHub's macOS runners, whose home
        // is /Users/runner, as is ours in the release workflow (DEC-7). Only the files
        // this build made or changed are checked.
        if same_as_stock(stock, rel, &data) {
            continue;
        }
        if let Some((n, s)) = machine_path(&data, needles, lean_paths) {
            return Err(format!(
                "{}: names this machine's {n} ({s:?}; spec 035 FR4)",
                rel.display()
            ));
        }
    }
    Ok(())
}

const SMOKE_LEAN: &str = r##"import Lean
open Lean Elab Command

elab "#slean_smoke" : command => do
  logInfo m!"slean smoke: {(← getEnv).contains ``Nat.add_comm}"

#slean_smoke

theorem smoke_omega (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega
theorem smoke_simp (xs : List Nat) : (xs ++ []).length = xs.length := by simp
example : (2 : Nat) ^ 10 = 1024 := by decide
/-- The SAT solver's proof of this has some 700 steps, in a file of a binary format. -/
theorem smoke_bv_decide (a b : BitVec 32) :
    (a.signExtend 64 + b.signExtend 64 != (a + b).signExtend 64) =
      ((!a.msb && !b.msb && (a + b).msb) || (a.msb && b.msb && !(a + b).msb)) := by
  bv_decide

#eval IO.println s!"slean smoke {(List.range 10).foldl (· + ·) 0}"
"##;

const SMOKE_LAKEFILE: &str = r#"name = "smoke"
defaultTargets = ["smoke"]

[[lean_lib]]
name = "Smoke"

[[lean_exe]]
name = "smoke"
root = "Main"
"#;

/// The smoke checks' executable importing Lean (spec 035 FR10): a `lakefile.toml` with one
/// executable.
const SMOKE_LAKEFILE_META: &str = r#"name = "smokemeta"
defaultTargets = ["smokemeta"]

[[lean_exe]]
name = "smokemeta"
root = "Main"
"#;

/// Its root: Lean's environment, imported from the toolchain, read (`IO.println` at a string
/// argument is one of the specializations Lean's own modules made, which the shim provides).
const SMOKE_META_MAIN: &str = "import Lean\nopen Lean\n\ndef main : IO Unit := do\n  initSearchPath (← findSysroot)\n  let env ← importModules #[{module := `Init.Prelude}] {}\n  IO.println s!\"slean smoke meta exe {(env.find? ``Nat.add).isSome}\"\n";

/// The smoke checks' `lakefile.lean` workspace, its lakefile elaborated by Lean: a library, and a target that starts `lean` by its name, as a package's own
/// targets start programs. (Lake keeps such a process by its number, which a `Child` has in another place on Windows.)
const SMOKE_LAKEFILE_LEAN: &str = r#"import Lake
open Lake DSL

package smokelean

@[default_target]
lean_lib SmokeLean

@[default_target]
target byName _pkg : Unit := Job.async do
  let said ← captureProc { cmd := "lean", args := #["--version"] }
  logInfo s!"slean smoke by name: {said}"
"#;

/// `Smoke.lean` of `proj`: defines both `Smoke.answer` (for the native executable) and
/// `@[noinline] def Smoke.jitLoop` (imported by [`SMOKE_RUNTIME_LEAN`] so its IR is loaded from a
/// compiled module and Cranelift JIT compiles it deterministically past `jit-threshold = 1536`,
/// catching macOS arm64 `MAP_JIT`/`W^X` and Windows x64 JIT bugs on every release).
const SMOKE_PROJ_LIB: &str = r#"def Smoke.answer : Nat := 6 * 7

@[noinline] def Smoke.jitLoop : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc => Smoke.jitLoop i (acc + (i + 1) % 7)
"#;

/// Cross-platform `1.7.0` runtime smoke (`#eval` Cranelift JIT + multi-threaded `IO.asTask` /
/// `Task.spawn` + `Task.get`, spec 035 FR5):
/// - `Smoke.jitLoop 4000 0` crosses default `jit-threshold = 1536` (`571 * 21 + 6 = 11997`),
///   logging `slean-ir jit: Smoke.jitLoop (` under `SLEAN_LOG=jit`.
/// - 8 dedicated `IO.asTask` workers (`8 * 6000 + 28 = 48028`) and 8 pooled `Task.spawn` workers
///   (`8 * 1497 + 28 = 12004`) execute concurrently and join via `Task.get`, exercising ARM64
///   `Acquire`/`Release` ordering and Windows thread/task runtime.
const SMOKE_RUNTIME_LEAN: &str = r#"import Smoke

#eval IO.println s!"slean smoke jit: {Smoke.jitLoop 4000 0}"

def smokeTasks : IO Unit := do
  let tasks ← (List.range 8).mapM fun i =>
    IO.asTask (prio := .dedicated) (pure (Smoke.jitLoop 2000 i))
  let mut dedicated := 0
  for t in tasks do
    match t.get with
    | .ok v => dedicated := dedicated + v
    | .error e => throw e
  let pooled := (List.range 8).map fun i =>
    Task.spawn fun _ => Smoke.jitLoop 500 i
  let pooledSum := pooled.foldl (fun acc t => acc + t.get) 0
  IO.println s!"slean smoke tasks: {dedicated} {pooledSum}"

#eval smokeTasks
"#;

/// The modules of [`write_many_modules`]'s package but its root: one more than an earlier slean kept
/// as files of their own (64).
const MANY_LEAVES: usize = 65;

/// A package of 66 modules in `projc`: 64 `prelude` ones, one with a value and a root importing
/// them all, and `ReadMany.lean`, which prints the value: `lake build` takes 1 to 2 s.
fn write_many_modules(projc: &Path) -> Result<(), String> {
    let sub = projc.join("SmokeMany");
    std::fs::create_dir_all(&sub).map_err(|e| format!("{}: {e}", sub.display()))?;
    let w =
        |p: PathBuf, s: &str| std::fs::write(&p, s).map_err(|e| format!("{}: {e}", p.display()));
    w(
        projc.join("lakefile.toml"),
        "name = \"projc\"\ndefaultTargets = [\"SmokeMany\"]\n\n[[lean_lib]]\nname = \"SmokeMany\"\n",
    )?;
    let mut root = String::new();
    for i in 1..=MANY_LEAVES {
        let text = if i < MANY_LEAVES {
            format!("prelude\ntheorem SmokeMany.M{i:02} (p : Prop) (h : p) : p := h\n")
        } else {
            "def SmokeMany.val : Nat := 65\n".to_string()
        };
        w(sub.join(format!("M{i:02}.lean")), &text)?;
        root.push_str(&format!("import SmokeMany.M{i:02}\n"));
    }
    root.push_str("theorem SmokeMany.check : True := SmokeMany.M01 True trivial\n");
    w(projc.join("SmokeMany.lean"), &root)?;
    w(
        projc.join("ReadMany.lean"),
        "import SmokeMany\n#eval IO.println s!\"slean smoke many: {SmokeMany.val}\"\n",
    )
}

/// A smoke step: its label, program, arguments, directory, expected output (on stdout or stderr),
/// environment and bar.
type SmokeStep<'a> = (
    &'a str,
    PathBuf,
    Vec<&'a str>,
    &'a Path,
    Vec<String>,
    Vec<(&'a str, &'a str)>,
    Option<Bar>,
);

/// spec 017 DEC-7: a smoke step's bar: the most user time (its waited-for children's included)
/// and peak resident memory a release may take for it, so that a regression of the first run's
/// region-cache fill, or of a warm import, fails the release instead of reaching users.
#[derive(Clone, Copy)]
struct Bar {
    user_s: f64,
    rss_mib: u64,
}

/// The bars of the runs of `import Lean` (spec 017 DEC-7, `import_runs`), the Lean core one package
/// pack (spec 035 FR8). An import of the core pack builds the whole closure's environment, on eight threads (spec 017 FR58): 6.8-7.3 s user (1.2-1.3 s wall) and
/// 3.2 GB at its peak on Linux x86_64 (176 threads; perf-db, Dec 18, v4.36.0-slean.1.6.0's
/// candidate); the first run of a release (its cold bar) pays the same, its core unpacked by the
/// bootstrapper. The 1.5.0 release's image hit, which a core pack has no use for, was 0.07 s and
/// 433 MB on macOS; no release does worse than its bars.
const COLD_IMPORT_BAR: Bar = Bar {
    user_s: 70.0,
    rss_mib: 4608,
};
/// spec 017 DEC-7 (olean/db, Dec 16): the cold import's bar on Intel macOS (x86_64-apple-darwin), whose
/// runners (the release workflow's macos-15-intel, a release-profile build without PGO) took 56-74 s
/// user for the same fill on Dec 16 (the other platforms 22-40 s), so that 70 s failed there on a
/// slower runner, not a regression; memory is barred as everywhere.
const COLD_IMPORT_BAR_INTEL_MAC: Bar = Bar {
    user_s: 100.0,
    rss_mib: 4608,
};
/// The by-itself run's bar: about twice the measured cost above.
const BY_ITSELF_IMPORT_BAR: Bar = Bar {
    user_s: 16.0,
    rss_mib: 4608,
};
/// The by-itself run's bar on Intel macOS, whose runners took twice the other platforms' user time
/// for the same work (spec 017 DEC-7, the cold import, Dec 16).
const BY_ITSELF_IMPORT_BAR_INTEL_MAC: Bar = Bar {
    user_s: 32.0,
    rss_mib: 4608,
};

/// The bars of the two `import Lean` runs of the toolchain `tc` (the first, and again) on
/// `platform` (the machine verifying it): those of a release's Lean core held as a value store (spec
/// 038 DEC-2). A toolchain without one
/// (a gate build smoked by hand) decodes the core's .olean files on every import, warm or not, and
/// is not barred.
fn import_bars(tc: &Path, platform: Option<Platform>) -> [Option<Bar>; 2] {
    if tc
        .join("lib/lean")
        .join(slean_pack::install::CORE)
        .is_file()
    {
        [
            Some(if platform == Some(Platform::Darwin) {
                COLD_IMPORT_BAR_INTEL_MAC
            } else {
                COLD_IMPORT_BAR
            }),
            Some(if platform == Some(Platform::Darwin) {
                BY_ITSELF_IMPORT_BAR_INTEL_MAC
            } else {
                BY_ITSELF_IMPORT_BAR
            }),
        ]
    } else {
        [None; 2]
    }
}

/// spec 017 DEC-7: a barred smoke step's report line, or the release's failure when the step took
/// more user time or memory than its bar.
fn under_bar(
    label: &str,
    secs: f64,
    user: f64,
    mib: u64,
    bar: Bar,
    machine: &str,
) -> Result<String, String> {
    if user > bar.user_s || mib > bar.rss_mib {
        return Err(format!(
            "smoke `{label}`: {user:.1} s user and {mib} MiB at its peak, over its bar of {:.1} s and {} MiB, on {machine} (spec 017 DEC-7)",
            bar.user_s, bar.rss_mib
        ));
    }
    Ok(format!(
        "ok: {label} ({secs:.1} s; {user:.1} s user, {mib} MiB peak, under {:.1} s and {} MiB, on {machine})",
        bar.user_s, bar.rss_mib
    ))
}

/// The machine a release is verified on, for its barred steps' lines (olean/db, Dec 16: so that a
/// slower runner is told apart from a regression) and for its verdict: its CPU model, how many threads it runs, and on a Mac which macOS, since
/// an archive is checked on two of them.
fn machine() -> String {
    let threads = std::thread::available_parallelism()
        .map(usize::from)
        .unwrap_or(0);
    let said = |program: &str, args: &[&str]| {
        let o = Command::new(program).args(args).output().ok();
        let o = o.filter(|o| o.status.success())?;
        Some(String::from_utf8_lossy(&o.stdout).trim().to_string())
    };
    let model = if cfg!(target_os = "linux") {
        std::fs::read_to_string("/proc/cpuinfo").ok().and_then(|s| {
            let field = |name: &str| {
                s.lines().find_map(|l| {
                    let (k, v) = l.split_once(':')?;
                    (k.trim() == name).then(|| v.trim().to_string())
                })
            };
            // An Arm CPU names its part, not a model.
            field("model name")
                .or_else(|| field("CPU part").map(|p| format!("an Arm CPU, part {p}")))
        })
    } else if cfg!(target_os = "macos") {
        said("sysctl", &["-n", "machdep.cpu.brand_string"])
    } else {
        std::env::var("PROCESSOR_IDENTIFIER").ok()
    };
    let model = model
        .filter(|m| !m.is_empty())
        .unwrap_or_else(|| "an unknown CPU".to_string());
    let system = match cfg!(target_os = "macos") {
        true => said("sw_vers", &["-productVersion"]).map(|v| format!(", macOS {v}")),
        false => None,
    };
    format!("{model}, {threads} threads{}", system.unwrap_or_default())
}

/// spec 035 FR8, spec 017 DEC-7: the runs of `import Lean` a release's smoke bars, its Lean core one
/// package pack, with a cache of their own (`cache_env`: a HOME, and on Windows a LOCALAPPDATA, of
/// their own), on every platform: the first under the cold bar, on Unix (`unix`) under a shell's
/// open-file limit (256, launchd's default on macOS: a fill once kept a file open per module and
/// failed with "Too many open files", olean/db, Dec 14), the second under the by-itself bar. `lean`
/// is the toolchain's, `lean_path` its path for the shell.
fn import_runs<'a>(
    unix: bool,
    lean: PathBuf,
    lean_path: &'a str,
    elab: &'a Path,
    cache_env: &[(&'a str, &'a str)],
    [cold_bar, by_itself_bar]: [Option<Bar>; 2],
) -> Vec<SmokeStep<'a>> {
    let (cold_label, cold_exe, cold_args): (&str, PathBuf, Vec<&str>) = if unix {
        (
            "lean ImportLean.lean (at most 256 open files)",
            PathBuf::from("/bin/sh"),
            vec![
                "-c",
                "ulimit -n 256 && exec \"$0\" \"$@\"",
                lean_path,
                "ImportLean.lean",
            ],
        )
    } else {
        (
            "lean ImportLean.lean",
            lean.clone(),
            vec!["ImportLean.lean"],
        )
    };
    vec![
        (
            cold_label,
            cold_exe,
            cold_args,
            elab,
            vec![],
            cache_env.to_vec(),
            cold_bar,
        ),
        (
            "lean ImportLean.lean (again)",
            lean.clone(),
            vec!["ImportLean.lean"],
            elab,
            vec![],
            cache_env.to_vec(),
            by_itself_bar,
        ),
    ]
}

/// spec 035 FR5: a failing smoke step's error `e`, followed by the lines of the steps that `passed`
/// before it (the barred ones with their measured user time and memory), so that a failure still
/// shows what passed and by how much.
fn with_passed(passed: &[String], e: String) -> String {
    if passed.is_empty() {
        return e;
    }
    format!(
        "{e}\nthe steps that passed before it:\n{}",
        passed.join("\n")
    )
}

/// The smoke checks (FR5), in `work`, with a clean environment: `PATH` the toolchain's `bin`
/// and the system's (on Windows with a MinGW between them), `HOME` and `TMPDIR` in `work`. `in_memory`: a directory with another copy of the toolchain, `toolchain`, which nothing of was started.
fn smoke(
    tc: &Path,
    work: &Path,
    emulated: bool,
    in_memory: Option<&Path>,
) -> Result<Vec<String>, String> {
    let lean = manifest_lean_version(tc);
    // spec 035 FR10: slean's own libraries under the stock names, and no stock static library for
    // the default Lean version (Linux and macOS).
    if cfg!(any(target_os = "linux", target_os = "macos")) {
        let bad = crate::shared_lib::check_libs(tc, lean == LEAN_VERSION)?;
        if !bad.is_empty() {
            return Err(format!("spec 035 FR10: {}", bad.join("; ")));
        }
    }
    let projm = work.join("projm");
    std::fs::create_dir_all(&projm).map_err(|e| e.to_string())?;
    let (home, tmp, elab, proj, projl, projo, home256) = (
        work.join("home"),
        work.join("tmp"),
        work.join("elab"),
        work.join("proj"),
        work.join("projl"),
        work.join("projo"),
        work.join("home-256"),
    );
    for d in [&home, &tmp, &elab, &proj, &projl, &projo, &home256] {
        std::fs::create_dir_all(d).map_err(|e| e.to_string())?;
    }
    let w =
        |p: PathBuf, s: &str| std::fs::write(&p, s).map_err(|e| format!("{}: {e}", p.display()));
    w(elab.join("Smoke.lean"), SMOKE_LEAN)?;
    w(elab.join("ImportLean.lean"), "import Lean\n")?;
    w(proj.join("lakefile.toml"), SMOKE_LAKEFILE)?;
    w(proj.join("Smoke.lean"), SMOKE_PROJ_LIB)?;
    w(proj.join("SmokeRuntime.lean"), SMOKE_RUNTIME_LEAN)?;
    // spec 017 FR44: the `.olean` opt-out, `SLEAN_PACK=0` (`lake build --olean`), in a project of its own.
    w(projo.join("lakefile.toml"), SMOKE_LAKEFILE)?;
    w(
        projo.join("Main.lean"),
        "import Smoke\n\ndef main : IO Unit :=\n  IO.println s!\"slean smoke exe {Smoke.answer}\"\n",
    )?;
    w(
        projo.join("Smoke.lean"),
        "def Smoke.answer : Nat := 6 * 7\n",
    )?;
    // A `lakefile.lean` workspace, which lake elaborates with Lean (Mathlib's kind): through the
    // multi-call binary's `lake` link, that elaboration once ran as `lean` (2c851aac6).
    w(projl.join("lakefile.lean"), SMOKE_LAKEFILE_LEAN)?;
    w(
        projl.join("SmokeLean.lean"),
        "def SmokeLean.answer : Nat := 6 * 7\n",
    )?;
    w(
        proj.join("Main.lean"),
        "import Smoke\n\ndef main : IO Unit :=\n  IO.println s!\"slean smoke exe {Smoke.answer}\"\n",
    )?;
    // spec 035 FR10: an executable importing Lean, which links against slean's libleanshared
    // with its shim (Lean's compiled-only functions it calls, from the toolchain's IR).
    w(projm.join("lakefile.toml"), SMOKE_LAKEFILE_META)?;
    w(projm.join("Main.lean"), SMOKE_META_MAIN)?;
    let bin = tc.join("bin");
    let bin_tool = |name: &str| {
        bin.join(if cfg!(windows) {
            format!("{name}.exe")
        } else {
            name.to_string()
        })
    };
    let path = if cfg!(windows) {
        // spec 035 FR11: and somebody's MinGW, by its `gcc`, as GitHub's machines have one. The toolchain's C compiler takes that one's directory for the system's then; here nothing is in it that a link needs.
        let mingw = work.join("mingw").join("bin");
        std::fs::create_dir_all(&mingw).map_err(|e| format!("{}: {e}", mingw.display()))?;
        w(mingw.join("x86_64-w64-mingw32-gcc.exe"), "")?;
        let sys = std::env::var("SystemRoot").unwrap_or_else(|_| r"C:\Windows".into());
        let (bin, mingw) = (bin.display(), mingw.display());
        format!("{bin};{mingw};{sys}\\System32;{sys}")
    } else {
        format!("{}:/usr/bin:/bin", bin.display())
    };
    let exe = proj.join(format!(
        ".lake/build/bin/smoke{}",
        std::env::consts::EXE_SUFFIX
    ));
    let exem = projm.join(format!(
        ".lake/build/bin/smokemeta{}",
        std::env::consts::EXE_SUFFIX
    ));
    let proj_lib_s = proj
        .join(".lake")
        .join("build")
        .join("lib")
        .join("lean")
        .display()
        .to_string();
    let (lean_path, home256_s) = (
        bin_tool("lean").display().to_string(),
        home256.display().to_string(),
    );
    let [cold_bar, by_itself_bar] = match emulated {
        true => [None; 2],
        false => import_bars(tc, Platform::host()),
    };
    let machine = machine();
    let mut steps: Vec<SmokeStep> = vec![(
        "lean --version",
        bin_tool("lean"),
        vec!["--version"],
        work,
        vec![format!("version {lean},")],
        vec![],
        None,
    )];
    let mut cache_env: Vec<(&str, &str)> = vec![("HOME", home256_s.as_str())];
    if cfg!(windows) {
        cache_env.push(("LOCALAPPDATA", home256_s.as_str()));
    }
    steps.extend(import_runs(
        cfg!(unix),
        bin_tool("lean"),
        &lean_path,
        elab.as_path(),
        &cache_env,
        [cold_bar, by_itself_bar],
    ));
    let home_in_memory = in_memory.map(|dir| dir.join("home").display().to_string());
    if let Some((dir, home)) = in_memory.zip(home_in_memory.as_deref()) {
        steps.push((
            "lean ImportLean.lean (a new toolchain in memory)",
            dir.join("toolchain/bin/lean"),
            vec!["ImportLean.lean"],
            elab.as_path(),
            vec![],
            vec![("HOME", home)],
            cold_bar,
        ));
    }
    if cfg!(unix) {
        steps.push((
            "lean Smoke.lean (at most 256 open files)",
            PathBuf::from("/bin/sh"),
            vec![
                "-c",
                "ulimit -n 256 && exec \"$0\" \"$@\"",
                &lean_path,
                "Smoke.lean",
            ],
            elab.as_path(),
            vec!["slean smoke: true".into(), "slean smoke 45".into()],
            cache_env.clone(),
            None,
        ));
    }
    steps.extend([
        (
            "lean Smoke.lean",
            bin_tool("lean"),
            vec!["Smoke.lean"],
            elab.as_path(),
            vec!["slean smoke: true".into(), "slean smoke 45".into()],
            vec![],
            None,
        ),
        (
            "lake --version",
            bin_tool("lake"),
            vec!["--version"],
            work,
            vec![format!("(Lean version {lean})")],
            vec![],
            None,
        ),
        (
            "lake build",
            bin_tool("lake"),
            vec!["build"],
            proj.as_path(),
            vec![],
            vec![],
            None,
        ),
        // (what `lake env` puts into the environment is a list of paths, which each system joins in its own way)
        (
            "lake env lean Main.lean (which imports a module of the package)",
            bin_tool("lake"),
            vec!["env", "lean", "Main.lean"],
            proj.as_path(),
            vec![],
            vec![],
            None,
        ),
        (
            "lean SmokeRuntime.lean (#eval Cranelift JIT + Task.spawn)",
            bin_tool("lean"),
            vec!["SmokeRuntime.lean"],
            proj.as_path(),
            vec![
                "slean-ir jit: Smoke.jitLoop (".into(),
                "slean smoke jit: 11997".into(),
                "slean smoke tasks: 48028 12004".into(),
            ],
            vec![("LEAN_PATH", proj_lib_s.as_str()), ("SLEAN_LOG", "jit")],
            None,
        ),
        (
            "lake build (lakefile.lean)",
            bin_tool("lake"),
            vec!["build"],
            projl.as_path(),
            vec!["slean smoke by name: Lean (version".into()],
            vec![],
            None,
        ),
        (
            "smoke executable",
            exe,
            vec![],
            proj.as_path(),
            vec!["slean smoke exe 42".into()],
            vec![],
            None,
        ),
    ]);
    // On Windows once its libraries are slean's DLLs (spec 035 FR10): the executable loads
    // them from the toolchain's `bin`, first on its `PATH`.
    if cfg!(unix) || windows_libs_are_sleans(tc).is_ok() {
        steps.extend([
            (
                "lake build (an executable importing Lean)",
                bin_tool("lake"),
                vec!["build"],
                projm.as_path(),
                vec![],
                vec![],
                None,
            ),
            (
                "smoke executable importing Lean",
                exem.clone(),
                vec![],
                projm.as_path(),
                vec!["slean smoke meta exe true".into()],
                vec![],
                None,
            ),
        ]);
    }
    steps.extend([
        (
            "leanchecker Init.Data.Nat.Basic",
            bin_tool("leanchecker"),
            vec!["Init.Data.Nat.Basic"],
            work,
            vec![],
            vec![],
            None,
        ),
        // The bundled clang's version, or with none bundled (spec 035 FR4, DEC-9: the default Lean
        // version's Linux and macOS releases) the host compiler's: `cc --version` succeeds.
        (
            "leanc --version",
            bin_tool("leanc"),
            vec!["--version"],
            work,
            if tc
                .join("bin")
                .join(format!("clang{}", std::env::consts::EXE_SUFFIX))
                .exists()
            {
                vec!["clang version".into()]
            } else {
                vec![]
            },
            vec![],
            None,
        ),
        // spec 017 FR44: the `.olean` opt-out on a toolchain whose core is a store: `lean` still reads
        // the core from it, and `lake build` writes `.olean` files (a store-only core once broke
        // `SLEAN_PACK=0` altogether, Dec 14).
        (
            "SLEAN_PACK=0 lean Smoke.lean",
            bin_tool("lean"),
            vec!["Smoke.lean"],
            elab.as_path(),
            vec!["slean smoke: true".into(), "slean smoke 45".into()],
            vec![("SLEAN_PACK", "0")],
            None,
        ),
        (
            "SLEAN_PACK=0 lake build",
            bin_tool("lake"),
            vec!["build"],
            projo.as_path(),
            vec![],
            vec![("SLEAN_PACK", "0")],
            None,
        ),
    ]);
    // `program` as the smoke starts it: with nothing of this machine's in its environment.
    let started = |program: &Path, args: &[&str], cwd: &Path| {
        let mut cmd = Command::new(program);
        cmd.args(args)
            .current_dir(cwd)
            .env_clear()
            .env("PATH", &path)
            .env("HOME", &home)
            .env("TMPDIR", &tmp);
        if cfg!(windows) {
            if let Ok(sr) = std::env::var("SystemRoot") {
                cmd.env("SystemRoot", sr);
            }
            cmd.env("USERPROFILE", &home)
                .env("LOCALAPPDATA", &home)
                .env("TEMP", &tmp)
                .env("TMP", &tmp);
        }
        cmd
    };
    let run_step = |step: SmokeStep<'_>, out: &mut Vec<String>| -> Result<(), String> {
        let (label, program, args, cwd, expect, env, bar) = step;
        let t0 = Instant::now();
        let mut cmd = started(&program, &args, cwd);
        cmd.envs(env).stdout(Stdio::piped()).stderr(Stdio::piped());
        let mut child = crate::util::own_process_group(&mut cmd)
            .spawn()
            .map_err(|e| format!("{label}: {}: {e}", program.display()))?;
        let (mut so, mut se) = (child.stdout.take().unwrap(), child.stderr.take().unwrap());
        let reader = slean_base::thread::spawn(move || {
            let mut s = String::new();
            let _ = se.read_to_string(&mut s);
            s
        });
        // A step that hangs is killed, with its process group, after 15 minutes. A watchdog does it,
        // not a poll after stdout's end: a hung child keeps stdout open (the 256-file hang of Dec 14
        // held the smoke until it was killed by hand).
        let pid = child.id() as i32;
        let (done, wait_done) = std::sync::mpsc::channel::<()>();
        let watchdog = slean_base::thread::spawn(move || {
            let expired = matches!(
                wait_done.recv_timeout(Duration::from_secs(900)),
                Err(std::sync::mpsc::RecvTimeoutError::Timeout)
            );
            if expired {
                slean_oracle::process::kill_group(pid);
            }
            expired
        });
        let mut stdout = String::new();
        let _ = so.read_to_string(&mut stdout);
        // Reaped with its resource usage (on Unix its waited-for children's included; on Windows the
        // process's own, `lean` running none).
        let (reaped, user_s, rss_mb) = {
            use wait4::Wait4;
            match child.wait4() {
                Ok(r) => (
                    Ok(r.status),
                    r.rusage.utime.as_secs_f64(),
                    r.rusage.maxrss >> 20,
                ),
                Err(e) => (Err(e), 0.0, 0),
            }
        };
        let _ = done.send(());
        let timed_out = watchdog.join().unwrap_or(false);
        let stderr = reader.join().unwrap_or_default();
        if timed_out {
            return Err(format!(
                "smoke `{label}`: timed out after 15 minutes\nstdout:\n{stdout}\nstderr:\n{stderr}"
            ));
        }
        let st = reaped.map_err(|e| format!("smoke `{label}`: wait: {e}"))?;
        let missing: Vec<&String> = expect
            .iter()
            .filter(|e| !stdout.contains(e.as_str()) && !stderr.contains(e.as_str()))
            .collect();
        if !st.success() || !missing.is_empty() || stdout.contains("error:") {
            return Err(format!(
                "smoke `{label}`: {st}, missing {missing:?}\nstdout:\n{stdout}\nstderr:\n{stderr}"
            ));
        }
        let secs = t0.elapsed().as_secs_f64();
        out.push(match bar {
            None => format!("ok: {label} ({secs:.1} s)"),
            Some(bar) => under_bar(label, secs, user_s, rss_mb, bar, &machine)?,
        });
        Ok(())
    };
    let mut out = Vec::new();
    // A failing step's error is followed by the steps that passed before it, the barred ones with
    // their measured user time and memory (the Windows dry run of Dec 17 failed at its image save
    // and showed nothing of its cold fill's).
    let ran = (|| -> Result<(), String> {
        for step in steps {
            run_step(step, &mut out)?;
        }
        needs_no_library_of_leans(&exem)?;
        out.push("ok: that executable needs no library of slean's".into());
        proves_in_a_file(started(&bin_tool("cadical"), &[], &elab), &elab)?;
        out.push("ok: cadical (a binary proof in a file, byte for byte)".into());
        // spec 035 FR5: the language server, as an editor starts it.
        let server = |tool: &str, arg: &str, dir: &Path| started(&bin_tool(tool), &[arg], dir);
        out.extend(crate::release_server::sessions(work, server)?);
        // spec 035 FR5: a package of many modules, and an edit's rebuild read by a program that holds the
        // module's file before the edit mapped (Windows renames over none).
        let projc = work.join("projc");
        write_many_modules(&projc)?;
        let projc_lib = projc.join(".lake").join("build").join("lib").join("lean");
        let projc_lib_s = projc_lib.display().to_string();
        let build = |label: &'static str| {
            (
                label,
                bin_tool("lake"),
                vec!["build"],
                projc.as_path(),
                vec![],
                vec![],
                None,
            )
        };
        let read = |label: &'static str, answer: &str| {
            (
                label,
                bin_tool("lean"),
                vec!["ReadMany.lean"],
                projc.as_path(),
                vec![format!("slean smoke many: {answer}")],
                vec![("LEAN_PATH", projc_lib_s.as_str())],
                None,
            )
        };
        run_step(build("lake build (66 modules)"), &mut out)?;
        let val = projc_lib
            .join("SmokeMany")
            .join(format!("M{MANY_LEAVES}.slean"));
        // (wine renames nothing over a file that somebody has mapped, as Windows does)
        let mapped = (!emulated).then(|| slean_pack::install::open(&val));
        let mapped = mapped.transpose().map_err(|e| format!("smoke: {e}"))?;
        run_step(read("lean ReadMany.lean (66 modules)", "65"), &mut out)?;
        let source = projc.join("SmokeMany").join(format!("M{MANY_LEAVES}.lean"));
        std::fs::write(&source, "def SmokeMany.val : Nat := 650\n")
            .map_err(|e| format!("{}: {e}", source.display()))?;
        run_step(build("lake build (one of 66 modules edited)"), &mut out)?;
        run_step(
            read("lean ReadMany.lean (the edited module read)", "650"),
            &mut out,
        )?;
        run_step(build("lake build (66 modules, nothing to do)"), &mut out)?;
        drop(mapped);
        Ok(())
    })();
    if let Err(e) = ran {
        return Err(with_passed(&out, e));
    }
    let olean = projo.join(".lake/build/lib/lean/Smoke.olean");
    if !olean.is_file() {
        return Err(format!(
            "`SLEAN_PACK=0 lake build` wrote no {} (spec 017 FR44)",
            olean.display()
        ));
    }
    out.push("ok: `SLEAN_PACK=0 lake build` wrote .olean files".into());
    // (the last of them, by itself: whatever a platform's linker does with it, all else has been said of the archive)
    let lacking = work.join("lacking");
    a_missing_library_is_named(&lacking, |dir| started(&bin_tool("lake"), &["build"], dir))
        .map_err(|e| with_passed(&out, e))?;
    out.push("ok: a link that lacks OpenSSL's `SHA256` says how to ask for it".into());
    let within = work.join("within");
    a_c_program_has_a_lean_library(tc, &within, |program, args| started(program, args, &within))
        .map_err(|e| with_passed(&out, e))?;
    out.push("ok: a C program with a Lean library in it, linked against libleanshared by its names alone".into());
    Ok(out)
}

/// spec 035 FR51: that `program` has all that it uses of Lean within it: it names no library but C's, and on Windows the system's own.
pub(crate) fn needs_no_library_of_leans(program: &Path) -> Result<(), String> {
    use object::Object as _;
    let failed = |e: String| format!("{}: {e}", program.display());
    let data = std::fs::read(program).map_err(|e| failed(e.to_string()))?;
    let file = object::File::parse(&*data).map_err(|e| failed(e.to_string()))?;
    let libraries = file.import_libraries().map_err(|e| failed(e.to_string()))?;
    let named =
        libraries.filter_map(|l| Some(String::from_utf8_lossy(l.ok()?.name()).into_owned()));
    // (a program with a shared C++ library of its own has gcc's unwinder beside it; this one has neither)
    let of_c = [
        "libc.",
        "libm.",
        "libdl.",
        "librt.",
        "libpthread.",
        "ld-linux",
    ];
    // (Windows has many, and none that begins so. All of a toolchain's do, and a program's shim. And macOS' own are all in one place.)
    let of_a_toolchain = ["lib", slean_ir::jit::shim::EXE_SHIM];
    let is_another = |l: &String| match file.format() {
        object::BinaryFormat::Pe => of_a_toolchain.iter().any(|t| l.starts_with(t)),
        object::BinaryFormat::MachO => !l.starts_with("/usr/lib/"),
        _ => !of_c.iter().any(|c| l.starts_with(c)),
    };
    let others: Vec<String> = named.filter(is_another).collect();
    match others.is_empty() {
        true => Ok(()),
        false => Err(failed(format!(
            "spec 035 FR51: it needs {}",
            others.join(", ")
        ))),
    }
}

/// spec 035 FR50: a C program that a Lean library is linked into, by a C compiler that knows nothing of Lean and is told of the toolchain's shared
/// libraries by `-l`, as Lean's own example `reverse-ffi` has it. The library uses functions and constants of `Init` and `Std` that slean itself
/// needs nothing of, so the shared libraries alone have them. `started`: a program with its arguments, in `dir`.
fn a_c_program_has_a_lean_library(
    tc: &Path,
    dir: &Path,
    started: impl Fn(&Path, &[&str]) -> Command,
) -> Result<(), String> {
    const LIBRARY: &str = "import Std.Data.HashMap\n\n\
        @[export smoke_sum] def smokeSum (n : UInt64) : UInt64 :=\n  \
        let m : Std.HashMap Nat Nat := (Array.range n.toNat).foldl (fun m i => m.insert i (i * i)) {}\n  \
        (m.fold (fun s _ v => s + v) 0).toUInt64\n";
    // (the C library's headers aren't part of an archive for Windows)
    const PROGRAM: &str = "#include <lean/lean.h>\n\
        extern int printf(const char *, ...);\n\
        extern uint64_t smoke_sum(uint64_t);\n\
        extern void lean_initialize_runtime_module(void);\n\
        extern lean_object *initialize_Within(uint8_t builtin);\n\
        int main(void) {\n  lean_initialize_runtime_module();\n  lean_object *r = initialize_Within(1);\n  \
        if (!lean_io_result_is_ok(r)) return 1;\n  \
        printf(\"slean smoke within C: %d\\n\", (int)smoke_sum(10));\n  return 0;\n}\n";
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    for (file, text) in [("Within.lean", LIBRARY), ("main.c", PROGRAM)] {
        std::fs::write(dir.join(file), text).map_err(|e| format!("{file}: {e}"))?;
    }
    let exe = |name: &str| {
        let name = format!("{name}{}", std::env::consts::EXE_SUFFIX);
        tc.join("bin").join(name)
    };
    let at = |place: &str| tc.join(place).display().to_string();
    let (root, lib) = (at(""), at("lib/lean"));
    let (include, headers) = (format!("-I{}", at("include")), at("include/clang"));
    let run_path = format!("-Wl,-rpath,{lib}");
    let mut link = vec!["-o", "within", "main.c", "Within.c", &include, "-L", &lib];
    link.extend(["-lInit_shared", "-lleanshared_3", "-lleanshared_2"]);
    link.extend(["-lleanshared_1", "-lleanshared"]);
    // (Windows has the compiler that the archive brings, with its headers, and finds a program's DLLs by `PATH`)
    let cc = match cfg!(windows) {
        true => {
            link.extend(["--sysroot", &root, "-nostdinc", "-isystem", &headers]);
            exe("clang")
        }
        false => {
            link.push(&run_path);
            PathBuf::from("cc")
        }
    };
    let program = dir.join(format!("within{}", std::env::consts::EXE_SUFFIX));
    let steps: [(&Path, &[&str]); 3] = [
        (&exe("lean"), &["-c", "Within.c", "Within.lean"]),
        (&cc, &link),
        (&program, &[]),
    ];
    let mut said = String::new();
    for (step, args) in steps {
        let ended = started(step, args).output();
        let ended = ended.map_err(|e| {
            format!(
                "smoke `a C program with a Lean library`, which needs a C compiler of the machine's, `cc`: {}: {e}",
                step.display()
            )
        })?;
        said = String::from_utf8_lossy(&[ended.stdout, ended.stderr].concat()).into_owned();
        if !ended.status.success() {
            return Err(format!(
                "smoke `a C program with a Lean library`: {}: {}:\n{said}",
                step.display(),
                ended.status
            ));
        }
    }
    match said.contains("slean smoke within C: 285") {
        true => Ok(()),
        false => Err(format!(
            "smoke `a C program with a Lean library`: it says\n{said}"
        )),
    }
}

/// spec 035 FR48: where `lake` links a program that calls a function of OpenSSL's, by this platform's own linker, the link fails, and slean says below
/// that linker's words which library has the function and which line asks for it. (Whether the machine has that library makes other words of it.)
fn a_missing_library_is_named(
    dir: &Path,
    lake: impl FnOnce(&Path) -> Command,
) -> Result<(), String> {
    let lakefile = "name = \"lacking\"\ndefaultTargets = [\"lacking\"]\n[[lean_exe]]\nname = \"lacking\"\nroot = \"Main\"\n";
    let main = "@[extern \"SHA256\"] opaque sha256 (a b c : USize) : USize\n\
                def main (args : List String) : IO Unit := IO.println s!\"{sha256 args.length.toUSize 0 0}\"\n";
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    for (file, text) in [("lakefile.toml", lakefile), ("Main.lean", main)] {
        std::fs::write(dir.join(file), text).map_err(|e| format!("{file}: {e}"))?;
    }
    let ended = lake(dir).output();
    let ended = ended.map_err(|e| format!("smoke `a missing library`: {e}"))?;
    let said = String::from_utf8_lossy(&[ended.stdout, ended.stderr].concat()).into_owned();
    let is = [
        "error: `SHA256` is part of OpenSSL, ",
        "error: `SHA256` looks like part of OpenSSL, ",
    ];
    let is_named = is.iter().any(|is| said.contains(is));
    let has_its_line =
        said.contains("lakefile.toml: `moreLinkArgs = [") && said.contains("\"-lcrypto\"]`");
    match !ended.status.success() && is_named && has_its_line {
        true => Ok(()),
        false => Err(format!(
            "smoke `a missing library`: {}, and not the line that asks for OpenSSL:\n{said}",
            ended.status
        )),
    }
}

/// spec 028 DEC-3, spec 035 FR11: the toolchain's `cadical` started by itself in `dir`, as `bv_decide` starts the solver that `sat.solver`
/// names, finds that four clauses contradict each other, and its proof is in the file byte for byte: the first clause that it adds to them has
/// the number 5, which is the byte 10 in that format, and was 13 and 10 on Windows.
fn proves_in_a_file(mut cadical: Command, dir: &Path) -> Result<(), String> {
    let (problem, proof) = ("four.dimacs", "four.lrat");
    let clauses = "p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n";
    std::fs::write(dir.join(problem), clauses).map_err(|e| format!("{problem}: {e}"))?;
    let options = ["--unsat", "--lrat", "--quiet", "--shrink=0", "--binary=1"];
    let ended = cadical.args([problem, proof]).args(options).output();
    let ended = ended.map_err(|e| format!("smoke `cadical`: {e}"))?;
    let written = std::fs::read(dir.join(proof)).unwrap_or_default();
    if ended.status.code() == Some(20) && written.starts_with(b"a\n") {
        return Ok(());
    }
    Err(format!(
        "smoke `cadical`: {}, and a proof that begins with {:?} where `a` and 10 belong\nstdout:\n{}\nstderr:\n{}",
        ended.status,
        &written[..written.len().min(8)],
        String::from_utf8_lossy(&ended.stdout),
        String::from_utf8_lossy(&ended.stderr)
    ))
}

/// The smoke checks with this machine's directories hidden. On Linux: under empty tmpfs mounts, in
/// a private user and mount namespace (`release smoke`, run under `unshare`). On macOS: under a
/// Seatbelt profile (`sandbox-exec`) that denies reading and writing them except the verify
/// directory, which may lie inside them there (a macOS machine may run new binaries only from
/// some directories).
fn smoke_hidden(
    tc: &Path,
    work: &Path,
    emulated: bool,
) -> Result<(Vec<String>, Vec<PathBuf>), String> {
    let hide = machine_dirs();
    let smoke = |cmd: &mut Command, exe: &Path| {
        cmd.arg(exe)
            .args(["release", "smoke", "--toolchain"])
            .arg(tc)
            .arg("--work")
            .arg(work)
            .args(emulated.then_some("--emulated"));
    };
    let mut cmd;
    if cfg!(target_os = "linux") {
        if let Some(h) = hide
            .iter()
            .find(|h| work.starts_with(h) || tc.starts_with(h))
        {
            return Err(format!(
                "{} is under {}, which the smoke checks hide: set TMPDIR elsewhere",
                work.display(),
                h.display()
            ));
        }
        cmd = Command::new("unshare");
        cmd.args(["--user", "--map-root-user", "--mount", "--"]);
        smoke(
            &mut cmd,
            &std::env::current_exe().map_err(|e| e.to_string())?,
        );
        for h in &hide {
            cmd.arg("--hide").arg(h);
        }
    } else if cfg!(target_os = "macos") {
        // The xtask binary lives in the hidden checkout: the smoke runs a copy of it.
        let exe = work.join("xtask");
        std::fs::copy(std::env::current_exe().map_err(|e| e.to_string())?, &exe)
            .map_err(|e| format!("{}: {e}", exe.display()))?;
        let real = std::fs::canonicalize(work).map_err(|e| e.to_string())?;
        cmd = Command::new("/usr/bin/sandbox-exec");
        cmd.arg("-p").arg(seatbelt_profile(&hide, &real));
        smoke(&mut cmd, &exe);
    } else {
        return Err("hiding the build tree needs Linux or macOS: pass --no-hide".into());
    }
    let o = cmd.output().map_err(|e| format!("{cmd:?}: {e}"))?;
    if !o.status.success() {
        return Err(format!(
            "{}{}",
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        ));
    }
    Ok((
        String::from_utf8_lossy(&o.stdout)
            .lines()
            .map(String::from)
            .collect(),
        hide,
    ))
}

/// A Seatbelt profile (SBPL) that allows everything but reading and writing under `hide`, except
/// under `keep` (the last matching rule wins).
pub fn seatbelt_profile(hide: &[PathBuf], keep: &Path) -> String {
    let quote = |p: &Path| {
        let s = p.display().to_string();
        format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\""))
    };
    let mut profile = String::from("(version 1)\n(allow default)\n");
    for h in hide {
        profile.push_str(&format!(
            "(deny file-read* file-write* (subpath {}))\n",
            quote(h)
        ));
    }
    profile.push_str(&format!(
        "(allow file-read* file-write* (subpath {}))\n",
        quote(keep)
    ));
    // The directories above it may be looked at (`stat`), not listed or read: a toolchain that
    // resolves its own path (`realpath`) stats each of them, and on the MacBook (Dec 12) `lean
    // --version` failed with "no such file or directory" on its `bin` without this (spec 035 FR5).
    for a in keep.ancestors().skip(1).filter(|a| a.parent().is_some()) {
        profile.push_str(&format!(
            "(allow file-read-metadata (literal {}))\n",
            quote(a)
        ));
    }
    profile
}

/// Mounts an empty file system in memory at `dir`, which takes `size` at most, for this process and those that it starts.
pub(crate) fn mount_memory(dir: &Path, size: &str) -> Result<(), String> {
    let st = Command::new("mount")
        .args(["-t", "tmpfs", "-o", &format!("size={size}"), "tmpfs"])
        .arg(dir)
        .status()
        .map_err(|e| format!("mount: {e}"))?;
    let is_empty = || std::fs::read_dir(dir).is_ok_and(|mut d| d.next().is_none());
    match st.success() && is_empty() {
        true => Ok(()),
        false => Err(format!("no memory was mounted at {}", dir.display())),
    }
}

/// `release smoke` (run by `verify` under `unshare`): hides each `--hide` directory, then runs
/// the smoke checks.
fn smoke_inner(args: &Args) -> Result<(), String> {
    // Absolute before the working directory changes: a relative `--toolchain` (`release smoke
    // --toolchain target/slean-toolchain`, perf-db's macOS run) named nothing from the work
    // directory.
    let absolute = |p: PathBuf| {
        std::fs::canonicalize(&p)
            .map(|c| {
                #[cfg(windows)]
                {
                    let s = c.to_string_lossy();
                    if let Some(rest) = s.strip_prefix(r"\\?\") {
                        return PathBuf::from(rest);
                    }
                }
                c
            })
            .map_err(|e| format!("{}: {e}", p.display()))
    };
    let tc = absolute(PathBuf::from(args.value("toolchain").ok_or("--toolchain")?))?;
    let work = absolute(PathBuf::from(args.value("work").ok_or("--work")?))?;
    std::env::set_current_dir(&work).map_err(|e| e.to_string())?;
    for (_, h) in args.flags.iter().filter(|(k, _)| k == "hide") {
        let h = h.as_deref().ok_or("--hide DIR")?;
        mount_memory(Path::new(h), "64k").map_err(|e| format!("could not hide {h}: {e}"))?;
        println!("hidden: {h}");
    }
    // (A file system in memory tells no time finer than a tick of the system's, like a Mac's and Docker's. What `lean` knows a file by that it
    // has just written goes by other rules there, which no disk of a Linux machine shows: on Dec 25, 2026 a release's archives read Lean's
    // library whole again at every open in their first seconds, and only a Mac was over the bar.)
    let emulated = args.has("emulated");
    let mounts = args.has("hide");
    let in_memory = (mounts && !emulated).then(|| work.join("memory"));
    if let Some(dir) = &in_memory {
        std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        mount_memory(dir, "8g")?;
        util::copy_tree(&tc, &dir.join("toolchain"))?;
        std::fs::create_dir_all(dir.join("home")).map_err(|e| e.to_string())?;
    }
    for line in smoke(&tc, &work, emulated, in_memory.as_deref())? {
        println!("{line}");
    }
    Ok(())
}

fn fresh_dir() -> Result<PathBuf, String> {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let d = std::env::temp_dir().join(format!(
        "slean-release-verify-{}-{nanos}",
        std::process::id()
    ));
    std::fs::create_dir(&d).map_err(|e| format!("{}: {e}", d.display()))?;
    Ok(d)
}

/// spec 035 FR9, spec 017 DEC-7: removes what verify's smoke left in `work` that the bootstrapper's
/// check does not need: the caches its HOMEs filled (`home`, `home-256`: each about 2 GB of the Lean
/// core's regions) and the unpacked toolchain `dest`.
fn free_smoke(work: &Path, dest: &Path) {
    for d in [work.join("home"), work.join("home-256"), dest.to_path_buf()] {
        let _ = std::fs::remove_dir_all(&d);
    }
}

/// `Err` unless an archive of `platform` is checked on a machine of that platform, `host`: elsewhere the kernel may have an emulator start
/// its programs, and then it's a look beforehand (`--emulated`), which gives no verdict.
fn checked_where_it_runs(platform: Platform, host: Option<Platform>) -> Result<(), String> {
    match host == Some(platform) {
        true => Ok(()),
        false => Err(format!(
            "an archive for {} is checked on a machine of that platform, and this is one of {}; `--emulated` looks at it here, and gives \
             no verdict (spec 035 FR5)",
            platform.informal(),
            host.map_or("none that slean has archives for", Platform::informal)
        )),
    }
}

/// Removes the verdict that `release verify` gave of `file` before, if any.
pub(crate) fn forget_verdict(file: &Path) -> Result<(), String> {
    let verdict = sidecar(file, ".verified.json");
    match std::fs::remove_file(&verdict) {
        Err(e) if e.kind() != std::io::ErrorKind::NotFound => {
            Err(format!("{}: {e}", verdict.display()))
        }
        _ => Ok(()),
    }
}

/// The archive that `release verify` is given, by its whole path: the installer beside it is started by its own, and one that's a name alone,
/// as release-check.yml gives the archive's, would be looked for in `PATH`.
fn named_archive(args: &Args) -> Result<PathBuf, String> {
    let named = args.positional.first();
    let named = named.ok_or("release verify: name the archive")?;
    std::path::absolute(named).map_err(|e| format!("{named}: {e}"))
}

fn verify(args: &Args) -> Result<(), String> {
    let archive = named_archive(args)?;
    let name = archive
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or_default()
        .to_string();
    let (tag, platform) = parse_archive_name(&name).ok_or_else(|| {
        format!("{name}: not slean-<lean>-slean.<major>.<minor>.<patch>-<elan target>.tar.zst (spec 035 FR3)")
    })?;
    if platform.is_windows() && args.has("emulated") && !cfg!(windows) {
        return crate::kit::verify_in_wine(&util::repo_root(), &archive);
    }
    if !args.has("emulated") {
        checked_where_it_runs(platform, Platform::host())?;
        // (what an earlier check said of these files doesn't outlive this one, however it ends)
        forget_verdict(&archive)?;
        forget_verdict(&archive.with_file_name(bootstrapper_name(platform)))?;
    }
    let t0 = Instant::now();
    let mut steps = Vec::new();
    let sums = std::fs::read_to_string(sidecar(&archive, ".sha256"))
        .map_err(|e| format!("{name}.sha256: {e}"))?;
    let expected = sums
        .lines()
        .find_map(|l| {
            l.split_once("  ")
                .filter(|(_, n)| *n == name)
                .map(|(h, _)| h.to_string())
        })
        .ok_or_else(|| format!("{name}.sha256 has no line for {name}"))?;
    let sha = sha256_file(&archive)?;
    if sha != expected {
        return Err(format!(
            "{name}: sha256 {sha}, its .sha256 file says {expected} (spec 035 FR5)"
        ));
    }
    steps.push(format!("ok: sha256 {sha}"));
    let listed = [name.clone(), SUMS.to_string()];
    check_asset_names(&tag, &listed)?;
    if elan_pick(&listed, platform) != Some(name.as_str()) {
        return Err(format!(
            "elan on {} would not pick {name} (spec 035 FR3)",
            platform.informal()
        ));
    }
    steps.push(format!("ok: elan on {} picks {name}", platform.informal()));
    let mut f = BufReader::new(std::fs::File::open(&archive).map_err(|e| e.to_string())?);
    let windows = zstd_frames(&mut f)?;
    check_zstd_windows(&windows)?;
    steps.push(format!(
        "ok: {} zstd frame(s), largest window {} bytes",
        windows.len(),
        windows.iter().max().unwrap_or(&0)
    ));
    let work = fresh_dir()?;
    let dest = work.join("toolchain");
    std::fs::create_dir(&dest).map_err(|e| e.to_string())?;
    // (by the zstd that this program has in it, as elan does: no machine that checks needs one of its own)
    let failed = |e: std::io::Error| format!("{name}: {e}");
    let packed = std::fs::File::open(&archive).map_err(failed)?;
    let packed = zstd::stream::read::Decoder::new(packed).map_err(failed)?;
    let mut tar = BufReader::with_capacity(1 << 20, packed);
    let u = unpack_like_elan(&mut tar, &dest, &tag.stem(platform))?;
    std::io::copy(&mut tar, &mut std::io::sink()).map_err(failed)?;
    steps.push(format!(
        "ok: unpacked like elan: {} files, {} directories, {} symlinks, {} MB",
        u.files,
        u.dirs,
        u.symlinks,
        u.bytes >> 20
    ));
    let (manifest, mut notes) = check_unpacked(&dest, &tag, platform)?;
    steps.push("ok: toolchain contents, run paths and libraries, no build-machine path".into());
    let (smoke_steps, hidden) = if args.has("no-hide") {
        (smoke(&dest, &work, args.has("emulated"), None)?, vec![])
    } else {
        smoke_hidden(&dest, &work, args.has("emulated"))?
    };
    steps.extend(smoke_steps);
    // spec 035 FR8, spec 017 FR53: a Lean core shipped as `lib/lean/core.slean` is read in place, as it came in the archive:
    // lib/lean holds no module file (`.olean`, its parts, `.ir`) after the smoke's runs.
    let lib = dest.join("lib/lean");
    let core = lib.join(slean_pack::install::CORE);
    if core.is_file() {
        let mut files = Vec::new();
        util::walk(&lib, &mut files);
        let parts: Vec<_> = files
            .iter()
            .filter(|f| {
                f.file_name().and_then(|n| n.to_str()).is_some_and(|n| {
                    [
                        ".olean",
                        ".olean.server",
                        ".olean.private",
                        ".ir",
                        ".ir.sig",
                    ]
                    .iter()
                    .any(|s| n.ends_with(s))
                })
            })
            .collect();
        if let Some(f) = parts.first() {
            return Err(format!(
                "{}: {} module files in lib/lean after the first runs, {} among them: the Lean \
                 core is read from {} in place (spec 017 FR53)",
                lib.display(),
                parts.len(),
                f.display(),
                slean_pack::install::CORE
            ));
        }
        steps.push(format!(
            "ok: {} read in place, no module file in lib/lean (spec 017 FR53)",
            slean_pack::install::CORE
        ));
    }
    // spec 035 FR52: what x86 processors can't show, on the one that this archive is for.
    if crate::orders::is_for(platform) {
        let tests = archive.with_file_name(crate::orders::name(platform));
        let (dir, home) = (work.join("orders"), work.join("home"));
        let said = match args.has("emulated") {
            true => crate::orders::looked_at(&tests, &dir),
            false => {
                let minutes = crate::orders::MINUTES;
                crate::orders::verified(&tests, &dir, &dest, &home, minutes)
            }
        };
        let said = said.map_err(|e| with_passed(&steps, e))?;
        let (ok, others): (Vec<_>, Vec<_>) = said.into_iter().partition(|s| s.starts_with("ok"));
        steps.extend(ok);
        notes.extend(others);
    }
    // spec 035 FR9: the bootstrapper beside the archive installs it, as a user's would from the
    // release (its assets copied into a directory with their SHA256SUMS), then runs.
    let boot = archive.with_file_name(bootstrapper_name(platform));
    // The smoke's caches (each of its HOMEs filled a region cache with the Lean core, about 2 GB) and
    // the unpacked toolchain are done with: freed before the bootstrapper fills a cache of its own,
    // so that verify never holds three caches of the Lean core at once (the Windows dry run of Dec 17
    // filled its runner's disk there: "the region cache is not writable").
    if boot.is_file() {
        free_smoke(&work, &dest);
    }
    let boot_record = if boot.is_file() {
        let t = Instant::now();
        let rel = work.join("release-assets");
        std::fs::create_dir_all(&rel).map_err(|e| e.to_string())?;
        if std::fs::hard_link(&archive, rel.join(&name)).is_err() {
            std::fs::copy(&archive, rel.join(&name)).map_err(|e| e.to_string())?;
        }
        std::fs::write(rel.join(SUMS), format!("{sha}  {name}\n")).map_err(|e| e.to_string())?;
        let elan = work.join("bootstrapped");
        // Its own cache home (and so region cache), to check that the bootstrapper fills it (spec
        // 038 DEC-2).
        let cache_home = work.join("bootstrapped-cache");
        let o = Command::new(&boot)
            .args(["--tag", &tag.name(), "--from"])
            .arg(format!("file://{}", rel.display()))
            .arg("--elan-home")
            .arg(&elan)
            .env("XDG_CACHE_HOME", &cache_home)
            .output()
            .map_err(|e| format!("{}: {e}", boot.display()))?;
        if !o.status.success() {
            return Err(with_passed(
                &steps,
                format!(
                    "{} could not install {name} (spec 035 FR9): {}",
                    boot.display(),
                    String::from_utf8_lossy(&o.stderr).trim()
                ),
            ));
        }
        let installed = elan
            .join("toolchains")
            .join(slean_install::toolchain_dir_name(DEFAULT_REPO, &tag.name()));
        let lean_bin = if cfg!(windows) {
            "bin/lean.exe"
        } else {
            "bin/lean"
        };
        let v = Command::new(installed.join(lean_bin))
            .arg("--version")
            .output()
            .map_err(|e| format!("{}: {e}", installed.display()))?;
        if !v.status.success() {
            return Err(with_passed(
                &steps,
                format!(
                    "{name} as {} installed it does not run, or has no Lean core (spec 035 FR9)",
                    boot.display()
                ),
            ));
        }
        let read = bootstrapped_core_is_read(&installed, &cache_home)
            .map_err(|e| with_passed(&steps, e))?;
        let step = format!(
            "ok: {} installs it and it runs ({:.1} s){read}",
            bootstrapper_name(platform),
            t.elapsed().as_secs_f64()
        );
        steps.push(step.clone());
        Some(serde_json::json!({
            "bootstrapper": bootstrapper_name(platform),
            "sha256": sha256_file(&boot)?,
            "ok": true,
            "tag": tag.name(),
            "archive": name,
            "steps": [step],
        }))
    } else {
        None
    };
    let record = serde_json::json!({
        "archive": name,
        "sha256": sha,
        "ok": true,
        "manifest": manifest,
        "checked_on": machine(),
        "hidden": hidden.iter().map(|h| h.display().to_string()).collect::<Vec<_>>(),
        "steps": steps,
        "notes": notes,
    });
    if !args.has("emulated") {
        std::fs::write(sidecar(&archive, ".verified.json"), format!("{record:#}\n"))
            .map_err(|e| e.to_string())?;
    }
    // FR9: the bootstrapper's own record, with the archive's manifest (its commit), for `--attach`.
    if let Some(mut b) = boot_record.filter(|_| !args.has("emulated")) {
        b["manifest"] = manifest.clone();
        std::fs::write(sidecar(&boot, ".verified.json"), format!("{b:#}\n"))
            .map_err(|e| e.to_string())?;
    }
    for s in steps.iter().chain(notes.iter()) {
        println!("{s}");
    }
    if args.has("keep") {
        println!("kept {}", work.display());
    } else {
        std::fs::remove_dir_all(&work).map_err(|e| e.to_string())?;
    }
    println!(
        "verified {name} in {:.0} s (clean: {}){}",
        t0.elapsed().as_secs_f64(),
        manifest["clean"],
        match args.has("emulated") {
            true => ", emulated: no verdict to attach it with",
            false => "",
        }
    );
    Ok(())
}

#[derive(Clone, Debug, Default)]
pub struct Remote {
    pub releases: Vec<RemoteRelease>,
    pub tags: Vec<String>,
}

#[derive(Clone, Debug)]
pub struct RemoteRelease {
    pub tag: String,
    pub draft: bool,
    pub target: String,
    pub body: String,
    pub assets: Vec<RemoteAsset>,
}

#[derive(Clone, Debug)]
pub struct RemoteAsset {
    pub name: String,
    pub digest: Option<String>,
}

impl Remote {
    pub(crate) fn release(&self, tag: &Tag) -> Option<&RemoteRelease> {
        self.releases.iter().find(|r| r.tag == tag.name())
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Action {
    CreateDraft {
        target: String,
        title: String,
        notes: String,
    },
    Upload {
        file: PathBuf,
    },
    SetNotes {
        notes: String,
    },
    Publish,
    /// A published release's `SHA256SUMS`, replaced by a superset of its lines (FR2).
    ReplaceSums {
        file: PathBuf,
    },
}

pub struct Attachment {
    pub path: PathBuf,
    pub name: String,
    pub tag: Tag,
    pub platform: Platform,
    pub sha256: String,
    pub commit: String,
    pub clean: bool,
    pub verified: bool,
    /// The platform's bootstrapper (FR9) rather than its archive.
    pub bootstrapper: bool,
}

impl Attachment {
    fn load(path: &Path) -> Result<Attachment, String> {
        let name = path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or_default()
            .to_string();
        let record: serde_json::Value = std::fs::read_to_string(sidecar(path, ".verified.json"))
            .ok()
            .and_then(|t| serde_json::from_str(&t).ok())
            .ok_or_else(|| {
                format!("{name} is not verified: run `cargo xtask release verify` (spec 035 FR5)")
            })?;
        // An archive names its tag; a bootstrapper (FR9) has the tag of the archive it installed.
        let (tag, platform, bootstrapper) = match parse_archive_name(&name) {
            Some((t, p)) => (t, p, false),
            None => {
                let p = parse_bootstrapper_name(&name)
                    .ok_or_else(|| format!("{name}: not a release archive or bootstrapper"))?;
                let t = Tag::parse(record["tag"].as_str().unwrap_or_default())?;
                (t, p, true)
            }
        };
        let sha256 = sha256_file(path)?;
        Ok(Attachment {
            path: path.to_path_buf(),
            verified: record["ok"] == true && record["sha256"] == sha256.as_str(),
            commit: record["manifest"]["commit"]
                .as_str()
                .unwrap_or_default()
                .to_string(),
            clean: record["manifest"]["clean"] == true,
            name,
            tag,
            platform,
            sha256,
            bootstrapper,
        })
    }
}

pub fn body_sums(body: &str) -> Vec<(String, String)> {
    let Some((_, rest)) = body.split_once(SUMS_BEGIN) else {
        return vec![];
    };
    let block = rest.split_once(SUMS_END).map_or(rest, |(b, _)| b);
    block
        .lines()
        .filter_map(|l| l.trim().split_once("  "))
        .filter(|(h, _)| h.len() == 64 && h.bytes().all(|b| b.is_ascii_hexdigit()))
        .map(|(h, n)| (h.to_string(), n.to_string()))
        .collect()
}

pub(crate) fn with_sums(body: &str, sums: &[(String, String)]) -> String {
    let before = body
        .split_once(SUMS_BEGIN)
        .map_or(body, |(b, _)| b)
        .trim_end();
    let lines: String = sums.iter().map(|(h, n)| format!("{h}  {n}\n")).collect();
    format!("{before}\n\n{SUMS_BEGIN}\n```text\n{lines}```\n{SUMS_END}\n")
}

/// spec 035 FR31: the release notes a release's notes hold (what changed, under "What's new"),
/// if any.
pub fn release_notes(body: &str) -> Option<&str> {
    let (_, rest) = body.split_once(NOTES_BEGIN)?;
    let (notes, _) = rest.split_once(NOTES_END)?;
    let notes = notes.trim();
    let notes = notes.strip_prefix("## What's new").unwrap_or(notes).trim();
    (!notes.is_empty()).then_some(notes)
}

/// spec 035 FR31: `body` with the release notes `notes` under "What's new", after its first line
/// (the release's name and commit) and before its install instructions, in place of the ones it
/// has. Notes with nothing in them are refused.
pub fn with_notes(body: &str, notes: &str) -> Result<String, String> {
    let notes = notes.trim();
    if notes.is_empty() {
        return Err("the release notes are empty: write what changed (spec 035 FR31)".into());
    }
    let section = format!("{NOTES_BEGIN}\n## What's new\n\n{notes}\n{NOTES_END}");
    if let Some((before, rest)) = body.split_once(NOTES_BEGIN)
        && let Some((_, after)) = rest.split_once(NOTES_END)
    {
        return Ok(format!("{before}{section}{after}"));
    }
    Ok(match body.split_once("\n\n") {
        Some((first, rest)) => format!("{first}\n\n{section}\n\n{rest}"),
        None => format!("{body}\n\n{section}"),
    })
}

/// spec 035 FR31: `--notes FILE` alone: the release's notes (a draft's or a published release's:
/// notes are not assets) with FILE's release notes in place of the ones they have.
pub fn plan_notes(remote: &Remote, tag: &Tag, notes: &str) -> Result<Vec<Action>, String> {
    let r = remote
        .release(tag)
        .ok_or_else(|| format!("{} has no release: run --draft first", tag.name()))?;
    Ok(vec![Action::SetNotes {
        notes: with_notes(&r.body, notes)?,
    }])
}

pub fn plan_draft(
    remote: &Remote,
    tag: &Tag,
    repo: &str,
    commit: &str,
    notes: Option<&str>,
) -> Result<Vec<Action>, String> {
    if let Some(r) = remote.release(tag) {
        return Err(if r.draft {
            format!(
                "{} already has a draft release: attach archives with --attach",
                tag.name()
            )
        } else {
            format!(
                "{} is published and immutable (spec 035 FR2): release a new version",
                tag.name()
            )
        });
    }
    if remote.tags.contains(&tag.name()) {
        return Err(format!(
            "the tag {} exists on GitHub and is immutable (spec 035 FR2)",
            tag.name()
        ));
    }
    let body = format!(
        "slean {t}: Lean v{l} with slean, at {commit}.\n\nInstall with elan: `elan toolchain install {repo}:{t}`.\n\nOr with the bootstrapper: download `slean-install-<platform>` from this release and run it (`--tag {t}`). It checks the archive against `SHA256SUMS` and installs it where elan keeps its toolchains.",
        t = tag.name(),
        l = tag.lean
    );
    let body = match notes {
        Some(n) => with_notes(&body, n)?,
        None => body,
    };
    let notes = with_sums(&body, &[]);
    Ok(vec![Action::CreateDraft {
        target: commit.to_string(),
        title: format!("slean {}", tag.name()),
        notes,
    }])
}

fn draft<'a>(remote: &'a Remote, tag: &Tag) -> Result<&'a RemoteRelease, String> {
    let r = remote
        .release(tag)
        .ok_or_else(|| format!("{} has no draft release: run --draft first", tag.name()))?;
    if !r.draft {
        return Err(format!(
            "{} is published: its assets are immutable (spec 035 FR2)",
            tag.name()
        ));
    }
    Ok(r)
}

pub fn plan_attach(remote: &Remote, tag: &Tag, a: &Attachment) -> Result<Vec<Action>, String> {
    let r = draft(remote, tag)?;
    if a.tag != *tag {
        return Err(format!(
            "{} is an archive of {}, not {}",
            a.name,
            a.tag.name(),
            tag.name()
        ));
    }
    if !a.verified {
        return Err(format!(
            "{} is not verified as it is now: run `cargo xtask release verify` (spec 035 FR5)",
            a.name
        ));
    }
    if !a.clean {
        return Err(format!("{} was built from uncommitted sources", a.name));
    }
    if a.commit.is_empty() || r.target != a.commit {
        return Err(format!(
            "{} was built at {}, the draft is at {}",
            a.name, a.commit, r.target
        ));
    }
    let mut sums = body_sums(&r.body);
    // A bootstrapper's name has no needle (FR9): it is refused only if attached already.
    let another = |x: &RemoteAsset| {
        x.name != a.name && !a.bootstrapper && x.name.contains(&a.platform.needle())
    };
    if r.assets.iter().any(another) || sums.iter().any(|(_, n)| *n == a.name) {
        return Err(format!(
            "{} already has {}: assets are never replaced (spec 035 FR2)",
            tag.name(),
            a.name
        ));
    }
    // A file that the notes record no checksum of is there for its check (`release elsewhere verify`): it's attached by its verdict, if it's
    // the very file that the verdict is of, by GitHub's own digest.
    let there = r.assets.iter().find(|x| x.name == a.name);
    if let Some(x) = there
        && x.digest != Some(format!("sha256:{}", a.sha256))
    {
        return Err(format!(
            "{} on GitHub is not the file that was verified ({:?}, verified sha256:{}): `release elsewhere verify` replaces it",
            a.name, x.digest, a.sha256
        ));
    }
    sums.push((a.sha256.clone(), a.name.clone()));
    sums.sort_by(|x, y| x.1.cmp(&y.1));
    let upload = there.is_none().then(|| Action::Upload {
        file: a.path.clone(),
    });
    let notes = Action::SetNotes {
        notes: with_sums(&r.body, &sums),
    };
    Ok(upload.into_iter().chain([notes]).collect())
}

/// spec 035 FR2, FR6: a published release gains a platform it lacks, an Intel Mac build that
/// finished after the release was out: the platform's archive and bootstrapper, verified, clean and
/// built at the release's own commit, or at `repair` ([`repaired_at`]) where the notes name that one, are uploaded, the
/// notes' checksum block gains their lines,
/// and `SHA256SUMS` (`old_sums`, GitHub's copy) is replaced by a superset of its lines (returned,
/// for `sums_file`). Nothing the release has changes: no asset, no line of `SHA256SUMS`, no word of
/// the notes outside their checksum block.
pub fn plan_attach_late(
    remote: &Remote,
    tag: &Tag,
    attachments: &[Attachment],
    old_sums: &str,
    sums_file: &Path,
    repair: Option<&str>,
) -> Result<(Vec<Action>, String), String> {
    let r = remote
        .release(tag)
        .ok_or_else(|| format!("{} has no release", tag.name()))?;
    if r.draft {
        return Err(format!(
            "{} is a draft: attach with --attach, then --finalize",
            tag.name()
        ));
    }
    let on_github = r
        .assets
        .iter()
        .find(|a| a.name == SUMS)
        .ok_or_else(|| format!("{} has no {SUMS}", tag.name()))?;
    let old_digest = format!("sha256:{}", hex(&Sha256::digest(old_sums.as_bytes())));
    if on_github.digest.as_ref().is_some_and(|d| *d != old_digest) {
        return Err(format!(
            "{SUMS} as read ({old_digest}) is not GitHub's ({:?})",
            on_github.digest
        ));
    }
    if !attachments.iter().any(|a| !a.bootstrapper) {
        return Err("--attach-late: a platform's archive, with its bootstrapper".into());
    }
    if let Some(rev) = repair
        && !release_notes(&r.body).is_some_and(|notes| notes.contains(&rev[..12]))
    {
        return Err(format!(
            "the notes of {} don't say that an archive is built from {}: add it first (--notes)",
            tag.name(),
            &rev[..12]
        ));
    }
    let mut sums = body_sums(&r.body);
    let mut lines: Vec<String> = old_sums.lines().map(|l| format!("{l}\n")).collect();
    let mut actions = Vec::new();
    for a in attachments {
        if a.tag != *tag {
            return Err(format!(
                "{} is an archive of {}, not {}",
                a.name,
                a.tag.name(),
                tag.name()
            ));
        }
        if !a.verified {
            return Err(format!(
                "{} is not verified as it is now: run `cargo xtask release verify` (spec 035 FR5)",
                a.name
            ));
        }
        if !a.clean {
            return Err(format!("{} was built from uncommitted sources", a.name));
        }
        let from = repair.unwrap_or(&r.target);
        if a.commit.is_empty() || a.commit != from {
            return Err(format!(
                "{} was built at {}, the release is at {}{}",
                a.name,
                a.commit,
                r.target,
                repair.map_or_else(String::new, |rev| format!(" and its repair at {rev}"))
            ));
        }
        let summed = |n: &str| {
            sums.iter().any(|(_, s)| s == n)
                || lines
                    .iter()
                    .any(|l| l.split_once("  ").is_some_and(|(_, s)| s.trim_end() == n))
        };
        let platform_has_archive = r
            .assets
            .iter()
            .any(|x| !a.bootstrapper && x.name.contains(&a.platform.needle()));
        if r.assets.iter().any(|x| x.name == a.name) || summed(&a.name) || platform_has_archive {
            return Err(format!(
                "{} already has {}: a published release only gains a platform it lacks (spec 035 FR2)",
                tag.name(),
                a.name
            ));
        }
        if a.bootstrapper
            && !attachments
                .iter()
                .any(|b| !b.bootstrapper && b.platform == a.platform)
        {
            return Err(format!(
                "{}: its platform's archive is not attached with it",
                a.name
            ));
        }
        sums.push((a.sha256.clone(), a.name.clone()));
        lines.push(format!("{}  {}\n", a.sha256, a.name));
        actions.push(Action::Upload {
            file: a.path.clone(),
        });
    }
    sums.sort_by(|x, y| x.1.cmp(&y.1));
    lines.sort();
    let content: String = lines.concat();
    if let Some(l) = old_sums.lines().find(|l| !content.lines().any(|n| n == *l)) {
        return Err(format!("{SUMS} would lose `{l}` (spec 035 FR2)"));
    }
    actions.push(Action::SetNotes {
        notes: with_sums(&r.body, &sums),
    });
    actions.push(Action::ReplaceSums {
        file: sums_file.to_path_buf(),
    });
    Ok((actions, content))
}

/// The finalize step: `SHA256SUMS` (returned, for `sums_file`) from the checksums `--attach`
/// recorded, each matching GitHub's digest of the uploaded asset, then publication as latest.
pub fn plan_finalize(
    remote: &Remote,
    tag: &Tag,
    platforms: &[Platform],
    sums_file: &Path,
) -> Result<(Vec<Action>, String), String> {
    let r = draft(remote, tag)?;
    if release_notes(&r.body).is_none() {
        return Err(format!(
            "{} has no release notes: write what changed since the previous release (`git log \
             --oneline <previous tag>..{}`) and add them with `release publish --tag {} --notes \
             FILE` (spec 035 FR31)",
            tag.name(),
            r.target,
            tag.name()
        ));
    }
    let names: Vec<String> = r.assets.iter().map(|a| a.name.clone()).collect();
    check_asset_names(tag, &names)?;
    let sums = body_sums(&r.body);
    for a in &r.assets {
        let ours = |p: &Platform| tag.archive(*p) == a.name || bootstrapper_name(*p) == a.name;
        if a.name != SUMS && !platforms.iter().any(ours) {
            return Err(format!("{} is attached but not in --platforms", a.name));
        }
    }
    let mut lines = Vec::new();
    for p in platforms {
        let name = tag.archive(*p);
        let asset = r
            .assets
            .iter()
            .find(|a| a.name == name)
            .ok_or_else(|| format!("no {} archive attached yet ({name})", p.informal()))?;
        let (sha, _) = sums
            .iter()
            .find(|(_, n)| *n == name)
            .ok_or_else(|| format!("the notes record no checksum for {name}"))?;
        if asset
            .digest
            .as_ref()
            .is_some_and(|d| *d != format!("sha256:{sha}"))
        {
            return Err(format!(
                "{name} on GitHub is not the verified archive ({:?}, verified sha256:{sha})",
                asset.digest
            ));
        }
        lines.push(format!("{sha}  {name}\n"));
        // FR9: the platform's bootstrapper, when one is attached, is summed with it.
        let boot = bootstrapper_name(*p);
        if r.assets.iter().any(|a| a.name == boot) {
            let (sha, _) = sums
                .iter()
                .find(|(_, n)| *n == boot)
                .ok_or_else(|| format!("the notes record no checksum for {boot}"))?;
            lines.push(format!("{sha}  {boot}\n"));
        }
    }
    lines.sort();
    let content: String = lines.concat();
    let mut actions = Vec::new();
    match r.assets.iter().find(|a| a.name == SUMS) {
        None => actions.push(Action::Upload {
            file: sums_file.to_path_buf(),
        }),
        Some(a)
            if a.digest.as_deref()
                == Some(&format!(
                    "sha256:{}",
                    hex(&Sha256::digest(content.as_bytes()))
                )) => {}
        Some(_) => {
            return Err(format!(
                "{SUMS} is already attached with other contents (spec 035 FR2)"
            ));
        }
    }
    actions.push(Action::Publish);
    Ok((actions, content))
}

pub fn gh_argv(a: &Action, repo: &str, tag: &Tag) -> Vec<String> {
    let t = tag.name();
    let v: Vec<&str> = match a {
        Action::CreateDraft {
            target,
            title,
            notes,
        } => {
            vec![
                "release", "create", &t, "--repo", repo, "--draft", "--target", target, "--title",
                title, "--notes", notes,
            ]
        }
        Action::Upload { file } => {
            return ["release", "upload", &t]
                .iter()
                .map(|s| s.to_string())
                .chain([file.display().to_string(), "--repo".into(), repo.into()])
                .collect();
        }
        Action::ReplaceSums { file } => {
            return ["release", "upload", &t]
                .iter()
                .map(|s| s.to_string())
                .chain([
                    file.display().to_string(),
                    "--clobber".into(),
                    "--repo".into(),
                    repo.into(),
                ])
                .collect();
        }
        Action::SetNotes { notes } => vec!["release", "edit", &t, "--repo", repo, "--notes", notes],
        // spec 035 FR2, spec 036 FR6: only a release of main's Lean version is GitHub's latest
        // (the one an installer finds by default); another version's leaves it as it is.
        Action::Publish => vec![
            "release",
            "edit",
            &t,
            "--repo",
            repo,
            "--draft=false",
            if tag.lean == LEAN_VERSION {
                "--latest"
            } else {
                "--latest=false"
            },
        ],
    };
    v.into_iter().map(String::from).collect()
}

pub(crate) fn gh(args: &[&str]) -> Result<String, String> {
    let o = Command::new("gh")
        .args(args)
        .output()
        .map_err(|e| format!("gh: {e}"))?;
    if !o.status.success() {
        return Err(format!(
            "gh {}: {}",
            args.join(" "),
            String::from_utf8_lossy(&o.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&o.stdout).to_string())
}

/// The releases of `repo`, drafts too.
pub(crate) fn releases(repo: &str) -> Result<Vec<RemoteRelease>, String> {
    let mut all = Vec::new();
    let jq =
        ".[] | {tag_name, draft, target_commitish, body, assets: [.assets[] | {name, digest}]}";
    for line in gh(&[
        "api",
        "--paginate",
        &format!("repos/{repo}/releases?per_page=100"),
        "--jq",
        jq,
    ])?
    .lines()
    {
        let v: serde_json::Value =
            serde_json::from_str(line).map_err(|e| format!("gh api releases: {e}"))?;
        all.push(RemoteRelease {
            tag: v["tag_name"].as_str().unwrap_or_default().into(),
            draft: v["draft"] == true,
            target: v["target_commitish"].as_str().unwrap_or_default().into(),
            body: v["body"].as_str().unwrap_or_default().into(),
            assets: v["assets"]
                .as_array()
                .into_iter()
                .flatten()
                .map(|a| RemoteAsset {
                    name: a["name"].as_str().unwrap_or_default().into(),
                    digest: a["digest"].as_str().map(String::from),
                })
                .collect(),
        });
    }
    Ok(all)
}

pub(crate) fn read_remote(repo: &str, tag: &Tag) -> Result<Remote, String> {
    let refs = gh(&[
        "api",
        &format!("repos/{repo}/git/matching-refs/tags/{}", tag.name()),
        "--jq",
        ".[].ref",
    ])?;
    Ok(Remote {
        releases: releases(repo)?,
        tags: refs
            .lines()
            .filter_map(|r| r.strip_prefix("refs/tags/"))
            .map(String::from)
            .collect(),
    })
}

/// spec 035 FR34: the SHA-256 of the Linux archive that the draft `r` holds, by GitHub's own digest of
/// the file. Refused without one, or when the notes record another: then nothing says that the file
/// there is the one that was verified.
fn shipped_linux_archive(r: &RemoteRelease, tag: &Tag) -> Result<String, String> {
    let name = tag.archive(Platform::Linux);
    let asset = r.assets.iter().find(|a| a.name == name).ok_or_else(|| {
        format!("{name} is not attached: it is what the release gate checks (spec 035 FR34)")
    })?;
    let there = asset
        .digest
        .as_deref()
        .and_then(|d| d.strip_prefix("sha256:"))
        .ok_or_else(|| {
            format!("GitHub gives no SHA-256 of {name}: ask again in a while (spec 035 FR34)")
        })?;
    match body_sums(&r.body).iter().find(|(_, n)| *n == name) {
        Some((sha, _)) if sha == there => Ok(sha.clone()),
        _ => Err(format!(
            "{name} on GitHub is sha256:{there}, which is not what the notes record (spec 035 FR34)"
        )),
    }
}

/// An error with all that the release of `tag` made of `commit` is refused for ([`crate::release_gate::of_its_commit`]); else what whoever publishes it is
/// told of it.
fn asked(
    root: &Path,
    main: &str,
    tag: &Tag,
    commit: &str,
    notes: Option<&str>,
) -> Result<(), String> {
    let said = crate::release_gate::of_its_commit(root, main, &tag.name(), commit, notes);
    said.notes.iter().for_each(|line| println!("{line}"));
    match said.wrong[..] {
        [] => Ok(()),
        _ => Err(format!(
            "{} is refused for {} reason(s):\n- {}",
            tag.name(),
            said.wrong.len(),
            said.wrong.join("\n- ")
        )),
    }
}

/// `cargo xtask release ask`: spec 035 FR34.
fn ask(args: &Args) -> Result<(), String> {
    let tag = args.value("tag").ok_or("release ask: --tag is required")?;
    let tag = Tag::parse(tag)?;
    let root = util::repo_root();
    let rev = args.value("commit").unwrap_or("HEAD");
    let commit = git(
        &root,
        &["rev-parse", "--verify", &format!("{rev}^{{commit}}")],
    )?;
    let notes = args
        .value("notes")
        .map(|f| std::fs::read_to_string(f).map_err(|e| format!("--notes {f}: {e}")))
        .transpose()?;
    let main = crate::release_gate::main_at_the_cut(&root, args.value("main"))?;
    asked(&root, &main, &tag, commit.trim(), notes.as_deref())?;
    println!(
        "release ask: {} may be made of {}; what's left is its archives' and the gate's",
        tag.name(),
        commit.trim()
    );
    Ok(())
}

fn publish(args: &Args) -> Result<(), String> {
    let tag = Tag::parse(
        args.value("tag")
            .ok_or("release publish: --tag is required")?,
    )?;
    let repo = args.value("repo").unwrap_or(DEFAULT_REPO);
    // spec 035 FR31: the release notes, Markdown, for --draft or alone.
    let notes = args
        .value("notes")
        .map(|f| std::fs::read_to_string(f).map_err(|e| format!("--notes {f}: {e}")))
        .transpose()?;
    let modes = [
        args.has("draft"),
        args.has("attach"),
        args.has("attach-late"),
        args.has("finalize"),
    ];
    let notes_only = notes.is_some() && !modes.iter().any(|m| *m);
    if modes.iter().filter(|m| **m).count() != 1 && !notes_only {
        return Err(
            "release publish: one of --draft, --attach ARCHIVE, --attach-late FILES, --finalize, \
             --notes FILE"
                .into(),
        );
    }
    if notes.is_some() && !notes_only && !args.has("draft") {
        return Err("release publish: --notes goes with --draft, or alone".into());
    }
    let remote = read_remote(repo, &tag)?;
    let main = || crate::release_gate::main_at_the_cut(&util::repo_root(), args.value("main"));
    // (what main got after the cut holds nothing up, and whoever publishes is told: another commit than the cut's is a mistake that
    // nothing else shows, and the notes' known problems want these)
    let say_what_came_since = |commit: &str| -> Result<(), String> {
        if args.value("main").is_none() {
            return Ok(());
        }
        for fix in crate::release_gate::fixed_since(&util::repo_root(), commit)? {
            println!(
                "{} lacks a soundness fix that main has got since: {fix}",
                tag.name()
            );
        }
        Ok(())
    };
    let sums_dir = fresh_dir()?;
    // --attach-late: the assets GitHub must then hold, by name and SHA-256.
    let mut expect: Vec<(String, String)> = Vec::new();
    let actions = if notes_only {
        let notes = notes.as_deref().unwrap_or_default();
        // spec 035 FR36: the notes name only what the release's commit fixes.
        if let Some(r) = remote.release(&tag) {
            let root = util::repo_root();
            crate::release_gate::notes_backed(&root, &main()?, &tag.name(), &r.target, notes)?;
        }
        plan_notes(&remote, &tag, notes)?
    } else if args.has("draft") {
        let root = util::repo_root();
        let commit = git(
            &root,
            &[
                "rev-parse",
                "--verify",
                &format!("{}^{{commit}}", args.value("commit").unwrap_or("HEAD")),
            ],
        )?;
        // A release names a published commit: on origin/main, or on its Lean version's branch.
        let homes = release_homes(&tag);
        if !homes
            .iter()
            .any(|h| git(&root, &["merge-base", "--is-ancestor", &commit, h]).is_ok())
        {
            return Err(format!(
                "{commit} is not on {}: a release names a published commit",
                homes.join(" or ")
            ));
        }
        // spec 035 FR35, FR36: main's soundness fixes are on the commit, and the notes name only
        // what it fixes.
        let main = main()?;
        crate::release_gate::soundness_covered(&root, &main, &tag.name(), &commit)?;
        crate::rebuilds::cut(&root, &commit, tag.version)?;
        say_what_came_since(&commit)?;
        if let Some(n) = notes.as_deref() {
            crate::release_gate::notes_backed(&root, &main, &tag.name(), &commit, n)?;
        }
        plan_draft(&remote, &tag, repo, &commit, notes.as_deref())?
    } else if args.has("attach") {
        let a = Attachment::load(Path::new(args.value("attach").ok_or("--attach ARCHIVE")?))?;
        plan_attach(&remote, &tag, &a)?
    } else if args.has("attach-late") {
        let files = args
            .value("attach-late")
            .ok_or("--attach-late ARCHIVE,BOOTSTRAPPER")?;
        let attachments = files
            .split(',')
            .map(|f| Attachment::load(Path::new(f)))
            .collect::<Result<Vec<_>, _>>()?;
        let old = gh(&[
            "release",
            "download",
            &tag.name(),
            "--repo",
            repo,
            "--pattern",
            SUMS,
            "--output",
            "-",
        ])?;
        let file = sums_dir.join(SUMS);
        let release = remote.release(&tag).map_or("", |r| &r.target);
        let repair = args
            .value("repair")
            .map(|rev| repaired_at(&util::repo_root(), release, rev))
            .transpose()?;
        let (actions, content) =
            plan_attach_late(&remote, &tag, &attachments, &old, &file, repair.as_deref())?;
        expect = attachments
            .iter()
            .map(|a| (a.name.clone(), a.sha256.clone()))
            .chain([(SUMS.to_string(), hex(&Sha256::digest(content.as_bytes())))])
            .collect();
        std::fs::write(&file, content).map_err(|e| e.to_string())?;
        actions
    } else {
        let platforms = match args.value("platforms") {
            Some(s) => s
                .split(',')
                .map(|p| Platform::parse(p).ok_or(format!("--platforms: {p}?")))
                .collect::<Result<Vec<_>, _>>()?,
            None => vec![Platform::Linux, Platform::DarwinAarch64],
        };
        let file = sums_dir.join(SUMS);
        let (actions, content) = plan_finalize(&remote, &tag, &platforms, &file)?;
        // spec 035 DEC-19: a release is published only from a gated commit (FR34), holding main's
        // soundness fixes (FR35), with notes naming only what it fixes (FR36). GitHub runs the
        // release workflows and nothing else (FR37), so no general CI run is asked for.
        let r = draft(&remote, &tag)?;
        let (root, main) = (util::repo_root(), main()?);
        say_what_came_since(&r.target)?;
        let notes = release_notes(&r.body).unwrap_or_default();
        asked(&root, &main, &tag, &r.target, Some(notes))?;
        // The gate checks the Linux archive, and the one it checked is the one that ships.
        let ships = shipped_linux_archive(r, &tag)?;
        let here = args.value("gate").map(Path::new);
        crate::release_gate::gated(repo, &tag.name(), &r.target, &ships, here)?;
        std::fs::write(&file, content).map_err(|e| e.to_string())?;
        actions
    };
    for a in &actions {
        let argv = gh_argv(a, repo, &tag);
        if args.has("dry-run") {
            println!(
                "would run: gh {}",
                argv.iter()
                    .map(|s| format!("{s:?}"))
                    .collect::<Vec<_>>()
                    .join(" ")
            );
        } else {
            gh(&argv.iter().map(|s| s.as_str()).collect::<Vec<_>>())?;
            println!("ran: gh {} {} ...", argv[0], argv[1]);
        }
    }
    let _ = std::fs::remove_dir_all(&sums_dir);
    // FR2: what a published release gained is what was verified, byte for byte.
    if !expect.is_empty() && !args.has("dry-run") {
        let after = read_remote(repo, &tag)?;
        let r = after
            .release(&tag)
            .ok_or_else(|| format!("{} vanished", tag.name()))?;
        for (name, sha) in &expect {
            let Some(asset) = r.assets.iter().find(|a| a.name == *name) else {
                return Err(format!("{name} is not on {} after the upload", tag.name()));
            };
            match &asset.digest {
                Some(d) if *d != format!("sha256:{sha}") => {
                    return Err(format!(
                        "{name} on GitHub is {d}, not the one verified (sha256:{sha})"
                    ));
                }
                Some(_) => {}
                None => println!("note: GitHub reports no digest for {name}"),
            }
        }
        println!(
            "{} gained {} assets, each GitHub's digest the verified one",
            tag.name(),
            expect.len()
        );
    }
    Ok(())
}

/// spec 035 DEC-7: `release llvm --out DIR`: LLVM's own Linux release of rustc's LLVM version,
/// unpacked into DIR, whose `bin` directory is printed (for `$GITHUB_PATH`). A Linux PGO build
/// compiles Lean's C with a clang of that version (`xtask slean --pgo` checks it: Rust's and C's
/// profiles share one format), which GitHub's runners lack.
fn llvm(args: &Args) -> Result<(), String> {
    let out = PathBuf::from(args.value("out").ok_or("release llvm: --out DIR")?);
    let vv = Command::new("rustc")
        .arg("-vV")
        .output()
        .map_err(|e| format!("rustc -vV: {e}"))?;
    let version = llvm_version(&String::from_utf8_lossy(&vv.stdout))
        .ok_or("release llvm: `rustc -vV` names no LLVM version")?;
    let name = llvm_release_name(&version, std::env::consts::OS, std::env::consts::ARCH)?;
    let url = format!(
        "https://github.com/llvm/llvm-project/releases/download/llvmorg-{version}/{name}.tar.xz"
    );
    std::fs::create_dir_all(&out).map_err(|e| format!("{}: {e}", out.display()))?;
    let file = out.join(format!("{name}.tar.xz"));
    let fetched = Command::new("curl")
        .args(["-fsSL", "--retry", "3", "-o"])
        .arg(&file)
        .arg(&url)
        .status()
        .map_err(|e| format!("curl: {e}"))?;
    if !fetched.success() {
        return Err(format!("release llvm: {url}: curl {fetched}"));
    }
    let unpacked = crate::kit::untar(&file, &out);
    let _ = std::fs::remove_file(&file);
    unpacked.map_err(|e| format!("release llvm: {e}"))?;
    let bin = out.join(&name).join("bin");
    if !bin.join("clang").is_file() {
        return Err(format!("release llvm: no clang in {}", bin.display()));
    }
    println!("{}", bin.display());
    Ok(())
}

/// The LLVM version `rustc -vV` names (`LLVM version: 23.1.5`).
fn llvm_version(rustc_vv: &str) -> Option<String> {
    rustc_vv
        .lines()
        .find_map(|l| l.strip_prefix("LLVM version: "))
        .map(|v| v.trim().to_string())
        .filter(|v| !v.is_empty())
}

/// The name of LLVM's release of `version` for `(os, arch)`: e.g. `LLVM-23.1.5-Linux-X64`,
/// `LLVM-23.1.5-Linux-ARM64`, or `LLVM-23.1.5-macOS-ARM64`.
fn llvm_release_name(version: &str, os: &str, arch: &str) -> Result<String, String> {
    let suffix = match (os, arch) {
        ("linux", "x86_64") => "Linux-X64",
        ("linux", "aarch64") => "Linux-ARM64",
        ("macos", "aarch64") => "macOS-ARM64",
        _ => return Err(format!("release llvm: no LLVM release for {os}/{arch}")),
    };
    Ok(format!("LLVM-{version}-{suffix}"))
}

/// The flags of `release`'s subcommands that take a value.
const FLAGS: [&str; 37] = [
    "tag",
    "main",
    "repair",
    "profile",
    "pgo-profile",
    "pgo-profile-url",
    "toolchain",
    "platform",
    "stock",
    "out",
    "jobs",
    "repo",
    "commit",
    "attach",
    "attach-late",
    "platforms",
    "work",
    "hide",
    "version",
    "leans",
    "local",
    "local-platforms",
    "notes",
    "checks",
    "shard",
    "untrained",
    "merge",
    "published",
    "starter-test",
    "minutes",
    "gate",
    "gates",
    "elab-tests",
    "run-with",
    "only",
    "ref",
    "from",
];

/// `release publish` with the arguments `argv` (spec 035 FR26: `release ship` publishes through
/// it).
pub(crate) fn publish_argv(argv: Vec<String>) -> Result<(), String> {
    let args = Args::parse(argv.into_iter(), &FLAGS)?;
    publish(&args)
}

/// The flags without a value that `release sub` takes.
fn switches(sub: &str) -> &'static [&'static str] {
    match sub {
        "verify" => &["keep", "no-hide", "emulated"],
        "publish" => &["draft", "finalize", "dry-run"],
        "cut" => &["no-watch", "dry-run"],
        "ship" => &["dry-run", "hold"],
        "smoke" => &["emulated"],
        "every-platform" => &["rehearse", "apart"],
        _ => &[],
    }
}

/// The subcommand that `raw` names, and its arguments, each flag one that it takes.
fn parsed(raw: Vec<String>) -> Result<(String, Args), String> {
    let sub = raw.first().cloned().unwrap_or_default();
    let args = Args::parse(raw.into_iter().skip(1), &FLAGS)?;
    args.check(&[&FLAGS[..], switches(&sub)].concat())?;
    Ok((sub, args))
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let given: Vec<String> = args.collect();
    let (sub, args) = parsed(given.clone())?;
    match sub.as_str() {
        "build" => build(&args),
        "verify" => verify(&args),
        "user-check" => crate::release_user::run(&args),
        "publish" => publish(&args),
        "ask" => ask(&args),
        "cut" => crate::release_cut::cut(&args),
        "ship" => crate::release_cut::ship(&args),
        "smoke" => smoke_inner(&args),
        "gate" => crate::release_gate::gate(&args),
        "elsewhere" => crate::elsewhere::run(&args),
        "every-platform" => {
            crate::every_platform::run(&args, &[vec!["release".to_string()], given].concat())
        }
        "xtask" => {
            let platform = args.value("platform").and_then(Platform::parse);
            let platform = platform.ok_or("release xtask: --platform P")?;
            let out = Path::new(args.value("out").ok_or("release xtask: --out DIR")?);
            std::fs::create_dir_all(out).map_err(|e| format!("{}: {e}", out.display()))?;
            crate::platform::make_for(platform.informal())?;
            build_xtask(&util::repo_root(), out, platform)?;
            match crate::orders::is_for(platform) {
                true => build_orders(&util::repo_root(), out, platform),
                false => Ok(()),
            }
        }
        "orders" => crate::orders::run(&args),
        "pack-training" => {
            let need = |flag: &str| {
                args.value(flag)
                    .ok_or(format!("release pack-training: --{flag}"))
            };
            let platform = args.value("platform").and_then(Platform::parse);
            let platform = platform.ok_or("release pack-training: --platform P")?;
            let toolchain = args.positional.first();
            let toolchain = toolchain.ok_or("release pack-training: name the toolchain")?;
            let out = Path::new(need("out")?);
            // (its library as an archive has it, one pack, is a tenth of the bytes of 2,600 files once packed; and it's what `lean` reads for
            // whoever uses an archive, so it's what a profile has to count)
            let as_released =
                PathBuf::from(format!("{}-as-released", toolchain.trim_end_matches('/')));
            let summary =
                crate::pack_toolchain::pack_toolchain_into(Path::new(toolchain), &as_released)?;
            println!("release pack-training: {summary}");
            crate::training::pack(
                &as_released,
                Path::new(need("elab-tests")?),
                &out.join(crate::elsewhere::training_name(platform)),
                util::jobs(&args, 256 * slean_oracle::room::MIB),
            )?;
            let _ = std::fs::remove_dir_all(&as_released);
            crate::platform::make_for(platform.informal())?;
            build_xtask(&util::repo_root(), out, platform).map(|_| ())
        }
        "train" => {
            let toolchain = args.positional.first();
            crate::training::train_elsewhere(
                Path::new(toolchain.ok_or("release train: name the toolchain")?),
                args.value("elab-tests").map(Path::new),
                Path::new(args.value("out").ok_or("release train: --out DIR")?),
                args.value("run-with"),
                util::jobs(&args, 256 * slean_oracle::room::MIB),
            )
        }
        "profile" => {
            let raw = args.positional.first();
            let raw = Path::new(raw.ok_or("release profile: name the directory of the counts")?);
            let out = Path::new(args.value("out").ok_or("release profile: --out FILE")?);
            let root = util::repo_root();
            let sources = util::source_key(&root)?;
            crate::training::profile_of(&crate::stdlib::llvm_profdata(&root)?, raw, out, &sources)
        }
        "c-libraries" => {
            crate::kit::compile_c_libraries(&util::repo_root(), args.value("out").map(Path::new))
        }
        "llvm" => llvm(&args),
        "llvm-mingw" => {
            let out = PathBuf::from(args.value("out").ok_or("release llvm-mingw: --out DIR")?);
            let bin = crate::release_src::llvm_mingw_bin(&out)?;
            println!("{}", bin.display());
            Ok(())
        }
        _ => Err(format!(
            "usage:\n{USAGE}{}{}{}",
            crate::release_cut::USAGE,
            crate::release_gate::USAGE,
            crate::release_user::USAGE
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    /// The arguments of each `xtask release` that `text` has a line or a word in code for.
    fn release_commands(text: &str) -> Vec<Vec<String>> {
        let mut all = Vec::new();
        for (at, release) in text.match_indices(" release ") {
            let before = text[..at].rsplit([' ', '\n', '`']).next().unwrap_or("");
            if !before.contains("xtask") {
                continue;
            }
            let rest = &text[at + release.len()..];
            let end = rest.find(['`', '\n', '#', '>']).unwrap_or(rest.len());
            let words = rest[..end].replace('"', "");
            let mut words: Vec<String> = words.split_whitespace().map(String::from).collect();
            // (one that a sentence names without its value)
            if words.last().is_some_and(|w| w.starts_with("--")) {
                words.push("X".into());
            }
            all.push(words);
        }
        all
    }

    /// spec 035 FR42: RELEASE.md and the workflows give each command of `release` flags that it takes. (`every-platform --only`, by
    /// which an archive is made once a Mac's counts are there, was refused, and so was `elsewhere --from`.)
    #[test]
    fn the_commands_that_a_release_goes_by_are_taken() {
        let mut taken = std::collections::BTreeSet::new();
        for file in [
            "RELEASE.md",
            ".github/workflows/release-check.yml",
            ".github/workflows/release-gate.yml",
            ".github/workflows/release.yml",
        ] {
            let text = std::fs::read_to_string(util::repo_root().join(file)).unwrap();
            for words in release_commands(&text) {
                let line = words.join(" ");
                let (sub, _) = parsed(words).unwrap_or_else(|e| panic!("{file}: {line}: {e}"));
                taken.insert(sub);
            }
        }
        for sub in [
            "elsewhere",
            "every-platform",
            "gate",
            "publish",
            "train",
            "verify",
        ] {
            assert!(taken.contains(sub), "no {sub} in {taken:?}");
        }
    }

    /// spec 035 FR4: a library that names a directory of the machine that built it is refused as a program is; what lies elsewhere in
    /// a toolchain, and a link, isn't looked at.
    #[test]
    fn a_library_names_no_directory_of_its_machine() {
        let dir = std::env::temp_dir().join(format!("slean-names-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let needles = ["/w/slean/".to_string()];
        let said = |file: &str| {
            let at = dir.join(file);
            std::fs::create_dir_all(at.parent().unwrap()).unwrap();
            std::fs::write(&at, b"\0/w/slean/target/a.o\0").unwrap();
            let files = [PathBuf::from(file)];
            names_no_directory_of(&dir, &files, None, &needles, &BTreeSet::new())
        };
        let refused = said("lib/lean/libslean_rt_static.a").unwrap_err();
        assert!(refused.contains("/w/slean/target/a.o"), "{refused}");
        assert!(said("bin/lean").is_err());
        assert_eq!(said("share/lean/lean.mk"), Ok(()));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 035 FR42: an archive named without a directory, as the check on GitHub's machines names it, is known by its whole path, and so is
    /// the installer beside it, which that check starts.
    #[test]
    fn an_archive_named_alone_has_its_installer_beside_it() {
        let named = "slean-4.36.0-slean.1.13.0-darwin.tar.zst";
        let args = Args::parse([named.to_string()].into_iter(), &FLAGS).unwrap();
        let archive = named_archive(&args).unwrap();
        assert_eq!(archive, std::env::current_dir().unwrap().join(named));
        let installer = archive.with_file_name(bootstrapper_name(Platform::Darwin));
        assert!(installer.is_absolute(), "{}", installer.display());
    }

    /// spec 035 FR5: an archive's verdict comes from a machine of its platform; an emulator's word is none. What an earlier check said
    /// goes before the next one starts.
    #[test]
    fn a_verdict_is_of_the_last_check_on_the_archive_s_platform() {
        let arm = Platform::LinuxAarch64;
        assert_eq!(checked_where_it_runs(arm, Some(arm)), Ok(()));
        assert!(checked_where_it_runs(arm, Some(Platform::Linux)).is_err());
        assert!(checked_where_it_runs(arm, None).is_err());
        let file = std::env::temp_dir().join(format!("slean-verdict-{}.zst", std::process::id()));
        let verdict = sidecar(&file, ".verified.json");
        std::fs::write(&verdict, "{}").unwrap();
        forget_verdict(&file).unwrap();
        assert!(!verdict.exists());
        forget_verdict(&file).unwrap();
    }

    /// spec 035 FR4: `/root`, which slean's own code names, is no trace of a build that ran as that user; what it has there is one.
    #[test]
    fn the_first_users_home_is_asked_for_by_what_a_build_has_there() {
        let needles = [Path::new("/root"), Path::new("/home/a")].map(needle);
        let named = |held: &[u8]| {
            let found = machine_path(held, &needles, &BTreeSet::new());
            found.map(|(_, path)| path)
        };
        assert_eq!(named(b"\0/root/run/user/tmp\0"), None);
        let of_cargo = "/root/.cargo/registry/src/lib.rs";
        assert_eq!(named(of_cargo.as_bytes()).as_deref(), Some(of_cargo));
        assert_eq!(named(b"/home/a/x").as_deref(), Some("/home/a/x"));
    }

    /// spec 035 FR4: a path into this machine's home that the stock toolchain's binaries also hold
    /// names the machine Lean's release was built on (GitHub's runners share the release workflow's
    /// home: its Linux run of Dec 15 refused bin/lean for Lean's own llvm.cpp); any other path into
    /// it is this machine's. Only the stock toolchain's binaries and libraries are read for them.
    #[test]
    fn paths_the_stock_binaries_hold_name_leans_build_machine() {
        let needles = vec!["/u/runner/".to_string()];
        let lean = b"/u/runner/work/lean4/lean4/src/library/llvm.cpp".to_vec();
        let stock = std::env::temp_dir().join(format!("slean-stock-paths-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&stock);
        std::fs::create_dir_all(stock.join("bin")).unwrap();
        std::fs::create_dir_all(stock.join("lib/lean")).unwrap();
        let mut held = b"\x7fELF\0".to_vec();
        held.extend_from_slice(&lean);
        held.push(0);
        std::fs::write(stock.join("lib/lean/libleancpp.a"), &held).unwrap();
        std::fs::write(stock.join("lib/lean/Init.olean"), b"/u/runner/elsewhere\0").unwrap();
        let paths = stock_paths(Some(&stock), &needles);
        assert_eq!(paths.into_iter().collect::<Vec<_>>(), vec![lean.clone()]);
        let paths = stock_paths(Some(&stock), &needles);
        assert_eq!(machine_path(&held, &needles, &paths), None);
        // Adjacent non-NUL message packed in .rodata after a stock path (aarch64 Linux llvm.cpp):
        let jammed = b"\x7fELF\0/u/runner/work/lean4/lean4/src/library/llvm.cpp'unreachable'\0";
        assert_eq!(machine_path(jammed, &needles, &paths), None);
        // Path characters packed after it, ended by a byte no path holds (x86_64 Linux built on
        // Ubuntu 22.04, Dec 21: `llvm.cppV\xef\xbf\xbd\x01`): still Lean's path.
        let packed = b"\x7fELF\0/u/runner/work/lean4/lean4/src/library/llvm.cppV\xef\xbf\xbd\x01\0";
        assert_eq!(machine_path(packed, &needles, &paths), None);
        // Two literals packed after it, the first of path characters (aarch64 Linux, Dec 27).
        let named = b"\x7fELF\0/u/runner/work/lean4/lean4/src/library/llvm.cpplean::unreachable_reached'unreachable' code was reached\0";
        assert_eq!(machine_path(named, &needles, &paths), None);
        // Positive control: a longer path extending a stock path is still rejected.
        let extended = b"\x7fELF\0/u/runner/work/lean4/lean4/src/library/llvm.cpp/extra\0";
        assert!(machine_path(extended, &needles, &paths).is_some());
        let mut ours = held.clone();
        ours.extend_from_slice(b"/u/runner/work/slean/slean/crates/a.rs\0");
        let (n, s) = machine_path(&ours, &needles, &paths).unwrap();
        assert_eq!(
            (n, s.as_str()),
            ("/u/runner/", "/u/runner/work/slean/slean/crates/a.rs")
        );
        assert!(machine_path(&held, &needles, &BTreeSet::new()).is_some());
        // With no stock toolchain (a release assembled with nothing from stock): Lean's CI path of
        // llvm.cpp, which slean's runtime reproduces, is still Lean's, and a path past it is not.
        let release = leans_release_paths(&needles);
        assert_eq!(machine_path(&held, &needles, &release), None);
        assert_eq!(machine_path(jammed, &needles, &release), None);
        assert_eq!(machine_path(packed, &needles, &release), None);
        assert_eq!(machine_path(named, &needles, &release), None);
        assert!(machine_path(extended, &needles, &release).is_some());
        assert!(machine_path(&ours, &needles, &release).is_some());
        // ir_interpreter.cpp's banner, held whole (the v4.35.0 Linux release of Dec 18 refused
        // bin/lean for Lean's checkout held alone: `.../lean4/lean4'unreachable' code was reached`).
        let banner =
            b"\x7fELF\0/u/runner/work/lean4/lean4/src/library/ir_interpreter.cpp'unreachable'\0";
        assert_eq!(machine_path(banner, &needles, &release), None);
        let checkout = b"\x7fELF\0/u/runner/work/lean4/lean4'unreachable' code was reached\0";
        assert!(machine_path(checkout, &needles, &release).is_some());
        let _ = std::fs::remove_dir_all(&stock);
    }

    /// spec 035 FR1, FR7, DEC-7: the release workflow's PGO jobs fetch LLVM's own release of
    /// rustc's LLVM version for Linux X64, Linux ARM64, and macOS ARM64.
    #[test]
    fn rustcs_llvm_names_its_linux_release() {
        let vv = "rustc 1.100.1 (0123abcd 2026-12-01)\nbinary: rustc\nhost: x86_64-unknown-linux-gnu\nrelease: 1.100.1\nLLVM version: 23.1.5\n";
        assert_eq!(llvm_version(vv).as_deref(), Some("23.1.5"));
        assert_eq!(llvm_version("rustc 1.100.1\n"), None);
        assert_eq!(
            llvm_release_name("23.1.5", "linux", "x86_64").unwrap(),
            "LLVM-23.1.5-Linux-X64"
        );
        assert_eq!(
            llvm_release_name("23.1.5", "linux", "aarch64").unwrap(),
            "LLVM-23.1.5-Linux-ARM64"
        );
        assert_eq!(
            llvm_release_name("23.1.5", "macos", "aarch64").unwrap(),
            "LLVM-23.1.5-macOS-ARM64"
        );
        assert!(llvm_release_name("23.1.5", "macos", "x86_64").is_err());
        assert!(llvm_release_name("23.1.5", "linux", "riscv64").is_err());
    }

    /// spec 035 FR28: a Linux archive needs no glibc newer than Ubuntu 22.04's (2.35): the newest
    /// `GLIBC_` version an ELF file needs is read from its version needs, and a tree holding a file
    /// that needs a newer one is refused (this test's own binary: refused exactly when it needs one).
    #[test]
    fn a_linux_archive_needs_no_glibc_newer_than_ubuntu_22_04_s() {
        assert_eq!(glibc_version("2.2.5"), Some([2, 2, 5]));
        assert_eq!(glibc_version("2.34"), Some([2, 34, 0]));
        assert_eq!(glibc_version("PRIVATE"), None);
        assert!([2, 39, 0] > GLIBC_PORTABLE && [2, 2, 5] < GLIBC_PORTABLE);
        assert_eq!(glibc_needed(b"not an ELF file").unwrap(), None);
        #[cfg(target_os = "linux")]
        {
            let exe = std::env::current_exe().unwrap();
            let needs = glibc_needed(&std::fs::read(&exe).unwrap())
                .unwrap()
                .expect("a program linked with glibc needs some GLIBC_ version");
            assert!(needs >= [2, 2, 5]);
            let dir = std::env::temp_dir().join(format!("slean-glibc-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(dir.join("bin")).unwrap();
            std::fs::copy(&exe, dir.join("bin/lean")).unwrap();
            std::fs::write(dir.join("bin/README"), "not an ELF file").unwrap();
            let checked = glibc_is_portable(&dir);
            assert_eq!(checked.is_err(), needs > GLIBC_PORTABLE, "{checked:?}");
            if let Err(e) = checked {
                assert!(e.contains("bin/lean needs GLIBC_"), "{e}");
            }
            let _ = std::fs::remove_dir_all(&dir);
        }
    }

    /// spec 035 FR29: what's released is optimized with a profile of its own sources, or says that it has none.
    #[test]
    fn a_release_is_trained_on_its_own_sources() {
        let stamp = |on: serde_json::Value| serde_json::json!({"source": "aa", "trained_on": on});
        let own = stamp("aa".into());
        assert_eq!(trained_as_released("pgo", &own), Ok(()));
        assert_eq!(trained_as_released("release", &stamp(().into())), Ok(()));
        // of other sources, of ones that it doesn't name, none, and a toolchain from before stamps said so
        let old = serde_json::json!({"source": "aa"});
        for other in [stamp("bb".into()), stamp("".into()), stamp(().into()), old] {
            assert!(trained_as_released("pgo", &other).is_err(), "{other}");
        }
        assert!(trained_as_released("release", &own).is_err());
    }

    /// spec 035 FR29: a release build with a merged PGO profile at hand builds its binaries with it
    /// alone (`xtask slean --pgo-use FILE`), skipping the instrumented build and its training;
    /// without one, the whole PGO build (pruned on CI), and `--lto` for `--profile release`, which
    /// refuses a profile.
    #[test]
    fn a_release_build_takes_a_pgo_profile_for_its_second_pass() {
        let os = |v: &[&str]| -> Vec<std::ffi::OsString> { v.iter().map(|s| s.into()).collect() };
        let p = Path::new("/inputs/slean.profdata");
        assert_eq!(
            slean_build_args("pgo", Some(p), true),
            os(&["slean", "--pgo-use", "/inputs/slean.profdata"])
        );
        assert_eq!(
            slean_build_args("pgo", None, true),
            os(&["slean", "--pgo", "--prune-pgo-gen"])
        );
        assert_eq!(
            slean_build_args("pgo", None, false),
            os(&["slean", "--pgo"])
        );
        assert_eq!(
            slean_build_args("release", None, true),
            os(&["slean", "--lto"])
        );
        assert!(pgo_profile_arg("pgo", None).unwrap().is_none());
        assert!(
            pgo_profile_arg("release", Some("/x"))
                .unwrap_err()
                .contains("needs --profile pgo")
        );
        assert!(
            pgo_profile_arg("pgo", Some("/no/such/profile"))
                .unwrap_err()
                .contains("no such file")
        );
        let f = std::env::temp_dir().join(format!("slean-pgo-{}.profdata", std::process::id()));
        std::fs::write(&f, b"profile").unwrap();
        assert_eq!(
            pgo_profile_arg("pgo", f.to_str()).unwrap().as_deref(),
            Some(f.as_path())
        );
        let _ = std::fs::remove_file(&f);
        assert!(is_profdata(&[
            0xff, b'l', b'p', b'r', b'o', b'f', b'i', 0x81, 0, 0
        ]));
        assert!(!is_profdata(b"<!DOCTYPE html>"));
        assert!(!is_profdata(b""));
        assert_eq!(
            profile_url_for("https://h/p/{platform}.profdata", Platform::DarwinAarch64),
            "https://h/p/darwin_aarch64.profdata"
        );
        assert_eq!(
            profile_url_for("https://h/p/linux.profdata", Platform::LinuxAarch64),
            "https://h/p/linux.profdata"
        );
    }

    /// spec 035 FR4: the C and C++ build scripts compile get the same prefix maps as Rust's
    /// `--remap-path-prefix`, so that `__FILE__` names no build machine's directory (a 1.4.0
    /// candidate's bin/lean named `$CARGO_HOME`'s cxx-1.0.206/src/cxx.cc).
    #[test]
    fn c_sources_are_remapped_as_rust_ones_are() {
        let maps = [
            (PathBuf::from("/b/u/.cargo"), "/cargo".to_string()),
            (PathBuf::from("/b/u/slean"), "/slean".to_string()),
        ];
        assert_eq!(
            c_prefix_maps(&maps),
            " -ffile-prefix-map=/b/u/.cargo=/cargo -ffile-prefix-map=/b/u/slean=/slean"
        );
        assert_eq!(c_prefix_maps(&[]), "");
    }

    /// spec 035 FR4: code of Rust's own library that a program makes for itself names no directory of this machine either, where that
    /// library's sources are (the component `rust-src`), and the name that it has is the one that it has without them.
    #[test]
    fn rusts_own_library_has_the_name_that_it_has_everywhere() {
        let maps = super::path_maps(Path::new("/w/slean"));
        let sysroot = Command::new("rustc").args(["--print", "sysroot"]).output();
        let sysroot = String::from_utf8(sysroot.unwrap().stdout).unwrap();
        let sources = Path::new(sysroot.trim()).join("lib/rustlib/src/rust");
        let its = maps.iter().find(|(from, _)| *from == sources);
        assert_eq!(its.is_some(), sources.is_dir());
        let commit = its.map_or("", |(_, to)| to.strip_prefix("/rustc/").unwrap());
        assert!(its.is_none() || commit.len() == 40, "{commit}");
        // (the last map that fits is rustc's: a tree below cargo's directory or Rust's is still the tree)
        assert_eq!(maps.last().unwrap().1, "/slean");
    }

    /// spec 035 FR4, DEC-7: a binary the archive carries verbatim from the stock toolchain may name
    /// the machine Lean's release was built on (GitHub's macOS runners, /Users/runner, as is the
    /// release workflow's own home): only a file that differs from stock's is checked.
    #[test]
    fn stock_files_may_name_the_machine_lean_was_built_on() {
        let d = std::env::temp_dir().join(format!("slean-stock-same-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(d.join("bin")).unwrap();
        let stock_bytes =
            b"\0/Users/runner/work/lean4/lean4/build/stage2/include/lean/lean.h\0".to_vec();
        std::fs::write(d.join("bin/beam-daemon"), &stock_bytes).unwrap();
        let rel = Path::new("bin/beam-daemon");
        assert!(same_as_stock(Some(&d), rel, &stock_bytes));
        let mut changed = stock_bytes.clone();
        changed.push(b'!');
        assert!(!same_as_stock(Some(&d), rel, &changed));
        assert!(!same_as_stock(
            Some(&d),
            Path::new("bin/lean"),
            &stock_bytes
        ));
        assert!(!same_as_stock(None, rel, &stock_bytes));
        let _ = std::fs::remove_dir_all(&d);
    }

    fn tag1() -> Tag {
        Tag::parse("v4.37.0-slean.1.0.0").unwrap()
    }

    /// spec 035 FR5: on macOS the smoke checks run under a profile that denies every hidden directory,
    /// the verify directory inside one excepted (Seatbelt: the last matching rule wins), its parents
    /// statable only (a toolchain resolving its own path stats each), quoting paths.
    #[test]
    fn seatbelt_profile_hides_all_but_the_verify_directory() {
        let hide = [PathBuf::from("/Users/u"), PathBuf::from("/opt/a \"b\"")];
        let p = seatbelt_profile(&hide, Path::new("/Users/u/work/w/tmp/v"));
        assert_eq!(
            p,
            "(version 1)\n(allow default)\n\
             (deny file-read* file-write* (subpath \"/Users/u\"))\n\
             (deny file-read* file-write* (subpath \"/opt/a \\\"b\\\"\"))\n\
             (allow file-read* file-write* (subpath \"/Users/u/work/w/tmp/v\"))\n\
             (allow file-read-metadata (literal \"/Users/u/work/w/tmp\"))\n\
             (allow file-read-metadata (literal \"/Users/u/work/w\"))\n\
             (allow file-read-metadata (literal \"/Users/u/work\"))\n\
             (allow file-read-metadata (literal \"/Users/u\"))\n\
             (allow file-read-metadata (literal \"/Users\"))\n"
        );
    }

    /// spec 017 FR53: only a toolchain whose Lean core is a package pack has import bars; a gate
    /// build without one decodes the core's .olean files on every import, warm or not.
    #[test]
    fn only_a_core_pack_is_barred() {
        let tc = std::env::temp_dir().join(format!("slean-bars-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tc);
        std::fs::create_dir_all(tc.join("lib/lean")).unwrap();
        assert!(
            import_bars(&tc, Some(Platform::Linux))
                .iter()
                .all(Option::is_none)
        );
        std::fs::write(tc.join("lib/lean").join(slean_pack::install::CORE), b"").unwrap();
        let [cold, by_itself] = import_bars(&tc, Some(Platform::Linux));
        assert_eq!(cold.map(|b| b.user_s), Some(COLD_IMPORT_BAR.user_s));
        // Intel macOS runners take twice the user time (56-74 s for a fill, Dec 16): their own
        // cold and by-itself bars.
        let [intel, intel_by_itself] = import_bars(&tc, Some(Platform::Darwin));
        assert_eq!(intel.map(|b| b.user_s), Some(100.0));
        assert_eq!(intel_by_itself.map(|b| b.user_s), Some(32.0));
        let [arm, arm_by_itself] = import_bars(&tc, Some(Platform::DarwinAarch64));
        assert_eq!(arm.map(|b| b.user_s), Some(COLD_IMPORT_BAR.user_s));
        assert_eq!(
            arm_by_itself.map(|b| b.user_s),
            Some(BY_ITSELF_IMPORT_BAR.user_s)
        );
        assert_eq!(
            by_itself.map(|b| b.user_s),
            Some(BY_ITSELF_IMPORT_BAR.user_s)
        );
        let _ = std::fs::remove_dir_all(&tc);
    }

    /// spec 035 FR2, spec 036 FR6: a release's commit is on origin/main, or on its Lean version's
    /// branch (`v4.34.1-slean.1.6.0` from `lean-4.34.1`, Dec 18), main's own version's too (1.11.0
    /// is 1.10.0 with a few repairs, and main had gone on; Dec 23), or on the release's own.
    #[test]
    fn a_release_s_commit_is_on_main_or_its_lean_s_branch() {
        let homes = |t: &str| release_homes(&Tag::parse(t).unwrap());
        assert_eq!(
            homes("v4.36.0-slean.1.29.0"),
            [
                "origin/main",
                "origin/lean-4.36.0",
                "origin/lean-4.36.0-slean.1.29"
            ]
        );
        assert_eq!(
            homes("v4.34.1-slean.1.6.0"),
            [
                "origin/main",
                "origin/lean-4.34.1",
                "origin/lean-4.34.1-slean.1.6"
            ]
        );
        assert_eq!(
            homes("v4.37.0-rc2-slean.1.6.0"),
            [
                "origin/main",
                "origin/lean-4.37.0",
                "origin/lean-4.37.0-slean.1.6"
            ]
        );
    }

    /// spec 035 FR2 (DEC-1): tags are `v<lean version>-slean.<major>.<minor>.<patch>`, three
    /// non-negative integers without leading zeros; the single-integer `slean.<N>` is refused.
    /// spec 017 DEC-7: a smoke step over its bar of user time or peak memory fails the release; one
    /// under both is reported with its measurements.
    #[test]
    fn smoke_steps_over_their_bar_fail_the_release() {
        let bar = Bar {
            user_s: 1.0,
            rss_mib: 2048,
        };
        let m = "a test CPU, 4 threads";
        let ok = under_bar("lean X.lean", 2.5, 0.2, 985, bar, m).unwrap();
        assert!(ok.contains("0.2 s user, 985 MiB peak"), "{ok}");
        assert!(
            ok.contains("on a test CPU, 4 threads"),
            "the machine is named: {ok}"
        );
        let slow = under_bar("lean X.lean", 9.0, 1.5, 985, bar, m).unwrap_err();
        assert!(
            slow.contains("1.5 s user") && slow.contains("over its bar") && slow.contains(m),
            "{slow}"
        );
        let big = under_bar("lean X.lean", 2.5, 0.2, 4096, bar, m).unwrap_err();
        assert!(
            big.contains("4096 MiB") && big.contains("over its bar"),
            "{big}"
        );
        assert!(COLD_IMPORT_BAR.user_s > BY_ITSELF_IMPORT_BAR.user_s);
    }

    /// spec 035 FR8, spec 017 DEC-7: `release verify` runs `import Lean` of the core pack twice on
    /// every platform, Windows included (the cold bar, then the by-itself bar: the import's whole
    /// cost), with the same cache of their own. No run expects an import image's event (a core pack
    /// has no image: v4.36.0-slean.1.6.0's first dry run waited for one, Dec 18).
    #[test]
    fn every_platform_bars_its_imports_of_the_core_pack() {
        let bars = [Some(COLD_IMPORT_BAR), Some(BY_ITSELF_IMPORT_BAR)];
        let env = [("HOME", "h"), ("LOCALAPPDATA", "h")];
        for unix in [true, false] {
            let runs = import_runs(
                unix,
                PathBuf::from("lean"),
                "lean",
                Path::new("elab"),
                &env,
                bars,
            );
            let got: Vec<(Vec<String>, Option<f64>)> = runs
                .iter()
                .map(|r| (r.4.clone(), r.6.map(|b| b.user_s)))
                .collect();
            assert_eq!(
                got,
                [(vec![], Some(70.0)), (vec![], Some(16.0))],
                "unix: {unix}"
            );
            assert!(runs.iter().all(|r| r.5 == env));
            // Only Unix limits the first run's open files, through a shell.
            assert_eq!(runs[0].1 == Path::new("/bin/sh"), unix);
        }
    }

    /// spec 035 FR5: a smoke failure is followed by the steps that passed before it, with their
    /// measured numbers (Windows, Dec 17: its image save failed and its cold fill's user time and
    /// memory were nowhere in the log); a failure of the first step is reported alone.
    #[test]
    fn a_failing_smoke_step_shows_the_steps_that_passed_before_it() {
        let passed = vec![
            "ok: lean --version (0.3 s)".to_string(),
            "ok: lean ImportLean.lean (a cold cache) (30.0 s; 41.2 s user, 1800 MiB peak, ...)"
                .to_string(),
        ];
        let e = with_passed(&passed, "smoke `save`: missing [\"save \"]".into());
        assert!(e.starts_with("smoke `save`: missing"), "{e}");
        assert!(
            e.ends_with(&format!("before it:\n{}", passed.join("\n"))),
            "{e}"
        );
        assert_eq!(with_passed(&[], "first".into()), "first");
    }

    /// spec 035 FR9, spec 017 DEC-7: before the bootstrapper fills a region cache of its own, verify
    /// frees the smoke's (each of its HOMEs' about 2 GB) and the unpacked toolchain, and keeps the
    /// rest of its work directory (the Windows dry run of Dec 17 filled its runner's disk holding
    /// all three caches at once).
    #[test]
    fn verify_frees_the_smokes_caches_before_the_bootstrapper_fills_its_own() {
        let work = std::env::temp_dir().join(format!("slean-free-smoke-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&work);
        let dest = work.join("toolchain");
        for f in [
            "home/.cache/slean/regions/a",
            "home-256/.cache/slean/regions/b",
            "toolchain/lib/lean/core.slean",
            "release-assets/SHA256SUMS",
        ] {
            let p = work.join(f);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(&p, f).unwrap();
        }
        free_smoke(&work, &dest);
        assert!(!work.join("home").exists() && !work.join("home-256").exists());
        assert!(!dest.exists());
        assert!(work.join("release-assets/SHA256SUMS").is_file());
        let _ = std::fs::remove_dir_all(&work);
    }

    /// spec 035 FR5: the cross-platform release smoke (`SMOKE_RUNTIME_LEAN` + `SMOKE_PROJ_LIB`)
    /// exercises `#eval` Cranelift JIT past default `jit-threshold = 1536` (`Smoke.jitLoop 4000 0`
    /// = 11997) and concurrent `IO.asTask` + `Task.spawn` + `Task.get` (`48028`, `12004`).
    #[test]
    fn smoke_runtime_exercises_jit_and_multithreaded_tasks() {
        let jit_loop = |n: u64, mut acc: u64| -> u64 {
            for k in (1..=n).rev() {
                acc += k % 7;
            }
            acc
        };
        assert_eq!(jit_loop(4000, 0), 11997);
        let dedicated: u64 = (0..8).map(|i| jit_loop(2000, i)).sum();
        let pooled: u64 = (0..8).map(|i| jit_loop(500, i)).sum();
        assert_eq!(dedicated, 48028);
        assert_eq!(pooled, 12004);
        assert!(SMOKE_PROJ_LIB.contains("@[noinline] def Smoke.jitLoop"));
        assert!(SMOKE_RUNTIME_LEAN.contains("Smoke.jitLoop 4000 0"));
        assert!(SMOKE_RUNTIME_LEAN.contains("IO.asTask"));
        assert!(SMOKE_RUNTIME_LEAN.contains("Task.spawn"));
        assert!(SMOKE_RUNTIME_LEAN.contains("t.get"));
    }

    /// spec 035 FR4: a stock toolchain whose lib/lean holds one of slean's Lean-core files (a core
    /// pack, a store, a first run's marker or lock) is refused, since staging it would ship them as the release's
    /// own (perf-sat, Dec 13).
    #[test]
    fn stock_toolchains_hold_no_slean_core_files() {
        let Some(sysroot) = slean_test_env::stock_lean() else {
            return;
        };
        let dir = std::env::temp_dir().join(format!("slean-stock-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("bin")).unwrap();
        std::fs::create_dir_all(dir.join("lib/lean")).unwrap();
        crate::util::symlink_any(&sysroot.join("bin/lean"), &dir.join("bin/lean")).unwrap();
        check_stock(&dir, LEAN_VERSION).unwrap();
        for f in [slean_pack::install::CORE, ".store.slean"] {
            std::fs::write(dir.join("lib/lean").join(f), b"").unwrap();
            let e = check_stock(&dir, LEAN_VERSION).unwrap_err();
            assert!(e.contains(f), "{e}");
            std::fs::remove_file(dir.join("lib/lean").join(f)).unwrap();
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn tags_follow_the_release_scheme() {
        let t = tag1();
        // spec 036 FR6: any Lean release slean builds on, a release candidate included.
        for (s, lean) in [
            ("v4.35.0-slean.1.0.0", "4.35.0"),
            ("v4.37.0-rc2-slean.1.0.0", "4.37.0-rc2"),
        ] {
            let t = Tag::parse(s).unwrap();
            assert_eq!((t.lean.as_str(), t.name()), (lean, s.to_string()));
            assert_eq!(
                t.archive(Platform::Linux),
                format!("slean-{lean}-slean.1.0.0-linux.tar.zst")
            );
            assert_eq!(
                parse_archive_name(&t.archive(Platform::Linux)),
                Some((t, Platform::Linux))
            );
        }
        assert_eq!(
            (t.lean.as_str(), t.version, t.name()),
            ("4.37.0", [1, 0, 0], "v4.37.0-slean.1.0.0".to_string())
        );
        let t = Tag::parse("v4.37.0-slean.0.12.3").unwrap();
        assert_eq!(
            (t.version, t.slean_version()),
            ([0, 12, 3], "0.12.3".to_string())
        );
        for bad in [
            "v4.37.0-slean.1",
            "v4.37.0-slean.12",
            "v4.37.0-slean.1.0",
            "v4.37.0-slean.1.0.0.0",
            "v4.37.0-slean.01.0.0",
            "v4.37.0-slean.1.a.0",
            "v4.37.0-slean.1..0",
            "v4.37.0-slean.1.0.0-rc1",
            "4.37.0-slean.1.0.0",
            "v4.37.0",
            "v4.37-slean.1.0.0",
            "v4.37.0-slean.",
            "v4.37.0-rc-slean.1.0.0",
            "v4.37.0-rc01-slean.1.0.0",
            "v4.37.0-beta1-slean.1.0.0",
            "v04.37.0-slean.1.0.0",
        ] {
            assert!(Tag::parse(bad).is_err(), "{bad}");
        }
    }

    /// spec 035 FR3: archive names carry elan's `<informal target>.`, elan picks each platform's
    /// archive and nothing else, and a checksum file named after its archive is refused.
    #[test]
    fn archive_names_match_elans_asset_matcher() {
        let t = tag1();
        assert_eq!(
            t.archive(Platform::Linux),
            "slean-4.37.0-slean.1.0.0-linux.tar.zst"
        );
        assert_eq!(
            t.archive(Platform::DarwinAarch64),
            "slean-4.37.0-slean.1.0.0-darwin_aarch64.tar.zst"
        );
        let assets = vec![
            SUMS.to_string(),
            t.archive(Platform::DarwinAarch64),
            t.archive(Platform::Linux),
            t.archive(Platform::LinuxAarch64),
        ];
        for p in [
            Platform::Linux,
            Platform::LinuxAarch64,
            Platform::DarwinAarch64,
        ] {
            assert_eq!(elan_pick(&assets, p), Some(t.archive(p).as_str()));
        }
        assert_eq!(elan_pick(&assets, Platform::Darwin), None);
        check_asset_names(&t, &assets).unwrap();
        let side = format!("{}.sha256", t.archive(Platform::Linux));
        let both = vec![side.clone(), t.archive(Platform::Linux)];
        assert_eq!(elan_pick(&both, Platform::Linux), Some(side.as_str()));
        assert!(check_asset_names(&t, &both).is_err());
        for p in Platform::ALL {
            assert_eq!(parse_archive_name(&t.archive(p)), Some((t.clone(), p)));
        }
        assert_eq!(parse_archive_name("lean-4.37.0-linux.tar.zst"), None);
        assert_eq!(
            parse_archive_name("slean-4.37.0-slean.1.0.0-linux.tar.gz"),
            None
        );
    }

    /// spec 035 FR3, FR9: all five release platforms (linux, linux_aarch64, darwin,
    /// darwin_aarch64, windows) parse, match elan's asset picker without colliding with any
    /// bootstrapper name, and pass `check_asset_names` together.
    #[test]
    fn all_five_platforms_parse_and_match_elan() {
        let t = tag1();
        let mut assets = vec![SUMS.to_string()];
        for p in Platform::ALL {
            assert_eq!(Platform::parse(p.informal()), Some(p));
            let boot = bootstrapper_name(p);
            assert_eq!(parse_bootstrapper_name(&boot), Some(p));
            assets.push(t.archive(p));
            assets.push(boot);
        }
        check_asset_names(&t, &assets).unwrap();
        for p in Platform::ALL {
            assert_eq!(elan_pick(&assets, p), Some(t.archive(p).as_str()));
        }
    }

    /// spec 035 FR1, FR7, FR11, FR28, DEC-7: the unified release workflow routes all five platforms
    /// (linux on ubuntu-22.04 PGO, linux_aarch64 on ubuntu-22.04-arm PGO, darwin_aarch64 on
    /// macos-15 PGO, Intel darwin on macos-15-intel thin LTO, and windows on windows-latest thin
    /// LTO with x86_64-pc-windows-gnullvm), exports macOS `SDKROOT`, keeps its default opt-in to
    /// `["linux", "darwin_aarch64"]`, removes the duplicate `release-windows.yml`, and stays
    /// read-only.
    #[test]
    fn release_workflow_routes_all_five_platforms() {
        let yml = include_str!("../../.github/workflows/release.yml");
        assert!(yml.contains(
            "default: '[\"linux\", \"linux_aarch64\", \"darwin_aarch64\", \"windows\"]'"
        ));
        assert!(yml.contains("'ubuntu-22.04-arm'"));
        assert!(yml.contains("'ubuntu-22.04'"));
        // spec 035 FR28: the Cargo cache is the runner image's: an ubuntu-24.04 cache's C/C++
        // objects need a newer glibc than ubuntu-22.04's (`__isoc23_fscanf`, Dec 20).
        let key = yml
            .lines()
            .find(|l| l.trim_start().starts_with("shared-key:"))
            .expect("a Cargo cache key");
        assert!(
            key.contains("'ubuntu-22.04'") && key.contains("'ubuntu-22.04-arm'"),
            "{key}"
        );
        // FR28: never a newer Ubuntu's glibc (a runner label of 24.04 is gone).
        assert!(!yml.contains("'ubuntu-24.04"));
        assert!(yml.contains("macos-15-intel"));
        assert!(yml.contains("macos-15"));
        assert!(yml.contains("windows-latest"));
        assert!(yml.contains("x86_64-pc-windows-gnullvm"));
        assert!(yml.contains("matrix.platform == 'linux_aarch64'"));
        assert!(yml.contains("matrix.platform == 'darwin'"));
        assert!(yml.contains("matrix.platform == 'windows'"));
        assert!(yml.contains(
            "PROFILE: ${{ (matrix.platform == 'darwin' || matrix.platform == 'windows') && 'release' || 'pgo' }}"
        ));
        assert!(yml.contains("SDKROOT=$(xcrun --show-sdk-path)"));
        assert!(yml.contains("if: runner.os != 'Windows' && env.PROFILE == 'pgo'"));
        assert!(yml.contains(
            "rm -rf target/lean4 && git clone --depth 1 --branch \"v$LEAN\" https://github.com/leanprover/lean4 target/lean4"
        ));
        assert!(yml.contains("mountpoint -q /mnt"));
        assert!(yml.contains("target/slean-release/slean-install-*"));
        assert!(yml.contains("Swatinem/rust-cache@v2"));
        assert!(yml.contains("workspaces: \". -> target\""));
        assert!(yml.contains("cache-all-crates: false"));
        assert!(!yml.contains("-> target/pgo"));
        // spec 002 FR28: every version builds from its release, with no Lean build (nor its cache);
        // PGO training files come from Lean's sources at the version's tag in `target/lean4`.
        assert!(!yml.contains("lean-build"));
        assert!(!yml.contains("lean-deps"));
        assert!(!yml.contains("actions/cache@v4"));
        assert!(!yml.contains("restore-keys:"));
        assert!(yml.contains("contents: read"));
        assert!(
            !crate::util::repo_root()
                .join(".github/workflows/release-windows.yml")
                .exists(),
            "Windows release workflow is folded into .github/workflows/release.yml"
        );
    }

    /// spec 035 FR1, FR11 (spec 004 FR35): linux x86_64's release build stays near its runner's
    /// 16 GB: without rustc's parallel front end (RUSTFLAGS keeps only `-Zallow-features=`) and
    /// with two jobs, since slean-lean's compile with them peaked over it and the swapping lost the
    /// runner (Dec 17, twice); the other platforms keep three jobs and the repository's flags.
    #[test]
    fn release_workflow_builds_linux_within_its_runner_memory() {
        let yml = include_str!("../../.github/workflows/release.yml");
        let step = yml
            .split("      - if: matrix.platform == 'linux'\n")
            .nth(1)
            .expect("linux's build step")
            .lines()
            .take(3)
            .collect::<Vec<_>>()
            .join("\n");
        assert!(step.contains("RUSTFLAGS: \"-Zallow-features=\""), "{step}");
        assert!(
            step.contains("release build") && step.contains("--jobs 2"),
            "{step}"
        );
        assert!(yml.contains(
            "      - if: runner.os != 'Windows' && matrix.platform != 'linux'\n        run: cargo xtask release build --tag \"$TAG\" --profile \"$PROFILE\" --jobs 3 "
        ));
    }

    /// spec 035 FR42: each platform's archive that was made elsewhere is checked on a machine of its own, and Apple Silicon's
    /// training runs on a Mac; the one job whose token may write runs no program of ours.
    #[test]
    fn other_platforms_are_checked_where_they_run() {
        let yml = include_str!("../../.github/workflows/release-check.yml");
        let jobs: Vec<&str> = yml.split_once("\njobs:").unwrap().1.split("\n  ").collect();
        let job = |name: &str| {
            let from = jobs.iter().position(|l| *l == format!("{name}:")).unwrap();
            let its = jobs[from + 1..].iter().take_while(|l| l.starts_with("  "));
            its.map(|l| format!("{l}\n")).collect::<String>()
        };
        assert!(yml.contains("\npermissions: {}\n"));
        let writes = |name: &str| job(name).contains("contents: write");
        assert_eq!(
            ["c-libraries", "files", "train", "verify"].map(writes),
            [false, true, false, false]
        );
        let files = job("files");
        let runs: Vec<&str> = files.split("run: ").skip(1).collect();
        assert_eq!(runs.len(), 2, "{files}");
        assert!(runs.iter().all(|r| r.starts_with("gh release download ")));
        assert!(!files.contains("checkout"));
        let verify = job("verify");
        for (platform, machine) in [
            (Platform::LinuxAarch64, "'ubuntu-22.04-arm'"),
            (Platform::DarwinAarch64, "'macos-15'"),
            (Platform::Darwin, "'macos-15-intel'"),
        ] {
            let its = format!("matrix.platform == '{}' && {machine}", platform.informal());
            assert!(verify.contains(&its), "{its}");
        }
        assert!(verify.contains("|| 'windows-latest' }}"));
        for by in [
            "./xtask-\"$PLATFORM\" release verify ",
            ".\\xtask-windows.exe release verify ",
        ] {
            assert!(verify.contains(by), "{by}");
        }
        assert!(verify.contains("release, user-check,") && !verify.contains("cargo"));
        let train = job("train");
        assert!(
            train.contains("runs-on: macos-15\n") && !train.contains("cargo"),
            "{train}"
        );
        assert!(job("c-libraries").contains("cargo xtask release c-libraries --out out"));
    }

    /// spec 035 FR3: paths and symlinks judged the way elan 4.5.0 judges them.
    #[test]
    fn paths_unpack_like_elan() {
        assert_eq!(
            strip_first_dir(Path::new("s/bin/lean")).unwrap(),
            PathBuf::from("bin/lean")
        );
        assert_eq!(strip_first_dir(Path::new("s")).unwrap(), PathBuf::new());
        for bad in ["s/../etc", "s/lib/../../x", "s/bin/lean.", "s/bin/lean "] {
            assert!(strip_first_dir(Path::new(bad)).is_err(), "{bad}");
        }
        for ok in ["libz.so.1.2.11", "sub/lib.so", "./lib.so"] {
            assert!(symlink_is_contained(Path::new(ok)), "{ok}");
        }
        for bad in [
            "../lib/libz.so",
            "/home/u/.elan/toolchains/x/lib",
            "sub/../../x",
            "..",
        ] {
            assert!(!symlink_is_contained(Path::new(bad)), "{bad}");
        }
    }

    fn scratch(name: &str) -> PathBuf {
        let d =
            std::env::temp_dir().join(format!("slean-release-test-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    fn crafted(f: impl FnOnce(&mut tar::Builder<Vec<u8>>)) -> Vec<u8> {
        let mut b = tar::Builder::new(Vec::new());
        b.append_data(
            &mut header(tar::EntryType::Directory, 0o755, 0, 0),
            "s",
            std::io::empty(),
        )
        .unwrap();
        f(&mut b);
        b.into_inner().unwrap()
    }

    /// spec 035 FR3: an archive `write_tar` writes has one top-level directory, files as files and
    /// a contained symlink as a symlink, and unpacks like elan; a link out is not written, and
    /// hard links, a second top-level directory, escaping symlinks and refused names don't unpack.
    #[cfg(unix)]
    #[test]
    fn archives_have_one_top_directory_and_no_links_out() {
        let d = scratch("tar");
        let stage = d.join("stage");
        std::fs::create_dir_all(stage.join("bin")).unwrap();
        std::fs::create_dir_all(stage.join("lib")).unwrap();
        std::fs::write(stage.join("bin/tool"), "#!tool").unwrap();
        std::fs::set_permissions(
            stage.join("bin/tool"),
            std::fs::Permissions::from_mode(0o755),
        )
        .unwrap();
        std::fs::write(stage.join("lib/libz.so.1.2.11"), "z").unwrap();
        std::os::unix::fs::symlink("libz.so.1.2.11", stage.join("lib/libz.so")).unwrap();
        let bytes = write_tar(Vec::new(), &stage, "s", 0).unwrap();
        let dest = d.join("dest");
        std::fs::create_dir(&dest).unwrap();
        let u = unpack_like_elan(&bytes[..], &dest, "s").unwrap();
        assert_eq!((u.files, u.symlinks, u.dirs), (2, 1, 3));
        assert_eq!(
            std::fs::read_to_string(dest.join("bin/tool")).unwrap(),
            "#!tool"
        );
        assert_eq!(
            std::fs::metadata(dest.join("bin/tool"))
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o755
        );
        assert_eq!(
            std::fs::read_link(dest.join("lib/libz.so")).unwrap(),
            PathBuf::from("libz.so.1.2.11")
        );
        assert!(unpack_like_elan(&bytes[..], &d.join("other"), "t").is_err());
        std::os::unix::fs::symlink("../../outside", stage.join("lib/out")).unwrap();
        assert!(write_tar(Vec::new(), &stage, "s", 0).is_err());
        let file = |b: &mut tar::Builder<Vec<u8>>, p: &str| {
            b.append_data(
                &mut header(tar::EntryType::Regular, 0o644, 1, 0),
                p,
                &b"x"[..],
            )
            .unwrap()
        };
        let bad: Vec<(&str, Vec<u8>)> = vec![
            (
                "hard link",
                crafted(|b| {
                    file(b, "s/a");
                    b.append_link(&mut header(tar::EntryType::Link, 0o644, 0, 0), "s/b", "s/a")
                        .unwrap();
                }),
            ),
            ("second top directory", crafted(|b| file(b, "t/a"))),
            (
                "escaping symlink",
                crafted(|b| {
                    b.append_link(
                        &mut header(tar::EntryType::Symlink, 0o777, 0, 0),
                        "s/l",
                        "../../x",
                    )
                    .unwrap()
                }),
            ),
            ("refused name", crafted(|b| file(b, "s/a."))),
        ];
        for (what, bytes) in bad {
            let dest = scratch(&format!("bad-{}", what.replace(' ', "-")));
            assert!(unpack_like_elan(&bytes[..], &dest, "s").is_err(), "{what}");
            let _ = std::fs::remove_dir_all(dest);
        }
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 035 FR4, DEC-9: the tools a release stages from the toolchain: with a stock toolchain to
    /// tell them by, every one it lacks and the multi-call binary's own (`cadical` though stock has
    /// one); with none (a stock-free release), slean's binaries and the multi-call binary's tools,
    /// never the toolchain's mirror of a release (`clang`).
    /// spec 035 FR4, FR10: a toolchain links with slean's own libraries when it has slean's static
    /// runtime and none of stock Lean's; a Linux or macOS release from it bundles no C compiler.
    /// spec 035 FR10 (Windows): a release stages the toolchain's DLLs that are slean's and its import
    /// libraries; a toolchain with no DLL of slean's fails, and verify refuses an archive with no stock
    /// toolchain that has no DLL of slean's or still holds a stock static library.
    #[test]
    fn a_windows_release_stages_sleans_dlls_and_import_libraries() {
        let base = std::env::temp_dir().join(format!("slean-win-libs-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let (tc, stage) = (base.join("tc"), base.join("stage"));
        for d in ["bin", "lib/lean"] {
            std::fs::create_dir_all(tc.join(d)).unwrap();
            std::fs::create_dir_all(stage.join(d)).unwrap();
        }
        assert!(stage_windows_libs(&tc, &stage).is_err(), "no DLL");
        // Not an object file: not slean's, so not staged.
        std::fs::write(tc.join("bin/zlib1.dll"), b"MZ").unwrap();
        std::fs::write(tc.join("lib/lean/libleanshared.dll.a"), b"!<arch>\n").unwrap();
        std::fs::write(tc.join("lib/lean/libslean_rt_static.a"), b"!<arch>\n").unwrap();
        assert!(
            stage_windows_libs(&tc, &stage).is_err(),
            "no DLL of slean's"
        );
        assert!(!stage.join("bin/zlib1.dll").exists());
        // Verify: a stock static library left is refused; the manifest library, which a Windows
        // release builds from Lean's sources (FR11), is not stock Lean's there.
        std::fs::write(stage.join("lib/lean/libleanmanifest.a"), b"!<arch>\n").unwrap();
        let e = windows_libs_are_sleans(&stage).unwrap_err();
        assert!(!e.contains("libleanmanifest"), "{e}");
        std::fs::write(stage.join("lib/lean/libleanrt.a"), b"!<arch>\n").unwrap();
        let e = windows_libs_are_sleans(&stage).unwrap_err();
        assert!(
            e.contains("lib/lean/libleanrt.a") && !e.contains("libleanmanifest"),
            "{e}"
        );
        assert!(!is_stock_lib("lib/lean/libleanmanifest.a", true));
        assert!(is_stock_lib("lib/lean/libleanmanifest.a", false));
        let _ = std::fs::remove_dir_all(&base);
    }

    /// spec 035 FR10 (Windows): verify refuses an archive whose DLL set lacks a DLL the toolchain's
    /// Lake looks for in `bin` (v4.37's `libleanshared_3.dll`) or its import library in `lib/lean`.
    #[test]
    fn a_windows_release_needs_every_dll_of_the_set() {
        let dir = std::env::temp_dir().join(format!("slean-win-set-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        for d in ["bin", "lib/lean"] {
            std::fs::create_dir_all(dir.join(d)).unwrap();
        }
        let dlls = crate::shared_lib::WINDOWS_DLLS.map(|dll| format!("bin/{dll}"));
        let libs = crate::shared_lib::windows_import_libs().map(|lib| format!("lib/lean/{lib}"));
        for file in dlls.iter().chain(&libs) {
            if !file.contains("leanshared_3") {
                std::fs::write(dir.join(file), b"MZ").unwrap();
            }
        }
        let e = windows_set_is_complete(&dir).unwrap_err();
        assert!(
            e.contains("no bin/libleanshared_3.dll, lib/lean/libleanshared_3.dll.a of"),
            "{e}"
        );
        std::fs::write(dir.join("bin/libleanshared_3.dll"), b"MZ").unwrap();
        let e = windows_set_is_complete(&dir).unwrap_err();
        assert!(e.contains("no lib/lean/libleanshared_3.dll.a of"), "{e}");
        std::fs::write(dir.join("lib/lean/libleanshared_3.dll.a"), b"!<arch>\n").unwrap();
        windows_set_is_complete(&dir).unwrap();
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 035 FR4, FR10, DEC-9: a toolchain linking with slean's own libraries and carrying a library
    /// slean built from source is released with no stock toolchain (and no bundled C compiler but on
    /// Windows, LLVM-MinGW's); without that library, or linking stock Lean's libraries, it is refused
    /// (never packaged from a stock copy).
    #[test]
    fn a_release_takes_nothing_from_stock_where_its_toolchain_is_sleans_alone() {
        let tc = std::env::temp_dir().join(format!("slean-assembly-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tc);
        std::fs::create_dir_all(tc.join("lib/lean")).unwrap();
        let err = assembly(&tc, Platform::Linux).unwrap_err();
        assert!(err.contains("stock Lean's libraries"), "{err}");
        std::fs::write(
            tc.join("lib/lean").join(crate::shared_lib::RT_STATIC),
            b"!<arch>\n",
        )
        .unwrap();
        let err = assembly(&tc, Platform::Linux).unwrap_err();
        assert!(err.contains("--library-from-source"), "{err}");
        std::fs::write(tc.join("lib/lean/.slean-library-from-source"), b"").unwrap();
        let free = Assembly { bundled_cc: false };
        for p in [
            Platform::Linux,
            Platform::LinuxAarch64,
            Platform::Darwin,
            Platform::DarwinAarch64,
        ] {
            assert_eq!(assembly(&tc, p).unwrap(), free, "{p:?}");
        }
        // Windows: nothing from stock either, with LLVM-MinGW's C toolchain bundled (FR11).
        assert_eq!(
            assembly(&tc, Platform::Windows).unwrap(),
            Assembly { bundled_cc: true }
        );
        // A toolchain still linking stock Lean's libraries is refused on every platform.
        std::fs::write(tc.join("lib/lean/libleanrt.a"), b"!<arch>\n").unwrap();
        for p in Platform::ALL {
            let err = assembly(&tc, p).unwrap_err();
            assert!(err.contains("stock Lean's libraries"), "{p:?}: {err}");
        }
        let _ = std::fs::remove_dir_all(&tc);
    }

    #[test]
    fn a_toolchain_with_sleans_libraries_alone_needs_no_bundled_compiler() {
        let tc = std::env::temp_dir().join(format!("slean-links-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tc);
        std::fs::create_dir_all(tc.join("lib/lean")).unwrap();
        assert!(!links_are_sleans(&tc), "no runtime");
        let rt = tc.join("lib/lean").join(crate::shared_lib::RT_STATIC);
        std::fs::write(&rt, b"!<arch>\n").unwrap();
        assert!(links_are_sleans(&tc));
        std::fs::write(tc.join("lib/lean/libleanrt.a"), b"!<arch>\n").unwrap();
        assert!(!links_are_sleans(&tc), "a stock library left");
        let _ = std::fs::remove_dir_all(&tc);
    }

    /// spec 035 FR4, DEC-9: a release stages slean's tools alone: the multi-call binary's (and its
    /// six), never another file of the toolchain's `bin`.
    #[test]
    fn a_stock_free_release_stages_only_sleans_tools() {
        let base = std::env::temp_dir().join(format!("slean-tools-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let tc = base.join("tc/bin");
        std::fs::create_dir_all(&tc).unwrap();
        for t in [
            "lean", "lake", "cadical", "clang", "repl", "leantar", "leanmake", "extra",
        ] {
            std::fs::write(tc.join(t), "x").unwrap();
        }
        let exe = std::env::consts::EXE_SUFFIX;
        let without = slean_tools(&base.join("tc")).unwrap();
        assert!(!without.contains(&"clang".to_string()) && !without.contains(&"extra".to_string()));
        assert!(without.contains(&format!("lean{exe}")) && without.contains(&format!("repl{exe}")));
        // No helper tool from elsewhere: leantar (slean-leantar) and leanmake are slean's own tools.
        for t in ["leantar", "leanmake"] {
            assert!(without.contains(&format!("{t}{exe}")), "{t}: {without:?}");
        }
        let _ = std::fs::remove_dir_all(&base);
    }

    /// spec 035 FR4, DEC-9: a toolchain whose library slean built from source gives the release its
    /// core: each module's `.slean` and `.ilean` in place of the stock copy's module files (the
    /// `.ilean` its `.slean` holds when it has no file of its own, spec 017 FR62), the toolchain's
    /// store file and marker left out; a stock module the library lacks fails.
    #[test]
    fn a_core_built_from_source_replaces_the_stock_copys() {
        let base =
            std::env::temp_dir().join(format!("slean-core-from-source-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let (tc, stage) = (base.join("tc"), base.join("stage"));
        let put = |p: PathBuf, s: &str| {
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(p, s).unwrap();
        };
        for m in ["Init/Prelude", "Lake/Build"] {
            put(tc.join(format!("{m}.slean")), "native");
            put(tc.join(format!("{m}.ilean")), "from source");
            for ext in [".olean", ".olean.server", ".olean.private", ".ir", ".ilean"] {
                put(stage.join(format!("{m}{ext}")), "stock");
            }
        }
        // spec 017 FR62: a module built in native mode holds its `.ilean` in its `.slean`, and
        // has no `.ilean` file of its own.
        let module = slean_base::name!("Init.Core").into();
        let ilean = slean_pack::ilean::section(br#"{"module":"Init.Core"}"#);
        let held = slean_pack::adapter::empty_module(&module, vec![ilean]);
        std::fs::create_dir_all(tc.join("Init")).unwrap();
        std::fs::write(tc.join("Init/Core.slean"), held).unwrap();
        for ext in [".olean", ".olean.server", ".olean.private", ".ir", ".ilean"] {
            put(stage.join(format!("Init/Core{ext}")), "stock");
        }
        put(tc.join(slean_pack::install::CORE), "a core pack");
        put(tc.join(".slean-library-from-source"), "key");
        put(stage.join("libInit.a"), "stock");
        put(stage.join("libStd.a"), "stock");
        put(stage.join("libleanshared.so"), "kept");
        assert!(
            core_from_source(&tc, &stage).is_err(),
            "a library built from source without its static archives"
        );
        put(tc.join("libInit.a"), "from source");
        put(tc.join("libStd.a"), "from source");
        assert_eq!(
            native_modules(&tc).unwrap(),
            [
                tc.join("Init/Core.slean"),
                tc.join("Init/Prelude.slean"),
                tc.join("Lake/Build.slean")
            ]
        );
        assert_eq!(core_from_source(&tc, &stage).unwrap(), 3);
        let mut files = Vec::new();
        util::walk(&stage, &mut files);
        files.sort();
        let rel: Vec<String> = files
            .iter()
            .map(|f| f.strip_prefix(&stage).unwrap().display().to_string())
            .collect();
        assert_eq!(
            rel,
            [
                "Init/Core.ilean",
                "Init/Core.slean",
                "Init/Prelude.ilean",
                "Init/Prelude.slean",
                "Lake/Build.ilean",
                "Lake/Build.slean",
                "libInit.a",
                "libStd.a",
                "libleanshared.so"
            ]
        );
        assert_eq!(
            std::fs::read_to_string(stage.join("Init/Prelude.ilean")).unwrap(),
            "from source"
        );
        assert_eq!(
            std::fs::read_to_string(stage.join("Init/Core.ilean")).unwrap(),
            r#"{"module":"Init.Core"}"#,
            "the .ilean the module's .slean holds"
        );
        assert_eq!(
            std::fs::read_to_string(stage.join("libStd.a")).unwrap(),
            "from source"
        );
        put(stage.join("Std/Data.olean"), "stock");
        let left = core_from_source(&tc, &stage).unwrap_err();
        assert!(left.contains("Std/Data.olean"), "{left}");
        let _ = std::fs::remove_dir_all(&base);
    }

    /// spec 035 FR4: slean's tools may be links in `bin` to one multi-call binary beside them:
    /// `stage_tool` keeps such a link a link, and the toolchain check accepts it, but not a link
    /// leaving `bin`, a dangling one or one to a file that is not executable.
    #[cfg(unix)]
    #[test]
    fn tools_may_be_links_to_one_binary() {
        let d = scratch("multicall");
        let (tc, stage) = (d.join("tc"), d.join("stage"));
        for dir in [
            tc.join("bin"),
            stage.join("bin"),
            stage.join("lib/lean"),
            stage.join("include/lean"),
        ] {
            std::fs::create_dir_all(dir).unwrap();
        }
        let exec = |p: PathBuf| {
            std::fs::write(&p, "#!").unwrap();
            std::fs::set_permissions(&p, std::fs::Permissions::from_mode(0o755)).unwrap();
        };
        std::os::unix::fs::symlink("lean", tc.join("bin/lake")).unwrap();
        stage_tool(&tc.join("bin/lake"), &stage.join("bin/lake")).unwrap();
        assert_eq!(
            std::fs::read_link(stage.join("bin/lake")).unwrap(),
            PathBuf::from("lean")
        );
        exec(stage.join("bin/lean"));
        for t in SLEAN_BINARIES
            .iter()
            .filter(|t| !["lean", "lake"].contains(t))
        {
            std::os::unix::fs::symlink("lean", stage.join("bin").join(t)).unwrap();
        }
        for t in HELPER_TOOLS {
            exec(stage.join("bin").join(t));
        }
        for f in [
            "lib/lean/Init.olean",
            "lib/lean/Std.olean",
            "include/lean/lean.h",
            "LICENSE",
            MANIFEST,
        ] {
            std::fs::write(stage.join(f), "x").unwrap();
        }
        check_tree(&stage, Platform::Linux, true).unwrap();
        // spec 035 FR4, DEC-9: a release that bundles no C compiler needs only leantar and leanmake.
        check_tree(&stage, Platform::Linux, false).unwrap();
        std::fs::remove_file(stage.join("bin/clang")).unwrap();
        check_tree(&stage, Platform::Linux, false).unwrap();
        assert!(
            check_tree(&stage, Platform::Linux, true).is_err(),
            "no bundled clang"
        );
        exec(stage.join("bin/clang"));
        let relink = |to: &str| {
            std::fs::remove_file(stage.join("bin/lake")).unwrap();
            std::os::unix::fs::symlink(to, stage.join("bin/lake")).unwrap();
        };
        relink("../lean");
        assert!(
            check_tree(&stage, Platform::Linux, true).is_err(),
            "a link leaving bin"
        );
        relink("missing");
        assert!(
            check_tree(&stage, Platform::Linux, true).is_err(),
            "a dangling link"
        );
        std::fs::write(stage.join("bin/plain"), "x").unwrap();
        relink("plain");
        assert!(
            check_tree(&stage, Platform::Linux, true).is_err(),
            "a link to a file that is not executable"
        );
        relink("lean");
        check_tree(&stage, Platform::Linux, true).unwrap();
        // spec 035 FR38 (issue #29): links are for Linux and macOS. A Windows archive's tools are
        // files, and no other link passes either.
        let refused = |what: &str| {
            let e = check_tree(&stage, Platform::Windows, true).unwrap_err();
            assert!(e.contains(what) && e.contains("os error 1314"), "{e}");
        };
        refused("a symlink to lean in a Windows archive");
        for t in SLEAN_BINARIES.iter().filter(|t| **t != "lean") {
            std::fs::remove_file(stage.join("bin").join(t)).unwrap();
            exec(stage.join("bin").join(t));
        }
        // (and programs by their names there, on whatever machine they were made, FR42)
        let e = check_tree(&stage, Platform::Windows, true).unwrap_err();
        assert!(e.contains("no bin/lean.exe"), "{e}");
        for t in SLEAN_BINARIES.iter().chain(&HELPER_TOOLS) {
            exec(stage.join("bin").join(format!("{t}.exe")));
        }
        check_tree(&stage, Platform::Windows, true).unwrap();
        std::os::unix::fs::symlink("Init.olean", stage.join("lib/lean/Other.olean")).unwrap();
        refused("lib/lean/Other.olean: a symlink to Init.olean");
        check_tree(&stage, Platform::Linux, true).unwrap();
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 035 FR3: zstd windows within elan's decoder limit (2^27 bytes) pass, larger fail.
    #[test]
    fn zstd_windows_stay_within_elans_limit() {
        let frame = |wd: u8| {
            let mut f = vec![0x28, 0xB5, 0x2F, 0xFD, 0x00, wd];
            f.extend(&(1u32 | (3 << 3)).to_le_bytes()[..3]);
            f.extend(b"abc");
            f
        };
        assert_eq!(
            zstd_frames(&mut Cursor::new(frame(13 << 3))).unwrap(),
            vec![8 << 20]
        );
        let at_limit = zstd_frames(&mut Cursor::new(frame(17 << 3))).unwrap();
        assert_eq!(at_limit, vec![ELAN_MAX_WINDOW]);
        check_zstd_windows(&at_limit).unwrap();
        let above = zstd_frames(&mut Cursor::new(frame((17 << 3) | 1))).unwrap();
        assert!(check_zstd_windows(&above).is_err());
        let mut two = frame(13 << 3);
        two.extend([0x50, 0x2A, 0x4D, 0x18, 2, 0, 0, 0, 9, 9]);
        two.extend(frame(14 << 3));
        assert_eq!(
            zstd_frames(&mut Cursor::new(two)).unwrap(),
            vec![8 << 20, 16 << 20]
        );
        let mut single = vec![0x28, 0xB5, 0x2F, 0xFD, 0x20, 3];
        single.extend(&(1u32 | (3 << 3)).to_le_bytes()[..3]);
        single.extend(b"abc");
        assert_eq!(zstd_frames(&mut Cursor::new(single)).unwrap(), vec![3]);
        assert!(zstd_frames(&mut Cursor::new(b"not zstd".to_vec())).is_err());
        assert!(check_zstd_windows(&[]).is_err());
    }

    fn attachment(p: Platform, commit: &str) -> Attachment {
        let t = tag1();
        Attachment {
            path: PathBuf::from(format!("/out/{}", t.archive(p))),
            name: t.archive(p),
            tag: t,
            platform: p,
            sha256: format!("{:064x}", p as u8 + 1),
            commit: commit.into(),
            clean: true,
            verified: true,
            bootstrapper: false,
        }
    }

    fn boot_attachment(p: Platform, commit: &str) -> Attachment {
        Attachment {
            path: PathBuf::from(format!("/out/{}", bootstrapper_name(p))),
            name: bootstrapper_name(p),
            sha256: format!("{:064x}", p as u8 + 100),
            bootstrapper: true,
            ..attachment(p, commit)
        }
    }

    /// spec 035 FR9: a platform's bootstrapper rides with its archive: attached once, summed in
    /// SHA256SUMS beside it, its name one elan never picks.
    #[test]
    fn bootstrappers_ride_with_their_archives() {
        assert_eq!(bootstrapper_name(Platform::Linux), "slean-install-linux");
        for p in Platform::ALL {
            assert_eq!(parse_bootstrapper_name(&bootstrapper_name(p)), Some(p));
        }
        assert_eq!(parse_bootstrapper_name("slean-install-nowhere"), None);
        let (t, c) = (tag1(), "c".repeat(40));
        let mut remote = Remote::default();
        let acts = plan_draft(&remote, &t, DEFAULT_REPO, &c, Some("- a change")).unwrap();
        apply(&mut remote, &t, &acts, "");
        let (a, b) = (
            attachment(Platform::Linux, &c),
            boot_attachment(Platform::Linux, &c),
        );
        let acts = plan_attach(&remote, &t, &a).unwrap();
        apply(&mut remote, &t, &acts, &a.sha256);
        let acts = plan_attach(&remote, &t, &b).unwrap();
        apply(&mut remote, &t, &acts, &b.sha256);
        assert!(plan_attach(&remote, &t, &b).is_err(), "attached once");
        let names: Vec<String> = remote.releases[0]
            .assets
            .iter()
            .map(|x| x.name.clone())
            .collect();
        check_asset_names(&t, &names).unwrap();
        let sums_file = PathBuf::from("/tmp/x/SHA256SUMS");
        let (_, content) = plan_finalize(&remote, &t, &[Platform::Linux], &sums_file).unwrap();
        assert_eq!(
            content,
            format!("{}  {}\n{}  {}\n", a.sha256, a.name, b.sha256, b.name)
        );
        // A bootstrapper of a platform not released is refused at finalize.
        let m = boot_attachment(Platform::DarwinAarch64, &c);
        let acts = plan_attach(&remote, &t, &m).unwrap();
        apply(&mut remote, &t, &acts, &m.sha256);
        assert!(plan_finalize(&remote, &t, &[Platform::Linux], &sums_file).is_err());
    }

    /// spec 035 FR8: the files that a core pack stands for go with the directories that have nothing else in them, and `lib` itself stays.
    #[test]
    fn a_core_pack_leaves_no_empty_directory() {
        let lib = std::env::temp_dir().join(format!("slean-emptied-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&lib);
        let files = ["Init.slean", "Init/Data/Nat.slean", "Lean/Meta/Basic.slean"];
        for f in files.iter().chain(&["Lean/Meta/kept.txt"]) {
            let f = lib.join(f);
            std::fs::create_dir_all(f.parent().unwrap()).unwrap();
            std::fs::write(f, "").unwrap();
        }
        assert_eq!(empty_directory(&lib), None);
        remove_files(&lib, &files.map(|f| lib.join(f))).unwrap();
        assert!(!lib.join("Init").exists());
        assert_eq!(empty_directory(&lib), None);
        std::fs::create_dir(lib.join("Lean/Elab")).unwrap();
        assert_eq!(empty_directory(&lib), Some(lib.join("Lean/Elab")));
        std::fs::remove_dir(lib.join("Lean/Elab")).unwrap();
        assert!(lib.join("Lean/Meta/kept.txt").exists());
        std::fs::remove_file(lib.join("Lean/Meta/kept.txt")).unwrap();
        std::fs::write(lib.join("Std.slean"), "").unwrap();
        remove_files(&lib, &[lib.join("Std.slean")]).unwrap();
        assert!(lib.is_dir());
        let _ = std::fs::remove_dir_all(&lib);
    }

    /// spec 035 FR42, FR6: an archive that is in the draft for its check is attached by its verdict alone, with nothing uploaded; another
    /// file of its name isn't, and one without a verdict is never published.
    #[test]
    fn an_archive_is_uploaded_once_for_its_check_and_the_release() {
        let (t, c) = (tag1(), "c".repeat(40));
        let sums_file = PathBuf::from("/tmp/x/SHA256SUMS");
        let mut remote = Remote::default();
        let acts = plan_draft(&remote, &t, DEFAULT_REPO, &c, Some("- a change")).unwrap();
        apply(&mut remote, &t, &acts, "");
        for a in [
            attachment(Platform::Linux, &c),
            boot_attachment(Platform::Linux, &c),
        ] {
            let asset = |digest: Option<String>| RemoteAsset {
                name: a.name.clone(),
                digest,
            };
            let at = remote.releases[0].assets.len();
            for other in [None, Some(format!("sha256:{}", "f".repeat(64)))] {
                remote.releases[0].assets.push(asset(other));
                let refused = plan_attach(&remote, &t, &a).unwrap_err();
                assert!(refused.contains("release elsewhere verify"), "{refused}");
                remote.releases[0].assets.truncate(at);
            }
            let its = asset(Some(format!("sha256:{}", a.sha256)));
            remote.releases[0].assets.push(its);
            let early = plan_finalize(&remote, &t, &[Platform::Linux], &sums_file).unwrap_err();
            assert!(early.contains("record no checksum"), "{early}");
            let acts = plan_attach(&remote, &t, &a).unwrap();
            assert!(matches!(acts[..], [Action::SetNotes { .. }]), "{acts:?}");
            apply(&mut remote, &t, &acts, &a.sha256);
            assert!(plan_attach(&remote, &t, &a).is_err(), "attached once");
        }
        assert!(plan_finalize(&remote, &t, &[Platform::Linux], &sums_file).is_ok());
    }

    /// spec 035 FR31: a release says what changed: the draft carries its release notes under
    /// "What's new", between its first line and its install instructions; `--notes` alone puts
    /// new ones in place of them (a published release's too: notes are not assets); empty notes
    /// are refused; and a draft without notes is not published.
    #[test]
    fn a_release_is_published_only_with_its_release_notes() {
        let (t, c) = (tag1(), "c".repeat(40));
        let sums_file = PathBuf::from("/tmp/x/SHA256SUMS");
        // Without notes: a draft, but no publication until they are added.
        let mut remote = Remote::default();
        let acts = plan_draft(&remote, &t, DEFAULT_REPO, &c, None).unwrap();
        apply(&mut remote, &t, &acts, "");
        let a = attachment(Platform::Linux, &c);
        let acts = plan_attach(&remote, &t, &a).unwrap();
        apply(&mut remote, &t, &acts, &a.sha256);
        let e = plan_finalize(&remote, &t, &[Platform::Linux], &sums_file).unwrap_err();
        assert!(
            e.contains("no release notes") && e.contains("git log --oneline"),
            "{e}"
        );
        assert!(plan_notes(&remote, &t, " \n").is_err(), "empty notes");
        let acts = plan_notes(&remote, &t, "- The CDN install needs half the memory.").unwrap();
        apply(&mut remote, &t, &acts, "");
        let body = remote.releases[0].body.clone();
        assert_eq!(
            release_notes(&body),
            Some("- The CDN install needs half the memory.")
        );
        let (first, rest) = body.split_once("\n\n").unwrap();
        assert!(first.starts_with(&format!("slean {}", t.name())), "{first}");
        assert!(
            rest.starts_with(NOTES_BEGIN),
            "the notes come right after the first line"
        );
        let install = body.find("Install with elan").unwrap();
        assert!(body.find("## What's new").unwrap() < install);
        // The checksums are kept, and notes added again replace the ones there.
        assert_eq!(body_sums(&body), vec![(a.sha256.clone(), a.name.clone())]);
        let acts = plan_notes(&remote, &t, "- Fixed.").unwrap();
        apply(&mut remote, &t, &acts, "");
        let body = remote.releases[0].body.clone();
        assert_eq!(release_notes(&body), Some("- Fixed."));
        assert_eq!(body.matches(NOTES_BEGIN).count(), 1);
        assert!(plan_finalize(&remote, &t, &[Platform::Linux], &sums_file).is_ok());
        // With notes from the start: they are there, and an empty file is refused.
        let fresh = Remote::default();
        assert!(plan_draft(&fresh, &t, DEFAULT_REPO, &c, Some("")).is_err());
        let acts = plan_draft(&fresh, &t, DEFAULT_REPO, &c, Some("- New.")).unwrap();
        let Action::CreateDraft { notes, .. } = &acts[0] else {
            panic!("a draft")
        };
        assert_eq!(release_notes(notes), Some("- New."));
    }

    /// spec 035 FR34: the Linux archive that ships is known by GitHub's own digest of the file, which
    /// must be the one that the notes record: a file GitHub gives none for, another file, one that the
    /// notes don't have and a release without one are refused.
    #[test]
    fn the_linux_archive_that_ships_is_known_by_github_s_digest() {
        let t = tag1();
        let (sha, name) = ("d".repeat(64), t.archive(Platform::Linux));
        let release = |digest: Option<String>, noted: &str| RemoteRelease {
            tag: t.name(),
            draft: true,
            target: "c".repeat(40),
            body: with_sums("words", &[(sha.clone(), noted.to_string())]),
            assets: vec![RemoteAsset {
                name: name.clone(),
                digest,
            }],
        };
        let there = Some(format!("sha256:{sha}"));
        assert_eq!(
            shipped_linux_archive(&release(there.clone(), &name), &t),
            Ok(sha.clone())
        );
        let other = Some(format!("sha256:{}", "e".repeat(64)));
        for r in [
            release(None, &name),
            release(other, &name),
            release(there, "another-file"),
            RemoteRelease {
                assets: vec![],
                ..release(None, &name)
            },
        ] {
            assert!(shipped_linux_archive(&r, &t).is_err(), "{r:?}");
        }
    }

    /// Applies planned actions to a simulated GitHub (uploads get GitHub's digest of `sha`).
    fn apply(remote: &mut Remote, tag: &Tag, actions: &[Action], sha: &str) {
        for a in actions {
            match a {
                Action::CreateDraft { target, notes, .. } => remote.releases.push(RemoteRelease {
                    tag: tag.name(),
                    draft: true,
                    target: target.clone(),
                    body: notes.clone(),
                    assets: vec![],
                }),
                Action::Upload { file } => {
                    let r = remote
                        .releases
                        .iter_mut()
                        .find(|r| r.tag == tag.name())
                        .unwrap();
                    r.assets.push(RemoteAsset {
                        name: file.file_name().unwrap().to_string_lossy().into(),
                        digest: Some(format!("sha256:{sha}")),
                    });
                }
                Action::SetNotes { notes } => {
                    remote
                        .releases
                        .iter_mut()
                        .find(|r| r.tag == tag.name())
                        .unwrap()
                        .body = notes.clone()
                }
                Action::Publish => {
                    remote
                        .releases
                        .iter_mut()
                        .find(|r| r.tag == tag.name())
                        .unwrap()
                        .draft = false;
                    remote.tags.push(tag.name());
                }
                Action::ReplaceSums { .. } => {
                    let r = remote
                        .releases
                        .iter_mut()
                        .find(|r| r.tag == tag.name())
                        .unwrap();
                    r.assets.retain(|a| a.name != SUMS);
                    r.assets.push(RemoteAsset {
                        name: SUMS.into(),
                        digest: Some(format!("sha256:{sha}")),
                    });
                }
            }
        }
    }

    /// spec 035 FR6: a draft from Linux, the Linux archive, the darwin_aarch64 archive from the
    /// MacBook, then SHA256SUMS and publication as latest.
    #[test]
    fn a_release_assembles_from_two_machines() {
        let (t, c) = (tag1(), "a".repeat(40));
        let mut remote = Remote::default();
        let acts = plan_draft(&remote, &t, DEFAULT_REPO, &c, Some("- a change")).unwrap();
        assert!(
            matches!(&acts[..], [Action::CreateDraft { notes, .. }] if notes.contains(&format!("{DEFAULT_REPO}:v4.37.0-slean.1.0.0")) && !notes.contains(":stable"))
        );
        apply(&mut remote, &t, &acts, "");
        let sums_file = PathBuf::from("/tmp/x/SHA256SUMS");
        assert!(
            plan_finalize(
                &remote,
                &t,
                &[Platform::Linux, Platform::DarwinAarch64],
                &sums_file
            )
            .is_err()
        );
        for p in [Platform::Linux, Platform::DarwinAarch64] {
            let a = attachment(p, &c);
            let acts = plan_attach(&remote, &t, &a).unwrap();
            assert_eq!(
                acts[0],
                Action::Upload {
                    file: a.path.clone()
                }
            );
            apply(&mut remote, &t, &acts, &a.sha256);
        }
        assert_eq!(body_sums(&remote.releases[0].body).len(), 2);
        let (acts, content) = plan_finalize(
            &remote,
            &t,
            &[Platform::Linux, Platform::DarwinAarch64],
            &sums_file,
        )
        .unwrap();
        assert_eq!(
            acts,
            vec![
                Action::Upload {
                    file: sums_file.clone()
                },
                Action::Publish
            ]
        );
        let l = attachment(Platform::Linux, &c);
        let m = attachment(Platform::DarwinAarch64, &c);
        assert_eq!(
            content,
            format!("{}  {}\n{}  {}\n", l.sha256, l.name, m.sha256, m.name)
                .lines()
                .collect::<BTreeSet<_>>()
                .into_iter()
                .map(|s| format!("{s}\n"))
                .collect::<String>()
        );
        apply(&mut remote, &t, &acts, "");
        assert!(!remote.releases[0].draft);
    }

    /// spec 035 FR2: nothing replaces a published release, a tag or an asset.
    #[test]
    fn published_releases_are_never_overwritten() {
        let (t, c) = (tag1(), "b".repeat(40));
        let mut remote = Remote::default();
        let acts = plan_draft(&remote, &t, DEFAULT_REPO, &c, Some("- a change")).unwrap();
        apply(&mut remote, &t, &acts, "");
        assert!(
            plan_draft(&remote, &t, DEFAULT_REPO, &c, Some("- a change")).is_err(),
            "a second draft"
        );
        let a = attachment(Platform::Linux, &c);
        let acts = plan_attach(&remote, &t, &a).unwrap();
        apply(&mut remote, &t, &acts, &a.sha256);
        assert!(
            plan_attach(&remote, &t, &a).is_err(),
            "the same platform again"
        );
        let mut bad = attachment(Platform::DarwinAarch64, &c);
        bad.verified = false;
        assert!(plan_attach(&remote, &t, &bad).is_err(), "unverified");
        bad.verified = true;
        bad.clean = false;
        assert!(plan_attach(&remote, &t, &bad).is_err(), "unclean");
        let other = attachment(Platform::DarwinAarch64, &"c".repeat(40));
        assert!(plan_attach(&remote, &t, &other).is_err(), "another commit");
        let mut tampered = remote.clone();
        tampered.releases[0].assets[0].digest = Some(format!("sha256:{}", "0".repeat(64)));
        assert!(
            plan_finalize(
                &tampered,
                &t,
                &[Platform::Linux],
                Path::new("/x/SHA256SUMS")
            )
            .is_err(),
            "digest"
        );
        let (acts, _) =
            plan_finalize(&remote, &t, &[Platform::Linux], Path::new("/x/SHA256SUMS")).unwrap();
        apply(&mut remote, &t, &acts, "");
        assert!(
            plan_attach(&remote, &t, &attachment(Platform::DarwinAarch64, &c)).is_err(),
            "published"
        );
        assert!(
            plan_finalize(&remote, &t, &[Platform::Linux], Path::new("/x/SHA256SUMS")).is_err()
        );
        assert!(plan_draft(&remote, &t, DEFAULT_REPO, &c, Some("- a change")).is_err());
        let only_tag = Remote {
            releases: vec![],
            tags: vec![t.name()],
        };
        assert!(
            plan_draft(&only_tag, &t, DEFAULT_REPO, &c, Some("- a change")).is_err(),
            "a bare tag"
        );
    }

    /// spec 035 FR2, FR6: a published release gains only a platform it lacks. An Intel Mac
    /// archive and its bootstrapper of the release's own commit are uploaded, and the notes'
    /// checksum block and SHA256SUMS gain their lines, keeping every other line byte for byte. A
    /// platform it has, a lone bootstrapper, another commit, an unverified archive, a draft and a
    /// SHA256SUMS that is not GitHub's are refused.
    #[test]
    fn a_published_release_gains_only_a_platform_it_lacks() {
        let (t, c) = (tag1(), "d".repeat(40));
        let mut remote = Remote::default();
        let acts = plan_draft(&remote, &t, DEFAULT_REPO, &c, Some("- a change")).unwrap();
        apply(&mut remote, &t, &acts, "");
        for a in [
            attachment(Platform::Linux, &c),
            boot_attachment(Platform::Linux, &c),
        ] {
            let acts = plan_attach(&remote, &t, &a).unwrap();
            apply(&mut remote, &t, &acts, &a.sha256);
        }
        let sums_file = PathBuf::from("/x/SHA256SUMS");
        let mac = || {
            [
                attachment(Platform::Darwin, &c),
                boot_attachment(Platform::Darwin, &c),
            ]
        };
        assert!(
            plan_attach_late(&remote, &t, &mac(), "", &sums_file, None).is_err(),
            "a draft takes --attach"
        );
        let (acts, old) = plan_finalize(&remote, &t, &[Platform::Linux], &sums_file).unwrap();
        apply(
            &mut remote,
            &t,
            &acts,
            &hex(&Sha256::digest(old.as_bytes())),
        );
        let before = remote.releases[0].body.clone();
        let (acts, new) = plan_attach_late(&remote, &t, &mac(), &old, &sums_file, None).unwrap();
        let [m, mb] = mac();
        assert!(
            matches!(&acts[..], [
                Action::Upload { file: a },
                Action::Upload { file: b },
                Action::SetNotes { .. },
                Action::ReplaceSums { file: s },
            ] if *a == m.path && *b == mb.path && *s == sums_file),
            "{acts:?}"
        );
        assert!(old.lines().all(|l| new.lines().any(|n| n == l)), "{new}");
        assert_eq!(new.lines().count(), old.lines().count() + 2);
        assert!(new.contains(&format!("{}  {}\n", m.sha256, m.name)));
        assert!(new.contains(&format!("{}  {}\n", mb.sha256, mb.name)));
        let Action::SetNotes { notes } = &acts[2] else {
            unreachable!()
        };
        let text = |b: &str| b.split_once(SUMS_BEGIN).unwrap().0.trim_end().to_string();
        assert_eq!(
            text(notes),
            text(&before),
            "only the checksum block changes"
        );
        assert_eq!(body_sums(notes).len(), 4);
        assert!(body_sums(notes).contains(&(mb.sha256.clone(), mb.name.clone())));
        let refused = |remote: &Remote, what: &str, files: &[Attachment], sums: &str| {
            assert!(
                plan_attach_late(remote, &t, files, sums, &sums_file, None).is_err(),
                "{what}"
            )
        };
        let lin = [attachment(Platform::Linux, &c)];
        refused(&remote, "a platform it has", &lin, &old);
        refused(&remote, "a lone bootstrapper", &[mb], &old);
        let other = [attachment(Platform::Darwin, &"e".repeat(40))];
        refused(&remote, "another commit", &other, &old);
        let unverified = Attachment {
            verified: false,
            ..attachment(Platform::Darwin, &c)
        };
        refused(&remote, "unverified", &[unverified], &old);
        refused(&remote, "not GitHub's SHA256SUMS", &mac(), "tampered\n");
        apply(
            &mut remote,
            &t,
            &acts,
            &hex(&Sha256::digest(new.as_bytes())),
        );
        refused(&remote, "attached already", &mac(), &new);
    }

    /// spec 035 FR6: a platform that needed a repair of its own comes from a later commit than the release's, where the
    /// notes name it, and then from no other.
    #[test]
    fn a_platform_that_was_repaired_comes_from_the_commit_that_the_notes_name() {
        let (t, c, rev) = (tag1(), "d".repeat(40), "e".repeat(40));
        let (sums_file, mut remote) = (PathBuf::from("/x/SHA256SUMS"), Remote::default());
        let said = "- a change\n- Windows' archive is built from `eeeeeeeeeeee`.";
        let late = |remote: &Remote, at: &str, repair: Option<&str>| {
            let files = [attachment(Platform::Windows, at)];
            let r = remote.release(&t).unwrap();
            let sums = body_sums(&r.body);
            let old: String = sums.iter().map(|(s, n)| format!("{s}  {n}\n")).collect();
            plan_attach_late(remote, &t, &files, &old, &sums_file, repair).map(|_| ())
        };
        let acts = plan_draft(&remote, &t, DEFAULT_REPO, &c, Some("- a change")).unwrap();
        apply(&mut remote, &t, &acts, "");
        let a = attachment(Platform::Linux, &c);
        let acts = plan_attach(&remote, &t, &a).unwrap();
        apply(&mut remote, &t, &acts, &a.sha256);
        let (acts, old) = plan_finalize(&remote, &t, &[Platform::Linux], &sums_file).unwrap();
        let digest = hex(&Sha256::digest(old.as_bytes()));
        apply(&mut remote, &t, &acts, &digest);

        let unsaid = late(&remote, &rev, Some(&rev)).unwrap_err();
        assert!(unsaid.contains("the notes"), "{unsaid}");
        let acts = plan_notes(&remote, &t, said).unwrap();
        apply(&mut remote, &t, &acts, "");
        assert_eq!(late(&remote, &rev, Some(&rev)), Ok(()));
        assert!(late(&remote, &rev, None).is_err(), "without --repair");
        assert!(late(&remote, &c, Some(&rev)).is_err(), "the release's own");
        assert!(late(&remote, &"f".repeat(40), Some(&rev)).is_err());
    }

    /// spec 035 FR6: a repair comes after the release's commit, and everybody can see it.
    #[test]
    fn a_repair_is_a_later_commit_on_a_branch_of_origins() {
        let d = std::env::temp_dir().join(format!("slean-repaired-at-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        let commit = |message: &str| {
            let who = ["-c", "user.name=t", "-c", "user.email=t@t"];
            let what = ["commit", "-q", "--allow-empty", "-m", message];
            git(&d, &[&who[..], &what[..]].concat()).unwrap();
            git(&d, &["rev-parse", "HEAD"]).unwrap()
        };
        git(&d, &["init", "-q", "-b", "main", "."]).unwrap();
        let before = commit("before");
        let release = commit("the release");
        let repair = commit("a repair for Windows");
        let own = repaired_at(&d, &release, &repair).unwrap_err();
        assert!(own.contains("no branch of origin's"), "{own}");
        let branch = "refs/remotes/origin/lean-4.36.0-slean.1.12";
        git(&d, &["update-ref", branch, &repair]).unwrap();
        assert_eq!(repaired_at(&d, &release, &repair[..10]).unwrap(), repair);
        for other in [&before, &release] {
            let e = repaired_at(&d, &release, other).unwrap_err();
            assert!(e.contains("doesn't come after"), "{e}");
        }
        assert!(repaired_at(&d, &release, "nowhere").is_err());
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 035 FR1, FR2: publish's GitHub writes are exactly the planned `gh release` calls, none
    /// deleting, and none replacing (`--clobber`) but `--attach-late`'s SHA256SUMS.
    /// spec 035 FR2, spec 036 FR6: publishing a release of main's Lean version makes it GitHub's
    /// latest; another version's (the 1.6.0 releases of Lean v4.33.1 to v4.37.0, Dec 18) does not
    /// take it, whatever order they are published in.
    #[test]
    fn only_main_s_lean_version_becomes_the_latest_release() {
        let main = Tag::parse(&format!("v{LEAN_VERSION}-slean.1.6.0")).unwrap();
        let other = Tag::parse("v4.34.1-slean.1.6.0").unwrap();
        let last = |t: &Tag| gh_argv(&Action::Publish, DEFAULT_REPO, t).pop().unwrap();
        assert_eq!(last(&main), "--latest");
        assert_eq!(last(&other), "--latest=false");
    }

    #[test]
    fn publish_plans_its_github_calls() {
        let name = format!("v{LEAN_VERSION}-slean.1.0.0");
        let t = Tag::parse(&name).unwrap();
        let all = [
            Action::CreateDraft {
                target: "c".into(),
                title: "t".into(),
                notes: "n".into(),
            },
            Action::Upload {
                file: PathBuf::from("/o/a.tar.zst"),
            },
            Action::SetNotes { notes: "n".into() },
            Action::Publish,
        ];
        for a in &all {
            let argv = gh_argv(a, DEFAULT_REPO, &t);
            assert_eq!(&argv[..3], ["release", argv[1].as_str(), name.as_str()]);
            assert!(["create", "upload", "edit"].contains(&argv[1].as_str()));
            assert!(argv.iter().any(|s| s == DEFAULT_REPO));
            assert!(
                !argv.iter().any(|s| s.contains("clobber") || s == "delete"),
                "{argv:?}"
            );
        }
        assert!(gh_argv(&all[3], DEFAULT_REPO, &t).contains(&"--latest".to_string()));
        let sums = gh_argv(
            &Action::ReplaceSums {
                file: PathBuf::from("/o/SHA256SUMS"),
            },
            DEFAULT_REPO,
            &t,
        );
        assert_eq!(
            sums,
            [
                "release",
                "upload",
                name.as_str(),
                "/o/SHA256SUMS",
                "--clobber",
                "--repo",
                DEFAULT_REPO
            ]
        );
    }
}
