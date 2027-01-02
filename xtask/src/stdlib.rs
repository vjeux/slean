//! `cargo xtask stdlib`: compiles the C that Lean's compiler generated for Lean's own `Init`,
//! `Std`, `Lean`, `LeanExport` and `Lake` against slean's `lean.h`, archives one static library
//! per package, and writes the link arguments that `slean-cli`'s build script uses to link the
//! `slean` binary (`SLEAN_INTERNAL_LINK_ARGS`).
//!
//! The generated C comes from a Lean build directory (stage 1 of Lean's CMake build, whose
//! `lib/temp` holds one `.c` per module). The runtime is slean-rt: none of Lean's C++ is linked
//! (CaDiCaL and Lean's bindings to it come from slean-cadical, spec 028 DEC-3).

use crate::platform::{Platform, is_elsewhere, made_for};
use crate::training;
use crate::util::{self, Args};
pub(crate) use pure_rust_link::NOOP;
use pure_rust_link::{Linker, noop_initializer_args, pure_rust_link_flags};
use slean_oracle::process;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::SystemTime;

/// What the pure-Rust link needs, for this link and for the one that cargo makes alone.
#[path = "../../engines/slean-rt-core/build_support/pure_rust_link.rs"]
pub(crate) mod pure_rust_link;

/// slean-cli's build script, which its test calls.
#[cfg(test)]
#[path = "../../engines/slean-cli/build.rs"]
#[allow(dead_code)] // (its `main`)
mod cargo_alone;

/// What C is compiled with for macOS (spec 035 FR7): the oldest release slean's binaries run on, the stock toolchain's (its
/// `lean` says `minos 11.0`) and rustc's default for aarch64-apple-darwin, so C and Rust objects
/// agree (clang otherwise targets the running macOS); and globals without an initializer as real
/// definitions, as on Linux: Apple's clang makes `lean_object* x;` a common symbol, which has no
/// section, so a ported module's original kept it unaliased and slean stopped at startup on
/// "the original of l_Lean_Parser_mkInputContext___auto__1 ... is not linked".
fn macos_min() -> &'static [&'static str] {
    match made_for().is_mac() {
        true => &["-mmacosx-version-min=11.0", "-fno-common"],
        false => &[],
    }
}

/// The target that an `--asan`, `--lto` or PGO build, and one for another platform, names explicitly (so that its RUSTFLAGS
/// stay off build scripts and procedural macros).
pub(crate) fn target() -> &'static str {
    made_for().triple()
}

/// macOS (spec 035 FR7): upstream LLVM `clang` (used for PGO so C matches rustc's LLVM version)
/// does not implicitly discover the Xcode SDK like Apple's `/usr/bin/clang` wrapper; resolve
/// `SDKROOT` once via `xcrun --show-sdk-path` when unset.
fn macos_sdkroot() -> Option<&'static str> {
    if !cfg!(target_vendor = "apple") {
        return None;
    }
    static SDK: std::sync::OnceLock<Option<String>> = std::sync::OnceLock::new();
    SDK.get_or_init(|| {
        if let Ok(s) = std::env::var("SDKROOT")
            && !s.is_empty()
        {
            return Some(s);
        }
        let o = Command::new("xcrun").arg("--show-sdk-path").output().ok()?;
        if !o.status.success() {
            return None;
        }
        let s = String::from_utf8_lossy(&o.stdout).trim().to_string();
        (!s.is_empty()).then_some(s)
    })
    .as_deref()
}

/// A C compiler invocation with `SDKROOT` resolved on macOS when unset (spec 035 FR7).
fn cc_command(cc: &str) -> Command {
    let mut c = Command::new(cc);
    if let Some(sdk) = macos_sdkroot() {
        c.env("SDKROOT", sdk);
    }
    c
}

/// macOS (spec 035 FR7): align Rust objects with [`MACOS_MIN`] (`11.0`, the stock toolchain's
/// floor) when `MACOSX_DEPLOYMENT_TARGET` is unset. `aarch64-apple-darwin` rustc already defaults
/// to `11.0`, while `x86_64-apple-darwin` rustc defaults to `10.12` and would otherwise disagree
/// with C objects compiled with `-mmacosx-version-min=11.0`.
fn apply_macos_deployment_target(cmd: &mut Command) {
    if made_for().is_mac() && std::env::var_os("MACOSX_DEPLOYMENT_TARGET").is_none() {
        cmd.env("MACOSX_DEPLOYMENT_TARGET", "11.0");
    }
}

pub const USAGE: &str =
    "  slean [--out DIR] [--jobs N] [--memcheck | --asan] [--library-from-source] [--every-platform] [--platform P]
      `cargo build -p slean-cli --bin slean` (the `gate` profile, or `release` with --lto): the
      multi-call binary (spec 004 FR26), every tool in one, linked with no compiled Lean code at
      all (spec 002 FR28/FR29: no libInit.a, libStd.a or `.ir`; the initializers pure Rust needs
      none of resolve to a no-op). The branch's Lean only (spec 036 FR9). Then a toolchain directory,
      target/slean-toolchain, with nothing of a stock Lean release (spec 035 DEC-9): bin/lean =
      slean; bin/lake, bin/leanc, bin/leanexport, bin/leanchecker and bin/leanir symbolic links
      to it; include/lean, src/lean, share/lean/lean.mk and bin/leanmake from the
      vendored sources (`stdlib/`); slean's libleanshared and static runtime; and Lean's core,
      lib/lean/core.slean with no module file beside it (spec 004 FR31), linked from the user's
      cache: the one that this compiler made, else the newest that another one made of the same
      sources, headers and pack format, else, where the cache has none of these, one that the toolchain just
      linked builds now. --library: this compiler's own in any case, built where the cache lacks it
      (4 to 8 min, spec 004 FR81): for a look at what the compiler makes of Lean's library, and a check that
      asks for it. For `elan toolchain link slean
      target/slean-toolchain`. bin/cadical is one of its links too (CaDiCaL's command-line App,
      spec 028 DEC-3). --library-from-source builds Lean's library (Init, Std, Lean, LeanExport,
      Lake, LakeMain, LeanChecker, LeanIR, Leanc) again with the toolchain just linked, in
      target/slean-library/<minor>, and installs each module's `.slean` and `.ilean` file in its
      lib/lean (`xtask release build` packs them into the release's core); --library-src DIR
      builds it from a release's `src` directory at hand instead (a toolchain's `src/lean`).
      --library-from TOOLCHAIN installs the library another toolchain of the same sources built from source (its
      modules' `.slean` and `.ilean`, the static archives): --pgo's optimized build takes its
      instrumented build's that way, in place of building it again. It waits for a toolchain that `release every-platform` is making.
      --programs-only compiles and links the programs, and stops before a toolchain is made of them.
      No `.ir` and no C (spec 002 FR28-FR30, DEC-15): every symbol the binary calls is Rust's.
      Thin-LTO builds (--lto, PGO) compile the binaries with -C relocation-model=static, for
      the host target (target/x86_64-unknown-linux-gnu/release): direct calls, no GOT (x86-64
      Linux only: Mach-O executables on Apple Silicon are position-independent). On Linux their
      libleanshared is a build of its own beside, the package slean-shared with the same profile (spec 035 FR10).
      Profile-guided optimization (thin LTO): --pgo-generate builds target/slean-pgo-gen-toolchain
      instrumented (its lean only; raw profiles where LLVM_PROFILE_FILE says); --pgo-use FILE
      builds target/slean-pgo-toolchain with a merged profile, one that was trained on these sources
      (--pgo-of-other-sources: whatever it was trained on, for a comparison); --pgo does both,
      training on every eighth file of lean4's tests/elab and merging with rustup's llvm-profdata
      (llvm-tools).
      --pgo builds the release and benchmark toolchain (~10% fewer cycles than
      --lto); --lto is the quick build for A/B loops.
      The thin-LTO builds have no debug info (the `release` profile); --debuginfo (with --lto
      or --pgo) builds them with line tables (`release-debug`, for perf annotate or a symbolized
      backtrace), as are the --memcheck and --asan builds.
      Another platform's toolchain (spec 035 FR42), on x86-64 Linux: --library-from-source --every-platform also compiles
      libInit.a and libStd.a from the library's IR for each other platform of a release, into the toolchain's
      platforms/P; --platform P --library-from that toolchain (with --lto, --pgo-generate, --pgo-use FILE or none) then
      compiles and links slean for P with what xtask/src/kit.rs names, in target/elsewhere-P, and puts P's archives
      beside the library: target/slean-P-toolchain, or target/slean-pgo-gen-P-toolchain and target/slean-pgo-P-toolchain. For
      macOS it takes the C libraries of `release c-libraries` out of ~/.cache/slean/release-deps.
";

fn mtime(p: &Path) -> Option<SystemTime> {
    std::fs::metadata(p).and_then(|m| m.modified()).ok()
}

/// The C compiler a bare name (`clang`) means: the first on `PATH` outside a Lean toolchain's
/// `bin` (one with `leanc` beside it), whose bundled clang has no system headers. A path, or a
/// name found nowhere else, is kept. The main compile and the weak-originals step both use it, and
/// the object cache's stamp records it, so a different compiler recompiles everything
/// (spec 002).
fn resolve_cc(name: &str) -> String {
    resolve_cc_in(name, std::env::var_os("PATH").as_deref())
}

fn resolve_cc_in(name: &str, path: Option<&std::ffi::OsStr>) -> String {
    if name.contains('/') {
        return name.to_string();
    }
    let Some(path) = path else {
        return name.to_string();
    };
    std::env::split_paths(path)
        .filter(|dir| !dir.join("leanc").is_file())
        .map(|dir| dir.join(name))
        .find(|p| p.is_file())
        .map(|p| p.to_string_lossy().into_owned())
        .unwrap_or_else(|| name.to_string())
}

/// The options `cargo xtask slean` takes with a value.
const SLEAN_FLAGS: &[&str] = &[
    "lean-version",
    "include",
    "out",
    "cc",
    "ar",
    "jobs",
    "runtime",
    "pgo-use",
    "library-src",
    "library-from",
    "platform",
];

/// The switches `cargo xtask slean` takes. None links Lean's compiled `.ir` (spec 002 FR30, DEC-15:
/// the cold tail's `--cold-tail*` and `--c-init-std` are gone).
const SLEAN_SWITCHES: &[&str] = &[
    "memcheck",
    "asan",
    "lto",
    "pgo-generate",
    "pgo",
    "prune-pgo-gen",
    "pgo-of-other-sources",
    "debuginfo",
    "library-from-source",
    "library",
    "every-platform",
    "programs-only",
];

/// `cargo xtask slean`'s arguments, checked.
fn slean_args(raw: &[String]) -> Result<Args, String> {
    let args = Args::parse(raw.iter().cloned(), SLEAN_FLAGS)?;
    args.check(&[SLEAN_FLAGS, SLEAN_SWITCHES].concat())?;
    if args.has("library-from-source") && args.value("library-from").is_some() {
        return Err(
            "--library-from-source and --library-from each say where the core comes from: one at most"
                .into(),
        );
    }
    Ok(args)
}

/// `cargo xtask slean`: `stdlib`, then `cargo build --release -p slean-cli` linking its output.
pub fn build_slean(args: impl Iterator<Item = String>) -> Result<(), String> {
    let raw: Vec<String> = args.collect();
    let args = slean_args(&raw)?;
    if let Some(platform) = args.value("platform") {
        crate::platform::make_for(platform)?;
    }
    // spec 035 FR42: nothing of another platform's runs here, so its core is one that was built here.
    let runs_it = ["pgo", "memcheck", "asan", "library-from-source"];
    if is_elsewhere() && runs_it.iter().any(|f| args.has(f)) {
        return Err(format!(
            "--platform {}: a program for it doesn't run here: no --{} (spec 035 FR42)",
            made_for().informal(),
            runs_it.join(", --")
        ));
    }
    if is_elsewhere() && args.value("library-from").is_none() {
        return Err(format!(
            "--platform {}: --library-from a toolchain of this machine's that was built with --library-from-source \
             --every-platform (spec 035 FR42)",
            made_for().informal()
        ));
    }
    if let Some(v) = args.value("lean-version") {
        let pin = crate::lean_src::source_tarball_for(v)?;
        if pin.version != crate::lean_src::DEFAULT_LEAN_VERSION {
            return Err(format!(
                "xtask slean builds Lean v{} only (spec 036 DEC-4: pure branch per release)",
                crate::lean_src::DEFAULT_LEAN_VERSION
            ));
        }
    }
    if args.has("pgo") {
        return build_slean_pgo(&args, &raw);
    }

    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let memcheck = args.has("memcheck");
    let asan = args.has("asan");
    if memcheck && asan {
        return Err("--memcheck and --asan are separate builds".into());
    }
    let pgo = pgo_mode(&args)?;
    if pgo != Pgo::Off && (memcheck || asan) {
        return Err(
            "--pgo-generate and --pgo-use are builds of their own, without --memcheck or --asan"
                .into(),
        );
    }
    // slean-rt is the runtime: the C symbols slean's Rust crates define replace Lean's C++.
    if args.value("runtime").is_some_and(|r| r != "slean") {
        return Err(
            "--runtime: slean-rt is the only runtime (Lean's C++ runtime was removed)".into(),
        );
    }
    let features: &[&str] = match args.has("every-platform") {
        true => &["--features", "slean-runtime,every-platform"],
        false => &["--features", "slean-runtime"],
    };
    if args.has("every-platform") && !args.has("library-from-source") {
        return Err("--every-platform goes with --library-from-source, which makes the archives (spec 035 FR42)".into());
    }
    // spec 040 FR19: the build stamp goes first, so a build that fails anywhere below leaves a
    // toolchain the oracle refuses; it is written last.
    let root = util::repo_root();
    let kind = if memcheck {
        "-memcheck"
    } else if asan {
        "-asan"
    } else if pgo == Pgo::Generate {
        "-pgo-gen"
    } else if pgo != Pgo::Off {
        "-pgo"
    } else {
        ""
    };
    let tc_name = format!("target/slean{kind}{}-toolchain", of_platform());
    // spec 035 FR10: a non-PIC build (spec 004 FR22: thin LTO and PGO on x86-64 Linux) — and any
    // Linux thin-LTO/PGO executable build (e.g. aarch64 Linux, where LLVM relaxes executable
    // `thread_local!` to `R_AARCH64_TLSLE_*` local-exec TLS) — cannot link its objects into a
    // shared library, so its libleanshared is a build of its own ([`OwnShared`]); PGO's
    // instrumented toolchain, which only trains, has none.
    let nonpic = binary_rustflags(
        toolchain_profile(
            args.has("lto") || pgo != Pgo::Off,
            pgo == Pgo::Generate,
            memcheck || asan,
            args.has("debuginfo"),
        )?,
        memcheck || asan,
        &pgo,
        asan,
    )
    .iter()
    .any(|f| f == "-Crelocation-model=static");
    let shared_mode = shared_mode(
        nonpic,
        args.has("lto") || pgo != Pgo::Off,
        pgo == Pgo::Generate,
        memcheck || asan,
    );
    let toolchain_dir = root.join(tc_name);
    let _ = std::fs::remove_file(toolchain_dir.join(util::BUILD_STAMP));
    // The previous toolchain goes first: a build that fails below leaves none behind, so the
    // oracle cannot run an old binary as if it were this tree's.
    if toolchain_dir.exists() {
        std::fs::remove_dir_all(&toolchain_dir)
            .map_err(|e| format!("{}: {e}", toolchain_dir.display()))?;
    }
    // A memcheck or PGO build has its own Cargo target directory and toolchain, beside the
    // normal ones.
    let target = if memcheck {
        root.join("target/memcheck")
    } else if asan {
        root.join("target/asan")
    } else if is_elsewhere() {
        elsewhere_target(&root)
    } else if pgo == Pgo::Generate {
        root.join("target/pgo-gen")
    } else if pgo != Pgo::Off {
        root.join("target/pgo")
    } else {
        root.join("target")
    };
    // The profile (spec 004 FR18, DEC-5): `gate` (no LTO, relinks in seconds) for a look while
    // working; `release` (thin LTO, no debug info) with --lto, as the full check takes it, and for the PGO variants,
    // whose numbers and baselines come from it; `release-debug` (`release` with line
    // tables) with --debuginfo, and for memcheck and asan, whose reports name source lines.
    let profile = toolchain_profile(
        args.has("lto") || pgo != Pgo::Off,
        pgo == Pgo::Generate,
        memcheck || asan,
        args.has("debuginfo"),
    )?;
    // The binaries' own codegen flags (spec 004 FR21, FR22), under an explicit target so that
    // they stay off build scripts and procedural macros.
    let codegen = binary_rustflags(profile, memcheck || asan, &pgo, asan);
    let target_name = self::target();
    let features: Vec<&str> = if memcheck {
        vec!["--features", "slean-runtime,memcheck"]
    } else if asan {
        // an explicit target keeps the sanitizer off build scripts and procedural macros
        let mut f = vec!["--features", "slean-runtime,asan", "--target", target_name];
        f.extend(NO_MARKS_OF_FRAMES_THAT_NEVER_RETURN);
        f
    } else if !codegen.is_empty() || made_for().is_windows() || is_elsewhere() {
        let mut f = features.to_vec();
        f.extend(["--target", target_name]);
        f
    } else {
        features.to_vec()
    };
    // The binaries' codegen flags go to their builds only: the symbol scan below reads the normal build's libraries.
    let mut codegen_env: Vec<(&str, String)> = if codegen.is_empty() {
        Vec::new()
    } else {
        let flags = crate::util::base_rustflags();
        vec![(
            "RUSTFLAGS",
            format!("{flags} {}", codegen.join(" ")).trim().to_string(),
        )]
    };
    if asan {
        // (cargo itself reads it, for `-Zprofile-rustflags`: the repository's configuration says it to rustc alone)
        codegen_env.push(("RUSTC_BOOTSTRAP", "1".to_string()));
    }
    // where cargo puts the binaries
    let bin_dir = bin_dir(&target, profile, &features);
    // One binary, the multi-call `slean` (spec 004 FR26): its package is the only one whose build
    // script reads the link arguments (rewritten by the gate link's retries below), so a relink
    // recompiles no library; the tools' `main` packages and every library only see whether
    // SLEAN_INTERNAL_LINK_ARGS is set, which the symbol scan sets alike (`LIBRARIES`, which it builds).
    // (Five binaries linked one after the other used to make a toolchain build link five times.)
    const PACKAGES: [&str; 1] = ["slean-cli"];
    const LIBRARIES: [&str; 4] = TOOLCHAIN_LIBRARIES;
    let cargo_args = toolchain_cargo_args(profile, &features, &PACKAGES);
    // sccache, when installed, shares compiled crates by content (third-party crates across
    // worktrees; workspace crates within one): the coordinator, Dec 10.
    let wrapper: Vec<(&str, String)> = match (std::env::var_os("RUSTC_WRAPPER"), sccache()) {
        (None, Some(s)) => vec![("RUSTC_WRAPPER", s)],
        _ => vec![],
    };
    // spec 004 FR18: the gate profile's links (no LTO). Without LTO the generated bindings to
    // symbols that only another binary links (or none: dead in every LTO build) stay alive under
    // -rdynamic and the link fails on them. Each such symbol is PROVIDEd as an alias of a trap that
    // aborts with a message, in a linker script beside the link arguments; the list grows from the
    // link's own undefined-symbol errors (one retry per new batch). The gate's lean-tests catch a
    // live call to one; LTO builds stay strict, but for PGO's instrumented build: its counters
    // reference every function, so no dead function (nor its bindings) is dropped either.
    let traps = profile == "gate" || pgo == Pgo::Generate;
    // The link-argument file `compile` writes (`SLEAN_INTERNAL_LINK_ARGS`: the multi-call binary's, spec
    // 004 FR26), and its gate form (`gate_link_files`).
    let out = out_dir(&args);
    let base_link = out.join("link-args.txt");
    // spec 004 FR18 (vjeux Dec 11, "Please fix everything"): the C symbols slean's Rust crates
    // define, read from the rlibs of the binaries' own libraries, built here with the binaries'
    // packages, features and environment but `--lib`: nothing links, and the binaries' build
    // below reuses every library. A separate dev-profile build of the packages used to compile the
    // workspace a second time and link three throwaway binaries (13 GB). An LTO profile's rlibs
    // hold bitcode without symbol tables, so an LTO build reads the `gate` profile's.
    // spec 002 FR28/FR29: no compiled Lean code is linked: the Rust crates' symbols matter only
    // to Windows' symbol table.
    let rust_symbols = if !made_for().is_windows() {
        BTreeSet::new()
    } else {
        let mut scan: Vec<String> = toolchain_cargo_args("gate", &features, &LIBRARIES);
        // A build with its own codegen flags (thin LTO, PGO) reads the normal build's libraries (the
        // same symbols, nothing compiled twice): no codegen flags, the normal target directory and link-argument file.
        // The gate build's only codegen flag is the no-op `--cfg slean_no_crosscheck` (FR27): its
        // libraries are the binaries' own, so the scan builds them under the binaries' target and
        // flags, and the binaries' build below compiles none of them again.
        let mirror = scan_mirrors_binaries(&codegen, asan);
        let (scan_target, scan_link) = if !codegen.is_empty() && !mirror {
            let normal = root.join(format!("target/slean{}", of_platform()));
            (target.clone(), normal.join("link-args.txt"))
        } else {
            (target.clone(), base_link.clone())
        };
        let features_arg = scan
            .iter()
            .position(|a| a == "--features")
            .and_then(|i| scan.get(i + 1).cloned());
        for p in workspace_closure(&cargo, &root, &LIBRARIES, features_arg.as_deref())? {
            if !LIBRARIES.contains(&p.as_str()) {
                scan.push("-p".into());
                scan.push(p);
            }
        }
        scan.push("--lib".into());
        scan.push("--message-format=json-render-diagnostics".into());
        let mut c = Command::new(&cargo);
        if mirror {
            c.envs(codegen_env.iter().map(|(k, v)| (*k, v.as_str())));
        }
        c.current_dir(&root)
            .args(&scan)
            .envs(wrapper.iter().map(|(k, v)| (*k, v.as_str())))
            .env("CARGO_TARGET_DIR", &scan_target)
            .envs(crate::kit::variables()?)
            // The gate builds' value, which the libraries see: the build scripts of slean-frontend,
            // the tools' `main` packages and slean-leanir set their `cfg(..._linked)` when
            // SLEAN_INTERNAL_LINK_ARGS is set; slean-cli's, which reads it, runs with the binary only.
            .env("SLEAN_INTERNAL_LINK_ARGS", gate_file_name(&scan_link));
        apply_macos_deployment_target(&mut c);
        let o = c
            .stderr(std::process::Stdio::inherit())
            .output()
            .map_err(|e| e.to_string())?;
        if !o.status.success() {
            return Err("cargo build --lib of the toolchain's libraries failed".into());
        }
        rlib_symbols(&o.stdout, &root)?
    };
    if let Some(p) = std::env::var_os("SLEAN_RUST_SYMBOLS_OUT") {
        let text: String = rust_symbols.iter().map(|s| format!("{s}\n")).collect();
        std::fs::write(&p, text).map_err(|e| format!("{}: {e}", Path::new(&p).display()))?;
    }
    let link_file = write_pure_rust_link_args(&args, &out, &rust_symbols)?;
    if link_file != base_link {
        return Err(format!(
            "stdlib wrote {}, expected {}",
            link_file.display(),
            base_link.display()
        ));
    }
    // PGO's instrumented build starts from the gate's list of unresolved symbols (the same dead
    // bindings), so that its first link already PROVIDEs them.
    if pgo == Pgo::Generate {
        let mine = out.join("gate-unresolved.txt");
        let normal = root.join(format!("target/slean{}/gate-unresolved.txt", of_platform()));
        if !mine.exists() && normal.exists() {
            std::fs::copy(&normal, &mine).map_err(|e| format!("{}: {e}", mine.display()))?;
        }
    }
    let link_file = if traps {
        gate_link_files(&cc_for_trap(&args)?, &base_link)?
    } else {
        base_link.clone()
    };
    // The same packages, features and environment in every invocation (so the shared crates
    // build once), but one binary at a time: their thin-LTO links take ~23 GB each, and three at
    // once thrashed a 98 GB machine (Dec 10).
    // spec 035 FR10: the binary's link also writes slean's `libleanshared` (`.so`, `.dylib` on
    // macOS, FR7) beside the link arguments, linked by the wrapper from the same objects; `cargo
    // rustc` gives the binary alone that linker (one package: slean-version's features named
    // through slean-cli).
    let shared_out =
        (shared_mode == SharedFrom::Link).then(|| out.join(crate::shared_lib::soname()));
    let own_shared = shared_mode == SharedFrom::Own;
    let linker_wrapper = out.join(crate::shared_lib::wrapper_file());
    // spec 035 FR10 on Windows: the wrapper links with the C compiler driver rustc would have run
    // (llvm-mingw's clang: `CARGO_TARGET_..._LINKER`, else `--cc`, `CC`, `clang`).
    let elsewhere_or_windows = made_for().is_windows() || is_elsewhere();
    let elsewhere = crate::kit::variables()?;
    let wraps = shared_out.is_some() || own_shared;
    let wrapper_cc = (elsewhere_or_windows && wraps).then(|| {
        let variable = crate::kit::linker_variable(made_for());
        let given = elsewhere.iter().find(|(name, _)| *name == variable);
        given
            .map(|(_, linker)| linker.to_string_lossy().into_owned())
            .or_else(|| std::env::var(variable).ok())
            .map_or_else(|| clang(&args), Ok)
    });
    let wrapper_cc = wrapper_cc.transpose()?;
    if wraps {
        let exe = std::env::current_exe().map_err(|e| e.to_string())?;
        let _ = std::fs::remove_file(&linker_wrapper);
        crate::util::symlink_any(&exe, &linker_wrapper)
            .map_err(|e| format!("{}: {e}", linker_wrapper.display()))?;
    }
    let build = |args: &[String], bin_args: &[String]| -> Result<(bool, String), String> {
        let mut c = Command::new(&cargo);
        c.current_dir(&root)
            .args(args)
            .args(bin_args)
            .envs(wrapper.iter().map(|(k, v)| (*k, v.as_str())))
            .env("CARGO_TARGET_DIR", &target)
            .envs(codegen_env.iter().map(|(k, v)| (*k, v.as_str())))
            .envs(elsewhere.iter().map(|(k, v)| (k, v)))
            .envs(shared_out.iter().map(|p| (crate::shared_lib::OUT_ENV, p)))
            .envs(wrapper_cc.iter().map(|c| (crate::shared_lib::CC_ENV, c)))
            .env("SLEAN_INTERNAL_LINK_ARGS", &link_file);
        apply_macos_deployment_target(&mut c);
        if !traps {
            let s = c.status().map_err(|e| e.to_string())?;
            return Ok((s.success(), String::new()));
        }
        let o = c.output().map_err(|e| e.to_string())?;
        let err = String::from_utf8_lossy(&o.stderr).to_string();
        print!("{}", String::from_utf8_lossy(&o.stdout));
        eprint!("{err}");
        Ok((o.status.success(), err))
    };
    // The toolchain's one binary, by its cargo name and its name in the toolchain: `slean` is every
    // tool (spec 004 FR26), the others being links to it in the toolchain's `bin`.
    let binaries: &[(&str, &str)] = &[("slean", "lean")];
    let steps: Vec<(String, Vec<String>, Vec<String>)> = binaries
        .iter()
        .map(|(bin, _)| {
            let mut bin_args = vec!["--bin".to_string(), bin.to_string()];
            let mut a = cargo_args.clone();
            if shared_out.is_some() {
                a[0] = "rustc".to_string();
                bin_args.extend([
                    "--".to_string(),
                    "-C".to_string(),
                    format!("linker={}", linker_wrapper.display()),
                ]);
            }
            (bin.to_string(), a, bin_args)
        })
        .collect();
    let own_shared = own_shared
        .then(|| {
            let dir = self::bin_dir(&own_shared_target(&target), profile, &features);
            let library = dir.join(OWN_SHARED);
            let mut c = own_shared_command(&cargo, &target, (profile, &features), &pgo);
            c.current_dir(&root)
                .arg(format!("linker={}", linker_wrapper.display()))
                .envs(wrapper.iter().map(|(k, v)| (*k, v.as_str())))
                .envs(elsewhere.iter().map(|(k, v)| (k, v)))
                .envs(wrapper_cc.iter().map(|c| (crate::shared_lib::CC_ENV, c)))
                .env(crate::shared_lib::KEEP_ENV, &library)
                .env("SLEAN_INTERNAL_LINK_ARGS", &link_file);
            OwnShared::start(c, library, &root, &cargo)
        })
        .transpose()?;
    let started = std::time::SystemTime::now();
    for (name, a, b) in &steps {
        let (ok, err) = build(a, b)?;
        if !ok {
            if traps {
                let _ = gate_add_unresolved(&link_file, &err)?;
                check_gate_unresolved(&out)?;
            }
            return Err(format!("cargo build of {name} ({}) failed", profile));
        }
    }
    // spec 006 FR15: hard-fail if gate-unresolved.txt holds any unresolved symbols (even stale
    // entries from an earlier run) so missing Rust exports can never silently link as traps.
    check_gate_unresolved(&out)?;
    let built: Vec<(PathBuf, &str)> = binaries
        .iter()
        .map(|(bin, name)| (bin_dir.join(made_for().program(bin)), *name))
        .collect();
    for (path, name) in &built {
        eprintln!("{name}: {}", path.display());
    }
    if let Some(units) = units_since(&bin_dir.join("incremental"), "slean_lean-", started) {
        eprintln!("{units}");
    }
    if args.has("programs-only") {
        return own_shared.map_or(Ok(()), |library| library.finish().map(drop));
    }
    // spec 035 FR10: a binary cargo did not relink (nothing changed) kept the library its link
    // wrote; a library missing or older than the binary (a build before the wrapper), or that isn't of
    // this binary's link (FR50), is written by one more link of the binary, its package's source touched
    // so that cargo relinks it.
    if let Some(shared) = &shared_out {
        let mtime = |p: &Path| std::fs::metadata(p).and_then(|m| m.modified()).ok();
        // (for macOS rustc strips the binary once its linker, and so the library, is done: every build made both twice)
        if mtime(shared).is_some_and(|written| written >= started) {
            touched(shared)?;
        }
        let stale = |exe: &Path| match (mtime(shared), mtime(exe)) {
            (Some(s), Some(e)) => s < e,
            _ => true,
        };
        let own = |exe: &Path| crate::whole_library::is_kept(shared, exe);
        if built.iter().any(|(exe, _)| stale(exe) || !own(exe)) {
            touched(&root.join("engines/slean-cli/src/main.rs"))?;
            for (name, a, b) in &steps {
                let (ok, _) = build(a, b)?;
                if !ok {
                    return Err(format!("cargo build of {name} ({profile}) failed"));
                }
            }
        }
    }
    // spec 035 DEC-9: nothing of a stock release (its headers, sources and `lean.mk` are the
    // vendored sources').
    let toolchain = assemble_standalone_toolchain(&built, &toolchain_dir)?;
    // spec 035 FR10: slean's libraries in place of stock Lean's (Linux and macOS): its
    // libleanshared for every Lean version (this link's, or a build's of its own), its static
    // runtime in place of the stock static libraries for the default one.
    let mut runtime = None;
    let shared = match (&shared_out, own_shared) {
        (Some(s), _) => {
            if !s.is_file() {
                return Err(format!(
                    "spec 035 FR10: the binary's link wrote no {}",
                    s.display()
                ));
            }
            Some(s.clone())
        }
        (None, Some(p)) => {
            let (library, made) = p.finish()?;
            let lacks = crate::shared_lib::lacks(&library, &toolchain.join("bin/lean"))?;
            if let [first, ..] = &lacks[..] {
                return Err(format!(
                    "spec 035 FR10: slean's libleanshared lacks {} name(s) that the binary exports: {first}, ...",
                    lacks.len()
                ));
            }
            runtime = made;
            Some(library)
        }
        // A checked build's programs that import Lean load the library of the toolchain in `target/`, of these sources, which is
        // made where there's none: a toolchain without one is no toolchain (spec 040 FR117), and stock Lean's in its place had
        // half of a check's programs run stock Lean's code.
        (None, None) if memcheck || asan => {
            let usual = crate::tcb::toolchain(&root, true)?;
            Some(usual.join("lib/lean").join(crate::shared_lib::soname()))
        }
        (None, None) => None,
    };
    if let Some(so) = &shared {
        let rt = match runtime {
            Some(made) => made,
            None => build_rt_static(&cargo, &root, memcheck || asan)?,
        };
        crate::shared_lib::replace_stock_libs(&toolchain, so, Some(&rt))?;
    }
    if made_for().is_windows() {
        // spec 035 FR11: install `libslean_rt_static.a` plus LLVM-MinGW's `libntdll.a` and
        // `libsynchronization.a` so `leanc.exe` and `lake.exe build` link native Windows
        // executables with zero external Visual Studio or MinGW installation.
        let dst = toolchain
            .join("lib/lean")
            .join(crate::shared_lib::RT_STATIC);
        if shared.is_none() {
            let rt = build_rt_static(&cargo, &root, false)?;
            std::fs::copy(&rt, &dst)
                .map_err(|e| format!("{} -> {}: {e}", rt.display(), dst.display()))?;
        }
        let cc = clang(&args)?;
        for lib in ["libntdll.a", "libsynchronization.a"] {
            let dst = toolchain.join("lib").join(lib);
            if !dst.is_file()
                && let Some(dir) = cc_lib_dir(&cc, lib)
                && dir.join(lib).is_file()
            {
                std::fs::copy(dir.join(lib), &dst).map_err(|e| {
                    format!("{} -> {}: {e}", dir.join(lib).display(), dst.display())
                })?;
            }
        }
    }
    let bad = crate::c_math::problems(&toolchain)?;
    if !bad.is_empty() {
        return Err(bad.join("\n"));
    }
    // Links to it: slean-rt's `IO.appPath` names the tool started. On Windows, copies of a program
    // that starts it (spec 035 FR38).
    let bin = toolchain.join("bin");
    if made_for().is_windows() {
        place_starters(&bin, MULTICALL_TOOLS, &build_starter(&cargo, &root)?)?;
    } else {
        link_tools(&bin, MULTICALL_TOOLS, "lean")?;
    }
    // spec 004 FR31: Lean's core. With --library-from-source, the library built again from its
    // sources by this toolchain, each module's `.slean` (a release's input); else the core as one
    // file, from the user's cache, built once by this toolchain when the cache has none.
    if let Some(from) = args.value("library-from") {
        crate::library_src::wait_for(Path::new(from))?;
        let n = crate::library_src::install_from(
            &PathBuf::from(from).join("lib/lean"),
            &toolchain.join("lib/lean"),
        )?;
        if is_elsewhere() {
            crate::library_src::take_archives(Path::new(from), &toolchain)?;
        }
        eprintln!(
            "library: {n} modules from {from}, built there from the same sources (spec 004 FR31)"
        );
    } else if args.has("library-from-source") {
        // --library-src DIR: a release's `src` directory already at hand (a toolchain's
        // `src/lean`), in place of the pinned sources.
        let src = match args.value("library-src") {
            Some(d) => PathBuf::from(d),
            None => crate::lean_src::ensure()?.join("src"),
        };
        let out = crate::library_src::out_dir(&root);
        let b = crate::library_src::build_and_install(
            &toolchain,
            &src,
            &out,
            args.has("every-platform"),
        )?;
        eprintln!(
            "library: {} modules built from {} in {:.0} s (spec 004 FR31)",
            b.modules,
            src.display(),
            b.seconds
        );
    } else {
        match crate::dev_core::install(&toolchain, args.has("library"))? {
            crate::dev_core::Got::Cached(entry) => {
                eprintln!(
                    "library: Lean's core from {} (spec 004 FR31)",
                    entry.display()
                )
            }
            crate::dev_core::Got::StandIn(entry) => eprintln!(
                "library: Lean's core from {}, which another compiler made of the same sources (this one's own: --library, spec 004 FR81)",
                entry.display()
            ),
            crate::dev_core::Got::Built {
                entry,
                modules,
                seconds,
            } => eprintln!(
                "library: Lean's core, {modules} modules built from the vendored sources in {seconds:.0} s, kept in {} (spec 004 FR31)",
                entry.display()
            ),
        }
    }
    let host = is_elsewhere().then(|| args.value("library-from")).flatten();
    // spec 035 FR50: (a checked build has the usual toolchain's library, which is whole)
    if let Some(library) = shared.filter(|_| !(memcheck || asan)) {
        let cc = if made_for().is_windows() {
            clang(&args)?
        } else {
            String::new()
        };
        // (a release's as its packs are, others quickly: 13 s and 2 s)
        let level = match args.has("lto") || pgo != Pgo::Off {
            true => crate::whole_library::RELEASE_LEVEL,
            false => 3,
        };
        crate::whole_library::complete(&library, &toolchain, host.map(Path::new), (&cc, level))?;
    }
    // spec 015 FR18: what a user's library gets Lean's names from, on a system whose libraries say whose each name is
    if made_for().is_mac() {
        crate::mac_doors::add(&toolchain, host.map_or(&toolchain, Path::new))?;
    }
    eprintln!(
        "toolchain: {} (`elan toolchain link slean {}`, then `lean +slean` / `lake +slean`)",
        toolchain.display(),
        toolchain.display()
    );
    // spec 017 FR9: leanchecker frees its import's regions after every value reaching them;
    // checking a module with imports exits 0 (a dangling value crashed it at teardown). Not the
    // instrumented build's, which would leave its counts in this directory.
    let bin = toolchain.join("bin");
    let path = std::env::var_os("PATH").unwrap_or_default();
    let mut paths = vec![bin.clone()];
    paths.extend(std::env::split_paths(&path));
    let lc_name = made_for().program("leanchecker");
    let lib_lean = toolchain.join("lib/lean");
    let has_init_lib = lib_lean.join(slean_pack::install::CORE).is_file()
        || lib_lean.join("Init/Data/Nat/Basic.slean").is_file()
        || lib_lean.join("Init/Data/Nat/Basic.olean").is_file();
    let runs = pgo != Pgo::Generate && !is_elsewhere();
    let has_leanchecker = bin.join(&lc_name).exists() && has_init_lib && runs;
    let st = if !has_leanchecker {
        None
    } else {
        Some(
            slean_oracle::toolchain::users_command(bin.join(&lc_name))
                .arg("Init.Data.Nat.Basic")
                .env(
                    "PATH",
                    std::env::join_paths(paths).map_err(|e| e.to_string())?,
                )
                .stdout(std::process::Stdio::null())
                .status()
                .map_err(|e| format!("leanchecker: {e}"))?,
        )
    };
    if let Some(st) = st
        && !st.success()
    {
        return Err(format!(
            "spec 017 FR9: `leanchecker Init.Data.Nat.Basic` with the new toolchain: {st}"
        ));
    }
    // The profile the toolchain was built with: the startup check judges only a gate build.
    std::fs::write(toolchain.join("slean-profile.txt"), format!("{profile}\n"))
        .map_err(|e| e.to_string())?;
    let trained_on = match &pgo {
        Pgo::Use(profile) => Some(training::trained_on(profile)?.unwrap_or_default()),
        _ => None,
    };
    util::write_build_stamp(&toolchain, &util::repo_root(), "all-rust", trained_on)?;
    Ok(())
}

/// `cargo xtask slean --pgo` (spec 004 FR21): the instrumented build (`--pgo-generate`), a
/// training run of it, the merge of its profiles with the Rust toolchain's `llvm-profdata`
/// (rustup's `llvm-tools` component: rustc's LLVM), and the optimized build (`--pgo-use`):
/// target/slean-pgo-toolchain. The training elaborates every eighth file of lean4's tests/elab
/// (by name), so the benchmarks (lean-bench, tests/elab_bench) stay out of it.
fn build_slean_pgo(args: &Args, raw: &[String]) -> Result<(), String> {
    if ["pgo-generate", "pgo-use", "memcheck", "asan"]
        .iter()
        .any(|f| args.has(f))
    {
        return Err(
            "--pgo makes its own --pgo-generate and --pgo-use builds, without --memcheck or --asan"
                .into(),
        );
    }
    let root = util::repo_root();
    // (as they are now: who edits them while it trains gets no build with the profile)
    let sources = util::source_key(&root)?;
    let profdata_tool = llvm_profdata(&root)?;
    let base: Vec<String> = raw
        .iter()
        .filter(|a| *a != "--pgo" && *a != "--prune-pgo-gen")
        .cloned()
        .collect();
    // (the training files first: without them the instrumented build and its library are for nothing)
    let tests = training::tests_dir(&root, crate::release::LEAN_VERSION);
    training::files(&tests)?;
    let mut generate = base.clone();
    generate.push("--pgo-generate".into());
    build_slean(generate.into_iter())?;

    let dir = root.join("target/pgo");
    let raw_dir = dir.join("raw");
    let lean = root.join("target/slean-pgo-gen-toolchain/bin/lean");
    // Lightweight `lean` training runs use ~200 MB each (unlike Cargo's thin-LTO link that caps
    // CI at `--jobs 3`), so fan them out across all available cores unless a higher `--jobs` is
    // already given.
    let jobs = match args.value("jobs") {
        Some(_) => {
            util::jobs(args, 256 * slean_oracle::room::MIB).max(training::every_core().min(16))
        }
        None => util::jobs(args, 256 * slean_oracle::room::MIB),
    };
    training::train(&[lean.into_os_string()], &tests, &raw_dir, jobs)?;
    let profdata = dir.join("slean.profdata");
    training::merge(&profdata_tool, &raw_dir, &profdata, &sources)?;
    if args.has("prune-pgo-gen") {
        prune_pgo_gen_dirs(&root, &raw_dir);
    }
    let generated = root.join("target/slean-pgo-gen-toolchain");
    let optimized = pgo_optimized_args(&base, &profdata, &generated);
    build_slean(optimized.into_iter())?;
    // The instrumented toolchain, whose library the optimized build took (`--library-from`), goes
    // last.
    if args.has("prune-pgo-gen") {
        let _ = std::fs::remove_dir_all(&generated);
    }
    Ok(())
}

/// spec 004 FR21, FR31: the optimized build's arguments, `base` (`xtask slean --pgo`'s, less
/// `--pgo`) with the merged profile: a build of the library from source takes the library the
/// instrumented build `generated` just built from the same sources (`--library-from`), in place of
/// building it again (`--library-from-source`, and the sources it names, `--library-src DIR`).
fn pgo_optimized_args(base: &[String], profdata: &Path, generated: &Path) -> Vec<String> {
    let from_source = base.iter().any(|a| a == "--library-from-source");
    let mut out = Vec::new();
    let mut it = base.iter();
    while let Some(a) = it.next() {
        if from_source && a == "--library-from-source" {
            continue;
        }
        if from_source && a == "--library-src" {
            it.next();
            continue;
        }
        out.push(a.clone());
    }
    if from_source {
        out.push("--library-from".into());
        out.push(generated.display().to_string());
    }
    out.push("--pgo-use".into());
    out.push(profdata.display().to_string());
    out
}

/// Drops the instrumented PGO build directories and raw profiles once `slean.profdata` is merged,
/// keeping peak disk usage bounded on CI runners (`--prune-pgo-gen`, spec 035 DEC-7); the
/// instrumented toolchain goes once the optimized build took its library.
fn prune_pgo_gen_dirs(root: &Path, raw_dir: &Path) {
    for p in [
        root.join("target/pgo-gen"),
        root.join("target/slean-pgo-gen"),
        raw_dir.to_path_buf(),
    ] {
        if p.exists() {
            let _ = std::fs::remove_dir_all(&p);
        }
    }
}

/// The `llvm-profdata` of rustc's LLVM (rustup's `llvm-tools`), after checking that the C compiler
/// has the same LLVM major version (its profiles must be readable by both).
pub(crate) fn llvm_profdata(root: &Path) -> Result<PathBuf, String> {
    let run = |cmd: &str, args: &[&str]| -> Result<String, String> {
        let o = Command::new(cmd)
            .args(args)
            .current_dir(root)
            .output()
            .map_err(|e| format!("{cmd}: {e}"))?;
        Ok(String::from_utf8_lossy(&o.stdout).into_owned())
    };
    let major = |text: &str, prefix: &str| -> Option<String> {
        let rest = &text[text.find(prefix)? + prefix.len()..];
        Some(rest.split('.').next()?.trim().to_string())
    };
    let rustc = run("rustc", &["-vV"])?;
    let cc = std::env::var("CC").unwrap_or_else(|_| "clang".into());
    let clang = run(&resolve_cc(&cc), &["--version"])?;
    let (r, c) = (
        major(&rustc, "LLVM version: "),
        major(&clang, "clang version "),
    );
    if r.is_none() || r != c {
        return Err(format!(
            "PGO needs rustc and {cc} on one LLVM major version (rustc: {r:?}, {cc}: {c:?})"
        ));
    }
    let sysroot = run("rustc", &["--print", "sysroot"])?;
    let p = PathBuf::from(sysroot.trim())
        .join("lib/rustlib")
        .join(Platform::host().map_or(target(), Platform::triple))
        .join("bin/llvm-profdata");
    if p.is_file() {
        Ok(p)
    } else {
        Err(format!(
            "{}: missing (`rustup component add llvm-tools`)",
            p.display()
        ))
    }
}

/// spec 035 FR10: where a build's libleanshared comes from.
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
enum SharedFrom {
    /// The binary's own link, done again as a shared library by the wrapper (a PIC build).
    Link,
    /// A build of its own ([`OwnShared`]): the binary's objects, of a non-PIC build (spec 004 FR22) or
    /// compiled for an executable, cannot be linked into a shared library.
    Own,
    /// Not of this build: another platform or PGO's instrumented build, which only trains, has none, and a checked build has that
    /// of the usual toolchain.
    NotHere,
}

/// Whether a build's executable objects cannot be re-linked into `libleanshared.so` (`nonpic`:
/// static relocation model on x86-64 Linux; `linux_lto`: thin LTO/PGO on Linux, including
/// aarch64 where LLVM relaxes executable `thread_local!` to `R_AARCH64_TLSLE_*`).
fn needs_own_shared(nonpic: bool, linux_lto: bool) -> bool {
    nonpic || linux_lto
}

/// Where cargo puts the binaries of a build given `features` (its feature and target arguments):
/// under the host triple when they name a `--target`. The memcheck build names none, and since its
/// codegen flags were no longer empty (`--cfg slean_no_crosscheck`), the binary was looked for
/// under the triple: `release-debug/slean -> .../lean.tmp: No such file or directory`.
fn bin_dir(target: &Path, profile: &str, features: &[&str]) -> PathBuf {
    if features.contains(&"--target") {
        target.join(self::target()).join(profile)
    } else {
        target.join(profile)
    }
}

/// [`SharedFrom`] for a toolchain build: `nonpic` (static relocation model), `lto_or_pgo` (`--lto`
/// or a PGO build), `pgo_generate` (PGO's instrumented build), `checked` (a memcheck or asan
/// build).
fn shared_mode(nonpic: bool, lto_or_pgo: bool, pgo_generate: bool, checked: bool) -> SharedFrom {
    shared_from(
        needs_own_shared(nonpic, made_for().is_linux() && lto_or_pgo),
        pgo_generate || checked,
    )
}

/// [`SharedFrom`] for a build (`nonpic`: its binaries cannot be re-linked into a shared library;
/// `instrumented`: PGO's instrumented build, which only trains, or a memcheck or asan build, whose
/// thin-LTO `release-debug` objects take local-exec thread-local storage on Linux, which no shared
/// library can hold: `R_X86_64_TPOFF32 ... cannot be used with -shared` failed every `--memcheck`
/// build's link) on this platform.
fn shared_from(nonpic: bool, instrumented: bool) -> SharedFrom {
    if Platform::host().is_none() || instrumented {
        SharedFrom::NotHere
    } else if nonpic {
        SharedFrom::Own
    } else {
        SharedFrom::Link
    }
}

/// spec 035 FR10: the build of the libleanshared of a build whose binary's objects can't be linked into one
/// ([`SharedFrom::Own`]): the package `slean-shared`, compiled as the binary is, by the same optimizer with the same profile
/// (`profile`, `features`, `pgo`), but position-independent, in a target directory of its own below the binary's, `target`.
/// Its linker, the wrapper ([`crate::shared_lib`]), is the last argument, and the caller's to add.
///
/// (Until Dec 23 the library was the gate build's, whose crates are optimized each for itself: a program that imports Lean,
/// whose own code is little, ran slean's a quarter slower than `lean` does.)
fn own_shared_command(
    cargo: &str,
    target: &Path,
    (profile, features): (&str, &[&str]),
    pgo: &Pgo,
) -> Command {
    let mut args = toolchain_cargo_args(profile, features, &["slean-shared"]);
    args[0] = "rustc".to_string();
    args.extend(["--lib", "--", "-C"].map(String::from));
    let flags = format!(
        "{} {}",
        crate::util::base_rustflags(),
        library_rustflags(pgo).join(" ")
    );
    let mut c = Command::new(cargo);
    c.args(&args)
        .env("CARGO_TARGET_DIR", own_shared_target(target))
        .env("RUSTFLAGS", flags.trim());
    c
}

fn own_shared_target(target: &Path) -> PathBuf {
    target.join("shared")
}

/// The file that cargo makes of the package `slean-shared`.
const OWN_SHARED: &str = "libslean_shared.so";

/// spec 035 FR10: what such a build needs besides its binary: libleanshared ([`own_shared_command`]) and the static runtime
/// ([`build_rt_static`]).
struct OwnShared {
    command: Command,
    build: std::process::Child,
    library: PathBuf,
    /// What's touched so that cargo links it again.
    source: PathBuf,
    /// The static runtime's build, where it runs beside too.
    runtime: Option<slean_base::thread::JoinHandle<Result<PathBuf, String>>>,
}

/// Its process group.
fn group(build: &std::process::Child) -> i32 {
    // fits: a process's id
    build.id() as i32
}

/// What each of the two builds holds at most: measured, two beside one another 44 GiB, each link 19 of them.
const BUILD: u64 = 24 * slean_oracle::room::GIB;

impl OwnShared {
    /// Starts it, `build`, which makes `library`: beside the binary's build where the machine has the memory and the
    /// processors for both, whose longest part is one crate each, and before it elsewhere (GitHub's runners). (Each of the
    /// three has a target directory of its own, so that none waits for Cargo's lock of another's.)
    fn start(
        mut command: Command,
        library: PathBuf,
        root: &Path,
        cargo: &str,
    ) -> Result<OwnShared, String> {
        let two = slean_oracle::machine::cpus() >= 32;
        let beside = slean_oracle::room::at_once(BUILD, if two { 2 } else { 1 }) == 2;
        eprintln!(
            "slean: its libleanshared is a build of its own (spec 035 FR10): building it {}",
            if beside { "beside the binary" } else { "first" }
        );
        // (with what it starts, it ends with this process)
        process::install_signal_handlers();
        let build = Self::begun(&mut command)?;
        let runtime = beside.then(|| {
            let (cargo, root) = (cargo.to_string(), root.to_path_buf());
            slean_base::thread::spawn(move || build_rt_static(&cargo, &root, false))
        });
        let mut this = OwnShared {
            command,
            build,
            library,
            source: root.join("engines/slean-shared/src/lib.rs"),
            runtime,
        };
        if !beside {
            this.wait()?;
        }
        Ok(this)
    }

    fn begun(command: &mut Command) -> Result<std::process::Child, String> {
        let build = util::own_process_group(command).spawn();
        let build = build.map_err(|e| format!("{}: {e}", command.get_program().display()))?;
        process::track_group(group(&build));
        Ok(build)
    }

    fn wait(&mut self) -> Result<(), String> {
        let ended = self.build.wait().map_err(|e| e.to_string())?;
        process::untrack_group(group(&self.build));
        ended.success().then_some(()).ok_or(format!(
            "spec 035 FR10: the build of slean's libleanshared failed ({ended})"
        ))
    }

    /// The library, once it's there, and the runtime if that's made too.
    fn finish(mut self) -> Result<(PathBuf, Option<PathBuf>), String> {
        self.wait()?;
        // (cargo gave out one of an earlier build, whose link isn't there any more, FR50)
        if !crate::whole_library::is_kept(&self.library, &self.library) {
            touched(&self.source)?;
            self.build = Self::begun(&mut self.command)?;
            self.wait()?;
        }
        let runtime = self.runtime.take().map(|t| t.join().unwrap());
        eprintln!("libleanshared: {}", self.library.display());
        Ok((self.library.clone(), runtime.transpose()?))
    }
}

/// A build that ends early leaves none running.
impl Drop for OwnShared {
    fn drop(&mut self) {
        if let Ok(None) = self.build.try_wait() {
            util::kill_process_group(&mut self.build);
            let _ = self.wait();
        }
    }
}

/// spec 035 FR10: slean's static runtime for the toolchain's `lib/lean`, `cargo build --release -p
/// slean-rt-static --features abi`: no codegen flags of the binary's (PGO, LTO), so that any C
/// toolchain links it. On Linux it takes initial-exec thread-local storage (spec 010 FR30): its
/// position-independent code would otherwise reach every thread-local through a `__tls_get_addr`
/// call, which the linker relaxes away in an executable only after the allocator's fast paths were
/// compiled around it (three to four registers saved on every allocation and free). The flag is
/// unstable, so this one build sets RUSTC_BOOTSTRAP, in a target directory of its own
/// (`target/rt-static`) so that its flags never rebuild the tree's other release builds.
/// `xtask rt-tests` and `rt-bench` build and link this same archive (spec 010 FR30), so that they
/// measure the runtime the toolchain ships. The one of a `checked` build (`--memcheck`, `--asan`) checks its programs'
/// memory too (spec 003 FR10; without the sanitizer, which only a program linked by rustc has).
pub(crate) fn build_rt_static(cargo: &str, root: &Path, checked: bool) -> Result<PathBuf, String> {
    let (mut cmd, _) = rt_static_command(cargo, root, checked);
    cmd.envs(crate::kit::variables()?);
    let st = cmd.status().map_err(|e| format!("{cargo}: {e}"))?;
    if !st.success() {
        return Err("cargo build -p slean-rt-static failed".into());
    }
    let archive = rt_static_archive(root, checked);
    // spec 035 FR47: the programs linked with it can have a library of the user's that's written in Rust, too
    crate::rt_names::make_ours(&archive)?;
    // spec 010 FR67: and call the C library's math functions. (An archiver writes the index anew, by the names that are there now.)
    crate::c_math::drop_from_archive(&archive)?;
    crate::older_c::check(&archive)?;
    // spec 010 FR25: a declaration without `#[abi]` in the runtime's own code calls what has the name in C, which can be a user's function
    let its = crate::symbols::Library::read(&archive)?;
    crate::library_src::names_of_its_own(&archive, &its, &its)?;
    Ok(archive)
}

/// [`build_rt_static`]'s archive in the tree at `root`.
pub(crate) fn rt_static_archive(root: &Path, checked: bool) -> PathBuf {
    let target = rt_static_target(root, checked);
    let out_dir = if made_for().is_windows() || is_elsewhere() {
        target.join(self::target()).join("release")
    } else {
        target.join("release")
    };
    out_dir.join(crate::shared_lib::RT_STATIC)
}

fn rt_static_target(root: &Path, checked: bool) -> PathBuf {
    if is_elsewhere() {
        return elsewhere_target(root).join("rt-static");
    }
    let name = if checked {
        "rt-static-memcheck"
    } else {
        "rt-static"
    };
    root.join("target").join(name)
}

/// [`build_rt_static`]'s cargo command and target directory.
pub(crate) fn rt_static_command(cargo: &str, root: &Path, checked: bool) -> (Command, PathBuf) {
    let target = rt_static_target(root, checked);
    let mut cmd = Command::new(cargo);
    cmd.current_dir(root)
        .args([
            "build",
            "--release",
            "-p",
            "slean-rt-static",
            "--features",
            if checked { "abi,memcheck" } else { "abi" },
        ])
        .env("CARGO_TARGET_DIR", &target)
        .env_remove("RUSTFLAGS")
        .env_remove("CARGO_ENCODED_RUSTFLAGS");
    if made_for().is_windows() || is_elsewhere() {
        cmd.args(["--target", self::target()]);
    }
    // (of the binary's flags, what a release's build calls this machine's directories: the archive ships)
    let binary_s = std::env::var("RUSTFLAGS").unwrap_or_default();
    let mut flags = path_maps_of(&binary_s);
    if initial_exec_tls() {
        flags.insert(0, "-Ztls-model=initial-exec");
        cmd.env("RUSTC_BOOTSTRAP", "1");
    }
    let of_the_processor = of_the_processor();
    flags.extend(of_the_processor.iter().map(String::as_str));
    if !flags.is_empty() {
        cmd.env("CARGO_ENCODED_RUSTFLAGS", flags.join("\x1f"));
    }
    apply_macos_deployment_target(&mut cmd);
    (cmd, target)
}

/// Those of the flags `rustflags` that map the paths of a build's machine to a release's names
/// ([`crate::release::names_no_path_here`]).
fn path_maps_of(rustflags: &str) -> Vec<&str> {
    let is_map = |f: &&str| f.starts_with("--remap-path-prefix=");
    rustflags.split_whitespace().filter(is_map).collect()
}

/// spec 010 FR30: whether the static runtime archive takes initial-exec thread-local storage
/// (glibc's and musl's executables, and shared libraries loaded with them).
fn initial_exec_tls() -> bool {
    made_for().is_linux()
}

/// spec 004 FR31, spec 035 DEC-9: writes `out/link-args.txt` for the pure-Rust link of
/// `slean` with zero stock Lean archives, zero C, and zero `.ir`.
fn write_pure_rust_link_args(
    args: &Args,
    out: &Path,
    rust_symbols: &BTreeSet<String>,
) -> Result<PathBuf, String> {
    std::fs::create_dir_all(out).map_err(|e| format!("{}: {e}", out.display()))?;
    let mut lines = Vec::new();
    if made_for().is_windows() {
        let cc = clang(args)?;
        let symtab = build_win_symtab(&cc, out, &[], rust_symbols, &BTreeSet::new())?;
        lines.push(symtab.display().to_string());
        lines.push(windows_manifest(out)?.display().to_string());
    }
    // On Linux aarch64, `linux_uses_lld()` returns true when `ld.lld` is on PATH (e.g. PGO's LLVM
    // bin) so `gate_link_files` appends `-Wl,--error-limit=0`; pass `-fuse-ld=lld` so `cc` links
    // with lld instead of GNU ld.bfd (spec 035 FR4, DEC-9).
    if made_for() == Platform::LinuxAarch64 && ld_lld_on_path() {
        lines.push("-fuse-ld=lld".into());
    }
    let linker = linker_of(made_for());
    lines.extend(pure_rust_link_flags(linker));
    // spec 002 FR29: the export glue's calls to initializers pure Rust needs none of resolve to a
    // no-op, bound only where nothing else defines them ([`noop_initializer_args`]).
    let syms = crate::abi_gen::noop_initializers()?;
    lines.extend(noop_initializer_args(linker, &syms, out)?);
    let link_file = out.join("link-args.txt");
    write_if_changed(&link_file, &(lines.join("\n") + "\n"))?;
    Ok(link_file)
}

/// spec 004 FR31, spec 035 DEC-9: assembles a standalone slean toolchain directory with ZERO stock
/// Lean base: installs `bin/lean`, creates `lib/lean`, and populates `include/lean`, `src/lean`,
/// `share/lean/lean.mk`, `bin/leanmake`, and `LICENSE` from the version's pinned source tarball
/// (`lean_src::ensure` + `release_src::install`).
fn assemble_standalone_toolchain(built: &[(PathBuf, &str)], dir: &Path) -> Result<PathBuf, String> {
    let bin = dir.join("bin");
    let lib_lean = dir.join("lib/lean");
    std::fs::create_dir_all(&bin).map_err(|e| format!("{}: {e}", bin.display()))?;
    std::fs::create_dir_all(&lib_lean).map_err(|e| format!("{}: {e}", lib_lean.display()))?;
    for (from, name) in built {
        let exe_name = made_for().program(name);
        let tmp = bin.join(format!("{exe_name}.tmp"));
        std::fs::copy(from, &tmp)
            .map_err(|e| format!("{} -> {}: {e}", from.display(), tmp.display()))?;
        let dst = bin.join(&exe_name);
        if cfg!(windows) {
            let _ = std::fs::remove_file(&dst);
        }
        std::fs::rename(&tmp, &dst).map_err(|e| e.to_string())?;
    }
    let platform = made_for();
    let lean_source = crate::lean_src::ensure()?;
    crate::release_src::install(
        &lean_source,
        dir,
        crate::lean_src::DEFAULT_LEAN_VERSION,
        platform,
    )?;
    // spec 035 FR11 (perf-db, small change): on Windows the toolchain carries LLVM-MinGW's C toolchain
    // and runtime DLLs, as its release does: its binaries load libunwind and libc++ from `bin`, and
    // `leanc` (the library's static archives, users' executables) runs `bin/clang.exe` and links
    // `lib/lean/libleanmanifest.a`.
    if platform.is_windows() {
        crate::release_src::install_windows_c_toolchain(dir, &lean_source)?;
    }
    Ok(dir.to_path_buf())
}

/// The toolchain's tools that the multi-call `lean` also is (spec 004 FR26), each a link to it in
/// `bin`, or on Windows a program that starts it (spec 035 FR38) (slean-cli's `TOOLS`).
pub const MULTICALL_TOOLS: &[&str] = &[
    // CaDiCaL's command-line application, in place of the release's binary (spec 028 DEC-3).
    "cadical",
    "lake",
    "leanc",
    "leanexport",
    "leanchecker",
    "leanir",
    // Lean's `leanmake` script, ported into the binary (spec 035 FR4): no shell script ships.
    "leanmake",
    // leanprover-community/repl's executable (spec 034 FR12): `lean repl`.
    "repl",
    // Lake's module archive tool, a port of leangz 0.1.20 (slean-leantar), in place of the
    // release's binary.
    "leantar",
    // slean by its own name (spec 004 FR26): `slean check`, `slean repl`, `slean gc`, and `lean` otherwise.
    "slean",
];

/// Makes each of `tools` in `bin` a link to `target` in the same directory (replacing whatever
/// was there): a relative symbolic link, which keeps the executable's real path, where Lean finds
/// its library, and which elan unpacks (only links that stay in their own directory).
pub fn link_tools(bin: &Path, tools: &[&str], target: &str) -> Result<(), String> {
    for tool in tools {
        let link = bin.join(tool);
        if std::fs::read_link(&link).ok().as_deref() == Some(Path::new(target)) {
            continue;
        }
        let _ = std::fs::remove_file(&link);
        crate::util::symlink_any(Path::new(target), &link)
            .map_err(|e| format!("{}: {e}", link.display()))?;
    }
    Ok(())
}

/// spec 035 FR11: in `out`, what each of slean's programs for Windows is linked with, as Lean's are ([`crate::release_src::write_manifest_object`]).
fn windows_manifest(out: &Path) -> Result<PathBuf, String> {
    let object = out.join("manifest.o");
    crate::release_src::write_manifest_object(&crate::lean_src::ensure()?, &object)?;
    Ok(object)
}

/// [`build_starter`]'s cargo command, without what it links with, for the directory `target` of cargo's. The program ships, so of the binary's `flags` it takes
/// what a release's build calls this machine's directories, as the runtime's archive does.
fn starter_command(cargo: &str, root: &Path, target: &Path, flags: &str) -> Command {
    let mut cmd = Command::new(cargo);
    cmd.current_dir(root)
        .args([
            "rustc",
            "--release",
            "-p",
            "slean-start",
            "--bin",
            "slean-start",
        ])
        .args(["--target", self::target()])
        .env("CARGO_TARGET_DIR", target)
        .env_remove("RUSTFLAGS")
        .env("CARGO_ENCODED_RUSTFLAGS", path_maps_of(flags).join("\x1f"));
    cmd
}

/// spec 035 FR38: the program a Windows toolchain's tools are copies of (slean-start), built for
/// release whatever the toolchain's own profile.
fn build_starter(cargo: &str, root: &Path) -> Result<PathBuf, String> {
    let target = match is_elsewhere() {
        true => elsewhere_target(root),
        false => root.join("target").join("slean-start"),
    };
    let manifest = windows_manifest(&target)?;
    let flags = std::env::var("RUSTFLAGS").unwrap_or_default();
    let st = starter_command(cargo, root, &target, &flags)
        .envs(crate::kit::variables()?)
        .args(["--", "-C"])
        .arg(format!("link-arg={}", manifest.display()))
        .status()
        .map_err(|e| format!("{cargo}: {e}"))?;
    if !st.success() {
        return Err("cargo rustc -p slean-start failed".into());
    }
    Ok(target
        .join(self::target())
        .join("release")
        .join(made_for().program("slean-start")))
}

/// spec 035 FR38: makes each of `tools` in `bin` a copy of `starter`. What was there goes first: an
/// older build's link to `lean.exe` would be written through, over `lean.exe`.
fn place_starters(bin: &Path, tools: &[&str], starter: &Path) -> Result<(), String> {
    for tool in tools {
        let to = bin.join(made_for().program(tool));
        let _ = std::fs::remove_file(&to);
        std::fs::copy(starter, &to).map_err(|e| format!("{}: {e}", to.display()))?;
    }
    Ok(())
}

/// spec 004 FR21: an x86-64 instruction that makes a number a float (`cvtsi2sd` and its like) writes one half of a register, and so waits
/// for what the register had before. LLVM empties it first where the function itself wrote it less than 64 instructions before. One that
/// the function hasn't written counts as written 2^21 instructions ago, whatever the caller left in it. This is above that, so each is emptied.
const EMPTIES_REGISTERS: &str = "-Cllvm-args=-partial-reg-update-clearance=16777216";

/// spec 015 FR113: a function begins at a multiple of 64, so where its loops and calls lie among the pieces by which a CPU takes instructions depends on the function alone, not on what the linker puts
/// before it: the same code took up to 1.5 times as long in one build of slean as in the next.
const BEGINS_AT_64: &str = "-Cllvm-args=-align-all-functions=6";

/// spec 015 FR113: a loop that has no other one in it begins at a multiple of 32, so none of 32 bytes or less lies across a border of 64. (One of 18 bytes over an array's elements takes twice as long there.)
const LOOPS_BEGIN_AT_32: &str = "-Cllvm-args=-x86-experimental-pref-innermost-loop-alignment=5";

/// Profile-guided optimization (spec 004 FR21): `--pgo-generate` builds slean, its tools and
/// Lean's generated C instrumented (LLVM's `-Cprofile-generate` / `-fprofile-generate`), each
/// process writing a raw profile (`LLVM_PROFILE_FILE`); `--pgo-use FILE` builds them optimized
/// with the merged profile (`-Cprofile-use` / `-fprofile-use`). rustc and the C compiler must
/// share an LLVM version: one profile runtime, one profile format.
#[derive(Clone, Debug, PartialEq)]
enum Pgo {
    Off,
    Generate,
    Use(PathBuf),
}

impl Pgo {
    /// Its rustc flags, for every crate of a build. What the training hardly ran stays as quick as without one (spec 004 FR21).
    fn rustflags(&self) -> Vec<String> {
        let use_flags = |p: &Path| {
            vec![
                format!("-Cprofile-use={}", p.display()),
                // (LLVM would make small whatever isn't among the hottest: of a program as large as slean everything but a twentieth of what its
                // training counts, so also what other work than the training's runs all the time)
                "-Cllvm-args=-pgso=false".to_string(),
                // (and it compiles a call that the training hardly came to into its caller only if that's next to nothing: at 45, where a call
                // that no profile has counts for has 250, LLVM's own number at `-O3`. `x :: xs` was a call then, and took 1.4 times as long)
                "-Cllvm-args=-inline-cold-callsite-threshold=250".to_string(),
            ]
        };
        match self {
            Pgo::Off => vec![],
            Pgo::Generate => vec!["-Cprofile-generate".to_string()],
            Pgo::Use(p) => use_flags(p),
        }
    }
}

fn pgo_mode(args: &Args) -> Result<Pgo, String> {
    match (args.has("pgo-generate"), args.value("pgo-use")) {
        (true, Some(_)) => Err("--pgo-generate and --pgo-use are separate builds".into()),
        (true, None) => Ok(Pgo::Generate),
        (false, Some(f)) => {
            let file = std::fs::canonicalize(f).map_err(|e| format!("--pgo-use {f}: {e}"))?;
            if !args.has("pgo-of-other-sources") {
                training::of_these_sources(&file, &util::source_key(&util::repo_root())?)?;
            }
            Ok(Pgo::Use(file))
        }
        (false, None) => Ok(Pgo::Off),
    }
}

/// The Rust codegen flags of the toolchain binaries' build, beyond the profile's: a thin-LTO
/// build (`release` without memcheck or asan instrumentation) compiles non-PIC
/// (`-Crelocation-model=static`, spec 004 FR22), and a PGO build adds its profile flag (FR21).
/// Under the PIE default, rustc's x86-64 Linux target calls every function it cannot prove local
/// (one of another codegen unit) through the GOT, with relocations the linker cannot relax; the
/// static relocation model makes those calls, and accesses to statics, direct.
/// The cargo profile of a toolchain build (spec 004 FR18, FR21, FR25, DEC-5): `gate` by
/// default; `release` (thin LTO, no debug info) for `--lto`, BOTH `--pgo-generate` and `--pgo-use`
/// (same-commit lean-bench A/B showed a non-LTO `-O2` `pgo-gen` regresses all 15 elab benchmarks
/// by +13–24% instructions:u by losing cross-crate thin-LTO profile context);
/// `release-debug` (`release` with line tables) for them with `--debuginfo`, and for the memcheck
/// and asan builds (`checked`), whose reports name source lines.
fn toolchain_profile(
    release: bool,
    _pgo_generate: bool,
    checked: bool,
    debuginfo: bool,
) -> Result<&'static str, String> {
    if debuginfo && !release {
        return Err("--debuginfo is for the thin-LTO builds (--lto, --pgo)".into());
    }
    Ok(if checked || debuginfo {
        "release-debug"
    } else if release {
        "release"
    } else {
        "gate"
    })
}

/// Whether thin-LTO builds compile non-PIC (spec 004 FR22): the GOT detour it removes is x86-64's.
fn static_relocation() -> bool {
    made_for() == Platform::Linux
}

/// spec 003 FR10: what cargo is told besides for a build with AddressSanitizer: none of slean-os' functions marks what lies around the variables of its frame.
///
/// A process that slean starts (`slean_os::start::start`) runs a few of these functions in the memory of the one that starts it, on a stack from the heap, and becomes another program there: none of them returns, which is when a
/// frame's marks go. So they stayed in the sanitizer's table, and whoever freed that stack was told of an overflow that was none. (All that runs there is slean-os' own.) Every other access of that crate's is checked as
/// before, and so are the frames of all other crates.
const NO_MARKS_OF_FRAMES_THAT_NEVER_RETURN: [&str; 3] = [
    "-Zprofile-rustflags",
    "--config",
    "profile.release-debug.package.slean-os.rustflags=[\"-Cllvm-args=-asan-stack=0\"]",
];

/// spec 003 FR10: with `asan`, AddressSanitizer in every crate, and in C code by what Cargo then tells `cc`. (It stood in a
/// `RUSTFLAGS` of its own until Dec 23, which this one replaced from the day it was never empty, Dec 12: nothing was checked.)
fn binary_rustflags(profile: &str, instrumented: bool, pgo: &Pgo, asan: bool) -> Vec<String> {
    let mut flags = Vec::new();
    if asan {
        flags.push("-Zsanitizer=address".to_string());
        // A function's local variables lie on the thread's own stack. AddressSanitizer puts them elsewhere by itself, on a stack of its own in the
        // heap, and `slean_os::end_stack_below` goes by where one lies: on Dec 28 it gave back everything between the two, other threads' memory among
        // it, in this build alone. Not by `ASAN_OPTIONS`: Lean's own tests set that anew. (Off again once the stack's place is asked otherwise.)
        flags.push("-Cllvm-args=-asan-use-after-return=never".to_string());
    }
    // (x86-64 Linux only: an Apple Silicon executable must be position-independent, spec 035 FR7.)
    if profile.starts_with("release") && !instrumented {
        if static_relocation() {
            flags.push("-Crelocation-model=static".to_string());
        }
        flags.extend(of_the_processor());
    }
    flags.extend(pgo.rustflags());
    // spec 004: `--cfg slean_no_crosscheck` on every build but the PGO ones. A no-op since
    // check mode went (Phase 1B step 4), it keeps the gate builds' codegen flags, and so their
    // target directory (target/<triple>/gate), as they were: drop it only with a change that
    // rebuilds everything anyway (IR, Dec 13).
    if *pgo == Pgo::Off {
        flags.push("--cfg".to_string());
        flags.push("slean_no_crosscheck".to_string());
    }
    flags
}

/// spec 004 FR21: the flags of each optimized build that go by its processor, trained or not, and of the runtime's archive: a trained one is compared
/// with one that isn't (`op-bench --untrained`), and what differs has to be the training's.
fn of_the_processor() -> Vec<String> {
    let all = [EMPTIES_REGISTERS, BEGINS_AT_64, LOOPS_BEGIN_AT_32].map(String::from);
    all.into_iter().filter(|_| made_for().is_x86_64()).collect()
}

/// spec 035 FR10: the Rust codegen flags of [`own_shared_command`]: the binary's but for the position-independent code that
/// a shared library has to be. There x86-64's calls between crates go through the GOT (spec 004 FR22); marked as relaxable,
/// the linker makes those of the library's own functions direct.
fn library_rustflags(pgo: &Pgo) -> Vec<String> {
    let relax = static_relocation().then(|| "-Zrelax-elf-relocations=yes".to_string());
    let flags = relax.into_iter().chain(of_the_processor());
    flags.chain(pgo.rustflags()).collect()
}

/// Whether the symbol scan builds the toolchain's libraries under the binaries' own target and
/// codegen flags `codegen` (spec 004 FR18): when those are only the no-op `--cfg
/// slean_no_crosscheck` (FR27, the gate profile), so that the binaries' build reuses every library
/// it compiled. A build with real codegen flags (thin LTO, PGO, a sanitizer) reads the normal
/// build's libraries instead: an LTO profile's rlibs hold bitcode without symbol tables.
fn scan_mirrors_binaries(codegen: &[String], asan: bool) -> bool {
    !asan && codegen.len() == 2 && codegen[0] == "--cfg" && codegen[1] == "slean_no_crosscheck"
}

/// What stands behind the names in `target` of what's made for another platform than this machine's (spec 035 FR42).
fn of_platform() -> String {
    match is_elsewhere() {
        true => format!("-{}", made_for().informal()),
        false => String::new(),
    }
}

/// The directory of cargo's for all that's compiled for another platform: one for each, since two runs of cargo in one directory
/// wait for each other.
pub(crate) fn elsewhere_target(root: &Path) -> PathBuf {
    root.join(format!("target/elsewhere{}", of_platform()))
}

/// The output directory: `--out`, default `target/slean`. (A build script reads files of it by their whole paths.)
fn out_dir(args: &Args) -> PathBuf {
    let given = args.value("out").map(|out| util::repo_root().join(out));
    given.unwrap_or_else(|| {
        let base = if args.has("memcheck") {
            "target/slean-memcheck"
        } else if args.has("asan") {
            "target/slean-asan"
        } else if args.has("pgo-generate") {
            "target/slean-pgo-gen"
        } else if args.has("pgo-use") {
            "target/slean-pgo"
        } else {
            "target/slean"
        };
        util::repo_root().join(format!("{base}{}", of_platform()))
    })
}

/// Whether cargo made `file` for the platform `to`. A build on another one, `host`, also compiles what procedural macros use, for `host`:
/// `slean-os`, which has names on Linux that it hasn't on Windows.
fn is_made_for(file: &str, host: Option<Platform>, to: Platform) -> bool {
    host == Some(to) || file.split(['/', '\\']).any(|dir| dir == to.triple())
}

/// The C symbols defined by the workspace rlibs a `cargo build --message-format=json` reported
/// (`stdout`): the Rust crates' definitions that replace Lean's C++ ones. The scan sees exactly
/// what is compiled (macros and cfg included). Lake's ports live in `slean-lake`, which only
/// `lake` and `leanchecker` link, and only they link Lake's modules.
fn rlib_symbols(stdout: &[u8], root: &Path) -> Result<BTreeSet<String>, String> {
    let norm = root.to_string_lossy().replace('\\', "/");
    let workspace = if norm.starts_with('/') {
        format!("path+file://{norm}")
    } else {
        format!("path+file:///{norm}")
    };
    let workspace_lower = workspace.to_ascii_lowercase();
    let mut symbols = BTreeSet::new();
    for line in String::from_utf8_lossy(stdout).lines() {
        let Ok(msg) = serde_json::from_str::<serde_json::Value>(line) else {
            continue;
        };
        if msg["reason"] != "compiler-artifact"
            || !msg["package_id"].as_str().is_some_and(|p| {
                p.starts_with(&workspace)
                    || (cfg!(windows) && p.to_ascii_lowercase().starts_with(&workspace_lower))
            })
        {
            continue;
        }
        for f in msg["filenames"].as_array().into_iter().flatten() {
            let is_its =
                |f: &&str| f.ends_with(".rlib") && is_made_for(f, Platform::host(), made_for());
            if let Some(f) = f.as_str().filter(is_its) {
                symbols.extend(crate::symbols::Library::read_lenient(Path::new(f))?.defined());
            }
        }
    }
    Ok(symbols)
}

/// The workspace packages in the normal-dependency closure of `roots` (themselves included), as
/// `cargo metadata` resolves the workspace with `features` (`--features`' value, packages
/// qualified): every library the toolchain binaries link, so a `--lib` build of them compiles
/// each one (a binary-only package's own dependencies included).
fn workspace_closure(
    cargo: &str,
    root: &Path,
    roots: &[&str],
    features: Option<&str>,
) -> Result<Vec<String>, String> {
    let mut c = Command::new(cargo);
    c.current_dir(root)
        .args(["metadata", "--format-version", "1"]);
    if let Some(f) = features {
        c.args(["--features", f]);
    }
    let o = c
        .stderr(std::process::Stdio::inherit())
        .output()
        .map_err(|e| e.to_string())?;
    if !o.status.success() {
        return Err("cargo metadata failed".into());
    }
    let v: serde_json::Value = serde_json::from_slice(&o.stdout).map_err(|e| e.to_string())?;
    let members: BTreeSet<&str> = v["workspace_members"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|m| m.as_str())
        .collect();
    let name_of: BTreeMap<&str, &str> = v["packages"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|p| Some((p["id"].as_str()?, p["name"].as_str()?)))
        .collect();
    let deps: BTreeMap<&str, Vec<&str>> = v["resolve"]["nodes"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|n| {
            let normal = n["deps"]
                .as_array()
                .into_iter()
                .flatten()
                .filter(|d| {
                    d["dep_kinds"]
                        .as_array()
                        .into_iter()
                        .flatten()
                        .any(|k| k["kind"].is_null())
                })
                .filter_map(|d| d["pkg"].as_str())
                .collect();
            Some((n["id"].as_str()?, normal))
        })
        .collect();
    let mut todo: Vec<&str> = members
        .iter()
        .copied()
        .filter(|m| name_of.get(m).is_some_and(|n| roots.contains(n)))
        .collect();
    if todo.len() != roots.len() {
        return Err(format!(
            "cargo metadata: not every toolchain package is a workspace member ({roots:?})"
        ));
    }
    let mut seen: BTreeSet<&str> = BTreeSet::new();
    while let Some(id) = todo.pop() {
        if !members.contains(id) || !seen.insert(id) {
            continue;
        }
        todo.extend(deps.get(id).into_iter().flatten().copied());
    }
    Ok(seen
        .iter()
        .filter_map(|id| name_of.get(id).map(|n| n.to_string()))
        .collect())
}

/// The gate profile's form of a link-argument file (`<stem>-gate.txt` beside it,
/// [`gate_link_files`]).
fn gate_file_name(f: &Path) -> PathBuf {
    let stem = f
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("link-args");
    f.with_file_name(format!("{stem}-gate.txt"))
}

/// The linker of a build for `platform`.
fn linker_of(platform: Platform) -> Linker {
    let os = match (platform.is_mac(), platform.is_windows()) {
        (true, _) => "macos",
        (_, true) => "windows",
        _ => "linux",
    };
    Linker::of(os).expect("a system that slean is built for")
}

/// spec 035 FR11: the source of `win_symtab.c` for the sorted symbol names `syms`: the table
/// `slean_win_syms` of each name and its address, and the lookup by name
/// (`slean_win_symtab_lookup`, which `dlsym_addr` calls), exported by its own object
/// (`__declspec(dllexport)`).
fn win_symtab_source(syms: &BTreeSet<String>) -> String {
    let mut src = String::with_capacity(syms.len() * 64 + 1024);
    src.push_str("#include <stddef.h>\n#include <string.h>\n");
    for s in syms {
        src.push_str(&format!("extern char {s}[];\n"));
    }
    src.push_str("typedef struct { const char *name; void *addr; } slean_sym_t;\n");
    // (its names in order are in a file beside it, by which the libraries are made: `crate::win_dll`)
    src.push_str("static const slean_sym_t slean_win_syms[] = {\n");
    for s in syms {
        src.push_str(&format!("  {{\"{s}\", (void *)&{s}}},\n"));
    }
    src.push_str("};\n");
    src.push_str(
        "__declspec(dllexport) void *slean_win_symtab_lookup(const char *name) {\n\
         size_t lo = 0, hi = sizeof(slean_win_syms) / sizeof(slean_win_syms[0]);\n\
         while (lo < hi) {\n\
           size_t mid = lo + (hi - lo) / 2;\n\
           int c = strcmp(slean_win_syms[mid].name, name);\n\
           if (c == 0) return slean_win_syms[mid].addr;\n\
           if (c < 0) lo = mid + 1; else hi = mid;\n\
         }\n\
         return NULL;\n\
         }\n",
    );
    src
}

/// spec 035 FR11: generates `win_symtab.c` -> `win_symtab.o` containing a sorted table of every
/// Lean/C ABI symbol linked into `slean.exe` (excluding `hidden` all-Rust forwarders), exported via
/// one PE function `__declspec(dllexport) void *slean_win_symtab_lookup(const char *name)`.
pub(crate) fn build_win_symtab(
    cc: &str,
    out: &Path,
    archives: &[PathBuf],
    rust_symbols: &BTreeSet<String>,
    hidden: &BTreeSet<String>,
) -> Result<PathBuf, String> {
    fn is_lean_abi(s: &str) -> bool {
        s.starts_with("l_")
            || s.starts_with("lp_")
            || s.starts_with("lean_")
            || s.starts_with("initialize_")
            || s.starts_with("runtime_initialize_")
            || s.starts_with("meta_initialize_")
            || s.starts_with("slean_")
            || s.starts_with("_ZN4lean")
            // (what `lean.h` calls of mimalloc's: spec 010 FR92)
            || s.starts_with("mi_")
    }
    let mut syms: BTreeSet<String> = BTreeSet::new();
    for s in rust_symbols {
        if is_lean_abi(s) && !hidden.contains(s) && !s.starts_with("slean_win_symtab") {
            syms.insert(s.clone());
        }
    }
    for a in archives {
        let lib = crate::symbols::Library::read(a)?;
        for s in lib.defined() {
            if is_lean_abi(&s) && !hidden.contains(&s) {
                syms.insert(s);
            }
        }
    }
    let c_path = out.join("win_symtab.c");
    let o_path = out.join("win_symtab.o");
    write_if_changed(&c_path, &win_symtab_source(&syms))?;
    let names: String = syms.iter().map(|s| format!("{s}\n")).collect();
    write_if_changed(&out.join("win_symtab.txt"), &names)?;
    let stale = match (mtime(&o_path), mtime(&c_path)) {
        (Some(o), Some(c)) => o < c,
        _ => true,
    };
    if stale {
        let st = cc_command(cc)
            .args(["-c", "-O2", "-o"])
            .arg(&o_path)
            .arg(&c_path)
            .status()
            .map_err(|e| format!("{cc}: {e}"))?;
        if !st.success() {
            return Err(format!("{cc} -c {} failed", c_path.display()));
        }
    }
    Ok(o_path)
}

/// The directory holding `file` in `cc`'s library search path (`cc -print-file-name=file`).
fn cc_lib_dir(cc: &str, file: &str) -> Option<PathBuf> {
    let out = Command::new(cc)
        .arg(format!("-print-file-name={file}"))
        .output()
        .ok()?;
    let path = PathBuf::from(String::from_utf8_lossy(&out.stdout).trim());
    // An unresolved name is echoed back as is.
    if path.is_absolute() {
        path.parent().map(Path::to_path_buf)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    /// spec 035 FR11, FR42: Windows' table of names, made on Linux, has none that slean's crates have on Linux alone. (1.25.0's first archive for
    /// Windows didn't link for four of them.)
    #[test]
    fn the_names_are_of_the_platform_that_a_build_is_for() {
        use super::{Platform, is_made_for};
        let (linux, windows) = (Some(Platform::Linux), Platform::Windows);
        let at = "/work/slean/target/elsewhere-windows";
        let its = format!("{at}/x86_64-pc-windows-gnullvm/gate/libslean_os.rlib");
        assert!(is_made_for(&its, linux, windows));
        for profile in ["gate", "release"] {
            let of_linux = format!("{at}/{profile}/build/slean-os/a3dec/out/libslean_os.rlib");
            assert!(!is_made_for(&of_linux, linux, windows), "{of_linux}");
        }
        let on_itself = r"D:\slean\target\gate\libslean_os.rlib";
        assert!(is_made_for(on_itself, Some(windows), windows));
        assert!(!is_made_for(on_itself, None, windows));
    }

    /// spec 003 FR18: what slean-pack has for tests alone (its feature `testing`) is in none of the packages that a toolchain is built from. (A
    /// build of the whole workspace would have it in all: a toolchain's is one of these packages alone.)
    #[test]
    fn a_toolchain_has_nothing_that_is_for_tests() {
        let root = crate::util::repo_root();
        for package in super::TOOLCHAIN_LIBRARIES
            .into_iter()
            .chain(["slean-cli", "slean-shared"])
        {
            let mut tree = std::process::Command::new(env!("CARGO"));
            tree.args(["tree", "-e", "features,normal,build", "-p", package])
                .current_dir(&root);
            let out = tree.output().unwrap();
            let said = String::from_utf8_lossy(&out.stdout);
            let err = String::from_utf8_lossy(&out.stderr);
            assert!(out.status.success(), "{package}: {err}");
            let mut of_tests = said.lines().filter(|l| l.contains("\"testing\""));
            assert_eq!(of_tests.next(), None, "{package}");
        }
        let mut with = std::process::Command::new(env!("CARGO"));
        with.args(["tree", "-e", "features", "-p", "slean-fuzz"])
            .current_dir(&root);
        let said = with.output().unwrap().stdout;
        let said = String::from_utf8_lossy(&said);
        assert!(said.contains("slean-pack feature \"testing\""), "{said}");
    }

    /// spec 004 FR18: a build says how many units of a crate it compiled and how large the largest is: those of the newest session
    /// that were written since it began, not what was kept of an earlier one's, nor another crate's.
    #[test]
    fn a_build_names_the_largest_unit_that_it_compiled() {
        use std::time::{Duration, SystemTime};
        let dir = std::env::temp_dir().join(format!("slean-units-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let long_ago = SystemTime::now() - Duration::from_secs(3600);
        let started = SystemTime::now() - Duration::from_secs(60);
        let put = |file: &str, bytes: usize, at: Option<SystemTime>| {
            let file = dir.join(file);
            std::fs::create_dir_all(file.parent().unwrap()).unwrap();
            std::fs::write(&file, vec![0; bytes]).unwrap();
            if let Some(at) = at {
                let open = std::fs::File::options().append(true).open(&file).unwrap();
                open.set_modified(at).unwrap();
            }
        };
        let said = || super::units_since(&dir, "slean_lean-", started);
        assert_eq!(said(), None);
        put("slean_lean-1/s-a-1/kept.o", 9_000_000, Some(long_ago));
        assert_eq!(said(), None);
        put("slean_lean-1/s-a-1/one.o", 1_200_000, None);
        put("slean_lean-1/s-a-1/two.o", 800_000, None);
        put("slean_lean-1/s-a-1/dep-graph.bin", 5_000_000, None);
        put("slean_leanobj-1/s-a-1/other.o", 7_000_000, None);
        let two = "slean-lean: 2 code units compiled, the largest of 1.2 MB (spec 004 FR18)";
        assert_eq!(said().as_deref(), Some(two));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 035 FR1: the toolchain's libraries are distinct workspace packages: listed twice,
    /// `slean-frontend` failed the Windows release build's check that every one is a workspace
    /// member (a count of roots against the members found, Dec 18).
    #[test]
    fn toolchain_libraries_are_distinct() {
        let mut libs = super::TOOLCHAIN_LIBRARIES.to_vec();
        libs.sort_unstable();
        libs.dedup();
        assert_eq!(libs.len(), super::TOOLCHAIN_LIBRARIES.len());
    }

    /// spec 035 FR11: the Windows symbol table exports its lookup; the table holds each name with
    /// its address, in order.
    #[test]
    fn the_windows_symbol_table_exports_its_lookup() {
        let syms: std::collections::BTreeSet<String> =
            ["l_List_map", "lean_alloc_small"].map(String::from).into();
        let src = super::win_symtab_source(&syms);
        assert!(src.contains(
            "static const slean_sym_t slean_win_syms[] = {\n  {\"l_List_map\", (void *)&l_List_map},\n  \
             {\"lean_alloc_small\", (void *)&lean_alloc_small},\n};\n"
        ));
        assert!(
            src.contains("__declspec(dllexport) void *slean_win_symtab_lookup(const char *name)")
        );
        assert!(!src.contains("slean_win_symtab_all"));
    }

    /// spec 002 FR30 (DEC-15): no build path links Lean's compiled `.ir`: `cargo xtask slean` refuses the
    /// cold tail's switches and options, which are gone with it.
    #[test]
    fn the_ir_flags_are_gone() {
        let raw = |v: &[&str]| -> Vec<String> { v.iter().map(|s| s.to_string()).collect() };
        assert!(super::slean_args(&raw(&["--lto"])).is_ok());
        for gone in ["--cold-tail", "--cold-tail-trace", "--c-init-std"] {
            assert!(super::slean_args(&raw(&[gone])).is_err(), "{gone}");
        }
        for gone in ["--cold-tail-packages", "--cold-tail-ir-from"] {
            assert!(super::slean_args(&raw(&[gone, "x"])).is_err(), "{gone}");
        }
    }

    /// spec 010 FR45, DEC-4: a release build aborts on a panic; the profiles we iterate and test with
    /// (dev, gate, xtask) unwind, so their deliberate catches catch.
    #[test]
    fn release_aborts_and_the_iterating_profiles_unwind() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        let toml = std::fs::read_to_string(root.join("Cargo.toml")).unwrap();
        let panic_of = |profile: &str| -> Option<String> {
            let head = format!("[profile.{profile}]");
            let at = toml.find(&head)? + head.len();
            let body = &toml[at..];
            let body = &body[..body.find("\n[").unwrap_or(body.len())];
            body.lines()
                .find_map(|l| l.trim().strip_prefix("panic = "))
                .map(|v| v.trim_matches('"').to_string())
        };
        assert_eq!(panic_of("release").as_deref(), Some("abort"));
        assert_eq!(panic_of("gate").as_deref(), Some("unwind"));
        assert_eq!(panic_of("xtask").as_deref(), Some("unwind"));
        // dev (and so test) keeps cargo's default, unwind.
        assert_eq!(panic_of("dev"), None);
    }

    /// spec 010 FR30: `xtask rt-tests` and `rt-bench` link the archive the toolchain build writes
    /// (the initial-exec build's, in its own target directory), never one of their own: they
    /// built `cargo build --release -p slean-rt-static` into `target/release`, without the flag, and
    /// so measured position-independent thread-local accesses the shipped runtime does not make.
    #[test]
    fn the_runtime_tests_link_the_archive_the_toolchain_ships() {
        let root = std::path::Path::new("/tree");
        let (cmd, target) = super::rt_static_command("cargo", root, false);
        let dir = cmd
            .get_envs()
            .find(|(k, _)| *k == "CARGO_TARGET_DIR")
            .and_then(|(_, v)| v)
            .map(std::path::PathBuf::from);
        assert_eq!(dir.as_deref(), Some(target.as_path()));
        assert!(super::rt_static_archive(root, false).starts_with(&target));
        assert!(
            !include_str!("rt.rs").contains("\"slean-rt-static\""),
            "xtask rt builds a runtime archive of its own"
        );
    }

    /// spec 035 FR4: of the binary's flags the runtime's archive takes the path maps, and those alone.
    #[test]
    fn the_runtime_archive_takes_a_release_s_path_maps() {
        let given = "-Zthreads=8 --remap-path-prefix=/root/.cargo=/cargo -Cprofile-use=/p --remap-path-prefix=/w=/slean";
        assert_eq!(
            super::path_maps_of(given),
            [
                "--remap-path-prefix=/root/.cargo=/cargo",
                "--remap-path-prefix=/w=/slean"
            ]
        );
        assert!(super::path_maps_of("-Zthreads=8 -Zallow-features=").is_empty());
    }

    /// spec 035 FR4, FR38: the program that each tool of Windows' is a copy of takes the path maps of a release's build, and those alone.
    #[test]
    fn the_starter_takes_a_release_s_path_maps() {
        let given = "-Zthreads=8 --remap-path-prefix=/r/rust=/rustc/1 -Cprofile-use=/p --remap-path-prefix=/w=/slean";
        let (root, target) = (std::path::Path::new("/w"), std::path::Path::new("/w/t"));
        let flags = |given: &str| {
            let cmd = super::starter_command("cargo", root, target, given);
            let mut envs = cmd.get_envs();
            let its = envs.find(|(name, _)| *name == "CARGO_ENCODED_RUSTFLAGS");
            its.unwrap().1.unwrap().to_string_lossy().into_owned()
        };
        assert_eq!(
            flags(given),
            "--remap-path-prefix=/r/rust=/rustc/1\u{1f}--remap-path-prefix=/w=/slean"
        );
        assert_eq!(flags("-Zthreads=8"), "");
    }

    /// spec 010 FR30: on Linux the static runtime archive builds with initial-exec thread-local
    /// storage (the unstable flag with RUSTC_BOOTSTRAP for this build only, none of the binary's
    /// own flags), in a target directory of its own.
    #[test]
    fn the_runtime_archive_takes_initial_exec_tls() {
        let root = std::path::Path::new("/tree");
        let (cmd, target) = super::rt_static_command("cargo", root, false);
        assert_eq!(target, root.join("target/rt-static"));
        // A checked build's archive checks, and lies elsewhere.
        let (checked, beside) = super::rt_static_command("cargo", root, true);
        assert_eq!(beside, root.join("target/rt-static-memcheck"));
        assert!(checked.get_args().any(|a| a == "abi,memcheck"));
        assert!(!cmd.get_args().any(|a| a == "abi,memcheck"));
        let envs: Vec<(String, Option<String>)> = cmd
            .get_envs()
            .map(|(k, v)| {
                (
                    k.to_string_lossy().into_owned(),
                    v.map(|v| v.to_string_lossy().into_owned()),
                )
            })
            .collect();
        let get = |k: &str| envs.iter().find(|(n, _)| n == k).map(|(_, v)| v.clone());
        assert_eq!(get("RUSTFLAGS"), Some(None), "the binary's flags removed");
        let on_linux = cfg!(target_os = "linux");
        let flags = [
            (on_linux, "-Ztls-model=initial-exec"),
            (cfg!(target_arch = "x86_64"), super::EMPTIES_REGISTERS),
            (cfg!(target_arch = "x86_64"), super::BEGINS_AT_64),
            (cfg!(target_arch = "x86_64"), super::LOOPS_BEGIN_AT_32),
        ];
        let flags = flags.into_iter().filter(|(here, _)| *here);
        let flags: Vec<&str> = flags.map(|(_, flag)| flag).collect();
        let encoded = get("CARGO_ENCODED_RUSTFLAGS").expect("set or removed");
        assert_eq!(encoded.unwrap_or_default(), flags.join("\x1f"));
        let bootstrap = on_linux.then(|| Some("1".to_string()));
        assert_eq!(get("RUSTC_BOOTSTRAP"), bootstrap);
    }

    /// spec 035 FR7: on macOS (both Apple Silicon and Intel), Cargo invocations set
    /// `MACOSX_DEPLOYMENT_TARGET=11.0` when unset so Rust and C (`macos_min`) share the stock floor.
    #[test]
    fn macos_cargo_builds_target_the_stock_floor() {
        let mut c = std::process::Command::new("true");
        super::apply_macos_deployment_target(&mut c);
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

    /// spec 035 FR7: on macOS, [`cc_command`] sets `SDKROOT` (from env or `xcrun --show-sdk-path`)
    /// so upstream LLVM `clang` (used for PGO) finds macOS SDK headers; elsewhere it leaves it unset.
    #[test]
    fn macos_cc_command_resolves_sdkroot() {
        let c = super::cc_command("clang");
        let got = c
            .get_envs()
            .find(|(k, _)| *k == "SDKROOT")
            .and_then(|(_, v)| v.map(|v| v.to_os_string()));
        if cfg!(target_vendor = "apple") {
            assert!(got.is_some(), "expected SDKROOT on macOS");
        } else {
            assert_eq!(got, None);
        }
    }

    /// spec 035 DEC-7: `--prune-pgo-gen` removes only the instrumented PGO directories and raw
    /// profiles, leaving the merged `target/pgo/slean.profdata` intact for `--pgo-use`, and the
    /// instrumented toolchain, whose library the optimized build takes (spec 004 FR31), until that
    /// build is done.
    #[test]
    fn pgo_prune_removes_only_instrumented_artifacts() {
        let tmp = std::env::temp_dir().join(format!("slean-pgo-prune-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        let pgo_dir = tmp.join("target/pgo");
        let raw_dir = pgo_dir.join("raw");
        for d in [
            tmp.join("target/pgo-gen"),
            tmp.join("target/slean-pgo-gen"),
            tmp.join("target/slean-pgo-gen-toolchain"),
            raw_dir.clone(),
        ] {
            std::fs::create_dir_all(&d).unwrap();
            std::fs::write(d.join("junk"), "x").unwrap();
        }
        let profdata = pgo_dir.join("slean.profdata");
        std::fs::write(&profdata, "merged").unwrap();
        super::prune_pgo_gen_dirs(&tmp, &raw_dir);
        assert!(!tmp.join("target/pgo-gen").exists());
        assert!(!tmp.join("target/slean-pgo-gen").exists());
        assert!(tmp.join("target/slean-pgo-gen-toolchain/junk").exists());
        assert!(!raw_dir.exists());
        assert_eq!(std::fs::read_to_string(&profdata).unwrap(), "merged");
        let _ = std::fs::remove_dir_all(&tmp);
    }
    /// spec 004 FR28: no crate depends on a crate that builds a `staticlib` or a `cdylib`. Such an
    /// output needs every dependency codegen'd, so a library crate with one keeps cargo from
    /// starting its dependents on its dependencies' metadata (slean-rt's did, on lean-types', for
    /// every crate past slean-rt); slean-rt-static builds the runtime's archive instead.
    #[test]
    fn no_crate_depends_on_a_static_or_dynamic_library_crate() {
        let manifests: Vec<(String, String)> =
            crate::util::read_crate_dirs(&crate::util::repo_root())
                .unwrap()
                .flatten()
                .filter_map(|d| {
                    let toml = std::fs::read_to_string(d.path().join("Cargo.toml")).ok()?;
                    Some((d.file_name().to_string_lossy().to_string(), toml))
                })
                .collect();
        let libraries: Vec<&String> = manifests
            .iter()
            .filter(|(_, toml)| {
                toml.lines().any(|l| {
                    let l = l.trim_start();
                    l.starts_with("crate-type") && (l.contains("staticlib") || l.contains("cdylib"))
                })
            })
            .map(|(name, _)| name)
            .collect();
        assert!(libraries.iter().any(|n| *n == "slean-rt-static"));
        assert!(!libraries.iter().any(|n| *n == "slean-rt"));
        for (name, toml) in &manifests {
            for lib in &libraries {
                assert!(
                    !toml.lines().any(|l| l.starts_with(&format!("{lib} ="))
                        || l.starts_with(&format!("{lib}.workspace"))),
                    "{name} depends on {lib}, which builds a staticlib or cdylib"
                );
            }
        }
    }
    /// spec 004 FR18, spec 035 FR7: a failed gate link's undefined symbols are recorded from
    /// lld's errors and from ld64's, and a recorded symbol that ld64 reports duplicated (its trap
    /// alias clashing with a definition) leaves the list.
    #[test]
    fn gate_links_read_lld_and_ld64_errors() {
        let dir =
            std::env::temp_dir().join(format!("slean-gate-unresolved-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let link = dir.join("link-args.txt");
        let lld = "ld.lld: error: undefined symbol: l_foo\n>>> referenced by a.o\n";
        assert_eq!(super::gate_add_unresolved(&link, lld).unwrap(), 1);
        let for_macos = "ld64.lld: error: undefined symbol: l_foo\n>>> referenced by a.o\n";
        assert_eq!(super::gate_add_unresolved(&link, for_macos).unwrap(), 0);
        let bfd = "a.o: in function `f': undefined reference to `l_gnu'\n";
        assert_eq!(super::gate_add_unresolved(&link, bfd).unwrap(), 1);
        let ld64 = "Undefined symbols for architecture arm64:\n  \"_l_bar\", referenced from:\n      _l_baz in b.o\nld: symbol(s) not found for architecture arm64\n";
        assert_eq!(super::gate_add_unresolved(&link, ld64).unwrap(), 1);
        assert_eq!(
            super::gate_add_unresolved(&link, ld64).unwrap(),
            0,
            "already recorded"
        );
        let list = |d: &std::path::Path| super::gate_unresolved(d).into_iter().collect::<Vec<_>>();
        assert_eq!(list(&dir), ["l_bar", "l_foo", "l_gnu"]);
        let dup = "duplicate symbol '_l_foo' in:\n    a.o\n    c.o\nld: 1 duplicate symbols\n";
        assert_eq!(super::gate_add_unresolved(&link, dup).unwrap(), 1);
        assert_eq!(list(&dir), ["l_bar", "l_gnu"]);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 006 FR15: `check_gate_unresolved` accepts a missing or empty `gate-unresolved.txt`
    /// and hard-fails whenever one or more unresolved symbols are recorded, naming each symbol.
    #[test]
    fn gate_unresolved_refuses_non_empty_list() {
        let dir = std::env::temp_dir().join(format!(
            "slean-gate-unresolved-check-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        assert!(super::check_gate_unresolved(&dir).is_ok());
        std::fs::write(dir.join("gate-unresolved.txt"), "\n  \n").unwrap();
        assert!(super::check_gate_unresolved(&dir).is_ok());
        std::fs::write(
            dir.join("gate-unresolved.txt"),
            "lean_st_ref_set\nl_missing_sym\n",
        )
        .unwrap();
        let err = super::check_gate_unresolved(&dir).unwrap_err();
        assert!(err.contains("lean_st_ref_set"), "{err}");
        assert!(err.contains("l_missing_sym"), "{err}");
        assert!(err.contains("2 unresolved symbol(s)"), "{err}");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 004 FR25: the thin-LTO builds carry no debug info unless --debuginfo asks for line
    /// tables; the memcheck and asan builds keep them; `--debuginfo` alone is refused; and the
    /// workspace's `release` profile sets no `debug`, while `release-debug` inherits it with
    /// line tables.
    #[test]
    fn release_builds_have_no_debug_info_unless_asked() {
        use super::toolchain_profile as p;
        assert_eq!(p(false, false, false, false), Ok("gate"));
        assert_eq!(p(true, true, false, false), Ok("release"));
        assert_eq!(p(true, false, false, false), Ok("release"));
        assert_eq!(p(true, false, false, true), Ok("release-debug"));
        assert_eq!(p(true, false, true, false), Ok("release-debug"));
        assert_eq!(p(false, false, true, false), Ok("release-debug"));
        assert!(p(false, false, false, true).is_err());
        let toml = std::fs::read_to_string(crate::util::repo_root().join("Cargo.toml")).unwrap();
        let section = |name: &str| -> String {
            let start = toml
                .find(&format!("[profile.{name}]\n"))
                .unwrap_or_else(|| panic!("Cargo.toml has [profile.{name}]"));
            let body = &toml[start..];
            let end = body[1..].find("\n[").map_or(body.len(), |i| i + 1);
            body[..end].to_string()
        };
        let release = section("release");
        assert!(
            !release.lines().any(|l| l.trim_start().starts_with("debug")),
            "[profile.release] sets no debug info: {release}"
        );
        let release_debug = section("release-debug");
        assert!(release_debug.contains("inherits = \"release\""));
        assert!(release_debug.contains("debug = 1"));
    }

    /// spec 002 FR29: the initializers pure Rust needs none of resolve to the no-op: an ELF linker
    /// script's `PROVIDE` and lld's `/alternatename` on Windows (lld's MinGW driver has no linker
    /// scripts) where nothing else defines them, ld64's `-alias` on macOS, with the no-op pulled out
    /// of its archive.
    #[test]
    fn noop_initializers_resolve_where_nothing_defines_them() {
        use super::{Linker, noop_initializer_args};
        let tmp = std::env::temp_dir().join(format!("slean-noop-inits-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();
        let syms = ["initialize_Init_RCases", "runtime_initialize_Init_RCases"].map(String::from);
        let gnu = noop_initializer_args(Linker::Gnu, &syms, &tmp).unwrap();
        assert_eq!(gnu[0], "-Wl,-u,slean_noop_module_initializer");
        assert_eq!(
            std::fs::read_to_string(&gnu[1]).unwrap(),
            "EXTERN(initialize_Init_RCases)\n\
             PROVIDE(initialize_Init_RCases = slean_noop_module_initializer);\n\
             EXTERN(runtime_initialize_Init_RCases)\n\
             PROVIDE(runtime_initialize_Init_RCases = slean_noop_module_initializer);\n"
        );
        assert_eq!(
            noop_initializer_args(Linker::LldMingw, &syms, &tmp).unwrap(),
            [
                "-Wl,-u,slean_noop_module_initializer",
                "-Wl,-Xlink=-alternatename:initialize_Init_RCases=slean_noop_module_initializer",
                "-Wl,-Xlink=-alternatename:runtime_initialize_Init_RCases=\
                 slean_noop_module_initializer",
            ]
        );
        assert_eq!(
            noop_initializer_args(Linker::Ld64, &syms, &tmp).unwrap(),
            [
                "-Wl,-u,_slean_noop_module_initializer",
                "-Wl,-alias,_slean_noop_module_initializer,_initialize_Init_RCases",
                "-Wl,-alias,_slean_noop_module_initializer,_runtime_initialize_Init_RCases",
            ]
        );
        let _ = std::fs::remove_dir_all(&tmp);
    }

    /// spec 002 FR28, GitHub #64: where cargo links `slean` alone, slean-cli's build script gives it the arguments that `cargo xtask slean` writes down
    /// for the same system, and none of the initializers that pure Rust needs none of is left out: on macOS they were, and 118 names had no definition.
    #[test]
    fn cargo_alone_links_slean_with_the_same_arguments() {
        use super::{Linker, noop_initializer_args, pure_rust_link_flags};
        let tmp = std::env::temp_dir().join(format!("slean-cargo-alone-{}", std::process::id()));
        std::fs::create_dir_all(&tmp).unwrap();
        let root = crate::util::repo_root();
        let list = root.join(crate::abi_gen::NOOP_INITIALIZERS);
        let syms = crate::abi_gen::noop_initializers().unwrap();
        for (os, linker) in [("linux", Linker::Gnu), ("macos", Linker::Ld64)] {
            let alone = super::cargo_alone::pure_rust_link_args(os, &list, &tmp).unwrap();
            let of_xtask = [
                pure_rust_link_flags(linker),
                noop_initializer_args(linker, &syms, &tmp).unwrap(),
            ]
            .concat();
            assert_eq!(alone, of_xtask, "{os}");
        }
        // what the linkers get: each of the list's names, by its spelling for the system
        let named = std::fs::read_to_string(&list).unwrap();
        let named: Vec<&str> = named
            .lines()
            .filter(|l| l.contains("initialize_"))
            .collect();
        assert!(named.len() > 100, "{}", named.len());
        let alone = super::cargo_alone::pure_rust_link_args("macos", &list, &tmp).unwrap();
        let script = std::fs::read_to_string(tmp.join("noop-initializers.ld")).unwrap();
        for name in named {
            let alias = format!("-Wl,-alias,_slean_noop_module_initializer,_{name}");
            assert!(alone.contains(&alias), "{name}");
            let provided = format!("PROVIDE({name} = slean_noop_module_initializer);");
            assert!(script.lines().any(|l| l == provided), "{name}");
        }
        // Windows links its symbol table, which only `xtask slean` makes
        assert!(super::cargo_alone::pure_rust_link_args("windows", &list, &tmp).is_none());
        std::fs::remove_dir_all(&tmp).unwrap();
    }

    /// spec 004 FR31, spec 035 DEC-9: `slean` links with host system flags only (zero
    /// stock Lean archives, zero Lean-generated C, zero `.ir`, and zero `leanc --print-ldflags`).
    #[test]
    fn pure_rust_link_flags_need_no_stock_lean() {
        use super::{Args, BTreeSet, Linker, pure_rust_link_flags, write_pure_rust_link_args};
        assert_eq!(
            pure_rust_link_flags(Linker::Gnu),
            vec!["-ldl", "-lm", "-lpthread", "-rdynamic"]
        );
        assert_eq!(
            pure_rust_link_flags(Linker::Ld64),
            vec![
                "-lm",
                "-lpthread",
                "-Wl,-dead_strip_dylibs",
                "-Wl,-export_dynamic"
            ]
        );
        assert_eq!(pure_rust_link_flags(Linker::LldMingw), ["-Wl,--build-id"]);
        let tmp = std::env::temp_dir().join(format!("slean-pure-rust-args-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        let args = Args::parse(std::iter::empty(), &[]).unwrap();
        let link = write_pure_rust_link_args(&args, &tmp, &BTreeSet::new()).unwrap();
        assert_eq!(link, tmp.join("link-args.txt"));
        let text = std::fs::read_to_string(&link).unwrap();
        assert!(
            !text.contains(".a"),
            "no stock archive in pure-Rust link: {text}"
        );
        let _ = std::fs::remove_dir_all(&tmp);
    }

    /// spec 004 FR26: the toolchain's tools are relative symbolic links to the multi-call binary in
    /// its `bin` (replacing the binaries of an older build), which elan unpacks and which keep
    /// Lean's library at the binary's real path.
    #[cfg(unix)]
    #[test]
    fn tools_are_links_to_the_multicall_binary() {
        let tmp = std::env::temp_dir().join(format!("slean-tool-links-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();
        std::fs::write(tmp.join("lean"), "binary").unwrap();
        std::fs::write(tmp.join("lake"), "an older build's lake").unwrap();
        super::link_tools(&tmp, super::MULTICALL_TOOLS, "lean").unwrap();
        super::link_tools(&tmp, super::MULTICALL_TOOLS, "lean").unwrap();
        for tool in super::MULTICALL_TOOLS {
            let link = tmp.join(tool);
            assert_eq!(
                std::fs::read_link(&link).unwrap(),
                std::path::Path::new("lean")
            );
            assert_eq!(std::fs::read_to_string(&link).unwrap(), "binary");
        }
        let _ = std::fs::remove_dir_all(&tmp);
    }

    /// spec 035 FR38 (issue #29): a Windows toolchain's tools are files of their own, copies of the
    /// starter, also where an older build left links to `lean.exe`, which stays as it was.
    #[cfg(unix)]
    #[test]
    fn windows_tools_are_copies_of_the_starter() {
        let tmp = std::env::temp_dir().join(format!("slean-starters-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(tmp.join("bin")).unwrap();
        let (bin, starter) = (tmp.join("bin"), tmp.join("starter"));
        std::fs::write(bin.join("lean"), "binary").unwrap();
        std::fs::write(&starter, "starter").unwrap();
        super::link_tools(&bin, super::MULTICALL_TOOLS, "lean").unwrap();
        super::place_starters(&bin, super::MULTICALL_TOOLS, &starter).unwrap();
        for tool in super::MULTICALL_TOOLS {
            let p = bin.join(tool);
            assert!(std::fs::symlink_metadata(&p).unwrap().is_file(), "{tool}");
            assert_eq!(std::fs::read_to_string(&p).unwrap(), "starter", "{tool}");
        }
        assert_eq!(std::fs::read_to_string(bin.join("lean")).unwrap(), "binary");
        let _ = std::fs::remove_dir_all(&tmp);
    }

    /// spec 004 FR18: a no-op `cargo xtask slean` compiles no crate: the toolchain binaries' build
    /// scripts watch only the link arguments that are files (`-l:libuv.a` names none, and a
    /// missing watched file re-runs the script, recompiling the binary, on every build).
    #[test]
    fn build_scripts_watch_only_paths() {
        for c in ["slean-cli", "slean-shared"] {
            let path = crate::util::crate_dir(&crate::util::repo_root(), c).join("build.rs");
            let text = std::fs::read_to_string(&path).unwrap();
            for line in text.lines().filter(|l| l.contains("ends_with(\".a\")")) {
                assert!(
                    line.contains("!arg.starts_with('-')"),
                    "{}: watches a link argument that may name no file: {line}",
                    path.display()
                );
            }
        }
    }

    /// spec 004 FR18: the symbol scan's `--lib` build sees the link-argument variables the gate
    /// build sets, so the libraries it compiles are the ones the binaries' build reuses: both
    /// name the gate files the same way.
    #[test]
    fn scan_and_gate_build_name_the_gate_files_alike() {
        let p = std::path::Path::new("/t/slean/lake-link-args.txt");
        assert_eq!(
            super::gate_file_name(p),
            std::path::Path::new("/t/slean/lake-link-args-gate.txt")
        );
        assert_eq!(
            super::gate_file_name(std::path::Path::new("/t/slean/link-args.txt")),
            std::path::Path::new("/t/slean/link-args-gate.txt")
        );
    }

    use super::resolve_cc_in;

    /// spec 010 FR10, spec 035 FR10: a memcheck or asan build (thin-LTO `release-debug`, PIE)
    /// keeps the stock libraries instead of re-linking its objects into a shared library, which
    /// their local-exec thread-local storage cannot go into: the `--memcheck` build's link failed
    /// (`R_X86_64_TPOFF32 against ... cannot be used with -shared`).
    #[test]
    fn a_checked_build_keeps_the_stock_libraries() {
        use super::{SharedFrom, shared_mode};
        // --memcheck and --asan: no --lto, not non-PIC, not PGO
        assert_eq!(shared_mode(false, false, false, true), SharedFrom::NotHere);
        if cfg!(any(target_os = "linux", target_os = "macos")) {
            // the gate build still links its own
            assert_eq!(shared_mode(false, false, false, false), SharedFrom::Link);
        }
    }

    /// spec 010 FR10: a build's binaries are looked for where cargo puts them: under the host
    /// triple with a `--target`, else in the profile's directory (the memcheck build's).
    #[test]
    fn the_binaries_are_where_cargo_puts_them() {
        use super::{bin_dir, target};
        let t = std::path::Path::new("/t");
        assert_eq!(
            bin_dir(
                t,
                "release-debug",
                &["--features", "slean-runtime,memcheck"]
            ),
            t.join("release-debug")
        );
        assert_eq!(
            bin_dir(t, "release", &["--features", "x", "--target", target()]),
            t.join(target()).join("release")
        );
    }

    /// spec 004 FR21, FR31: `--pgo`'s optimized build takes the library its instrumented build
    /// built from the same sources (`--library-from`, the instrumented toolchain) in place of
    /// building it again (`--library-from-source` and its `--library-src DIR` dropped); a build
    /// without a library from source keeps its arguments. One source of the core at most.
    #[test]
    fn pgo_s_optimized_build_takes_the_instrumented_build_s_library() {
        let s = |v: &[&str]| -> Vec<String> { v.iter().map(|x| x.to_string()).collect() };
        let (prof, generated) = (
            std::path::Path::new("/t/pgo/slean.profdata"),
            std::path::Path::new("/t/gen-tc"),
        );
        assert_eq!(
            super::pgo_optimized_args(
                &s(&[
                    "--library-from-source",
                    "--library-src",
                    "/src",
                    "--jobs",
                    "3"
                ]),
                prof,
                generated
            ),
            s(&[
                "--jobs",
                "3",
                "--library-from",
                "/t/gen-tc",
                "--pgo-use",
                "/t/pgo/slean.profdata"
            ])
        );
        assert_eq!(
            super::pgo_optimized_args(&s(&["--jobs", "3"]), prof, generated),
            s(&["--jobs", "3", "--pgo-use", "/t/pgo/slean.profdata"])
        );
        let two = super::slean_args(&s(&["--library-from", "/t", "--library-from-source"]));
        assert!(two.is_err_and(|e| e.contains("one at most")));
    }

    /// spec 035 FR10: a PIC build's libleanshared is its own link's; one whose binary's objects are not
    /// position-independent (thin LTO, PGO's optimized build on x86-64 Linux, spec 004 FR22) or are an executable's (the same
    /// on any Linux) has a build of its own; PGO's instrumented build has none.
    #[test]
    fn a_build_whose_objects_are_an_executables_builds_its_library_apart() {
        use super::{SharedFrom, shared_from};
        if !cfg!(any(target_os = "linux", target_os = "macos")) {
            return;
        }
        assert_eq!(shared_from(false, false), SharedFrom::Link);
        assert_eq!(shared_from(true, false), SharedFrom::Own);
        assert_eq!(
            shared_from(super::needs_own_shared(false, true), false),
            SharedFrom::Own
        );
        assert_eq!(shared_from(true, true), SharedFrom::NotHere);
        assert_eq!(shared_from(false, true), SharedFrom::NotHere);
    }

    /// spec 035 FR10: the library built apart is compiled as the binary is, with its profile where there is one, but
    /// position-independent.
    #[test]
    fn a_library_built_apart_has_the_binarys_flags_but_for_its_position() {
        use super::{Pgo, binary_rustflags, library_rustflags, of_the_processor};
        let of_position = |f: &String| f == "-Crelocation-model=static";
        for pgo in [Pgo::Off, Pgo::Use("/p.profdata".into())] {
            let mut binary = binary_rustflags("release", false, &pgo, false);
            assert_eq!(binary.iter().any(of_position), super::static_relocation());
            let of_both = [of_the_processor(), pgo.rustflags()].concat();
            binary.retain(|f| of_both.contains(f));
            assert_eq!(binary, of_both);
            let library = library_rustflags(&pgo);
            assert!(!library.iter().any(of_position));
            assert_eq!(
                library[super::static_relocation() as usize..],
                binary[..],
                "{pgo:?}"
            );
        }
    }

    /// spec 004 FR22: thin-LTO builds (`--lto`, PGO) compile the binaries non-PIC; the gate
    /// profile and the instrumented debug builds keep rustc's default.
    #[test]
    fn thin_lto_builds_compile_non_pic() {
        use super::{Pgo, binary_rustflags};
        // (x86-64 Linux; spec 035 FR7: Apple Silicon executables stay position-independent. And FR21's of the processor beside it)
        let mut static_reloc: Vec<String> = if super::static_relocation() {
            vec!["-Crelocation-model=static".to_string()]
        } else {
            vec![]
        };
        static_reloc.extend(super::of_the_processor());
        assert_eq!(
            !super::of_the_processor().is_empty(),
            cfg!(target_arch = "x86_64")
        );
        assert_eq!(
            super::static_relocation(),
            cfg!(all(target_os = "linux", target_arch = "x86_64"))
        );
        // (every build but the PGO ones also passes the no-op `--cfg slean_no_crosscheck`, FR27)
        let no_crosscheck = vec!["--cfg".to_string(), "slean_no_crosscheck".to_string()];
        assert_eq!(
            binary_rustflags("release", false, &Pgo::Off, false),
            [static_reloc.clone(), no_crosscheck.clone()].concat()
        );
        assert_eq!(
            binary_rustflags("gate", false, &Pgo::Off, false),
            no_crosscheck
        );
        assert_eq!(
            binary_rustflags("release", true, &Pgo::Off, false),
            no_crosscheck
        );
        // spec 003 FR10: AddressSanitizer is among the flags of an --asan build, and of no other (Dec 23: two sets of
        // flags in one variable, and the second replaced the first).
        let asan = binary_rustflags("release-debug", true, &Pgo::Off, true);
        assert_eq!(asan[0], "-Zsanitizer=address");
        assert_eq!(asan[1], "-Cllvm-args=-asan-use-after-return=never");
        assert_eq!(asan[2..], no_crosscheck[..]);
        // (what it's told of slean-os is of the profile that it's built with)
        let profile = super::toolchain_profile(false, false, true, false).unwrap();
        let [_, _, of_one] = super::NO_MARKS_OF_FRAMES_THAT_NEVER_RETURN;
        assert!(of_one.starts_with(&format!("profile.{profile}.package.slean-os.")));
        let mut generate = static_reloc.clone();
        generate.push("-Cprofile-generate".to_string());
        assert_eq!(
            binary_rustflags("release", false, &Pgo::Generate, false)[..generate.len()],
            generate[..]
        );
        let p = std::path::PathBuf::from("/t/slean.profdata");
        let trained = [
            "-Cprofile-use=/t/slean.profdata",
            "-Cllvm-args=-pgso=false",
            "-Cllvm-args=-inline-cold-callsite-threshold=250",
        ];
        let p = Pgo::Use(p);
        assert_eq!(
            binary_rustflags("release", false, &p, false)[static_reloc.len()..],
            trained[..]
        );
        // (the library that programs load is a build of its own)
        let library = super::library_rustflags(&p);
        assert_eq!(library[library.len() - trained.len()..], trained[..]);
    }

    /// spec 004 FR21: with [`super::EMPTIES_REGISTERS`] a whole number is made a float in a register that waits for nothing, and without it not
    /// (or else LLVM does it by itself, and the flag can go).
    #[test]
    fn a_number_becomes_a_float_in_an_emptied_register() {
        if !super::made_for().is_x86_64() {
            return;
        }
        let dir = std::env::temp_dir().join(format!("slean-register-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("a directory");
        let source = dir.join("quotient.rs");
        let text = "#![crate_type = \"lib\"]\n#[unsafe(no_mangle)]\npub fn quotient(m: i64, p: f64) -> f64 {\n    m as f64 / p\n}\n";
        std::fs::write(&source, text).expect("the source");
        // (the lines of the function that name a register for floats. Into a file here, not to rustc's output: for that it writes one into the directory
        // that it runs in, by a name made of the source file's alone, and two at once take it away from each other)
        let asm = dir.join("quotient.s");
        let made = |flags: &[&str]| -> Vec<String> {
            let mut cmd = std::process::Command::new("rustc");
            cmd.args(["--edition=2024", "-O", "--emit=asm", "-o"])
                .arg(&asm);
            let ran = cmd.args(flags).arg(&source).output().expect("rustc");
            assert!(
                ran.status.success(),
                "{}",
                String::from_utf8_lossy(&ran.stderr)
            );
            let text = std::fs::read_to_string(&asm).expect("the function");
            let lines = text.lines().filter(|l| l.contains("xmm"));
            lines.map(|l| l.trim().to_string()).collect()
        };
        let emptied = |code: &[String]| {
            let at = code.iter().position(|l| l.starts_with("cvtsi2sd"));
            let at = at.unwrap_or_else(|| panic!("no number becomes a float: {code:?}"));
            at > 0 && code[at - 1].starts_with("xorp")
        };
        let (with, without) = (made(&[super::EMPTIES_REGISTERS]), made(&[]));
        assert!(emptied(&with), "{with:?}");
        assert!(!emptied(&without), "the flag isn't needed: {without:?}");
        std::fs::remove_dir_all(&dir).expect("removed");
    }

    /// spec 015 FR113: with [`super::BEGINS_AT_64`] each function begins at a multiple of 64, and with [`super::LOOPS_BEGIN_AT_32`] a loop that has no
    /// other one in it at a multiple of 32, whatever stands before them; without these not (or else LLVM does it by itself, and the flag can go).
    #[test]
    fn functions_and_loops_begin_where_a_cpu_takes_them_whole() {
        if !super::made_for().is_x86_64() {
            return;
        }
        let dir = std::env::temp_dir().join(format!("slean-begins-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("a directory");
        let (source, asm) = (dir.join("counts.rs"), dir.join("counts.s"));
        // (it goes over an array's elements and does something of those that are objects)
        let text = r#"#![crate_type = "lib"]
#[unsafe(no_mangle)]
pub unsafe fn counts(its: *const *mut i32, n: usize) {
    unsafe {
        for i in 0..n {
            let x = *its.add(i);
            if x as usize & 1 == 0 {
                *x += 1;
            }
        }
    }
}
"#;
        std::fs::write(&source, text).expect("the source");
        // (where the function has to begin, and some of what's in it, as powers of two)
        let places = |flags: &[&str]| -> (u32, Vec<u32>) {
            let mut cmd = std::process::Command::new("rustc");
            cmd.args(["--edition=2024", "-O", "--emit=asm", "-o"])
                .arg(&asm);
            let ran = cmd.args(flags).arg(&source).output().expect("rustc");
            let says = String::from_utf8_lossy(&ran.stderr);
            assert!(ran.status.success(), "{says}");
            let text = std::fs::read_to_string(&asm).expect("the function");
            let (before, its) = text.split_once("counts:").expect("it");
            let of = |text: &str| -> Vec<u32> {
                let lines = text
                    .lines()
                    .filter_map(|l| l.trim().strip_prefix(".p2align"));
                let first = lines.filter_map(|l| l.trim().split([',', ' ', '\t']).next());
                first.filter_map(|n| n.parse().ok()).collect()
            };
            (of(before).pop().unwrap_or(0), of(its))
        };
        let (begins, loops) = places(&[super::BEGINS_AT_64]);
        assert!(begins == 6 && !loops.contains(&5), "{begins}, {loops:?}");
        let (begins, loops) = places(&[super::LOOPS_BEGIN_AT_32]);
        assert!(begins < 6 && loops.contains(&5), "{begins}, {loops:?}");
        let (begins, loops) = places(&[]);
        assert!(begins < 6 && !loops.contains(&5), "{begins}, {loops:?}");
        std::fs::remove_dir_all(&dir).expect("removed");
    }

    /// spec 004 FR18: the gate build's symbol scan builds the libraries under the binaries' own
    /// target and flags (the no-op crosscheck cfg), so the binaries' build compiles none again;
    /// the release, PGO and sanitizer builds read the normal build's libraries (positive control).
    #[test]
    fn the_gate_scan_builds_the_binaries_libraries() {
        use super::{Pgo, binary_rustflags, scan_mirrors_binaries};
        assert!(scan_mirrors_binaries(
            &binary_rustflags("gate", false, &Pgo::Off, false),
            false
        ));
        assert!(!scan_mirrors_binaries(
            &binary_rustflags("gate", false, &Pgo::Off, false),
            true
        ));
        assert!(!scan_mirrors_binaries(
            &binary_rustflags("release", false, &Pgo::Generate, false),
            false
        ));
        assert!(!scan_mirrors_binaries(&[], false));
        if super::static_relocation() {
            assert!(!scan_mirrors_binaries(
                &binary_rustflags("release", false, &Pgo::Off, false),
                false
            ));
        }
    }
    /// spec 004: every build but the PGO ones keeps passing the no-op `--cfg
    /// slean_no_crosscheck`, so the gate builds keep their codegen flags and target directory; the
    /// PGO builds don't (positive control).
    #[test]
    fn builds_keep_the_no_op_crosscheck_cfg() {
        use super::{Pgo, binary_rustflags};
        let off = |f: &[String]| {
            f.windows(2)
                .any(|w| w[0] == "--cfg" && w[1] == "slean_no_crosscheck")
        };
        assert!(off(&binary_rustflags("gate", false, &Pgo::Off, false)));
        assert!(off(&binary_rustflags("release", false, &Pgo::Off, false)));
        assert!(off(&binary_rustflags("release", true, &Pgo::Off, false)));
        assert!(!off(&binary_rustflags(
            "release",
            false,
            &Pgo::Generate,
            false
        )));
    }

    /// spec 002: a bare compiler name resolves past a Lean toolchain's `bin` (`leanc` beside
    /// it: its clang has no system headers); without one, the first on `PATH` wins; a path stays.
    #[test]
    fn bare_cc_skips_lean_toolchains() {
        let tmp = std::env::temp_dir().join(format!("slean-cc-{}", std::process::id()));
        let lean_bin = tmp.join("lean/bin");
        let sys_bin = tmp.join("sys/bin");
        for d in [&lean_bin, &sys_bin] {
            std::fs::create_dir_all(d).unwrap();
            std::fs::write(d.join("clang"), "").unwrap();
        }
        std::fs::write(lean_bin.join("leanc"), "").unwrap();
        let path = std::env::join_paths([&lean_bin, &sys_bin]).unwrap();
        let sys_clang = sys_bin.join("clang").to_string_lossy().into_owned();
        assert_eq!(resolve_cc_in("clang", Some(&path)), sys_clang);
        assert_eq!(resolve_cc_in("/opt/cc", Some(&path)), "/opt/cc");
        std::fs::remove_file(lean_bin.join("leanc")).unwrap();
        let lean_clang = lean_bin.join("clang").to_string_lossy().into_owned();
        assert_eq!(resolve_cc_in("clang", Some(&path)), lean_clang);
        let _ = std::fs::remove_dir_all(&tmp);
    }
}

/// The sccache binary, when installed (`~/.cargo/bin/sccache` or on PATH).
fn sccache() -> Option<String> {
    // Opt-in (SLEAN_SCCACHE=1): sccache 0.10 failed a whole build zipping slean-tactic's
    // outputs ("I/O error (os error 5)", Dec 10), so it is no default.
    std::env::var_os("SLEAN_SCCACHE")?;
    let home =
        PathBuf::from(std::env::var_os("HOME").unwrap_or_default()).join(".cargo/bin/sccache");
    if home.exists() {
        return Some(home.to_string_lossy().to_string());
    }
    Command::new("sccache")
        .arg("--version")
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|_| "sccache".to_string())
}

/// Writes `text` to `path` only when it differs, keeping the file's mtime otherwise: slean-cli's,
/// slean-lake's and slean-leanexport's build scripts rerun (and relink, ~6 min of thin LTO each)
/// when a file they watch is rewritten, even unchanged (Dec 10: a no-change `cargo xtask slean`
/// took 18 min).
fn write_if_changed(path: &Path, text: &str) -> Result<(), String> {
    if std::fs::read_to_string(path).ok().as_deref() == Some(text) {
        return Ok(());
    }
    std::fs::write(path, text).map_err(|e| format!("{}: {e}", path.display()))
}

/// spec 004 FR18: how many code units of the crate `of` a build compiled that began at `started`, and how large the largest is; none
/// where the build didn't compile the crate, or keeps nothing for the next one. The compiler puts the instances of a generic function
/// of another crate's into one unit for that function's module, so a small function that isn't `#[inline]` can make each edit cost a
/// minute (spec 023 FR33): this line is where it shows.
fn units_since(incremental: &Path, of: &str, started: SystemTime) -> Option<String> {
    let newest = |dirs: Vec<PathBuf>| {
        let at = |d: &PathBuf| d.metadata().and_then(|m| m.modified()).ok();
        dirs.into_iter().filter(|d| d.is_dir()).max_by_key(at)
    };
    let inside = |d: &Path, starts: &str| -> Vec<PathBuf> {
        let all = std::fs::read_dir(d).into_iter().flatten().flatten();
        let named = all.filter(|e| e.file_name().to_string_lossy().starts_with(starts));
        named.map(|e| e.path()).collect()
    };
    // (a session of the compiler's is a directory; those of an earlier build's flags stand beside it)
    let sessions = inside(incremental, of)
        .iter()
        .flat_map(|c| inside(c, "s-"))
        .collect();
    let session = newest(sessions)?;
    let sizes: Vec<u64> = inside(&session, "")
        .iter()
        .filter(|f| f.extension().is_some_and(|x| x == "o"))
        .filter_map(|f| f.metadata().ok())
        .filter(|m| m.modified().is_ok_and(|at| at >= started))
        .map(|m| m.len())
        .collect();
    let largest = *sizes.iter().max()?;
    let (n, mb) = (sizes.len(), largest as f64 / 1e6);
    let what = of.trim_end_matches('-').replace('_', "-");
    Some(format!(
        "{what}: {n} code units compiled, the largest of {mb:.1} MB (spec 004 FR18)"
    ))
}

/// Makes `file` one that was changed just now.
fn touched(file: &Path) -> Result<(), String> {
    let open = std::fs::File::options().append(true).open(file);
    open.and_then(|f| f.set_modified(std::time::SystemTime::now()))
        .map_err(|e| format!("{}: {e}", file.display()))
}

/// The C compiler of a build for Windows: `--cc`, `CC`, or else clang; the kit's on another machine (spec 035 FR42).
fn clang(args: &Args) -> Result<String, String> {
    if is_elsewhere() {
        return Ok(crate::kit::compiler()?.display().to_string());
    }
    let given = args.value("cc").map(String::from);
    let given = given.or_else(|| std::env::var("CC").ok());
    Ok(resolve_cc(&given.unwrap_or_else(|| "clang".into())))
}

/// The C compiler for the gate profile's trap object: `--cc` when given, else `cc`.
fn cc_for_trap(args: &Args) -> Result<String, String> {
    match args.value("cc") {
        Some(cc) => Ok(cc.to_string()),
        None if is_elsewhere() => Ok(crate::kit::compiler()?.display().to_string()),
        None => Ok("cc".into()),
    }
}

/// The trap every symbol a gate link leaves unresolved aliases: a call aborts, naming the build. (No headers: this machine has
/// none of macOS's, spec 035 FR42.)
const GATE_TRAP_C: &str = "/* spec 004 FR18: the no-LTO gate build PROVIDEs every symbol its link leaves unresolved as\n   this trap (generated by cargo xtask slean). */\nlong write(int, const void *, unsigned long);\nvoid abort(void);\nvoid slean_gate_unresolved(void) {\n  static const char text[] = \"slean: called a symbol the no-LTO gate build left unresolved; `cargo xtask slean --lto` links it strictly\\n\";\n  write(2, text, sizeof text - 1);\n  abort();\n}\n";

/// Whether `ld.lld` is present on `PATH`.
fn ld_lld_on_path() -> bool {
    let Some(path) = std::env::var_os("PATH") else {
        return false;
    };
    std::env::split_paths(&path).any(|dir| dir.join("ld.lld").is_file())
}

/// Whether this Linux host links with `lld` (`rust-lld` default on x86_64, `-fuse-ld=lld` on
/// aarch64 when `ld.lld` is on `PATH`).
fn linux_uses_lld() -> bool {
    match made_for() {
        Platform::Linux => true,
        Platform::LinuxAarch64 => ld_lld_on_path(),
        _ => false,
    }
}

/// The gate profile's link-argument file (`<name>-gate.txt` beside it): the normal arguments,
/// the trap object, and a linker script PROVIDing each recorded unresolved symbol as the trap
/// (named by its content, so a new symbol changes the arguments and relinks).
fn gate_link_files(cc: &str, link_file: &Path) -> Result<PathBuf, String> {
    let dir = link_file.parent().ok_or("link-args.txt has no directory")?;
    let trap_c = dir.join("slean-gate-trap.c");
    let trap_o = dir.join("slean-gate-trap.o");
    let list = gate_unresolved(dir);
    // ld64 (spec 035 FR7) takes no linker script, and `-alias` defines a symbol even in a binary
    // that defines it itself (lake defines `runtime_initialize_LakeMain`, which leanchecker leaves
    // unresolved): on macOS the trap itself is weak and each recorded symbol is its alias in the
    // trap's own assembly, so a real definition wins, as with `PROVIDE_HIDDEN`.
    let trap_text = if made_for().is_mac() {
        let mut t = format!("#pragma weak slean_gate_unresolved\n{GATE_TRAP_C}");
        for s in &list {
            t.push_str(&format!(
                "__asm__(\".globl _{s}\\n.set _{s}, _slean_gate_unresolved\");\n"
            ));
        }
        t
    } else if made_for().is_windows() {
        // COFF / MinGW lld takes no ELF `PROVIDE_HIDDEN` script (spec 035 FR11): emit weak C
        // stubs so any strong definition in Rust or C wins.
        let mut t = GATE_TRAP_C.to_string();
        for s in &list {
            t.push_str(&format!(
                "__attribute__((weak)) void {s}(void) {{ slean_gate_unresolved(); }}\n"
            ));
        }
        t
    } else {
        GATE_TRAP_C.to_string()
    };
    write_if_changed(&trap_c, &trap_text)?;
    let stale = |o: &Path, c: &Path| -> bool {
        let m = |p: &Path| std::fs::metadata(p).and_then(|m| m.modified()).ok();
        match (m(o), m(c)) {
            (Some(o), Some(c)) => o < c,
            _ => true,
        }
    };
    if stale(&trap_o, &trap_c) {
        let mut c = cc_command(cc);
        c.args(macos_min()).args(["-c", "-O2"]);
        if !made_for().is_windows() {
            c.arg("-fPIC");
        }
        let s = c
            .arg("-o")
            .arg(&trap_o)
            .arg(&trap_c)
            .status()
            .map_err(|e| format!("{cc}: {e}"))?;
        if !s.success() {
            return Err(format!("{cc} -c {} failed", trap_c.display()));
        }
    }
    let mut ld = String::from(
        "/* spec 004 FR18: symbols the no-LTO gate link leaves unresolved (cargo xtask slean). */\n",
    );
    for s in &list {
        ld.push_str(&format!("PROVIDE_HIDDEN({s} = slean_gate_unresolved);\n"));
    }
    let key = {
        use std::hash::{Hash, Hasher};
        let mut h = std::collections::hash_map::DefaultHasher::new();
        ld.hash(&mut h);
        format!("{:016x}", h.finish())
    };
    let script = dir.join(format!("gate-unresolved-{key}.ld"));
    write_if_changed(&script, &ld)?;
    if let Ok(entries) = std::fs::read_dir(dir) {
        for e in entries.flatten() {
            let n = e.file_name().to_string_lossy().to_string();
            if n.starts_with("gate-unresolved-") && n.ends_with(".ld") && e.path() != script {
                let _ = std::fs::remove_file(e.path());
            }
        }
    }
    let gate_file = |f: &Path| -> Result<PathBuf, String> {
        let out = gate_file_name(f);
        let base = std::fs::read_to_string(f).map_err(|e| format!("{}: {e}", f.display()))?;
        let text = if made_for().is_mac() || made_for().is_windows() {
            // ld64 and Windows COFF carry trap aliases/weak stubs in `trap_o`.
            format!("{}\n{}\n", base.trim_end(), trap_o.display())
        } else if linux_uses_lld() {
            format!(
                "{}\n{}\n{}\n-Wl,--error-limit=0\n-Wl,--no-demangle\n",
                base.trim_end(),
                trap_o.display(),
                script.display()
            )
        } else {
            format!(
                "{}\n{}\n{}\n-Wl,--no-demangle\n",
                base.trim_end(),
                trap_o.display(),
                script.display()
            )
        };
        write_if_changed(&out, &text)?;
        Ok(out)
    };
    gate_file(link_file)
}

/// spec 006 FR15: hard-fails if `dir/gate-unresolved.txt` holds any unresolved symbol so missing
/// Rust exports (e.g. `lean_st_ref_set`) can never silently ship as gate traps.
pub(crate) fn check_gate_unresolved(dir: &Path) -> Result<(), String> {
    let list = gate_unresolved(dir);
    if list.is_empty() {
        return Ok(());
    }
    let names: Vec<String> = list.into_iter().collect();
    Err(format!(
        "spec 006 FR15: {} holds {} unresolved symbol(s): {} — export every missing symbol in Rust before building or pushing",
        dir.join("gate-unresolved.txt").display(),
        names.len(),
        names.join(", ")
    ))
}

/// The symbols recorded as unresolved by earlier gate links (`gate-unresolved.txt`).
fn gate_unresolved(dir: &Path) -> BTreeSet<String> {
    std::fs::read_to_string(dir.join("gate-unresolved.txt"))
        .unwrap_or_default()
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(String::from)
        .collect()
}

/// Records the symbols a failed gate link reported undefined; the number of changes. lld says
/// `undefined symbol: X`; GNU ld.bfd says `undefined reference to \`X'` or `'X'`; ld64 lists
/// `"_X", referenced from:` under "Undefined symbols", and a recorded symbol something now defines
/// comes back as `duplicate symbol '_X'` (its trap alias clashes), which takes it off the list
/// (spec 035 FR7).
fn gate_add_unresolved(link_file: &Path, stderr: &str) -> Result<usize, String> {
    let dir = link_file.parent().ok_or("link-args.txt has no directory")?;
    let mut list = gate_unresolved(dir);
    let mut changes = 0;
    for l in stderr.lines() {
        if let Some((_, s)) = l.split_once("undefined symbol: ") {
            let s = s.trim();
            if !s.is_empty() && !s.contains(' ') && list.insert(s.to_string()) {
                changes += 1;
            }
        } else if let Some((_, rest)) = l.split_once("undefined reference to ") {
            let rest = rest.trim_start_matches(['`', '\'']);
            if let Some((s, _)) = rest.split_once('\'')
                && !s.is_empty()
                && !s.contains(' ')
                && list.insert(s.to_string())
            {
                changes += 1;
            }
        } else if let Some(rest) = l.trim_start().strip_prefix("\"_")
            && let Some((s, tail)) = rest.split_once('"')
            && tail.starts_with(", referenced from")
        {
            if !s.is_empty() && list.insert(s.to_string()) {
                changes += 1;
            }
        } else if let Some(rest) = l.trim_start().strip_prefix("duplicate symbol '_")
            && let Some((s, _)) = rest.split_once('\'')
            && list.remove(s)
        {
            changes += 1;
        }
    }
    let text: String = list.iter().map(|s| format!("{s}\n")).collect();
    write_if_changed(&dir.join("gate-unresolved.txt"), &text)?;
    Ok(changes)
}

/// `cargo build --profile <profile>` of the toolchain's `packages`, with `features` (the
/// `cargo xtask slean` flags' cargo arguments): each `--features` list qualified by every package,
/// the other arguments as they are.
/// The packages whose libraries a toolchain links (their version features select the Lean
/// version).
pub(crate) const TOOLCHAIN_LIBRARIES: [&str; 4] = [
    "slean-cli",
    "slean-lake",
    "slean-leanexport",
    "slean-frontend",
];

fn toolchain_cargo_args(profile: &str, features: &[&str], packages: &[&str]) -> Vec<String> {
    let mut args: Vec<String> = vec!["build".into(), "--profile".into(), profile.into()];
    for p in packages {
        args.push("-p".into());
        args.push(p.to_string());
    }
    let mut i = 0;
    while i < features.len() {
        if features[i] == "--features" && i + 1 < features.len() {
            let qualified: Vec<String> = features[i + 1]
                .split(',')
                .filter(|f| !f.is_empty())
                .flat_map(|f| packages.iter().map(move |p| format!("{p}/{f}")))
                .collect();
            args.push("--features".into());
            args.push(qualified.join(","));
            i += 2;
        } else {
            args.push(features[i].to_string());
            i += 1;
        }
    }
    args
}
