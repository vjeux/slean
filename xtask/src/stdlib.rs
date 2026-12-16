//! `cargo xtask stdlib`: compiles the C that Lean's compiler generated for Lean's own `Init`,
//! `Std`, `Lean`, `LeanExport` and `Lake` against slean's `lean.h`, archives one static library
//! per package, and writes the link arguments that `slean-cli`'s build script uses to link the
//! `slean` binary (`SLEAN_INTERNAL_LINK_ARGS`).
//!
//! The generated C comes from a Lean build directory (stage 1 of Lean's CMake build, whose
//! `lib/temp` holds one `.c` per module). The runtime is slean-rt: none of Lean's C++ is linked
//! (CaDiCaL and Lean's bindings to it come from slean-cadical, spec 028 DEC-3).

use crate::util::{self, Args};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::SystemTime;

/// Packages compiled, in dependency order (dependents first, for the linker).
pub(crate) const PACKAGES: &[&str] = &["Lake", "LeanExport", "Lean", "Std", "Init"];

/// Lean's own packages: the code of Lean's `lean` executable (its libleanshared). Lake and
/// LeanExport are the other tools' (Lean's libLake_shared), which the multi-call binary links too
/// but hides from `lean`'s by-name lookups (spec 004 FR26).
const SLEAN_PACKAGES: &[&str] = &["Lean", "Std", "Init"];

/// Flags Lean's build uses for the generated C of its own libraries (see `leanc --print-cflags`
/// and Lake's `-O3 -DNDEBUG` for release builds); `LEAN_EXPORTING` gives `LEAN_EXPORT` symbols
/// default visibility, so the IR interpreter can find them with `dlsym`.
const CFLAGS: &[&str] = &[
    "-O3",
    "-DNDEBUG",
    "-fstack-clash-protection",
    "-ffp-contract=off",
    "-fdata-sections",
    "-ffunction-sections",
    "-fPIC",
    "-fvisibility=hidden",
    "-DLEAN_EXPORTING",
    "-Wno-unused-command-line-argument",
];

/// macOS (spec 035 FR7): the oldest release slean's binaries run on, the stock toolchain's (its
/// `lean` says `minos 11.0`) and rustc's default for aarch64-apple-darwin, so C and Rust objects
/// agree (clang otherwise targets the running macOS); and globals without an initializer as real
/// definitions, as on Linux: Apple's clang makes `lean_object* x;` a common symbol, which has no
/// section, so a ported module's original kept it unaliased and slean stopped at startup on
/// "the original of l_Lean_Parser_mkInputContext___auto__1 ... is not linked".
const MACOS_MIN: &[&str] = if cfg!(target_vendor = "apple") {
    &["-mmacosx-version-min=11.0", "-fno-common"]
} else {
    &[]
};

/// `--coverage`: every function of Lean's generated C calls a coverage hook on entry, with a
/// table of the functions' addresses (crates/slean-coverage records them for the oracle's test
/// selection).
const COVERAGE_CFLAG: &str = "-fsanitize-coverage=func,trace-pc-guard,pc-table";
/// `--memcheck`: `lean.h`'s reference count operations check for freed objects (slean-rt's memcheck).
const MEMCHECK_CFLAG: &str = "-DSLEAN_MEMCHECK";
/// `--asan`: AddressSanitizer instrumentation, with memcheck (`lean.h`'s checks too).
const ASAN_CFLAGS: &[&str] = &[
    "-DSLEAN_MEMCHECK",
    "-fsanitize=address",
    "-fno-omit-frame-pointer",
    // ODR indicators keep their global's original name, so the renamed originals of ported
    // definitions would clash with the ports' own
    "-fno-sanitize-address-use-odr-indicator",
];
/// The Rust target triple for a supported `(os, arch)` pair (spec 035 FR3, FR7, FR11).
const fn host_target_for(os: &str, arch: &str) -> &'static str {
    match (os.as_bytes(), arch.as_bytes()) {
        (b"macos", b"aarch64") => "aarch64-apple-darwin",
        (b"macos", b"x86_64") => "x86_64-apple-darwin",
        (b"linux", b"aarch64") => "aarch64-unknown-linux-gnu",
        (b"windows", b"x86_64") => "x86_64-pc-windows-gnullvm",
        _ => "x86_64-unknown-linux-gnu",
    }
}

/// The target an `--asan`, `--lto` or PGO build names explicitly (so that its RUSTFLAGS stay off
/// build scripts and procedural macros).
const HOST_TARGET: &str = host_target_for(std::env::consts::OS, std::env::consts::ARCH);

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
    if cfg!(target_vendor = "apple") && std::env::var_os("MACOSX_DEPLOYMENT_TARGET").is_none() {
        cmd.env("MACOSX_DEPLOYMENT_TARGET", "11.0");
    }
}

pub const USAGE: &str =
    "  stdlib [--toolchain-base DIR] [--include DIR] [--out DIR] [--cc CC] [--ar AR] [--jobs N]
         [--coverage | --memcheck | --asan]
      Lean's code from the Lean version's release (--toolchain-base, default elan's; spec 004
      FR30), with no Lean build: with zero C (the cold tail) Init, Std and the drivers compiled
      from its IR; otherwise the C its `lean --c` generates from its sources (Init's, Std's and the
      drivers'; every package's on another Lean version; into target/slean/lean-c), compiled
      against lean/lean.h in --include (default crates/slean-rt/include); the other packages'
      objects read from its archives (their symbols only), its CaDiCaL and libc++. Writes
      lib/lib<Pkg>.a and link-args.txt (for SLEAN_INTERNAL_LINK_ARGS: the multi-call binary's, spec 004
      FR26) to --out (default target/slean). The link is all-Rust (spec 002 FR28): none of Lean's,
      Lake's or LeanExport's compiled code is linked (every module of theirs is defined in Rust;
      their archives are still written, for the tools that read them), and the forwarders that
      could only reach it stay out of the dynamic symbol table; Init, Std and the originals of
      their ported modules stay in. The runtime is slean-rt (the `slean-runtime` feature of
      slean-cli and the tools' libraries): none of Lean's C++ is linked but CaDiCaL and its
      bindings. --coverage compiles the C with function coverage hooks
      (-fsanitize-coverage) into target/slean-coverage; `slean --coverage` builds slean and lake
      with crates/slean-coverage into target/coverage and the toolchain
      target/slean-coverage-toolchain (for `cargo xtask oracle coverage`).
      --memcheck compiles the C with -DSLEAN_MEMCHECK into target/slean-memcheck; `slean
      --memcheck` builds slean and lake with slean-rt's memory checking debug mode (the `memcheck`
      features: freed blocks poisoned and quarantined, reference count operations on freed objects,
      double frees and writes after free abort with a report) into target/memcheck and the
      toolchain target/slean-memcheck-toolchain.
      --asan is --memcheck with AddressSanitizer: the C compiled with -fsanitize=address into
      target/slean-asan, slean and lake with -Zsanitizer=address (stable rustc, RUSTC_BOOTSTRAP)
      and slean-rt's `asan` feature (quarantined blocks poisoned in ASan's shadow memory) into
      target/asan, and the toolchain target/slean-asan-toolchain.
  slean [stdlib flags] [--toolchain-base DIR]
      `stdlib`, then `cargo build -p slean-cli --bin slean` (the `gate` profile, or `release`
      with --lto), linked with its output: the multi-call binary (spec 004 FR26), every tool in
      one; the Rust crates' symbols come first from `--lib` of the libraries, same profile and
      features (no link). Then a toolchain directory target/slean-toolchain (bin/lean = slean;
      bin/lake, bin/leanc, bin/leanexport, bin/leanchecker, bin/leanir and bin/kcheck symbolic
      links to it; the rest from
      --toolchain-base, default elan's v4.36.0 release if installed, else the Lean build)
      for `elan toolchain link slean target/slean-toolchain`. bin/cadical is one of its links
      too (CaDiCaL's command-line App, spec 028 DEC-3). --library-from-source builds Lean's
      library (Init, Std, Lean, LeanExport, Lake, LakeMain, LeanChecker, LeanIR, Leanc) from
      the version's pinned sources (`xtask lean-src`) with the toolchain just linked, in
      target/slean-library/<minor>, and installs its `.slean` and `.ilean` files in the
      toolchain's lib/lean in place of the release's module files (spec 004 FR31);
      --library-src DIR builds it from a release's `src` directory at hand instead (a
      toolchain's `src/lean`).
      Zero-C (spec 002 FR30): on Linux the default Lean version links Init, Std and Lake compiled
      from the release's IR by slean's AOT backend (the cold tail, target/slean/lib/
      libInitStdIR.a), no C of theirs; --c-init-std links Init's and Std's C archives instead (as
      macOS and Windows still do by default); --cold-tail asks for the cold tail anywhere,
      --cold-tail-packages P,... adds packages to it (Lake), --cold-tail-ir-from DIR compiles
      it from a slean-built library's .slean files, --cold-tail-trace records each function's
      first run (`SLEAN_LOG=cold-tail-trace`).
      Thin-LTO builds (--lto, PGO) compile the binaries with -C relocation-model=static, for
      the host target (target/x86_64-unknown-linux-gnu/release): direct calls, no GOT (x86-64
      Linux only: Mach-O executables on Apple Silicon are position-independent).
      Profile-guided optimization (thin LTO): --pgo-generate builds target/slean-pgo-gen-toolchain
      instrumented (its lean only; raw profiles where LLVM_PROFILE_FILE says); --pgo-use FILE
      builds target/slean-pgo-toolchain with a merged profile; --pgo does both, training on every
      eighth file of lean4's tests/elab and merging with rustup's llvm-profdata (llvm-tools).
      --pgo builds the release and benchmark toolchain (the nightly's; ~10% fewer cycles than
      --lto), with the port switches compiled out (SLEAN_RUST and SLEAN_RUST_CHECK ignored);
      --lto is the quick build for A/B loops and keeps them.
      The thin-LTO builds have no debug info (the `release` profile); --debuginfo (with --lto
      or --pgo) builds them with line tables (`release-debug`, for perf annotate or a symbolized
      backtrace), as are the --memcheck and --asan builds.
";

struct Unit {
    c: PathBuf,
    o: PathBuf,
    package: &'static str,
    /// The Lean module, e.g. `Lean.PrivateName` for `Lean/PrivateName.c`.
    module: String,
}

fn mtime(p: &Path) -> Option<SystemTime> {
    std::fs::metadata(p).and_then(|m| m.modified()).ok()
}

/// The C compiler a bare name (`clang`) means: the first on `PATH` outside a Lean toolchain's
/// `bin` (one with `leanc` beside it), whose bundled clang has no system headers. A path, or a
/// name found nowhere else, is kept. The main compile and the weak-originals step both use it, and
/// the object cache's stamp records it, so a different compiler recompiles everything
/// (spec 002 FR15).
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

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let flags = [
        "toolchain-base",
        "include",
        "out",
        "cc",
        "ar",
        "jobs",
        "runtime",
        "pgo-use",
        "cold-tail-packages",
        "cold-tail-ir-from",
    ];
    let args = Args::parse(args, &flags)?;
    args.check(
        &[
            &flags[..],
            &[
                "coverage",
                "memcheck",
                "asan",
                "pgo-generate",
                "cold-tail",
                "cold-tail-trace",
                "c-init-std",
            ],
        ]
        .concat(),
    )?;
    compile(&args, &BTreeSet::new()).map(|_| ())
}

/// `cargo xtask slean`: `stdlib`, then `cargo build --release -p slean-cli` linking its output.
pub fn build_slean(args: impl Iterator<Item = String>) -> Result<(), String> {
    let flags = [
        "lean-version",
        "include",
        "out",
        "cc",
        "ar",
        "jobs",
        "toolchain-base",
        "runtime",
        "pgo-use",
        "cold-tail-packages",
        "cold-tail-ir-from",
        "library-src",
    ];
    let raw: Vec<String> = args.collect();
    let args = Args::parse(raw.iter().cloned(), &flags)?;
    args.check(
        &[
            &flags[..],
            &[
                "coverage",
                "memcheck",
                "asan",
                "lto",
                "pgo-generate",
                "pgo",
                "prune-pgo-gen",
                "debuginfo",
                "library-from-source",
                "cold-tail",
                "cold-tail-trace",
                "c-init-std",
                "no-stock",
            ],
        ]
        .concat(),
    )?;
    let minor = parse_minor(&args)?;
    let no_stock = args.has("no-stock");
    if no_stock && !minor.is_default() {
        return Err(
            "--no-stock is for default Lean v4.36.0 only (non-default minors still link version-specific unported modules)".into(),
        );
    }
    if args.has("pgo") {
        return build_slean_pgo(&args, &raw);
    }
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let coverage = args.has("coverage");
    let memcheck = args.has("memcheck");
    let asan = args.has("asan");
    if [coverage, memcheck, asan].iter().filter(|b| **b).count() > 1 {
        return Err("--coverage, --memcheck and --asan are separate builds".into());
    }
    let pgo = pgo_mode(&args)?;
    if pgo != Pgo::Off && (coverage || memcheck || asan) {
        return Err("--pgo-generate and --pgo-use are builds of their own, without --coverage, --memcheck or --asan".into());
    }
    // slean-rt is the runtime: the C symbols slean's Rust crates define replace Lean's C++.
    if args.value("runtime").is_some_and(|r| r != "slean") {
        return Err(
            "--runtime: slean-rt is the only runtime (Lean's C++ runtime was removed)".into(),
        );
    }
    let features: &[&str] = &["--features", "slean-runtime"];
    // spec 040 FR19: the build stamp goes first, so a build that fails anywhere below leaves a
    // toolchain the oracle refuses; it is written last.
    let root = util::repo_root();
    let tc_name = if coverage {
        "target/slean-coverage-toolchain".to_string()
    } else if memcheck {
        "target/slean-memcheck-toolchain".to_string()
    } else if asan {
        "target/slean-asan-toolchain".to_string()
    } else if pgo == Pgo::Generate {
        if minor.is_default() {
            "target/slean-pgo-gen-toolchain".to_string()
        } else {
            format!("target/slean-pgo-gen-toolchain-{}", minor.minor_str())
        }
    } else if pgo != Pgo::Off {
        if minor.is_default() {
            "target/slean-pgo-toolchain".to_string()
        } else {
            format!("target/slean-pgo-toolchain-{}", minor.minor_str())
        }
    } else if !minor.is_default() {
        format!("target/slean-toolchain-{}", minor.minor_str())
    } else {
        "target/slean-toolchain".to_string()
    };
    // spec 035 FR10: a non-PIC build (spec 004 FR22: thin LTO and PGO on x86-64 Linux) — and any
    // Linux thin-LTO/PGO executable build (e.g. aarch64 Linux, where LLVM relaxes executable
    // `thread_local!` to `R_AARCH64_TLSLE_*` local-exec TLS) — cannot link its objects into a
    // shared library, so its libleanshared is the gate build's of the same sources (PIC), built
    // first (an --lto toolchain takes the gate's directory) and kept aside; PGO's instrumented
    // toolchain, which only trains, keeps the stock libraries.
    let nonpic = binary_rustflags(
        toolchain_profile(
            args.has("lto") || pgo != Pgo::Off,
            pgo == Pgo::Generate,
            coverage,
            memcheck || asan,
            args.has("debuginfo"),
        )?,
        coverage || memcheck || asan,
        &pgo,
    )
    .iter()
    .any(|f| f == "-Crelocation-model=static");
    let shared_mode = shared_from(
        needs_pic_gate_shared(
            nonpic,
            cfg!(target_os = "linux") && (args.has("lto") || pgo != Pgo::Off),
        ),
        pgo == Pgo::Generate,
    );
    let pic_shared = if shared_mode == SharedFrom::PicGate {
        Some(pic_shared_library(&args, minor, &root)?)
    } else {
        None
    };
    let toolchain_dir = root.join(tc_name);
    let _ = std::fs::remove_file(toolchain_dir.join(util::BUILD_STAMP));
    // The previous toolchain goes first: a build that fails below leaves none behind, so the
    // oracle cannot run an old binary as if it were this tree's.
    if toolchain_dir.exists() {
        std::fs::remove_dir_all(&toolchain_dir)
            .map_err(|e| format!("{}: {e}", toolchain_dir.display()))?;
    }
    // A coverage, memcheck or PGO build has its own Cargo target directory and toolchain, beside
    // the normal ones.
    let target = root.join(if coverage {
        "target/coverage"
    } else if memcheck {
        "target/memcheck"
    } else if asan {
        "target/asan"
    } else if pgo == Pgo::Generate {
        "target/pgo-gen"
    } else if pgo != Pgo::Off {
        "target/pgo"
    } else {
        "target"
    });
    // The profile (spec 004 FR18, DEC-3, DEC-5): `gate` (no LTO, relinks in seconds) for the gates
    // and the lander; `release` (thin LTO, no debug info) with --lto, and for the coverage and PGO
    // variants, whose numbers and baselines come from it; `release-debug` (`release` with line
    // tables) with --debuginfo, and for memcheck and asan, whose reports name source lines.
    let profile = toolchain_profile(
        args.has("lto") || pgo != Pgo::Off,
        pgo == Pgo::Generate,
        coverage,
        memcheck || asan,
        args.has("debuginfo"),
    )?;
    // The binaries' own codegen flags (spec 004 FR21, FR22), under an explicit target so that
    // they stay off build scripts and procedural macros.
    let codegen = binary_rustflags(profile, coverage || memcheck || asan, &pgo);
    let features: Vec<&str> = if coverage {
        vec!["--features", "slean-runtime,coverage"]
    } else if memcheck {
        vec!["--features", "slean-runtime,memcheck"]
    } else if asan {
        // an explicit target keeps the sanitizer off build scripts and procedural macros
        vec!["--features", "slean-runtime,asan", "--target", HOST_TARGET]
    } else if !codegen.is_empty() || cfg!(windows) {
        let mut f = features.to_vec();
        f.extend(["--target", HOST_TARGET]);
        f
    } else {
        features.to_vec()
    };
    // AddressSanitizer on stable rustc: an unstable flag, so RUSTC_BOOTSTRAP (only for --asan:
    // setting RUSTFLAGS at all would replace the configuration's). The binaries' codegen flags go
    // to their builds only (`codegen_env`): the symbol scan below reads the normal build's
    // libraries.
    let sanitizer_env: Vec<(&str, String)> = if asan {
        let flags = std::env::var("RUSTFLAGS").unwrap_or_default();
        vec![
            (
                "RUSTFLAGS",
                format!("{flags} -Zsanitizer=address").trim().to_string(),
            ),
            ("RUSTC_BOOTSTRAP", "1".to_string()),
        ]
    } else {
        Vec::new()
    };
    let codegen_env: Vec<(&str, String)> = if codegen.is_empty() {
        Vec::new()
    } else {
        let flags = std::env::var("RUSTFLAGS").unwrap_or_default();
        vec![(
            "RUSTFLAGS",
            format!("{flags} {}", codegen.join(" ")).trim().to_string(),
        )]
    };
    // where cargo puts the binaries
    let bin_dir = if asan || !codegen.is_empty() || cfg!(windows) {
        target.join(HOST_TARGET).join(profile)
    } else {
        target.join(profile)
    };
    // One binary, the multi-call `slean` (spec 004 FR26): its package is the only one whose build
    // script reads the link arguments (rewritten by the gate link's retries below), so a relink
    // recompiles no library; the tools' `main` packages and every library only see whether
    // SLEAN_INTERNAL_LINK_ARGS is set, which the symbol scan sets alike (`LIBRARIES`, which it builds).
    // (Five binaries linked one after the other used to make a toolchain build link five times.)
    const PACKAGES: [&str; 1] = ["slean-cli"];
    const LIBRARIES: [&str; 5] = TOOLCHAIN_LIBRARIES;
    let cargo_args = toolchain_cargo_args_for(profile, &features, &PACKAGES, minor);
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
    let rust_symbols = if no_stock && !cfg!(windows) {
        BTreeSet::new()
    } else {
        let mut scan: Vec<String> = toolchain_cargo_args_for("gate", &features, &LIBRARIES, minor);
        // A build with its own codegen flags (thin LTO, PGO) reads the normal build's libraries (the
        // same symbols, nothing compiled twice): no explicit target, no codegen flags, the normal
        // target directory and link-argument file.
        // The gate build's only codegen flag is the no-op `--cfg slean_no_crosscheck` (FR27): its
        // libraries are the binaries' own, so the scan builds them under the binaries' target and
        // flags, and the binaries' build below compiles none of them again.
        let mirror = scan_mirrors_binaries(&codegen, asan);
        let (scan_target, scan_link) = if !codegen.is_empty() && !mirror {
            if !cfg!(windows)
                && let Some(i) = scan.iter().position(|a| a == "--target")
            {
                scan.drain(i..i + 2);
            }
            let normal = if minor.is_default() {
                root.join("target/slean")
            } else {
                root.join(format!("target/slean-{}", minor.minor_str()))
            };
            (target.clone(), normal.join("link-args.txt"))
        } else {
            (target.clone(), base_link.clone())
        };
        let features_arg = scan
            .iter()
            .position(|a| a == "--features")
            .and_then(|i| scan.get(i + 1).cloned());
        for p in workspace_closure(&cargo, &root, &LIBRARIES, features_arg.as_deref(), minor)? {
            if !LIBRARIES.contains(&p.as_str()) && p != "slean-version" {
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
            .envs(sanitizer_env.iter().map(|(k, v)| (*k, v.as_str())))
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
    let link_file = if no_stock {
        write_pure_rust_link_args(&args, &out, &rust_symbols)?
    } else {
        compile(&args, &rust_symbols)?
    };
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
        let normal = root.join("target/slean/gate-unresolved.txt");
        if !mine.exists() && normal.exists() {
            std::fs::copy(&normal, &mine).map_err(|e| format!("{}: {e}", mine.display()))?;
        }
    }
    let link_file = if traps {
        gate_link_files(&cc_for_trap(&args), &base_link)?
    } else {
        base_link.clone()
    };
    // The same packages, features and environment in every invocation (so the shared crates
    // build once), but one binary at a time: their thin-LTO links take ~23 GB each, and three at
    // once thrashed a 98 GB machine (Dec 10).
    // The stock toolchain the slean toolchain is assembled over (None under `--no-stock`, where
    // `assemble_standalone_toolchain` installs headers/sources/leanmake from pinned `lean-src`).
    let base: Option<PathBuf> = if no_stock {
        None
    } else {
        Some(match args.value("toolchain-base") {
            Some(d) => PathBuf::from(d),
            None => stock_toolchain(&args, minor)?,
        })
    };
    // spec 035 FR10: the binary's link also writes slean's `libleanshared` (`.so`, `.dylib` on
    // macOS, FR7) beside the link arguments, linked by the wrapper from the same objects; `cargo
    // rustc` gives the binary alone that linker (one package: slean-version's features named
    // through slean-cli). When assembled over a stock toolchain, the library also defines the
    // compiled-only Lean functions the stock toolchain's bundled programs (lean-beam, ...) call
    // (`SLEAN_INTERNAL_SHARED_BUNDLED`); `--no-stock` carries none.
    let shared_out = (shared_mode == SharedFrom::Link).then(|| out.join(crate::shared_lib::SONAME));
    let linker_wrapper = out.join(crate::shared_lib::WRAPPER_NAME);
    if shared_out.is_some() {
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
            .envs(sanitizer_env.iter().map(|(k, v)| (*k, v.as_str())))
            .envs(codegen_env.iter().map(|(k, v)| (*k, v.as_str())))
            .envs(shared_out.iter().map(|p| (crate::shared_lib::OUT_ENV, p)))
            .envs(
                shared_out
                    .iter()
                    .zip(base.iter())
                    .map(|(_, b)| (crate::shared_lib::BUNDLED_ENV, b.as_path())),
            )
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
                if let Some(i) = a
                    .windows(2)
                    .position(|w| w[0] == "-p" && w[1] == "slean-version")
                {
                    a.drain(i..i + 2);
                }
                bin_args.extend([
                    "--".to_string(),
                    "-C".to_string(),
                    format!("linker={}", linker_wrapper.display()),
                ]);
            }
            (bin.to_string(), a, bin_args)
        })
        .collect();
    for (name, a, b) in &steps {
        let mut tries = 0;
        loop {
            let (ok, err) = build(a, b)?;
            if ok {
                break;
            }
            let new = if traps {
                gate_add_unresolved(&link_file, &err)?
            } else {
                0
            };
            tries += 1;
            if new == 0 || tries > 4 {
                return Err(format!("cargo build of {name} ({}) failed", profile));
            }
            eprintln!(
                "slean: the gate link of {name} left {new} more symbol(s) unresolved: PROVIDEd as traps, relinking"
            );
            if traps {
                gate_link_files(&cc_for_trap(&args), &base_link)?;
            }
        }
    }
    let built: Vec<(PathBuf, &str)> = binaries
        .iter()
        .map(|(bin, name)| {
            (
                bin_dir.join(format!("{bin}{}", std::env::consts::EXE_SUFFIX)),
                *name,
            )
        })
        .collect();
    for (path, name) in &built {
        eprintln!("{name}: {}", path.display());
    }
    // spec 035 FR10: a binary cargo did not relink (nothing changed) kept the library its link
    // wrote; a library missing or older than the binary (a build before the wrapper) is written by
    // one more link of the binary, its package's source touched so that cargo relinks it.
    if let Some(shared) = &shared_out {
        let mtime = |p: &Path| std::fs::metadata(p).and_then(|m| m.modified()).ok();
        let stale = |exe: &Path| match (mtime(shared), mtime(exe)) {
            (Some(s), Some(e)) => s < e,
            _ => true,
        };
        if built.iter().any(|(exe, _)| stale(exe)) {
            let main = root.join("crates/slean-cli/src/main.rs");
            std::fs::File::options()
                .append(true)
                .open(&main)
                .and_then(|f| f.set_modified(std::time::SystemTime::now()))
                .map_err(|e| format!("{}: {e}", main.display()))?;
            for (name, a, b) in &steps {
                let (ok, _) = build(a, b)?;
                if !ok {
                    return Err(format!("cargo build of {name} ({profile}) failed"));
                }
            }
        }
    }
    // spec 004 FR31: a toolchain whose library was built from source is mirrored from the release
    // again when this build does not build it (its `.slean` files are an older binary's).
    if !args.has("library-from-source")
        && toolchain_dir
            .join("lib/lean/.slean-library-from-source")
            .exists()
    {
        let lib = toolchain_dir.join("lib");
        std::fs::remove_dir_all(&lib).map_err(|e| format!("{}: {e}", lib.display()))?;
    }
    let toolchain = match &base {
        Some(b) => assemble_toolchain(&built, b, &toolchain_dir)?,
        None => assemble_standalone_toolchain(&built, minor, &toolchain_dir)?,
    };
    // spec 035 FR10: slean's libraries in place of stock Lean's (Linux and macOS): its
    // libleanshared for every Lean version (this link's, or a non-PIC build's PIC one), its static
    // runtime in place of the stock static libraries for the default one.
    let shared = match (&shared_out, &pic_shared) {
        (Some(s), _) => {
            if !s.is_file() {
                return Err(format!(
                    "spec 035 FR10: the binary's link wrote no {}",
                    s.display()
                ));
            }
            Some(s.clone())
        }
        (None, Some(p)) => Some(p.clone()),
        (None, None) => None,
    };
    if let Some(shared) = &shared {
        let rt = if minor.is_default() {
            Some(build_rt_static(&cargo, &root)?)
        } else {
            None
        };
        crate::shared_lib::replace_stock_libs(&toolchain, shared, rt.as_deref())?;
    } else if cfg!(windows) && minor.is_default() {
        // spec 035 FR11: install `libslean_rt_static.a` plus LLVM-MinGW's `libntdll.a` and
        // `libsynchronization.a` so `leanc.exe` and `lake.exe build` link native Windows
        // executables with zero external Visual Studio or MinGW installation.
        let rt = build_rt_static(&cargo, &root)?;
        let dst = toolchain
            .join("lib/lean")
            .join(crate::shared_lib::RT_STATIC);
        std::fs::copy(&rt, &dst)
            .map_err(|e| format!("{} -> {}: {e}", rt.display(), dst.display()))?;
        let cc = resolve_cc(
            &args
                .value("cc")
                .map(String::from)
                .or_else(|| std::env::var("CC").ok())
                .unwrap_or_else(|| "clang".into()),
        );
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
    // Symbolic links to it: slean-rt's `IO.appPath` names the tool started.
    link_tools(
        &toolchain.join("bin"),
        MULTICALL_TOOLS,
        if cfg!(windows) { "lean.exe" } else { "lean" },
    )?;
    // spec 004 FR31: Lean's library built from its sources by this toolchain, in place of the
    // release's module files.
    if args.has("library-from-source") {
        // --library-src DIR: a release's `src` directory already at hand (a toolchain's
        // `src/lean`), in place of the pinned sources.
        let src = match args.value("library-src") {
            Some(d) => PathBuf::from(d),
            None => crate::lean_src::ensure(minor)?.join("src"),
        };
        let out = root.join("target/slean-library").join(minor.minor_str());
        let b = crate::library_src::build_and_install(&toolchain, &src, &out, &[])?;
        eprintln!(
            "library: {} modules built from {} in {:.0} s (spec 004 FR31)",
            b.modules,
            src.display(),
            b.seconds
        );
    }
    eprintln!(
        "toolchain: {} (`elan toolchain link slean {}`, then `lean +slean` / `lake +slean`)",
        toolchain.display(),
        toolchain.display()
    );
    // spec 017 FR9: leanchecker frees its import's regions after every value reaching them;
    // checking a module with imports exits 0 (a dangling value crashed it at teardown). The
    // instrumented PGO build has no leanchecker (`lean` only): nothing to check there.
    let bin = toolchain.join("bin");
    let path = std::env::var_os("PATH").unwrap_or_default();
    let mut paths = vec![bin.clone()];
    paths.extend(std::env::split_paths(&path));
    let lc_name = format!("leanchecker{}", std::env::consts::EXE_SUFFIX);
    let lib_lean = toolchain.join("lib/lean");
    let has_init_lib = lib_lean.join(slean_db::native::STORE_FILE).is_file()
        || lib_lean.join("Init/Data/Nat/Basic.slean").is_file()
        || lib_lean.join("Init/Data/Nat/Basic.olean").is_file();
    let has_leanchecker = bin.join(&lc_name).exists() && has_init_lib;
    let st = if !has_leanchecker {
        None
    } else {
        Some(
            std::process::Command::new(bin.join(&lc_name))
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
    // The profile the toolchain was built with: the startup check picks its baseline by it.
    std::fs::write(toolchain.join("slean-profile.txt"), format!("{profile}\n"))
        .map_err(|e| e.to_string())?;
    util::write_build_stamp(&toolchain, &util::repo_root(), "all-rust")?;
    Ok(())
}

/// `cargo xtask slean --pgo` (spec 004 FR21): the instrumented build (`--pgo-generate`), a
/// training run of it, the merge of its profiles with the Rust toolchain's `llvm-profdata`
/// (rustup's `llvm-tools` component: rustc's LLVM), and the optimized build (`--pgo-use`):
/// target/slean-pgo-toolchain. The training elaborates every eighth file of lean4's tests/elab
/// (by name), so the benchmarks (lean-bench, tests/elab_bench) stay out of it.
fn build_slean_pgo(args: &Args, raw: &[String]) -> Result<(), String> {
    if ["pgo-generate", "pgo-use", "coverage", "memcheck", "asan"]
        .iter()
        .any(|f| args.has(f))
    {
        return Err(
            "--pgo makes its own --pgo-generate and --pgo-use builds, without --coverage, --memcheck or --asan".into(),
        );
    }
    let root = util::repo_root();
    let profdata_tool = llvm_profdata(&root)?;
    let base: Vec<String> = raw
        .iter()
        .filter(|a| *a != "--pgo" && *a != "--prune-pgo-gen")
        .cloned()
        .collect();
    let mut generate = base.clone();
    generate.push("--pgo-generate".into());
    build_slean(generate.into_iter())?;

    let minor = parse_minor(args)?;
    let dir = if minor.is_default() {
        root.join("target/pgo")
    } else {
        root.join(format!("target/pgo-{}", minor.minor_str()))
    };
    let raw_dir = dir.join("raw");
    let logs = dir.join("logs");
    for d in [&raw_dir, &logs] {
        let _ = std::fs::remove_dir_all(d);
        std::fs::create_dir_all(d).map_err(|e| format!("{}: {e}", d.display()))?;
    }
    let lean = if minor.is_default() {
        root.join("target/slean-pgo-gen-toolchain/bin/lean")
    } else {
        root.join(format!(
            "target/slean-pgo-gen-toolchain-{}/bin/lean",
            minor.minor_str()
        ))
    };
    let tests = if minor.is_default() {
        root.join("target/lean4/tests/elab")
    } else {
        root.join(format!("target/lean4-{}/tests/elab", minor.minor_str()))
    };
    let mut files = pgo_training_files(&tests)?;
    // Also train on `import Lean` so module import + core startup paths carry real PGO counts.
    let import_lean = dir.join("ImportLean.lean");
    std::fs::write(
        &import_lean,
        "import Lean\n#check Lean.Elab.Term.elabTerm\n",
    )
    .map_err(|e| format!("{}: {e}", import_lean.display()))?;
    files.push(import_lean.display().to_string());
    // Lightweight `lean` training runs use ~200 MB each (unlike Cargo's thin-LTO link that caps
    // CI at `--jobs 3`), so fan them out across all available cores unless a higher `--jobs` is
    // already given.
    let avail = std::thread::available_parallelism()
        .map(usize::from)
        .unwrap_or(4);
    let jobs = if args.value("jobs").is_some() {
        util::jobs(args).max(avail.min(16))
    } else {
        util::jobs(args)
    };
    eprintln!(
        "pgo: training on {} files of {} ({jobs} jobs)",
        files.len(),
        tests.display()
    );
    let started = std::time::Instant::now();
    // `%4m`: per binary, four raw profiles that the processes merge into as they exit (one per
    // process would take hundreds of MB each)
    let pattern = raw_dir.join("slean-%4m.profraw");
    let outcomes = util::par_map(&files, jobs, |name| {
        let log_name = Path::new(name)
            .file_name()
            .map(|f| f.to_string_lossy().into_owned())
            .unwrap_or_else(|| name.clone());
        let spec = slean_oracle::process::Spec::new(&lean, &tests)
            .arg(name)
            .env("LLVM_PROFILE_FILE", &pattern)
            .timeout(std::time::Duration::from_secs(300));
        slean_oracle::process::run(&spec, &logs.join(format!("{log_name}.log")))
    });
    let errors = outcomes.iter().filter(|o| o.is_err()).count();
    eprintln!(
        "pgo: trained in {:.0}s ({errors} runs could not start)",
        started.elapsed().as_secs_f64()
    );
    let profdata = dir.join("slean.profdata");
    let status = Command::new(&profdata_tool)
        .arg("merge")
        .arg("-o")
        .arg(&profdata)
        .arg(&raw_dir)
        .status()
        .map_err(|e| format!("{}: {e}", profdata_tool.display()))?;
    if !status.success() {
        return Err(format!("{} merge failed", profdata_tool.display()));
    }
    eprintln!("pgo: profile {}", profdata.display());
    if args.has("prune-pgo-gen") {
        prune_pgo_gen_dirs(&root, minor, &raw_dir);
    }
    let mut optimized = base;
    optimized.push("--pgo-use".into());
    optimized.push(profdata.display().to_string());
    build_slean(optimized.into_iter())
}

/// Drops the instrumented PGO build directories and raw profiles once `slean.profdata` is merged,
/// keeping peak disk usage bounded on CI runners (`--prune-pgo-gen`, spec 035 DEC-7).
fn prune_pgo_gen_dirs(root: &Path, minor: slean_version::LeanMinor, raw_dir: &Path) {
    let suffix = if minor.is_default() {
        String::new()
    } else {
        format!("-{}", minor.minor_str())
    };
    for p in [
        root.join("target/pgo-gen"),
        root.join(format!("target/slean-pgo-gen{suffix}")),
        root.join(format!("target/slean-pgo-gen-toolchain{suffix}")),
        raw_dir.to_path_buf(),
    ] {
        if p.exists() {
            let _ = std::fs::remove_dir_all(&p);
        }
    }
}

/// The training files of `--pgo`: every eighth `.lean` file of `tests` (lean4's `tests/elab`) by
/// name, skipping any with a `.init.sh`/`.before.sh` hook. Keeping all ~424 files (fanned out
/// across all cores) avoids the up to +4.0% instructions:u regressions a 66-file subset showed on
/// same-commit lean-bench A/B (spec 035 DEC-7).
fn pgo_training_files(tests: &Path) -> Result<Vec<String>, String> {
    let mut names: Vec<String> = std::fs::read_dir(tests)
        .map_err(|e| {
            format!(
                "{}: {e} (clone Lean's sources at the version's tag there)",
                tests.display()
            )
        })?
        .flatten()
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .filter(|n| n.ends_with(".lean"))
        .filter(|n| {
            !tests.join(format!("{n}.init.sh")).exists()
                && !tests.join(format!("{n}.before.sh")).exists()
        })
        .collect();
    names.sort();
    Ok(names.into_iter().step_by(8).collect())
}

/// The `llvm-profdata` of rustc's LLVM (rustup's `llvm-tools`), after checking that the C compiler
/// has the same LLVM major version (its profiles must be readable by both).
fn llvm_profdata(root: &Path) -> Result<PathBuf, String> {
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
        .join(HOST_TARGET)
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

fn parse_minor(args: &Args) -> Result<slean_version::LeanMinor, String> {
    match args.value("lean-version") {
        Some(v) => slean_version::LeanMinor::parse(v),
        None => Ok(slean_version::LeanMinor::V4_36),
    }
}

/// Elan's install of the official Lean release for `minor`, if present (spec 036 FR3).
pub(crate) fn official_toolchain_for(minor: slean_version::LeanMinor) -> Option<PathBuf> {
    let elan = std::env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".elan")))?;
    for dir_name in minor.elan_toolchain_dirs() {
        let dir = elan.join("toolchains").join(dir_name);
        if dir.join("bin/lean").exists() {
            return Some(dir);
        }
    }
    None
}

/// Elan's install of the official Lean v4.36.0 release, if present.
pub(crate) fn official_toolchain() -> Option<PathBuf> {
    official_toolchain_for(slean_version::LeanMinor::V4_36)
}

/// A Lean toolchain directory around `slean`: `bin/lean` is a copy of slean (Lean finds its
/// library relative to the real path of its executable; the binaries `built` names, and the
/// toolchain's own tools, `lake`, `leanc`, `leanexport`, `leanir` and `leanchecker`, are not taken
/// from `base`: they are links to `lean`, spec 004 FR26, made by [`link_tools`]); the other
/// executables (the bundled C compiler, ...)
/// are hard links to those of `base`, `lib` mirrors `base`'s ([`mirror_lib`]) and `include` links
/// to `base`'s. `base` is the
/// official release when elan has it (self-contained, with its own C toolchain), else the Lean
/// build.
/// spec 035 FR10: where a build's libleanshared comes from.
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
enum SharedFrom {
    /// The binary's own link, done again as a shared library by the wrapper (a PIC build).
    Link,
    /// The gate build's of the same sources: a non-PIC build's objects (spec 004 FR22) cannot be
    /// linked into a shared library.
    PicGate,
    /// None: the stock libraries stay (another platform, or PGO's instrumented build, which only
    /// trains).
    Stock,
}

/// Whether a build's executable objects cannot be re-linked into `libleanshared.so` (`nonpic`:
/// static relocation model on x86-64 Linux; `linux_lto`: thin LTO/PGO on Linux, including
/// aarch64 where LLVM relaxes executable `thread_local!` to `R_AARCH64_TLSLE_*`).
fn needs_pic_gate_shared(nonpic: bool, linux_lto: bool) -> bool {
    nonpic || linux_lto
}

/// [`SharedFrom`] for a build (`nonpic`: its binaries cannot be re-linked into a shared library;
/// `pgo_generate`: PGO's instrumented build) on this platform.
fn shared_from(nonpic: bool, pgo_generate: bool) -> SharedFrom {
    if !cfg!(any(target_os = "linux", target_os = "macos")) || pgo_generate {
        SharedFrom::Stock
    } else if nonpic {
        SharedFrom::PicGate
    } else {
        SharedFrom::Link
    }
}

/// spec 035 FR10: the libleanshared of a non-PIC build (spec 004 FR22): the gate build's of the
/// same sources (`cargo xtask slean` at the same Lean version, PIC), copied out of its toolchain to
/// `target/slean-pic[-<minor>]/` before the non-PIC build replaces any of it.
fn pic_shared_library(
    args: &Args,
    minor: slean_version::LeanMinor,
    root: &Path,
) -> Result<PathBuf, String> {
    let exe = std::env::current_exe().map_err(|e| format!("current executable: {e}"))?;
    let mut c = Command::new(&exe);
    c.current_dir(root).arg("slean");
    for opt in ["lean-version", "jobs", "toolchain-base"] {
        if let Some(v) = args.value(opt) {
            c.arg(format!("--{opt}")).arg(v);
        }
    }
    if args.has("no-stock") {
        c.arg("--no-stock");
    }
    eprintln!(
        "slean: a non-PIC build's libleanshared is the gate build's (spec 035 FR10): building it"
    );
    let s = c.status().map_err(|e| format!("{}: {e}", exe.display()))?;
    if !s.success() {
        return Err(format!(
            "spec 035 FR10: the gate build of the non-PIC build's libleanshared failed ({s})"
        ));
    }
    let suffix = if minor.is_default() {
        String::new()
    } else {
        format!("-{}", minor.minor_str())
    };
    let src = root
        .join(format!("target/slean-toolchain{suffix}"))
        .join("lib/lean")
        .join(crate::shared_lib::SONAME);
    if !crate::shared_lib::is_sleans(&src)? {
        return Err(format!(
            "spec 035 FR10: {} is not slean's libleanshared",
            src.display()
        ));
    }
    let dir = root.join(format!("target/slean-pic{suffix}"));
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let dst = dir.join(crate::shared_lib::SONAME);
    let tmp = dir.join(format!(
        "{}.tmp.{}",
        crate::shared_lib::SONAME,
        std::process::id()
    ));
    std::fs::copy(&src, &tmp)
        .map_err(|e| format!("{} -> {}: {e}", src.display(), tmp.display()))?;
    std::fs::rename(&tmp, &dst).map_err(|e| format!("{}: {e}", dst.display()))?;
    Ok(dst)
}

/// spec 035 FR10: slean's static runtime for the toolchain's `lib/lean`, `cargo build --release -p
/// slean-rt-static --features abi`: no codegen flags of the binary's (PGO, LTO), so that any C
/// toolchain links it. On Linux it takes initial-exec thread-local storage (spec 010 FR30): its
/// position-independent code would otherwise reach every thread-local through a `__tls_get_addr`
/// call, which the linker relaxes away in an executable only after the allocator's fast paths were
/// compiled around it (three to four registers saved on every allocation and free). The flag is
/// unstable, so this one build sets RUSTC_BOOTSTRAP, in a target directory of its own
/// (`target/rt-static`) so that its flags never rebuild the tree's other release builds.
fn build_rt_static(cargo: &str, root: &Path) -> Result<PathBuf, String> {
    let (mut cmd, target) = rt_static_command(cargo, root);
    let st = cmd.status().map_err(|e| format!("{cargo}: {e}"))?;
    if !st.success() {
        return Err("cargo build -p slean-rt-static failed".into());
    }
    let out_dir = if cfg!(windows) {
        target.join(HOST_TARGET).join("release")
    } else {
        target.join("release")
    };
    Ok(out_dir.join(crate::shared_lib::RT_STATIC))
}

/// [`build_rt_static`]'s cargo command and target directory.
fn rt_static_command(cargo: &str, root: &Path) -> (Command, PathBuf) {
    let target = root.join("target").join("rt-static");
    let mut cmd = Command::new(cargo);
    cmd.current_dir(root)
        .args([
            "build",
            "--release",
            "-p",
            "slean-rt-static",
            "--features",
            "abi",
        ])
        .env("CARGO_TARGET_DIR", &target)
        .env_remove("RUSTFLAGS")
        .env_remove("CARGO_ENCODED_RUSTFLAGS");
    if cfg!(windows) {
        cmd.args(["--target", HOST_TARGET]);
    }
    if INITIAL_EXEC_TLS {
        cmd.env("CARGO_ENCODED_RUSTFLAGS", "-Ztls-model=initial-exec")
            .env("RUSTC_BOOTSTRAP", "1");
    }
    apply_macos_deployment_target(&mut cmd);
    (cmd, target)
}

/// spec 010 FR30: whether the static runtime archive takes initial-exec thread-local storage
/// (glibc's and musl's executables, and shared libraries loaded with them).
const INITIAL_EXEC_TLS: bool = cfg!(target_os = "linux");

/// spec 004 FR31, spec 035 DEC-9: host linker flags for a pure-Rust (`--no-stock`) link of `slean`
/// with zero Lean-generated C, zero `.ir`, and zero `leanc --print-ldflags` call.
fn pure_rust_link_flags(linker: Linker) -> Vec<String> {
    let mut tail = Vec::new();
    match linker {
        Linker::Gnu => tail.extend(["-ldl".into(), "-lm".into(), "-lpthread".into()]),
        Linker::Ld64 => tail.extend(["-lm".into(), "-lpthread".into()]),
        Linker::LldMingw => {}
    }
    tail.extend(linker.drop_unused_dylibs().map(String::from));
    if let Some(flag) = linker.export_dynamic() {
        tail.push(flag.into());
    }
    tail
}

/// spec 004 FR31, spec 035 DEC-9: writes `out/link-args.txt` and `out/ported.txt` for a pure-Rust
/// (`--no-stock`) link of `slean` with zero stock Lean archives, zero C, and zero `.ir`.
fn write_pure_rust_link_args(
    args: &Args,
    out: &Path,
    rust_symbols: &BTreeSet<String>,
) -> Result<PathBuf, String> {
    std::fs::create_dir_all(out).map_err(|e| format!("{}: {e}", out.display()))?;
    let mut lines = Vec::new();
    if cfg!(windows) {
        let cc = resolve_cc(
            &args
                .value("cc")
                .map(String::from)
                .or_else(|| std::env::var("CC").ok())
                .unwrap_or_else(|| "clang".into()),
        );
        let symtab = build_win_symtab(&cc, out, &[], rust_symbols, &BTreeSet::new())?;
        lines.push(symtab.display().to_string());
    }
    lines.extend(pure_rust_link_flags(Linker::host()));
    let link_file = out.join("link-args.txt");
    write_if_changed(&link_file, &(lines.join("\n") + "\n"))?;
    write_if_changed(&out.join("ported.txt"), "")?;
    Ok(link_file)
}

/// spec 004 FR31, spec 035 DEC-9: assembles a standalone slean toolchain directory with ZERO stock
/// Lean base: installs `bin/lean`, creates `lib/lean`, and populates `include/lean`, `src/lean`,
/// `share/lean/lean.mk`, `bin/leanmake`, and `LICENSE` from the version's pinned source tarball
/// (`lean_src::ensure` + `release_src::install`).
fn assemble_standalone_toolchain(
    built: &[(PathBuf, &str)],
    minor: slean_version::LeanMinor,
    dir: &Path,
) -> Result<PathBuf, String> {
    let bin = dir.join("bin");
    let lib_lean = dir.join("lib/lean");
    std::fs::create_dir_all(&bin).map_err(|e| format!("{}: {e}", bin.display()))?;
    std::fs::create_dir_all(&lib_lean).map_err(|e| format!("{}: {e}", lib_lean.display()))?;
    for (from, name) in built {
        let exe_name = format!("{name}{}", std::env::consts::EXE_SUFFIX);
        let tmp = bin.join(format!("{exe_name}.tmp"));
        std::fs::copy(from, &tmp)
            .map_err(|e| format!("{} -> {}: {e}", from.display(), tmp.display()))?;
        let dst = bin.join(&exe_name);
        if cfg!(windows) {
            let _ = std::fs::remove_file(&dst);
        }
        std::fs::rename(&tmp, &dst).map_err(|e| e.to_string())?;
    }
    let platform = crate::release::Platform::host()
        .ok_or("xtask slean --no-stock: unsupported host platform")?;
    let lean_source = crate::lean_src::ensure(minor)?;
    crate::release_src::install(&lean_source, dir, minor.default_version_str(), platform)?;
    Ok(dir.to_path_buf())
}

fn assemble_toolchain(
    built: &[(PathBuf, &str)],
    base: &Path,
    dir: &Path,
) -> Result<PathBuf, String> {
    let bin = dir.join("bin");
    std::fs::create_dir_all(&bin).map_err(|e| format!("{}: {e}", bin.display()))?;
    // Replace rather than overwrite in place: the old binary may be running.
    for (from, name) in built {
        let exe_name = format!("{name}{}", std::env::consts::EXE_SUFFIX);
        let tmp = bin.join(format!("{exe_name}.tmp"));
        std::fs::copy(from, &tmp)
            .map_err(|e| format!("{} -> {}: {e}", from.display(), tmp.display()))?;
        let dst = bin.join(&exe_name);
        if cfg!(windows) {
            let _ = std::fs::remove_file(&dst);
        }
        std::fs::rename(&tmp, &dst).map_err(|e| e.to_string())?;
    }
    let entries =
        std::fs::read_dir(base.join("bin")).map_err(|e| format!("{}: {e}", base.display()))?;
    for entry in entries.flatten() {
        let name = entry.file_name();
        let stem = name
            .to_string_lossy()
            .strip_suffix(std::env::consts::EXE_SUFFIX)
            .map(str::to_string)
            .unwrap_or_else(|| name.to_string_lossy().into_owned());
        if matches!(
            stem.as_str(),
            "lean" | "lake" | "leanexport" | "leanir" | "leanchecker" | "leanc" | "leantar"
        ) {
            continue;
        }
        let (from, to) = (entry.path(), bin.join(&name));
        let _ = std::fs::remove_file(&to);
        if let Ok(target) = std::fs::read_link(&from) {
            crate::util::symlink_any(&target, &to).map_err(|e| format!("{}: {e}", to.display()))?;
        } else if std::fs::hard_link(&from, &to).is_err() {
            std::fs::copy(&from, &to)
                .map_err(|e| format!("{} -> {}: {e}", from.display(), to.display()))?;
        }
    }
    // `lib` is the toolchain's own directory, never a link to `base`'s. Its `lean` is a tree of
    // hard links to `base`'s files, and its other entries are links to `base`'s. With `lib` a
    // symlink to `base/lib`, as before Dec 13, any file a tool or a person added to or removed
    // from the toolchain's `lib/lean` landed in the stock toolchain, which no slean tool may
    // change. That happened on one box on Dec 13: elan's v4.36.0 was left with a `.store.slean`
    // and no `.olean`.
    mirror_lib(&base.join("lib"), &dir.join("lib"))?;
    let link = dir.join("include");
    let target = base.join("include");
    if std::fs::read_link(&link).ok().as_deref() != Some(target.as_path()) && !link.exists() {
        let _ = std::fs::remove_file(&link);
        crate::util::symlink_any(&target, &link).map_err(|e| format!("{}: {e}", link.display()))?;
    }
    Ok(dir.to_path_buf())
}

/// The record in a toolchain's `lib` of the stock `lib` it mirrors: its path and its `lean`
/// tree's file count, so that an unchanged mirror is kept as it is.
const LIB_MIRROR_STAMP: &str = ".slean-lib-mirror";

/// `to` as a directory mirroring `from` (a stock toolchain's `lib`): each directory (`lean`,
/// `lean-beam`, ...) a tree of hard links to its files (copies across file systems), every other
/// entry a link to `from`'s. Nothing in `to` reaches `from` by a link to a directory into which a
/// file could be written, and a program that checks where its files really are finds them in the
/// toolchain (spec 035 FR10: lean-beam, on slean's `libleanshared`, refuses a component that
/// "escapes its recorded path"). Built beside `to` and renamed into place; a `to` that is a
/// symlink (the old layout) is replaced, never followed.
pub(crate) fn mirror_lib(from: &Path, to: &Path) -> Result<(), String> {
    let io = |p: &Path, e: std::io::Error| format!("{}: {e}", p.display());
    let lean = from.join("lean");
    let mut files = 0usize;
    count_files(&lean, &mut files).map_err(|e| io(&lean, e))?;
    // 2: every directory a tree of hard links (was: `lean` alone).
    let stamp = format!("2\n{}\n{files}\n", from.display());
    let is_dir = std::fs::symlink_metadata(to).is_ok_and(|m| m.is_dir());
    if is_dir
        && std::fs::read_to_string(to.join(LIB_MIRROR_STAMP))
            .ok()
            .as_deref()
            == Some(&stamp)
    {
        return Ok(());
    }
    let tmp = to.with_extension(format!("tmp.{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).map_err(|e| io(&tmp, e))?;
    for e in std::fs::read_dir(from).map_err(|e| io(from, e))? {
        let e = e.map_err(|e| io(from, e))?;
        let (src, dst) = (e.path(), tmp.join(e.file_name()));
        if e.file_type().map_err(|x| io(&src, x))?.is_dir() {
            link_tree(&src, &dst).map_err(|x| io(&src, x))?;
        } else {
            crate::util::symlink_any(&src, &dst).map_err(|x| io(&dst, x))?;
        }
    }
    std::fs::write(tmp.join(LIB_MIRROR_STAMP), &stamp).map_err(|e| io(&tmp, e))?;
    match std::fs::symlink_metadata(to) {
        Ok(m) if m.is_dir() => std::fs::remove_dir_all(to).map_err(|e| io(to, e))?,
        Ok(_) => std::fs::remove_file(to).map_err(|e| io(to, e))?,
        Err(_) => {}
    }
    std::fs::rename(&tmp, to).map_err(|e| io(to, e))
}

fn count_files(dir: &Path, n: &mut usize) -> std::io::Result<()> {
    for e in std::fs::read_dir(dir)? {
        let e = e?;
        if e.file_type()?.is_dir() {
            count_files(&e.path(), n)?;
        } else {
            *n += 1;
        }
    }
    Ok(())
}

/// `to` as a tree of hard links to the files under `from` (copies when they are on another file
/// system); a symlink in it is the same symlink.
fn link_tree(from: &Path, to: &Path) -> std::io::Result<()> {
    std::fs::create_dir(to)?;
    for e in std::fs::read_dir(from)? {
        let e = e?;
        let (src, dst) = (e.path(), to.join(e.file_name()));
        let t = e.file_type()?;
        if t.is_dir() {
            link_tree(&src, &dst)?;
        } else if t.is_symlink() {
            crate::util::symlink_any(&std::fs::read_link(&src)?, &dst)?;
        } else if std::fs::hard_link(&src, &dst).is_err() {
            std::fs::copy(&src, &dst)?;
        }
    }
    Ok(())
}

/// The toolchain's tools that the multi-call `lean` also is (spec 004 FR26), each a link to it in
/// `bin` (slean-cli's `TOOLS`).
pub const MULTICALL_TOOLS: &[&str] = &[
    // CaDiCaL's command-line application, in place of the release's binary (spec 028 DEC-3).
    "cadical",
    "lake",
    "leanc",
    "leanexport",
    "leanchecker",
    "leanir",
    "kcheck",
    // leanprover-community/repl's executable (spec 034 FR12): `lean repl`.
    "repl",
    // Lake's module archive tool, a port of leangz 0.1.20 (slean-leantar), in place of the
    // release's binary.
    "leantar",
];

/// Makes each of `tools` in `bin` a link to `target` in the same directory (replacing whatever
/// was there): a relative symbolic link, which keeps the executable's real path, where Lean finds
/// its library, and which elan unpacks (only links that stay in their own directory), or with
/// `hard` a hard link, whose own path `/proc/self/exe` gives.
pub fn link_tools(bin: &Path, tools: &[&str], target: &str) -> Result<(), String> {
    for tool in tools {
        let name = format!("{tool}{}", std::env::consts::EXE_SUFFIX);
        let link = bin.join(&name);
        if !cfg!(windows) && std::fs::read_link(&link).ok().as_deref() == Some(Path::new(target)) {
            continue;
        }
        let _ = std::fs::remove_file(&link);
        crate::util::symlink_any(Path::new(target), &link)
            .map_err(|e| format!("{}: {e}", link.display()))?;
    }
    Ok(())
}

/// spec 004 FR30: the stock toolchain the build takes Lean's code from (its sources' C or IR, its
/// archives' symbols, its CaDiCaL and system libraries): `--toolchain-base` when given and usable,
/// else elan's release of the Lean version when it can serve ([`crate::stock_lean::usable`]); there
/// is no Lean build. Another Lean version links Lean's unported modules, which slean compiles
/// itself, from the C the release's `lean --c` generates for every package (against its own
/// `lean.h`, with the functions Rust replaces weak) or with zero C from the release's IR
/// (`--cold-tail`, spec 002 FR30): the release's objects are never linked.
fn stock_toolchain(args: &Args, minor: slean_version::LeanMinor) -> Result<PathBuf, String> {
    if let Some(base) = args.value("toolchain-base").map(PathBuf::from)
        && crate::stock_lean::usable(&base)
    {
        return Ok(base);
    }
    official_toolchain_for(minor)
        .filter(|d| crate::stock_lean::usable(d))
        .ok_or_else(|| {
            format!(
                "no usable Lean v{} release: install it with `elan toolchain install leanprover/lean4:v{}`, or pass --toolchain-base",
                minor.default_version_str(),
                minor.default_version_str()
            )
        })
}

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

fn pgo_mode(args: &Args) -> Result<Pgo, String> {
    match (args.has("pgo-generate"), args.value("pgo-use")) {
        (true, Some(_)) => Err("--pgo-generate and --pgo-use are separate builds".into()),
        (true, None) => Ok(Pgo::Generate),
        (false, Some(f)) => std::fs::canonicalize(f)
            .map(Pgo::Use)
            .map_err(|e| format!("--pgo-use {f}: {e}")),
        (false, None) => Ok(Pgo::Off),
    }
}

/// The Rust codegen flags of the toolchain binaries' build, beyond the profile's: a thin-LTO
/// build (`release` without coverage, memcheck or asan instrumentation) compiles non-PIC
/// (`-Crelocation-model=static`, spec 004 FR22), and a PGO build adds its profile flag (FR21).
/// Under the PIE default, rustc's x86-64 Linux target calls every function it cannot prove local
/// (one of another codegen unit) through the GOT, with relocations the linker cannot relax; the
/// static relocation model makes those calls, and accesses to statics, direct.
/// The cargo profile of a toolchain build (spec 004 FR18, FR21, FR25, DEC-3, DEC-5): `gate` by
/// default; `release` (thin LTO, no debug info) for `--lto`, BOTH `--pgo-generate` and `--pgo-use`
/// (same-commit lean-bench A/B showed a non-LTO `-O2` `pgo-gen` regresses all 15 elab benchmarks
/// by +13–24% instructions:u by losing cross-crate thin-LTO profile context), and coverage;
/// `release-debug` (`release` with line tables) for them with `--debuginfo`, and for the memcheck
/// and asan builds (`checked`), whose reports name source lines.
fn toolchain_profile(
    release: bool,
    _pgo_generate: bool,
    coverage: bool,
    checked: bool,
    debuginfo: bool,
) -> Result<&'static str, String> {
    if debuginfo && !release {
        return Err("--debuginfo is for the thin-LTO builds (--lto, --pgo)".into());
    }
    Ok(if checked || debuginfo {
        "release-debug"
    } else if release || coverage {
        "release"
    } else {
        "gate"
    })
}

/// Whether thin-LTO builds compile non-PIC (spec 004 FR22): the GOT detour it removes is x86-64's.
const STATIC_RELOCATION: bool = cfg!(all(target_os = "linux", target_arch = "x86_64"));

fn binary_rustflags(profile: &str, instrumented: bool, pgo: &Pgo) -> Vec<String> {
    let mut flags = Vec::new();
    // (x86-64 Linux only: an Apple Silicon executable must be position-independent, spec 035 FR7.)
    if profile.starts_with("release") && !instrumented && STATIC_RELOCATION {
        flags.push("-Crelocation-model=static".to_string());
    }
    match pgo {
        Pgo::Off => {}
        Pgo::Generate => flags.push("-Cprofile-generate".to_string()),
        Pgo::Use(p) => flags.push(format!("-Cprofile-use={}", p.display())),
    }
    // spec 004 FR23: the release toolchain (both PGO builds, so the profile matches the code it
    // optimizes) has no port switches.
    if *pgo != Pgo::Off {
        flags.push("--cfg".to_string());
        flags.push("slean_release".to_string());
    }
    // spec 004 FR27: `--cfg slean_no_crosscheck` on every build but the PGO ones. A no-op since
    // check mode went (Phase 1B step 4), it keeps the gate builds' codegen flags, and so their
    // target directory (target/<triple>/gate), as they were: drop it only with a change that
    // rebuilds everything anyway (IR, Dec 13).
    if *pgo == Pgo::Off {
        flags.push("--cfg".to_string());
        flags.push("slean_no_crosscheck".to_string());
    }
    flags
}

/// Whether the symbol scan builds the toolchain's libraries under the binaries' own target and
/// codegen flags `codegen` (spec 004 FR18): when those are only the no-op `--cfg
/// slean_no_crosscheck` (FR27, the gate profile), so that the binaries' build reuses every library
/// it compiled. A build with real codegen flags (thin LTO, PGO, a sanitizer) reads the normal
/// build's libraries instead: an LTO profile's rlibs hold bitcode without symbol tables.
fn scan_mirrors_binaries(codegen: &[String], asan: bool) -> bool {
    !asan && codegen.len() == 2 && codegen[0] == "--cfg" && codegen[1] == "slean_no_crosscheck"
}

/// The C compiler flags of a PGO build, and what its object cache key must also cover (the
/// profile's content: a new profile at the same path recompiles everything).
fn pgo_cflags(pgo: &Pgo) -> Result<(Vec<String>, String), String> {
    Ok(match pgo {
        Pgo::Off => (Vec::new(), String::new()),
        // Keep `-O3` from CFLAGS on `--pgo-generate` matching `--pgo-use`.
        Pgo::Generate => (vec!["-fprofile-generate".into()], String::new()),
        Pgo::Use(p) => {
            let data = std::fs::read(p).map_err(|e| format!("{}: {e}", p.display()))?;
            (
                vec![
                    format!("-fprofile-use={}", p.display()),
                    // functions the training never ran, and C changed since: no warning per
                    // function
                    "-Wno-profile-instr-unprofiled".into(),
                    "-Wno-profile-instr-out-of-date".into(),
                    "-Wno-profile-instr-missing".into(),
                ],
                format!("profile {}\n", content_key(&[&data])),
            )
        }
    })
}

/// The output directory: `--out`, default `target/slean`.
fn out_dir(args: &Args) -> PathBuf {
    args.value("out").map(PathBuf::from).unwrap_or_else(|| {
        let minor = parse_minor(args).unwrap_or(slean_version::LeanMinor::V4_36);
        let base = if args.has("coverage") {
            "target/slean-coverage"
        } else if args.has("memcheck") {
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
        if minor.is_default() {
            util::repo_root().join(base)
        } else {
            util::repo_root().join(format!("{base}-{}", minor.minor_str()))
        }
    })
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
            if let Some(f) = f.as_str().filter(|f| f.ends_with(".rlib")) {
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
    minor: slean_version::LeanMinor,
) -> Result<Vec<String>, String> {
    let mut c = Command::new(cargo);
    c.current_dir(root)
        .args(["metadata", "--format-version", "1"]);
    if !minor.is_default() {
        c.arg("--no-default-features");
    }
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

/// The objcopy that renames symbols in objects and archives: OBJCOPY, else GNU objcopy, or on
/// macOS, which has none, llvm-objcopy (rustup's llvm-tools), which reads Mach-O (spec 035 FR7).
fn objcopy_program() -> String {
    std::env::var("OBJCOPY").unwrap_or_else(|_| {
        if cfg!(target_vendor = "apple") {
            "llvm-objcopy".into()
        } else {
            "objcopy".into()
        }
    })
}

/// Compiles and archives; returns the link arguments file. `replaced` holds the symbols slean's
/// Rust crates define (the C's own definitions of them are made weak, or left out).
fn compile(args: &Args, replaced: &BTreeSet<String>) -> Result<PathBuf, String> {
    let root = util::repo_root();
    let minor = parse_minor(args)?;
    // spec 004 FR30: Lean's code from the stock toolchain.
    let stock = stock_toolchain(args, minor)?;
    let include = args
        .value("include")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("crates/slean-rt/include"));
    if !include.join("lean/lean.h").exists() {
        return Err(format!(
            "{}: no lean/lean.h (pass --include)",
            include.display()
        ));
    }
    let out = out_dir(args);
    let cc = resolve_cc(
        &args
            .value("cc")
            .map(String::from)
            .or_else(|| std::env::var("CC").ok())
            .unwrap_or_else(|| "clang".into()),
    );
    let ar = args
        .value("ar")
        .map(String::from)
        .or_else(|| std::env::var("AR").ok())
        // (macOS: Apple's ar reads no `@file` response files, which the archives' member lists
        // need; llvm-ar, the stock toolchain's or rustup's llvm-tools', does: spec 035 FR7.)
        .unwrap_or_else(|| {
            if cfg!(target_vendor = "apple") {
                "llvm-ar".into()
            } else {
                "ar".into()
            }
        });
    let jobs = util::jobs(args);

    // spec 002 FR30 (zero C): with the cold tail on and Lean's code from the stock toolchain, the
    // cold tail's packages (Init and Std) and the drivers are compiled from their IR only: no C is
    // generated or compiled for them. Their modules' symbols, which decide the swaps, are read from
    // the release's archives, whose objects are never linked. Another Lean version links Lean's
    // unported modules too: with zero C every package is compiled from the IR, none from the
    // release's objects (built by Lean's own build, they let clang assume the original bodies of
    // functions Rust replaces: spec 004 FR30).
    let zero_c = cold_tail_on(args, minor);
    let cold_pkgs = cold_packages(args, minor, zero_c);
    // spec 004 FR30: the packages whose C slean generates from the stock toolchain's sources and
    // compiles itself: Init's and Std's on the default Lean version, whose other packages are ported
    // or compiled from their IR; every package on another version, which links Lean's unported
    // modules (never the release's objects, built without the replaced functions weak).
    let generated_pkgs: &[&str] = if minor.is_default() {
        crate::stock_lean::GENERATED
    } else {
        PACKAGES
    };
    // The C files, laid out as a Lean build's `lib/temp` (spec 004 FR30: generated by the stock
    // toolchain's `lean --c` for those packages and the drivers; none with zero C).
    let temp = out.join("lean-c");
    if !zero_c {
        crate::stock_lean::generate_c(&stock, &temp, jobs, generated_pkgs)?;
    }
    let mut files = Vec::new();
    if !zero_c {
        util::walk(&temp, &mut files);
    }
    let mut units = Vec::new();
    for c in files {
        if c.extension().is_none_or(|e| e != "c") {
            continue;
        }
        let rel = c.strip_prefix(&temp).unwrap();
        let first = rel
            .components()
            .next()
            .unwrap()
            .as_os_str()
            .to_string_lossy();
        let pkg = first.strip_suffix(".c").unwrap_or(&first);
        let Some(package) = PACKAGES.iter().find(|p| **p == pkg) else {
            continue;
        };
        let o = out.join("obj").join(rel).with_extension("o");
        let module = rel
            .with_extension("")
            .to_string_lossy()
            .replace(['/', '\\'], ".");
        units.push(Unit {
            c,
            o,
            package,
            module,
        });
    }
    // spec 004 FR30: the other packages' modules as the stock toolchain's archives hold them
    // compiled (a unit with no C file: nothing to compile).
    {
        let s = &stock;
        let generated: BTreeSet<String> = units.iter().map(|u| u.module.clone()).collect();
        let packages: Vec<&'static str> = PACKAGES
            .iter()
            .copied()
            .filter(|p| zero_c || !generated_pkgs.contains(p))
            .collect();
        let modules = crate::stock_lean::modules(s, &packages)?;
        for package in packages {
            let archive = s.join(format!("lib/lean/lib{package}.a"));
            if !archive.exists() {
                continue;
            }
            let dir = out.join("stock-obj").join(package);
            for (module, o) in crate::stock_lean::extract(&archive, &dir, &modules)? {
                if !generated.contains(&module) {
                    units.push(Unit {
                        c: PathBuf::new(),
                        o,
                        package,
                        module,
                    });
                }
            }
        }
    }
    units.sort_by(|a, b| a.c.cmp(&b.c).then_with(|| a.module.cmp(&b.module)));
    if units.is_empty() {
        return Err(format!(
            "{}: no generated C files (is this a Lean stage-1 build directory?)",
            temp.display()
        ));
    }

    // Rebuild everything when the flags, compiler or headers change; otherwise only C files
    // newer than their object.
    let mut flags: Vec<String> = CFLAGS.iter().map(|s| s.to_string()).collect();
    if !minor.is_default() {
        // Override `lean/version.h` for non-default Lean versions without modifying
        // `crates/slean-rt/include/lean/version.h` (keeps default v4.36 cache untouched).
        let ver_inc = out.join("include");
        let ver_dir = ver_inc.join("lean");
        std::fs::create_dir_all(&ver_dir).map_err(|e| format!("{}: {e}", ver_dir.display()))?;
        let base_vh = std::fs::read_to_string(include.join("lean/version.h"))
            .map_err(|e| format!("read version.h: {e}"))?;
        let patched_vh = base_vh
            .replace(
                "#define LEAN_VERSION_MINOR 36",
                &format!("#define LEAN_VERSION_MINOR {}", minor.minor()),
            )
            .replace(
                "#define LEAN_VERSION_PATCH 0",
                &format!("#define LEAN_VERSION_PATCH {}", minor.default_patch()),
            )
            .replace(
                "#define LEAN_VERSION_STRING \"4.36.0\"",
                &format!("#define LEAN_VERSION_STRING \"{}\"", minor.release_str()),
            )
            // v4.37.0-rc2: `Lean.version.specialDesc` is `"rc2"` (spec 036 FR3)
            .replace(
                "#define LEAN_SPECIAL_VERSION_DESC \"\"",
                &format!(
                    "#define LEAN_SPECIAL_VERSION_DESC \"{}\"",
                    minor.special_desc()
                ),
            );
        let ver_path = ver_dir.join("version.h");
        if std::fs::read_to_string(&ver_path).ok().as_deref() != Some(patched_vh.as_str()) {
            std::fs::write(&ver_path, patched_vh)
                .map_err(|e| format!("{}: {e}", ver_path.display()))?;
        }
        flags.push(format!("-I{}", ver_inc.display()));
    }
    flags.push(format!("-I{}", include.display()));
    flags.extend(MACOS_MIN.iter().map(|f| f.to_string()));
    if args.has("coverage") {
        flags.push(COVERAGE_CFLAG.to_string());
    }
    if args.has("memcheck") {
        flags.push(MEMCHECK_CFLAG.to_string());
    }
    if args.has("asan") {
        flags.extend(ASAN_CFLAGS.iter().map(|f| f.to_string()));
    }
    let (pgo_flags, pgo_key) = pgo_cflags(&pgo_mode(args)?)?;
    flags.extend(pgo_flags);
    let stamp_path = out.join("obj/flags.txt");
    let stamp = format!("{cc}\n{}\n{pgo_key}", flags.join("\n"));
    // Objects are keyed by content (the coordinator, Dec 10: by mtime, a checkout or rebase that
    // touched a header recompiled all ~2,600 C files in most gates): hash(compiler, flags, every
    // header's content, the C file's content), with one object cache per machine shared by all
    // worktrees (~/.cache/slean/obj/<key>.o); an object whose `.key` sidecar matches is fresh.
    let header_hash = {
        let mut hs = Vec::new();
        util::walk(&include, &mut hs);
        hs.sort();
        let mut text = Vec::new();
        for h in &hs {
            text.extend_from_slice(
                h.strip_prefix(&include)
                    .unwrap_or(h)
                    .to_string_lossy()
                    .as_bytes(),
            );
            text.extend_from_slice(&std::fs::read(h).unwrap_or_default());
        }
        content_key(&[stamp.as_bytes(), &text])
    };
    let cache =
        PathBuf::from(std::env::var_os("HOME").unwrap_or_default()).join(".cache/slean/obj");
    let _ = std::fs::create_dir_all(&cache);
    let keys: Vec<String> = util::par_map(&units.iter().collect::<Vec<_>>(), jobs, |u| {
        let c = std::fs::read(&u.c).unwrap_or_default();
        Ok::<String, String>(content_key(&[header_hash.as_bytes(), &c]))
    })
    .into_iter()
    .map(|k| k.unwrap_or_default())
    .collect();
    let key_of = |u: &Unit| -> &str {
        let i = units.iter().position(|v| std::ptr::eq(v, u)).unwrap_or(0);
        &keys[i]
    };
    let side = |o: &Path| o.with_extension("o.key");
    let mut from_cache = 0usize;
    let mut todo: Vec<&Unit> = vec![];
    for u in &units {
        // Compiled already (spec 004 FR30: a stock archive's member).
        if u.c.as_os_str().is_empty() {
            continue;
        }
        let k = key_of(u);
        if u.o.exists() && std::fs::read_to_string(side(&u.o)).ok().as_deref() == Some(k) {
            continue;
        }
        let cached = cache.join(format!("{k}.o"));
        if cached.exists() {
            if let Some(dir) = u.o.parent() {
                let _ = std::fs::create_dir_all(dir);
            }
            if std::fs::copy(&cached, &u.o).is_ok() && std::fs::write(side(&u.o), k).is_ok() {
                from_cache += 1;
                continue;
            }
        }
        todo.push(u);
    }
    eprintln!(
        "stdlib: {} C files, {} to compile ({from_cache} from the object cache), {jobs} jobs",
        units.iter().filter(|u| !u.c.as_os_str().is_empty()).count(),
        todo.len()
    );
    let started = std::time::Instant::now();
    let results = util::par_map(&todo, jobs, |u| {
        if let Some(dir) = u.o.parent() {
            let _ = std::fs::create_dir_all(dir);
        }
        let output = cc_command(&cc)
            .args(&flags)
            .arg("-c")
            .arg(&u.c)
            .arg("-o")
            .arg(&u.o)
            .output();
        match output {
            Ok(o) if o.status.success() => {
                let k = key_of(u);
                let _ = std::fs::write(side(&u.o), k);
                let tmp = cache.join(format!("{k}.o.{}", std::process::id()));
                if std::fs::copy(&u.o, &tmp).is_ok() {
                    let _ = std::fs::rename(&tmp, cache.join(format!("{k}.o")));
                }
                Ok(())
            }
            Ok(o) => {
                let _ = std::fs::remove_file(&u.o);
                Err(format!(
                    "{}:\n{}",
                    u.c.display(),
                    String::from_utf8_lossy(&o.stderr)
                ))
            }
            Err(e) => Err(format!("{cc}: {e}")),
        }
    });
    let errors: Vec<String> = results.into_iter().filter_map(Result::err).collect();
    if !errors.is_empty() {
        for e in &errors {
            eprintln!("{e}");
        }
        return Err(format!(
            "{} of {} C files failed to compile",
            errors.len(),
            todo.len()
        ));
    }
    std::fs::create_dir_all(stamp_path.parent().unwrap()).map_err(|e| e.to_string())?;
    std::fs::write(&stamp_path, &stamp).map_err(|e| e.to_string())?;
    eprintln!(
        "stdlib: compiled in {:.1}s",
        started.elapsed().as_secs_f64()
    );

    // spec 002 FR30 (zero C): the drivers compiled from their IR instead.
    let ir_drivers = if zero_c {
        Some(ir_drivers(args, &out, &stock, jobs)?)
    } else {
        None
    };
    // `LakeMain`, Lake's driver, for slean's `lake`: its C `main` becomes `slean_lake_main`.
    let lake_main_c = temp.join("LakeMain.c");
    let lake_main_o = match &ir_drivers {
        Some(d) => d.lake.clone(),
        None => out.join("obj/LakeMain.o"),
    };
    if ir_drivers.is_none() && !lake_main_c.exists() {
        return Err(format!("{}: missing", lake_main_c.display()));
    }
    let lake_key = content_key(&[
        header_hash.as_bytes(),
        b"-Dmain=slean_lake_main",
        &std::fs::read(&lake_main_c).unwrap_or_default(),
    ]);
    if ir_drivers.is_none()
        && std::fs::read_to_string(side(&lake_main_o)).ok().as_deref() != Some(lake_key.as_str())
    {
        let _ = std::fs::remove_file(side(&lake_main_o));
        let o = cc_command(&cc)
            .args(&flags)
            .arg("-Dmain=slean_lake_main")
            .arg("-c")
            .arg(&lake_main_c)
            .arg("-o")
            .arg(&lake_main_o)
            .output()
            .map_err(|e| format!("{cc}: {e}"))?;
        if !o.status.success() {
            return Err(format!(
                "{}:\n{}",
                lake_main_c.display(),
                String::from_utf8_lossy(&o.stderr)
            ));
        }
        let _ = std::fs::write(side(&lake_main_o), &lake_key);
    }

    // `LeanChecker`, the `leanchecker` driver (one module, outside the packages), for slean's
    // `leanchecker` (crates/slean-driver/src/tools/leanchecker.rs): its C `main` becomes `slean_leanchecker_main`.
    // Its references (some to other modules' specializations) are left out of the ported modules'
    // required symbols: what Rust does not define stays in the originals it links.
    let leanchecker_main_c = temp.join("LeanChecker.c");
    let leanchecker_main_o = match &ir_drivers {
        Some(d) => d.leanchecker.clone(),
        None => out.join("obj/LeanCheckerMain.o"),
    };
    if ir_drivers.is_none() && !leanchecker_main_c.exists() {
        return Err(format!("{}: missing", leanchecker_main_c.display()));
    }
    let leanchecker_key = content_key(&[
        header_hash.as_bytes(),
        b"-Dmain=slean_leanchecker_main",
        &std::fs::read(&leanchecker_main_c).unwrap_or_default(),
    ]);
    if ir_drivers.is_none()
        && std::fs::read_to_string(side(&leanchecker_main_o))
            .ok()
            .as_deref()
            != Some(leanchecker_key.as_str())
    {
        let _ = std::fs::remove_file(side(&leanchecker_main_o));
        let o = cc_command(&cc)
            .args(&flags)
            .arg("-Dmain=slean_leanchecker_main")
            .arg("-c")
            .arg(&leanchecker_main_c)
            .arg("-o")
            .arg(&leanchecker_main_o)
            .output()
            .map_err(|e| format!("{cc}: {e}"))?;
        if !o.status.success() {
            return Err(format!(
                "{}:\n{}",
                leanchecker_main_c.display(),
                String::from_utf8_lossy(&o.stderr)
            ));
        }
        let _ = std::fs::write(side(&leanchecker_main_o), &leanchecker_key);
    }

    // `LeanExport`, the `leanexport` driver, for slean's `leanexport`: its C `main` becomes
    // `slean_leanexport_main` (the object is left out of the archives, as it defines `main`).
    // Absent in Lean <= v4.34 (LeanExport was added in v4.35; spec 036 FR4).
    let leanexport_main_c = temp.join("LeanExport.c");
    let leanexport_main_o = if let Some(d) = &ir_drivers {
        d.leanexport.clone()
    } else if leanexport_main_c.exists() {
        let o_path = out.join("obj/LeanExportMain.o");
        let leanexport_key = content_key(&[
            header_hash.as_bytes(),
            b"-Dmain=slean_leanexport_main",
            &std::fs::read(&leanexport_main_c).unwrap_or_default(),
        ]);
        if std::fs::read_to_string(side(&o_path)).ok().as_deref() != Some(leanexport_key.as_str()) {
            let _ = std::fs::remove_file(side(&o_path));
            let o = cc_command(&cc)
                .args(&flags)
                .arg("-Dmain=slean_leanexport_main")
                .arg("-c")
                .arg(&leanexport_main_c)
                .arg("-o")
                .arg(&o_path)
                .output()
                .map_err(|e| format!("{cc}: {e}"))?;
            if !o.status.success() {
                return Err(format!(
                    "{}:\n{}",
                    leanexport_main_c.display(),
                    String::from_utf8_lossy(&o.stderr)
                ));
            }
            let _ = std::fs::write(side(&o_path), &leanexport_key);
        }
        Some(o_path)
    } else if minor.minor() <= 34 {
        None
    } else {
        return Err(format!("{}: missing", leanexport_main_c.display()));
    };

    // Modules ported to Rust. A module's required symbols are those other code references (the
    // undefined symbols of every other linked object, Lean's C++ included) plus its
    // initializers; its other symbols (the compiler's `_spec`, `_lam`, `_redArg`, ... helpers
    // used only inside the module) need no counterpart. When the Rust crates define all the
    // required symbols, the object leaves its package's archive, and a copy in which the
    // originals of the symbols Rust defines are kept as `slean_lean_<symbol>` is linked instead
    // (functions weakened and aliased, so every caller binds to Rust; data renamed), so a disabled
    // port can forward to the original and a cross-check can call it. A module whose required symbols are only
    // partly defined in Rust is an error: nothing half-switches. `Init` and `Std` stay Lean.
    let lib_dir = out.join("lib");
    std::fs::create_dir_all(lib_dir.join("orig")).map_err(|e| e.to_string())?;
    // References from everything linked into `slean` or slean's `lake` (Lake, its driver).
    let mut referenced: BTreeSet<String> = crate::symbols::object_undefined(&lake_main_o)?;
    // spec 016 FR52: the declarations the crates record unreferenced.
    let dead = crate::refscan::marked_symbols(std::path::Path::new("."));
    for u in &units {
        referenced.extend(crate::symbols::object_undefined(&u.o)?);
    }
    let mut ported: BTreeSet<&str> = BTreeSet::new();
    let mut originals = Vec::new();
    // spec 002 FR28, FR29: the originals of ported Init and Std modules, in an archive
    // of their own: the all-Rust link keeps them (a Rust swap of a Std module may still delegate
    // to its original) and drops the rest of `LeanOriginals`.
    let mut init_std_originals = Vec::new();
    // Callers in a module's own C are compiled seeing its originals' bodies, and clang optimizes
    // the calls against them: an argument the original ignores is left undefined at the call site
    // (and facts about the original's result could be propagated), while the call reaches the
    // Rust definition every caller binds to, which then reads garbage: check mode's state
    // snapshots read every slot, and a port may read context its original did not. So a module
    // whose functions Rust replaces is compiled again with those functions declared weak
    // (`#pragma weak`), which clang treats as interposable: no interprocedural assumptions and no
    // inlining of them; the module's other code is compiled as before (spec 002 DEC-8, FR9).
    // With `--asan`, the replaced zero-initialized globals (their storage dead once Rust's copy
    // is the one every caller binds to) are left out of ASan's instrumentation by an ignorelist
    // (`global:<symbol>`): instrumented, the C copy registers with ASan under the same name as the
    // Rust global and every process stops on an odr-violation.
    let asan = args.has("asan");
    // Mach-O (spec 035 FR7) and Windows COFF (spec 035 FR11): llvm-objcopy cannot add the
    // `slean_lean_<symbol>` aliases there (`--add-symbol`/`--weaken-symbol` are ELF-only), so the
    // recompile makes them: the replaced zero-initialized globals weak as well (`#pragma weak`),
    // and each replaced function and zero-initialized global aliased in the module's own assembly
    // (`.set`, at the same place; Mach-O prefixes C symbols with `_`, COFF x64 does not).
    let mach_o = cfg!(target_vendor = "apple");
    let coff = cfg!(windows);
    let weak_via_cc = mach_o || coff;
    let sym_prefix = if mach_o { "_" } else { "" };
    type Weak<'a> = (&'a Unit, Vec<String>, Vec<String>, Vec<String>);
    let weak_candidates: Vec<Weak> = units
        .iter()
        // (A unit with no C file, a stock archive's member, keeps its object: spec 004 FR30.)
        .filter(|u| !u.c.as_os_str().is_empty())
        .filter(|u| {
            SLEAN_PACKAGES.contains(&u.package) || matches!(u.package, "Lake" | "LeanExport")
        })
        .map(|u| -> Result<Option<Weak>, String> {
            let defs = crate::symbols::object_definitions(&u.o)?;
            let locations = crate::symbols::object_symbol_locations(&u.o)?;
            let replaced_kind = |function: bool| -> Vec<String> {
                defs.iter()
                    .filter(|s| replaced.contains(*s))
                    .filter(|s| locations.get(*s).is_some_and(|(_, _, f)| *f == function))
                    .cloned()
                    .collect()
            };
            let functions = replaced_kind(true);
            let globals = if asan {
                replaced_kind(false)
            } else {
                Vec::new()
            };
            let mut aliased = Vec::new();
            if weak_via_cc {
                let zeroed = crate::symbols::object_data_symbols(&u.o)?;
                aliased.extend(functions.iter().cloned());
                aliased.extend(
                    replaced_kind(false)
                        .into_iter()
                        .filter(|s| zeroed.get(s).copied().unwrap_or(false)),
                );
            }
            Ok(
                (!functions.is_empty() || !globals.is_empty() || !aliased.is_empty())
                    .then_some((u, functions, globals, aliased)),
            )
        })
        .collect::<Result<Vec<_>, String>>()?
        .into_iter()
        .flatten()
        .collect();
    let weak_results = util::par_map(
        &weak_candidates,
        jobs,
        |(u, functions, globals, aliased)| {
            let h = lib_dir.join("orig").join(format!("{}.weak.h", u.module));
            let o = lib_dir.join("orig").join(format!("{}.weak.o", u.module));
            let ignore = lib_dir
                .join("orig")
                .join(format!("{}.asan-ignore.txt", u.module));
            let mut header: String = functions
                .iter()
                .chain(aliased.iter().filter(|s| !functions.contains(*s)))
                .map(|s| format!("#pragma weak {s}\n"))
                .collect();
            for s in aliased {
                header.push_str(&format!(
                    "__asm__(\".globl {sym_prefix}slean_lean_{s}\\n.set {sym_prefix}slean_lean_{s}, {sym_prefix}{s}\");\n"
                ));
            }
            let ignored = asan_ignorelist(globals);
            for (path, text) in [(&h, &header), (&ignore, &ignored)] {
                if std::fs::read_to_string(path).ok().as_deref() != Some(text.as_str()) {
                    std::fs::write(path, text).map_err(|e| format!("{}: {e}", path.display()))?;
                }
            }
            let fresh = match (mtime(&o), mtime(&u.o), mtime(&h), mtime(&ignore)) {
                (Some(o), Some(plain), Some(h), Some(i)) => o > plain && o > h && o > i,
                _ => false,
            };
            if !fresh {
                let mut cmd = cc_command(&cc);
                cmd.args(&flags);
                if !globals.is_empty() {
                    cmd.arg(format!("-fsanitize-ignorelist={}", ignore.display()));
                }
                let output = cmd
                    .arg("-include")
                    .arg(&h)
                    .arg("-c")
                    .arg(&u.c)
                    .arg("-o")
                    .arg(&o)
                    .output()
                    .map_err(|e| format!("{cc}: {e}"))?;
                if !output.status.success() {
                    let _ = std::fs::remove_file(&o);
                    return Err(format!(
                        "{} (replaced functions weak):\n{}",
                        u.c.display(),
                        String::from_utf8_lossy(&output.stderr)
                    ));
                }
            }
            // Every replaced function must have come out weak, or its callers were compiled against
            // its body.
            let weak = crate::symbols::object_weak_definitions(&o)?;
            let strong: Vec<&str> = functions
                .iter()
                .chain(aliased.iter())
                .filter(|s| !weak.contains(*s))
                .map(String::as_str)
                .collect();
            if !strong.is_empty() {
                return Err(format!(
                    "{}: replaced functions still strong after `#pragma weak`: {}",
                    o.display(),
                    strong.join(" ")
                ));
            }
            Ok((u.module.clone(), o))
        },
    );
    let mut weak_objects: BTreeMap<String, PathBuf> = BTreeMap::new();
    for r in weak_results {
        let (module, o) = r?;
        weak_objects.insert(module, o);
    }
    // Lake's and LeanExport's ported modules' originals: only slean's `lake` and `leanexport` link them.
    let mut lake_originals = Vec::new();
    // LeanExport's: `lake` and `leanexport` link LeanExport.
    let mut leanexport_originals = Vec::new();
    // Every partly defined module, reported together.
    let mut partly: Vec<String> = Vec::new();
    let mut unlinked_partly: Vec<String> = Vec::new();
    for u in units.iter().filter(|u| {
        SLEAN_PACKAGES.contains(&u.package) || matches!(u.package, "Lake" | "LeanExport")
    }) {
        let defs = crate::symbols::object_definitions(&u.o)?;
        let covered: Vec<&String> = defs.iter().filter(|s| replaced.contains(*s)).collect();
        if covered.is_empty() {
            continue;
        }
        // spec 002 FR29 (DEC-14, zero C): a module of Init's or Std's swaps like one of Lean's, its
        // compiled original kept while forwarders reach it (`original_kept`).
        let (missing, missing_new) =
            missing_required(&u.module, &defs, &replaced, &referenced, &dead);
        // The `_redArg` forms and the boxed wrappers of replaced functions are warned about until
        // every port defines them (then they join the error below).
        if !missing_new.is_empty() {
            eprintln!(
                "stdlib: warning: module {} lacks `_redArg` forms or boxed wrappers of functions it replaces (required soon, PORTING.md): {}",
                u.module,
                missing_new.join(" ")
            );
        }
        if !missing.is_empty() {
            if minor.is_default() && original_kept(&u.module) {
                partly.push(format!(
                    "module {} is only partly defined in Rust; missing: {}",
                    u.module,
                    missing.join(" ")
                ));
                continue;
            } else {
                unlinked_partly.push(format!("{} ({})", u.module, missing.len()));
            }
        }
        // The globals the module's initializers set (zero-initialized data in Lean's C: every
        // `l_...` object or scalar global, `_autoParam` syntax included): the port's initializers
        // replace the original's, so a global the port leaves to the original is never set, and
        // compiled code or the interpreter reading it by name finds null (a crash: spec 024 FR8's
        // bug class). Warned about until every port sets its globals, then an error. An extracted
        // closed term (`___closed__N`, or a `___boxed__const__N`) the port leaves out is one only
        // ported code reads: the generator lists every one compiled code reaches (spec 016 FR17).
        let unset: Vec<String> = crate::symbols::object_data_symbols(&u.o)?
            .into_iter()
            .filter(|(s, zeroed)| *zeroed && s.starts_with("l_") && !replaced.contains(s))
            .filter(|(s, _)| !s.contains("___closed__") && !s.contains("___boxed__const__"))
            .map(|(s, _)| s)
            .collect();
        if !unset.is_empty() {
            eprintln!(
                "stdlib: warning: module {}'s port leaves globals that Lean's initializers set, which read as null (define them and set them in the port's initializers; required soon): {}",
                u.module,
                unset.join(" ")
            );
        }
        // spec 002 FR30 (zero C): a module the IR archive compiles has no C original; its renames
        // come from its IR (`cold_tail::renames_from_ir`), and stale originals are dropped.
        if zero_c && cold_pkgs.iter().any(|p| p == u.package) {
            for ext in ["o", "syms", "objcopy", "src"] {
                let _ =
                    std::fs::remove_file(lib_dir.join("orig").join(format!("{}.{ext}", u.module)));
            }
            ported.insert(&u.module);
            continue;
        }
        let orig = lib_dir.join("orig").join(format!("{}.o", u.module));
        let map = lib_dir.join("orig").join(format!("{}.syms", u.module));
        let opts = lib_dir.join("orig").join(format!("{}.objcopy", u.module));
        // Only the symbols Rust defines change: the module's other globals keep their names, so
        // the interpreter, which calls native code by name (private helpers included, after
        // inlining into other modules' IR), still finds them instead of interpreting their IR.
        // A function or zero-initialized global Rust defines is weakened and kept as
        // `slean_lean_<symbol>`, an alias at the same place: every reference, the module's own
        // compiled code included, binds to the Rust definition, while forwarders and cross-checks
        // reach the original through the alias (spec 002 DEC-8, FR9). So the original's
        // initializer sets the port's globals, and the port's functions it calls read them set.
        // Initialized data (a constant pointing at a static object, set at load time, which the
        // port's initializer aliases) and common symbols are renamed instead, the module's
        // references with them, so the original's code reads its own initialized storage before
        // the port's initializer has run.
        // The module compiled with its replaced functions weak (above).
        let obj = weak_objects.get(&u.module).unwrap_or(&u.o);
        let locations = crate::symbols::object_symbol_locations(obj)?;
        // (Mach-O: from the plain object, as the recompile chose its aliases: there `#pragma weak`
        // moves a zero-initialized global into `__DATA,__data`, and a weak global taken for
        // initialized data was renamed on top of its alias, a duplicate `slean_lean_` symbol and an
        // original initializing its own copy, so slean read the global unset at startup.)
        let zeroed = crate::symbols::object_data_symbols(if weak_via_cc { &u.o } else { obj })?;
        let mut renamed = String::new();
        let map_arg = map.to_string_lossy().replace('\\', "/");
        let mut args = vec![format!("--redefine-syms={map_arg}")];
        for s in defs.iter().filter(|s| replaced.contains(*s)) {
            let weak_alias = locations.get(s).is_some_and(|(_, _, f)| *f)
                || zeroed.get(s).copied().unwrap_or(false);
            match locations.get(s) {
                // Mach-O and COFF: weak and aliased when the module was compiled again (above).
                Some(_) if weak_via_cc && weak_alias => {}
                Some((section, offset, function))
                    if *function || zeroed.get(s).copied().unwrap_or(false) =>
                {
                    let kind = if *function { "function" } else { "object" };
                    args.push(format!("--weaken-symbol={s}"));
                    args.push(format!(
                        "--add-symbol=slean_lean_{s}={section}:0x{offset:x},global,{kind}"
                    ));
                }
                // objcopy renames object-file symbols: Mach-O's carry a leading underscore.
                _ if mach_o => renamed.push_str(&format!("_{s} _slean_lean_{s}\n")),
                _ => renamed.push_str(&format!("{s} slean_lean_{s}\n")),
            }
        }
        // Rewritten only when they change, and the original renamed again only when its inputs
        // did: a fresh original would rebuild the `*Originals` archives, whose new modification
        // time re-runs the binaries' build scripts (they watch every archive they link), so every
        // `cargo xtask slean`, a no-op included, recompiled `slean` and `leanir`.
        let opts_text = args.join("\n");
        // The object it is made from (spec 004 FR30: a Lean build's, or the stock toolchain's).
        let src = lib_dir.join("orig").join(format!("{}.src", u.module));
        let src_text = obj.display().to_string();
        let mut inputs_changed = false;
        for (path, text) in [(&map, &renamed), (&opts, &opts_text), (&src, &src_text)] {
            if std::fs::read_to_string(path).ok().as_deref() != Some(text.as_str()) {
                std::fs::write(path, text).map_err(|e| e.to_string())?;
                inputs_changed = true;
            }
        }
        let fresh = !inputs_changed
            && match (mtime(&orig), mtime(obj), mtime(&map), mtime(&opts)) {
                (Some(o), Some(i), Some(m), Some(p)) => o > i && o > m && o > p,
                _ => false,
            };
        if !fresh {
            let status = Command::new(objcopy_program())
                .arg(format!("@{}", opts.display()))
                .arg(obj)
                .arg(&orig)
                .status()
                .map_err(|e| format!("objcopy: {e}"))?;
            if !status.success() {
                return Err(format!("objcopy failed for {}", u.o.display()));
            }
        }
        ported.insert(&u.module);
        match u.package {
            "Lake" => lake_originals.push(orig),
            "LeanExport" => leanexport_originals.push(orig),
            "Init" | "Std" => init_std_originals.push(orig),
            _ => originals.push(orig),
        }
    }
    if !partly.is_empty() {
        return Err(partly.join("\n"));
    }
    if !unlinked_partly.is_empty() {
        eprintln!(
            "stdlib ({}): {} ported modules omit unreferenced symbols (all-Rust link)",
            minor.minor_str(),
            unlinked_partly.len()
        );
    }
    if !ported.is_empty() {
        eprintln!(
            "stdlib: {} Lean modules ported to Rust: {}",
            ported.len(),
            ported.iter().copied().collect::<Vec<_>>().join(" ")
        );
    }
    // The module list for `slean --slean-ported`: every module of Lean's implementation.
    let list: String = units
        .iter()
        .filter(|u| !matches!(u.package, "Init" | "Std"))
        .map(|u| {
            format!(
                "{}\t{}\n",
                u.module,
                ported.contains(u.module.as_str()) as u8
            )
        })
        .collect();
    write_if_changed(&out.join("ported.txt"), &list)?;

    // One archive per package (the ported modules' originals in one more), rebuilt when its
    // member list changes or a member is newer. Objects defining `main` (the `leanexport`
    // driver in `LeanExport.c`) are left out: the archives are linked whole.
    let mut archives = Vec::new();
    let mut groups: Vec<(String, Vec<PathBuf>)> = Vec::new();
    for pkg in PACKAGES {
        // spec 002 FR30 (zero C): the IR archive stands for the cold tail's packages.
        if zero_c && cold_pkgs.iter().any(|p| p == pkg) {
            continue;
        }
        let mut members = Vec::new();
        let mut any_unit = false;
        for u in units.iter().filter(|u| u.package == *pkg) {
            any_unit = true;
            if crate::symbols::defines(&u.o, "main")? {
                eprintln!("stdlib: leaving out {} (defines main)", u.o.display());
            } else if !ported.contains(u.module.as_str()) {
                members.push(u.o.clone());
            }
        }
        // A package whose every module is ported (or is a driver defining `main`) has no archive:
        // its originals are in the `<Package>Originals` one.
        if members.is_empty() && any_unit {
            continue;
        }
        if members.is_empty() && *pkg == "LeanExport" && minor.minor() <= 34 {
            continue;
        }
        if members.is_empty() {
            return Err(format!(
                "no C files for package {pkg} in {}",
                temp.display()
            ));
        }
        groups.push((pkg.to_string(), members));
    }
    if !originals.is_empty() {
        groups.push(("LeanOriginals".into(), originals));
    }
    if !init_std_originals.is_empty() {
        groups.push(("InitStdOriginals".into(), init_std_originals));
    }
    if !lake_originals.is_empty() {
        groups.push(("LakeOriginals".into(), lake_originals));
    }
    if !leanexport_originals.is_empty() {
        groups.push(("LeanExportOriginals".into(), leanexport_originals));
    }
    for (name, members) in &groups {
        let lib = lib_dir.join(format!("lib{name}.a"));
        let rsp = lib_dir.join(format!("lib{name}.rsp"));
        let list: String = members
            .iter()
            .map(|o| format!("\"{}\"\n", o.to_string_lossy().replace('\\', "/")))
            .collect();
        let newest_member = members.iter().filter_map(|o| mtime(o)).max();
        let same_list = std::fs::read_to_string(&rsp).ok().as_deref() == Some(list.as_str());
        if !(same_list
            && mtime(&lib).is_some()
            && newest_member.is_some_and(|m| mtime(&lib).unwrap() >= m))
        {
            std::fs::write(&rsp, &list).map_err(|e| e.to_string())?;
            let _ = std::fs::remove_file(&lib);
            let status = Command::new(&ar)
                .arg("rcs")
                .arg(&lib)
                .arg(format!("@{}", rsp.display()))
                .status()
                .map_err(|e| format!("{ar}: {e}"))?;
            if !status.success() {
                return Err(format!("{ar} failed for {}", lib.display()));
            }
        }
        // The multi-call binary's (spec 004 FR26, spec 002 FR28): default v4.36.0 is an all-Rust
        // link (`archive_linked`); non-default Lean minors (spec 036 FR2, FR4) keep Lean/Lake
        // archives and originals for version-skipped / held modules.
        if archive_linked(name) || !minor.is_default() {
            archives.push(lib);
        }
    }

    // Link arguments for `slean`: the Lean libraries in full (the IR interpreter finds compiled
    // code with `dlsym`, so nothing may be dropped), then the system libraries Lean's own
    // `leanc --print-ldflags` lists. CaDiCaL and Lean's bindings to it come from slean-cadical
    // (cadical-sys builds CaDiCaL from source; spec 028 DEC-3), not from a Lean archive.
    let linker = Linker::host();
    let mut tail: Vec<String> = Vec::new();
    tail.extend(crate::stock_lean::ldflags(&stock)?);
    tail.extend(linker.drop_unused_dylibs().map(String::from));
    if !minor.is_default() {
        let alias_dir = util::repo_root()
            .join("target/lean-abi")
            .join(minor.minor_str())
            .join("init-aliases");
        let mut pairs: Vec<(String, String)> = Vec::new();
        if let Ok(entries) = std::fs::read_dir(&alias_dir) {
            let mut paths: Vec<PathBuf> = entries
                .filter_map(|e| e.ok().map(|e| e.path()))
                .filter(|p| p.extension().is_some_and(|e| e == "txt"))
                .collect();
            paths.sort();
            for p in paths {
                if let Ok(text) = std::fs::read_to_string(&p) {
                    for line in text.lines() {
                        let mut parts = line.split_whitespace();
                        if let (Some(old_c), Some(new_c)) = (parts.next(), parts.next()) {
                            if old_c != new_c
                                && !replaced.contains(old_c)
                                && replaced.contains(new_c)
                            {
                                // Unconditional linker alias (`old = new;`, not `PROVIDE`, which
                                // drops symbols with no static undefined reference) so `dlsym`
                                // by-name lookups (e.g. `#[builtin_simproc]` hygienic `UInt`/`SInt`
                                // decls) find the v4.36 alias in `.dynsym` too (spec 036 FR4).
                                pairs.push((old_c.to_string(), new_c.to_string()));
                            }
                        }
                    }
                }
            }
        }
        if !pairs.is_empty() {
            let (name, text, flag) = init_alias_link(&pairs, cfg!(target_vendor = "apple"));
            let path = out.join(name);
            write_if_changed(&path, &text)?;
            eprintln!(
                "stdlib ({}): wrote {} ({} initFn hygiene-hash aliases)",
                minor.minor_str(),
                path.display(),
                pairs.len()
            );
            tail.push(format!("{flag}{}", path.display()));
        }
    }
    if let Some(flag) = linker.export_dynamic() {
        tail.push(flag.into());
    }
    // On x86_64 Linux rustc defaults to rust-lld; on aarch64 Linux rustc still invokes GNU ld.bfd
    // unless told otherwise, which is slower and rejects lld's `--error-limit=0`. Prefer `ld.lld`
    // when available on `PATH` (e.g. from `release llvm` or stock Lean's `bin/ld.lld`).
    if cfg!(all(target_os = "linux", target_arch = "aarch64")) && ld_lld_on_path() {
        tail.push("-fuse-ld=lld".into());
    }
    if minor.is_default() {
        tail.extend(all_rust_hidden_forwards(&root, &out, linker)?);
    }
    // spec 004 FR26: one binary is the toolchain's `lean`, `lake`, `leanc`, `leanexport`,
    // `leanchecker`, `leanir` and `kcheck`, so `slean` links what each of them linked: the three
    // drivers (each keeping only its entry symbols global), then every package's archive whole,
    // then the tail.
    let mut driver_specs: Vec<(&str, &Path)> = vec![("lake", lake_main_o.as_path())];
    if let Some(ref p) = leanexport_main_o {
        driver_specs.push(("leanexport", p.as_path()));
    }
    driver_specs.push(("leanchecker", leanchecker_main_o.as_path()));
    let drivers = multicall_drivers(&out, &driver_specs)?;
    let mut link: Vec<String> = drivers.iter().map(|p| p.display().to_string()).collect();
    // spec 031 Step 2B (P3): on the default Lean version Lake is linked compiled from its IR by
    // slean's AOT backend, as the cold tail compiles Init's and Std's (`cold_tail::build`), its
    // ported declarations renamed `slean_lean_<symbol>`: slean-lake's ports override it, an
    // override calls the original where it needs Lake's own (lean-obj-macros `keeps_originals`),
    // and what slean-lake no longer ports is Lake's. With `--cold-tail-packages …,Lake` Lake is in
    // that archive already.
    let lake_in_cold_tail = cold_tail_on(args, minor)
        && crate::cold_tail::packages(args.value("cold-tail-packages"))
            .iter()
            .any(|p| p == "Lake");
    if minor.is_default() && !lake_in_cold_tail {
        let pkgs = vec!["Lake".to_string()];
        // A library `--cold-tail-ir-from` names without Lake (an Init/Std one: elaborator core's
        // B1) leaves Lake's IR to the stock toolchain's.
        let ir = args
            .value("cold-tail-ir-from")
            .and_then(|d| crate::cold_tail::ir_source(Some(std::path::Path::new(d)), &pkgs).ok());
        let ir = match ir {
            Some(ir) => ir,
            None => crate::cold_tail::ir_source(None, &pkgs)?,
        };
        archives.push(crate::cold_tail::build(
            &out,
            &ir,
            &pkgs,
            Some(&ported),
            Some(replaced),
            args.has("cold-tail-trace"),
            &ar,
            jobs,
        )?);
    }
    // spec 002 FR30 (zero C): the cold tail's archive, linked whole in place of its packages' C
    // archives, which were never made. Its IR is the release's (this Lean version's), unless
    // `--cold-tail-ir-from` names a library.
    if zero_c {
        let ir = match args.value("cold-tail-ir-from") {
            Some(d) => crate::cold_tail::ir_source(Some(std::path::Path::new(d)), &cold_pkgs)?,
            None => stock.join("lib/lean"),
        };
        archives.push(crate::cold_tail::build(
            &out,
            &ir,
            &cold_pkgs,
            Some(&ported),
            Some(replaced),
            args.has("cold-tail-trace"),
            &ar,
            jobs,
        )?);
    }
    // spec 035 FR11: PE32+ caps export ordinals at 65,535 (`u16::MAX`), whereas slean defines
    // ~117k Lean/C ABI symbols. On Windows, generate an in-process sorted symbol table exporting a
    // single PE function `slean_win_symtab_lookup(const char *)`, queried first by slean-rt-core
    // and slean-ir.
    if linker == Linker::LldMingw {
        let hidden = if minor.is_default() {
            crate::originals::forward_symbols(&root, original_kept)
        } else {
            BTreeSet::new()
        };
        let symtab_o = build_win_symtab(&cc, &out, &archives, replaced, &hidden)?;
        link.push(symtab_o.display().to_string());
    }
    link.extend(linker.whole_archives(archives.iter().map(|a| a.display().to_string())));
    link.extend(tail);
    let link_file = out.join("link-args.txt");
    let mut text = link.join("\n") + "\n";
    // spec 002 FR30: Init and Std compiled from their IR in place of their C archives (with zero C,
    // above: those archives were never made).
    if cold_tail_on(args, minor) && !zero_c {
        let pkgs = crate::cold_tail::packages(args.value("cold-tail-packages"));
        let archive = crate::cold_tail::build(
            &out,
            &crate::cold_tail::ir_source(
                args.value("cold-tail-ir-from").map(std::path::Path::new),
                &pkgs,
            )?,
            &pkgs,
            Some(&ported),
            Some(replaced),
            args.has("cold-tail-trace"),
            &ar,
            jobs,
        )?;
        text = crate::cold_tail::replace_archives(&text, &archive, &pkgs);
    }
    write_if_changed(&link_file, &text)?;
    eprintln!("stdlib: wrote {}", link_file.display());
    Ok(link_file)
}

/// The tools' drivers compiled from their IR (spec 002 FR30, zero C): one object each.
struct IrDrivers {
    lake: PathBuf,
    leanchecker: PathBuf,
    /// Absent in Lean <= v4.34 (LeanExport was added in v4.35).
    leanexport: Option<PathBuf>,
}

/// spec 002 FR30 (zero C): the tools' drivers (`LakeMain`, `LeanChecker`, `LeanExport`) compiled from
/// their IR by slean's AOT backend, one object each, which [`multicall_drivers`] then leaves only
/// their initializers global, as it does the C drivers' objects (their `main`s are never called:
/// slean's tools run them in Rust). Nothing is renamed: as in the C drivers, a definition Rust also
/// has stays the driver's own. Their IR comes from `--cold-tail-ir-from` when it holds them, else
/// from the stock toolchain.
fn ir_drivers(args: &Args, out: &Path, stock: &Path, jobs: usize) -> Result<IrDrivers, String> {
    let stock_lib = stock.join("lib/lean");
    let mut modules = vec!["LakeMain".to_string(), "LeanChecker".to_string()];
    if crate::cold_tail::ir_file(&stock_lib, "LeanExport").is_file() {
        modules.push("LeanExport".to_string());
    }
    let lib = args
        .value("cold-tail-ir-from")
        .and_then(|d| crate::cold_tail::ir_source(Some(Path::new(d)), &modules).ok())
        .filter(|l| {
            modules
                .iter()
                .all(|m| crate::cold_tail::ir_file(l, m).is_file())
        })
        .unwrap_or(stock_lib);
    let (objs, _) = crate::cold_tail::compile_modules(
        out,
        &lib,
        "Drivers",
        &modules,
        None,
        Some(&BTreeSet::new()),
        false,
        jobs,
    )?;
    Ok(IrDrivers {
        lake: objs[0].clone(),
        leanchecker: objs[1].clone(),
        leanexport: objs.get(2).cloned(),
    })
}

/// spec 002 FR30: whether Init and Std are linked compiled from their IR (the cold tail) in place of
/// their C archives: with `--cold-tail`, and by default for the default Lean version on Linux
/// (vjeux, Dec 15: zero-C, the C-linked build only with `--c-init-std`). macOS and Windows keep
/// the C archives by default until the cold tail is measured there.
fn cold_tail_on(args: &Args, minor: slean_version::LeanMinor) -> bool {
    args.has("cold-tail") || (cold_tail_default(minor) && !args.has("c-init-std"))
}

/// spec 002 FR30: the packages the cold tail compiles from their IR: `--cold-tail-packages` (Init and
/// Std by default), but every package with zero C on another Lean version, which links Lean's
/// unported modules too: none of the release's objects is linked.
fn cold_packages(args: &Args, minor: slean_version::LeanMinor, zero_c: bool) -> Vec<String> {
    if zero_c && !minor.is_default() {
        PACKAGES.iter().map(|p| p.to_string()).collect()
    } else {
        crate::cold_tail::packages(args.value("cold-tail-packages"))
    }
}

/// Whether [`cold_tail_on`] holds without a flag: the default Lean version on Linux.
fn cold_tail_default(minor: slean_version::LeanMinor) -> bool {
    minor.is_default() && cfg!(target_os = "linux")
}

/// The linker the link-argument files are for (spec 035 FR7, FR11): GNU ld or lld on Linux,
/// Apple's ld64 on macOS, or LLVM-MinGW's ld.lld on Windows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Linker {
    Gnu,
    Ld64,
    LldMingw,
}

impl Linker {
    fn host() -> Linker {
        if cfg!(target_vendor = "apple") {
            Linker::Ld64
        } else if cfg!(windows) {
            Linker::LldMingw
        } else {
            Linker::Gnu
        }
    }

    /// `archives`, every member linked.
    fn whole_archives(self, archives: impl IntoIterator<Item = String>) -> Vec<String> {
        match self {
            Linker::Gnu | Linker::LldMingw => {
                let mut v = vec!["-Wl,--whole-archive".to_string()];
                v.extend(archives);
                v.push("-Wl,--no-whole-archive".into());
                v
            }
            Linker::Ld64 => archives
                .into_iter()
                .map(|a| format!("-Wl,-force_load,{a}"))
                .collect(),
        }
    }

    /// Leaves out the shared libraries nothing references. rustc passes `--as-needed` on Linux;
    /// ld64 keeps every dylib it is given, so slean needed the Homebrew OpenSSL Lean's configure
    /// had found, which no symbol uses (spec 035 FR4, FR7).
    fn drop_unused_dylibs(self) -> Option<&'static str> {
        match self {
            Linker::Gnu | Linker::LldMingw => None,
            Linker::Ld64 => Some("-Wl,-dead_strip_dylibs"),
        }
    }

    /// Exports the executable's symbols, which slean finds by `dlsym` (spec 002 FR22). On Windows
    /// (spec 035 FR11), PE32+ caps export ordinals at 65,535 so `slean_win_symtab_lookup` serves
    /// dynamic lookups instead of `--export-all-symbols`.
    fn export_dynamic(self) -> Option<&'static str> {
        match self {
            Linker::Gnu => Some("-rdynamic"),
            Linker::Ld64 => Some("-Wl,-export_dynamic"),
            Linker::LldMingw => None,
        }
    }
}

/// spec 035 FR11: generates `win_symtab.c` -> `win_symtab.o` containing a sorted table of every
/// Lean/C ABI symbol linked into `slean.exe` (excluding `hidden` all-Rust forwarders), exported via
/// one PE function `__declspec(dllexport) void *slean_win_symtab_lookup(const char *name)`.
fn build_win_symtab(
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
    let mut src = String::with_capacity(syms.len() * 64 + 1024);
    src.push_str("#include <stddef.h>\n#include <string.h>\n");
    for s in &syms {
        src.push_str(&format!("extern char {s}[];\n"));
    }
    src.push_str("typedef struct { const char *name; void *addr; } slean_sym_t;\n");
    src.push_str("static const slean_sym_t slean_win_syms[] = {\n");
    for s in &syms {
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
    write_if_changed(&c_path, &src)?;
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

/// spec 002 FR28: whether the multi-call binary links the `stdlib` archive `name`. The link is
/// all-Rust: every module of Lean, Lake and LeanExport is defined in Rust, so none of their
/// compiled code is linked (their archives, `Lake` and `Lean` if a module were still compiled, and
/// the originals of their ported modules); Init, Std and their ported modules' originals
/// (`InitStdOriginals`, which a Rust swap of a Std module may still delegate to) stay in. The
/// hybrid link (`--hybrid`, Lean's originals too) went with the swap glue (PLAN Phase 1 #4).
fn archive_linked(name: &str) -> bool {
    matches!(name, "Init" | "Std" | "InitStdOriginals")
}

/// Whether the all-Rust link keeps the compiled original of `module` (spec 002 FR28): Init's and
/// Std's.
fn original_kept(module: &str) -> bool {
    ["Init", "Std"]
        .iter()
        .any(|p| module == *p || module.starts_with(&format!("{p}.")))
}

/// spec 002 FR28 (as spec 040 FR43 for link-check's relink): the forwarders of the generated
/// export! blocks whose module's compiled original the all-Rust link leaves out can only reach a
/// missing original, so they are kept out of the binary's dynamic symbol table: the IR
/// interpreter and the JIT then find none of them by `dlsym` and run the declarations' IR. The
/// linker arguments that hide them: a version script for GNU ld and lld (listing the forwards of
/// every crate, also those the binary does not link: `--undefined-version`), an unexported symbols
/// list for ld64.
fn all_rust_hidden_forwards(
    root: &Path,
    out: &Path,
    linker: Linker,
) -> Result<Vec<String>, String> {
    let hidden = crate::originals::forward_symbols(root, original_kept);
    match linker {
        Linker::Gnu => {
            let mut script = String::from("{\n  global: *;\n");
            if !hidden.is_empty() {
                script.push_str("  local:\n");
                for h in &hidden {
                    script.push_str(&format!("    {h};\n"));
                }
            }
            script.push_str("};\n");
            let file = out.join("all-rust-forwards.ver");
            write_if_changed(&file, &script)?;
            Ok(vec![
                format!("-Wl,--version-script={}", file.display()),
                "-Wl,--undefined-version".to_string(),
            ])
        }
        Linker::Ld64 => {
            let list: String = hidden.iter().map(|h| format!("_{h}\n")).collect();
            let file = out.join("all-rust-forwards.exp");
            write_if_changed(&file, &list)?;
            Ok(vec![format!(
                "-Wl,-unexported_symbols_list,{}",
                file.display()
            )])
        }
        // Windows hides all-Rust forwarders by omitting them from `build_win_symtab` (spec 035 FR11).
        Linker::LldMingw => Ok(Vec::new()),
    }
}

/// The tool drivers' objects as the multi-call binary links them (spec 004 FR26): a copy of each
/// (obj/multicall/) in which only the symbols other code calls stay global, the module
/// initializers (`initialize_`, `runtime_initialize_`, `meta_initialize_`) and the renamed C
/// `main` (`slean_`). Every driver defines Lean's `_lean_main`, `l_main___boxed`, `run_main`,
/// ... for its own `main`, which would clash in one link, and its declarations' symbols would
/// answer the interpreter's by-name lookups for a user's `main` module (`main`'s specializations
/// share their names). A copy is made again only when its object is newer or its list changed.
fn multicall_drivers(out: &Path, drivers: &[(&str, &Path)]) -> Result<Vec<PathBuf>, String> {
    use object::{Object, ObjectSymbol};
    const KEPT: [&str; 4] = [
        "initialize_",
        "runtime_initialize_",
        "meta_initialize_",
        "slean_",
    ];
    let dir = out.join("obj/multicall");
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let objcopy = objcopy_program();
    let mut objects = Vec::with_capacity(drivers.len());
    for (tool, o) in drivers {
        let data = std::fs::read(o).map_err(|e| format!("{}: {e}", o.display()))?;
        let file = object::File::parse(&*data).map_err(|e| format!("{}: {e}", o.display()))?;
        // Mach-O names C symbols with a leading underscore.
        let macho = file.format() == object::BinaryFormat::MachO;
        let c_name = |n: &str| {
            if macho {
                n.strip_prefix('_').unwrap_or(n).to_string()
            } else {
                n.to_string()
            }
        };
        let coff = file.format() == object::BinaryFormat::Coff;
        let name = o
            .file_name()
            .ok_or_else(|| format!("{}: no file name", o.display()))?;
        let copy = dir.join(name);
        if coff {
            // llvm-objcopy does not support `--keep-global-symbols` on COFF (spec 035 FR11):
            // rename every non-kept global definition to a tool-private name via `--redefine-syms`.
            let renamed: String = file
                .symbols()
                .filter(|s| s.is_global() && s.is_definition())
                .filter_map(|s| s.name().ok().map(str::to_string))
                .filter(|n| !n.starts_with('.') && !n.starts_with('@'))
                .filter(|n| !KEPT.iter().any(|k| n.starts_with(k)))
                .map(|n| format!("{n} __slean_priv_{tool}_{n}\n"))
                .collect();
            let redef = dir.join(format!("{tool}.redef"));
            let list_changed =
                std::fs::read_to_string(&redef).ok().as_deref() != Some(renamed.as_str());
            if list_changed {
                std::fs::write(&redef, &renamed)
                    .map_err(|e| format!("{}: {e}", redef.display()))?;
            }
            let fresh =
                !list_changed && matches!((mtime(&copy), mtime(o)), (Some(c), Some(s)) if c > s);
            if !fresh {
                if renamed.is_empty() {
                    std::fs::copy(o, &copy).map_err(|e| format!("{}: {e}", copy.display()))?;
                } else {
                    let status = Command::new(&objcopy)
                        .arg(format!(
                            "--redefine-syms={}",
                            redef.to_string_lossy().replace('\\', "/")
                        ))
                        .arg(o)
                        .arg(&copy)
                        .status()
                        .map_err(|e| format!("{objcopy}: {e}"))?;
                    if !status.success() {
                        return Err(format!("{objcopy} failed on {}", o.display()));
                    }
                }
            }
        } else {
            let kept: BTreeSet<String> = file
                .symbols()
                .filter(|s| s.is_global() && s.is_definition())
                .filter_map(|s| s.name().ok().map(str::to_string))
                .filter(|n| KEPT.iter().any(|k| c_name(n).starts_with(k)))
                .collect();
            let list: String = kept.iter().map(|s| format!("{s}\n")).collect();
            let keep = dir.join(format!("{tool}.keep"));
            let list_changed =
                std::fs::read_to_string(&keep).ok().as_deref() != Some(list.as_str());
            if list_changed {
                std::fs::write(&keep, &list).map_err(|e| format!("{}: {e}", keep.display()))?;
            }
            let fresh =
                !list_changed && matches!((mtime(&copy), mtime(o)), (Some(c), Some(s)) if c > s);
            if !fresh {
                let status = Command::new(&objcopy)
                    .arg(format!("--keep-global-symbols={}", keep.display()))
                    .arg(o)
                    .arg(&copy)
                    .status()
                    .map_err(|e| format!("{objcopy}: {e}"))?;
                if !status.success() {
                    return Err(format!("{objcopy} failed on {}", o.display()));
                }
            }
        }
        objects.push(copy);
    }
    Ok(objects)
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

pub const CPP_USAGE: &str = "  cpp-usage [--symbols] [--why]
      The C and C++ object files of Lean's archives that slean still needs, as the linker
      selects them for the link arguments of the last `cargo xtask slean` (replaced definitions
      excluded): starting from what the Lean libraries and `lean_main` reference, every archive
      member defining a needed symbol is needed, with its own references. Per archive and
      object file, the number of its symbols that are referenced. The work list for replacing
      Lean's C++. --symbols lists the referenced symbols, demangled; --why names the objects
      whose references pull each object file in (up to 4, with one symbol each).
";

/// `cargo xtask cpp-usage`.
pub fn cpp_usage(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &[])?;
    args.check(&["symbols", "why"])?;
    let show_symbols = args.has("symbols");
    let show_why = args.has("why");
    let link_file = out_dir(&args).join("link-args.txt");
    let link_args = std::fs::read_to_string(&link_file).map_err(|e| {
        format!(
            "{}: {e} (run `cargo xtask slean` first)",
            link_file.display()
        )
    })?;
    // Whole archives (Lean's compiled libraries) and the archive group (Lean's C/C++).
    let (mut whole, mut group) = (Vec::new(), Vec::new());
    let (mut in_whole, mut in_group) = (false, false);
    for line in link_args.lines() {
        match line {
            "-Wl,--whole-archive" => in_whole = true,
            "-Wl,--no-whole-archive" => in_whole = false,
            "-Wl,--start-group" => in_group = true,
            "-Wl,--end-group" => in_group = false,
            l if l.ends_with(".a") && in_whole => {
                whole.push((l.to_string(), crate::symbols::Library::read(Path::new(l))?))
            }
            l if l.ends_with(".a") && in_group => group.push((
                l.to_string(),
                crate::symbols::Library::read_strong(Path::new(l))?,
            )),
            _ => {}
        }
    }
    let mut provided: BTreeSet<String> = whole.iter().flat_map(|(_, l)| l.defined()).collect();
    let file_name = |p: &str| {
        Path::new(p)
            .file_name()
            .map(|f| f.to_string_lossy().into_owned())
            .unwrap_or_default()
    };
    // (symbol, the object that references it)
    let mut needed: Vec<(String, String)> = whole
        .iter()
        .flat_map(|(p, l)| {
            let lib = file_name(p);
            l.members.iter().flat_map(move |m| {
                let who = format!("{lib}:{}", m.name);
                m.undefined.iter().map(move |u| (u.clone(), who.clone()))
            })
        })
        .collect();
    // slean's Rust `main` calls Lean's C++ shell.
    needed.push(("lean_main".into(), "slean's main".into()));
    let mut definer = std::collections::BTreeMap::new();
    for (a, (_, lib)) in group.iter().enumerate() {
        for (m, member) in lib.members.iter().enumerate() {
            for s in &member.defined {
                definer.entry(s.clone()).or_insert((a, m));
            }
        }
    }
    let mut used: std::collections::BTreeMap<(usize, usize), BTreeSet<String>> = Default::default();
    let mut why: std::collections::BTreeMap<
        (usize, usize),
        std::collections::BTreeMap<String, String>,
    > = Default::default();
    while let Some((s, who)) = needed.pop() {
        let Some(&(a, m)) = definer.get(&s) else {
            continue;
        };
        let first = !used.contains_key(&(a, m));
        used.entry((a, m)).or_default().insert(s.clone());
        why.entry((a, m))
            .or_default()
            .entry(who)
            .or_insert_with(|| s.clone());
        if first {
            let member = &group[a].1.members[m];
            let me = format!("{}:{}", file_name(&group[a].0), member.name);
            provided.extend(member.defined.iter().cloned());
            needed.extend(
                member
                    .undefined
                    .iter()
                    .filter(|u| !provided.contains(*u))
                    .map(|u| (u.clone(), me.clone())),
            );
        }
    }
    let mut total = (0, 0);
    for (a, (path, lib)) in group.iter().enumerate() {
        let mut rows: Vec<(&str, usize, &BTreeSet<String>)> = used
            .iter()
            .filter(|((ua, _), _)| *ua == a)
            .map(|((_, m), syms)| (lib.members[*m].name.as_str(), syms.len(), syms))
            .collect();
        rows.sort_by(|x, y| y.1.cmp(&x.1).then(x.0.cmp(y.0)));
        let syms: usize = rows.iter().map(|r| r.1).sum();
        println!(
            "{path}: {} of {} members needed, {syms} symbols referenced",
            rows.len(),
            lib.members.len()
        );
        for (name, n, syms) in &rows {
            println!("  {name}: {n}");
            if show_why {
                let m = lib.members.iter().position(|x| x.name == *name).unwrap();
                if let Some(w) = why.get(&(a, m)) {
                    for (who, s) in w.iter().take(4) {
                        println!("    <- {who} ({})", crate::externs::demangle(s));
                    }
                    if w.len() > 4 {
                        println!("    <- ... {} more", w.len() - 4);
                    }
                }
            }
            if show_symbols {
                for s in syms.iter() {
                    println!("    {}", crate::externs::demangle(s));
                }
            }
        }
        total.0 += rows.len();
        total.1 += syms;
    }
    println!(
        "total: {} object files needed, {} symbols referenced",
        total.0, total.1
    );
    Ok(())
}

/// An AddressSanitizer ignorelist leaving `globals` uninstrumented (spec 002 FR15).
fn asan_ignorelist(globals: &[String]) -> String {
    globals.iter().map(|s| format!("global:{s}\n")).collect()
}

#[cfg(test)]
mod tests {
    /// spec 002 FR30: zero C on another Lean version compiles every package from its IR (none of the
    /// release's objects linked); the default version's cold tail is `--cold-tail-packages`, Init
    /// and Std by default.
    #[test]
    fn zero_c_on_another_version_compiles_every_package() {
        use slean_version::LeanMinor;
        let args = |v: &[&str]| {
            crate::util::Args::parse(v.iter().map(|s| s.to_string()), &["cold-tail-packages"])
                .unwrap()
        };
        let all: Vec<String> = super::PACKAGES.iter().map(|p| p.to_string()).collect();
        assert_eq!(
            super::cold_packages(&args(&[]), LeanMinor::V4_37, true),
            all
        );
        assert_eq!(
            super::cold_packages(
                &args(&["--cold-tail-packages", "Init,Std"]),
                LeanMinor::V4_37,
                true
            ),
            all
        );
        assert_eq!(
            super::cold_packages(&args(&[]), LeanMinor::V4_36, true),
            ["Init", "Std"]
        );
        assert_eq!(
            super::cold_packages(
                &args(&["--cold-tail-packages", "Init,Std,Lake"]),
                LeanMinor::V4_36,
                true
            ),
            ["Init", "Std", "Lake"]
        );
    }

    /// spec 002 FR30 (zero C): the tools' drivers compile from their IR, one object each defining its
    /// initializer; [`multicall_drivers`] then leaves the initializers global and makes the rest
    /// (`main` and its helpers, which every driver defines) private, as it does the C drivers'.
    #[test]
    fn the_drivers_compile_from_their_ir() {
        let Some(stock) = crate::cold_tail::lib_lean()
            .ok()
            .and_then(|l| l.parent()?.parent().map(std::path::Path::to_path_buf))
            .filter(|s| s.join("lib/lean/LakeMain.ir").is_file())
        else {
            eprintln!("skipped: no stock Lean (LEAN_SYSROOT, elan)");
            return;
        };
        let out = std::env::temp_dir().join(format!("slean-ir-drivers-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&out);
        let args = crate::util::Args::parse(std::iter::empty(), &[]).unwrap();
        let d = super::ir_drivers(&args, &out, &stock, 4).unwrap();
        let symbols = crate::symbols::defines;
        assert!(symbols(&d.lake, "initialize_LakeMain").unwrap());
        assert!(symbols(&d.leanchecker, "initialize_LeanChecker").unwrap());
        let leanexport = d.leanexport.as_deref().unwrap();
        assert!(symbols(leanexport, "initialize_LeanExport").unwrap());
        assert!(symbols(leanexport, "l_main").unwrap());
        let objs = super::multicall_drivers(
            &out,
            &[
                ("lake", d.lake.as_path()),
                ("leanchecker", d.leanchecker.as_path()),
                ("leanexport", leanexport),
            ],
        )
        .unwrap();
        assert!(symbols(&objs[0], "initialize_LakeMain").unwrap());
        assert!(symbols(&objs[0], "runtime_initialize_LakeMain").unwrap());
        assert!(symbols(&objs[1], "initialize_LeanChecker").unwrap());
        assert!(symbols(&objs[2], "initialize_LeanExport").unwrap());
        assert!(!symbols(&objs[2], "l_main").unwrap());
        let _ = std::fs::remove_dir_all(&out);
    }

    /// spec 004 FR30: every Lean version builds from its release (a usable `--toolchain-base`, else
    /// elan's), another version too: it links Lean's unported modules, compiled by slean from the C
    /// the release's `lean --c` generates for every package (never the release's objects: linked
    /// into slean, a 4.37 tactic read a shifted argument, Dec 15). There is no Lean build: a
    /// `--toolchain-base` that cannot serve falls back to elan's release.
    #[test]
    fn every_version_builds_from_its_release() {
        let base = std::env::temp_dir().join(format!("slean-stock-minor-{}", std::process::id()));
        let lean = if cfg!(windows) {
            "bin/lean.exe"
        } else {
            "bin/lean"
        };
        for f in [
            lean,
            "src/lean/Init.lean",
            "lib/lean/libLean.a",
            "lib/lean/libInit.a",
        ] {
            std::fs::create_dir_all(base.join(f).parent().unwrap()).unwrap();
            std::fs::write(base.join(f), b"").unwrap();
        }
        let b = base.to_string_lossy().to_string();
        let args = |v: &[&str]| {
            crate::util::Args::parse(v.iter().map(|s| s.to_string()), &["toolchain-base"]).unwrap()
        };
        let with_base = args(&["--toolchain-base", &b]);
        for minor in [
            slean_version::LeanMinor::V4_36,
            slean_version::LeanMinor::V4_37,
        ] {
            assert_eq!(super::stock_toolchain(&with_base, minor), Ok(base.clone()));
            assert_ne!(
                super::stock_toolchain(&args(&["--toolchain-base", "/no/such/toolchain"]), minor),
                Ok(base.clone())
            );
        }
        let _ = std::fs::remove_dir_all(&base);
    }

    /// spec 002 FR30: zero-C is the default build of the default Lean version on Linux;
    /// `--c-init-std` links the C archives instead; another Lean version keeps them unless
    /// `--cold-tail` asks.
    #[test]
    fn the_cold_tail_is_the_default_linux_build() {
        use slean_version::LeanMinor;
        let args =
            |v: &[&str]| crate::util::Args::parse(v.iter().map(|s| s.to_string()), &[]).unwrap();
        let linux = cfg!(target_os = "linux");
        assert_eq!(super::cold_tail_on(&args(&[]), LeanMinor::V4_36), linux);
        assert!(!super::cold_tail_on(
            &args(&["--c-init-std"]),
            LeanMinor::V4_36
        ));
        assert!(!super::cold_tail_on(&args(&[]), LeanMinor::V4_37));
        assert!(super::cold_tail_on(
            &args(&["--cold-tail"]),
            LeanMinor::V4_37
        ));
    }

    /// spec 036 FR4: another Lean version's initFn aliases reach each linker in its own form: a linker
    /// script for GNU ld and lld, an alias list for Apple's ld64, which takes no linker script (the
    /// v4.35 macOS release build of Dec 15 failed on `-T`).
    #[test]
    fn init_aliases_link_as_each_linker_reads_them() {
        let pairs = vec![("l_old___hyg_1".to_string(), "l_new___hyg_2".to_string())];
        let (name, text, flag) = super::init_alias_link(&pairs, false);
        assert_eq!((name, flag), ("init-aliases.ld", "-Wl,-T,"));
        assert!(text.ends_with("l_old___hyg_1 = l_new___hyg_2;\n"), "{text}");
        let (name, text, flag) = super::init_alias_link(&pairs, true);
        assert_eq!((name, flag), ("init-aliases.txt", "-Wl,-alias_list,"));
        assert_eq!(text, "_l_new___hyg_2 _l_old___hyg_1\n");
    }

    /// spec 009 FR3, DEC-2: a release build aborts on a panic; the profiles we iterate and test with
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

    /// spec 010 FR30: on Linux the static runtime archive builds with initial-exec thread-local
    /// storage (the unstable flag with RUSTC_BOOTSTRAP for this build only, none of the binary's
    /// own flags), in a target directory of its own.
    #[test]
    fn the_runtime_archive_takes_initial_exec_tls() {
        let root = std::path::Path::new("/tree");
        let (cmd, target) = super::rt_static_command("cargo", root);
        assert_eq!(target, root.join("target/rt-static"));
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
        if cfg!(target_os = "linux") {
            assert_eq!(
                get("CARGO_ENCODED_RUSTFLAGS"),
                Some(Some("-Ztls-model=initial-exec".to_string()))
            );
            assert_eq!(get("RUSTC_BOOTSTRAP"), Some(Some("1".to_string())));
        } else {
            assert_eq!(get("CARGO_ENCODED_RUSTFLAGS"), Some(None));
            assert_eq!(get("RUSTC_BOOTSTRAP"), None);
        }
    }

    /// spec 035 FR7: every objcopy this file runs is [`objcopy_program`]'s, llvm-objcopy on macOS: a
    /// Mac has no GNU objcopy, and the multi-call drivers' copy once ran plain `objcopy` there.
    #[test]
    fn every_objcopy_is_the_platforms() {
        let src = include_str!("stdlib.rs");
        let reads = src
            .matches(concat!("std::env::var(\"OB", "JCOPY\")"))
            .count();
        assert_eq!(reads, 1, "OBJCOPY is read outside objcopy_program");
        if cfg!(target_vendor = "apple") && std::env::var_os("OBJCOPY").is_none() {
            assert_eq!(super::objcopy_program(), "llvm-objcopy");
        }
    }

    /// spec 035 FR3, FR7, FR11: `HOST_TARGET` covers all five release platforms, including
    /// `linux_aarch64` (`aarch64-unknown-linux-gnu`) and Intel `darwin` (`x86_64-apple-darwin`).
    #[test]
    fn host_target_covers_all_five_release_platforms() {
        assert_eq!(
            super::host_target_for("linux", "x86_64"),
            "x86_64-unknown-linux-gnu"
        );
        assert_eq!(
            super::host_target_for("linux", "aarch64"),
            "aarch64-unknown-linux-gnu"
        );
        assert_eq!(
            super::host_target_for("macos", "aarch64"),
            "aarch64-apple-darwin"
        );
        assert_eq!(
            super::host_target_for("macos", "x86_64"),
            "x86_64-apple-darwin"
        );
        assert_eq!(
            super::host_target_for("windows", "x86_64"),
            "x86_64-pc-windows-gnullvm"
        );
        assert_eq!(
            super::HOST_TARGET,
            super::host_target_for(std::env::consts::OS, std::env::consts::ARCH)
        );
    }

    /// spec 035 FR7: on macOS (both Apple Silicon and Intel), Cargo invocations set
    /// `MACOSX_DEPLOYMENT_TARGET=11.0` when unset so Rust and C (`MACOS_MIN`) share the stock floor.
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
    /// profiles, leaving the merged `target/pgo/slean.profdata` intact for `--pgo-use`.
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
        super::prune_pgo_gen_dirs(&tmp, slean_version::LeanMinor::V4_36, &raw_dir);
        assert!(!tmp.join("target/pgo-gen").exists());
        assert!(!tmp.join("target/slean-pgo-gen").exists());
        assert!(!tmp.join("target/slean-pgo-gen-toolchain").exists());
        assert!(!raw_dir.exists());
        assert_eq!(std::fs::read_to_string(&profdata).unwrap(), "merged");
        let _ = std::fs::remove_dir_all(&tmp);
    }
    /// spec 035 FR4: a toolchain `xtask slean` assembles has a `lib` of its own. Files added to
    /// or removed from its `lib/lean` never reach the stock toolchain it mirrors. On Dec 13 a gate
    /// toolchain whose `lib` linked to elan's left elan's v4.36.0 with a `.store.slean` and no
    /// `.olean`.
    #[test]
    fn assembled_toolchains_mirror_the_stock_lib_never_link_it() {
        let d = std::env::temp_dir().join(format!("slean-lib-mirror-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let stock = d.join("stock/lib");
        std::fs::create_dir_all(stock.join("lean/Init")).unwrap();
        std::fs::create_dir_all(stock.join("glibc")).unwrap();
        std::fs::write(stock.join("lean/Init.olean"), b"i").unwrap();
        std::fs::write(stock.join("lean/Init/Prelude.olean"), b"p").unwrap();
        std::fs::write(stock.join("libfoo.so"), b"so").unwrap();
        let lib = d.join("tc/lib");
        std::fs::create_dir_all(d.join("tc")).unwrap();
        // The layout before Dec 13: a link to the stock `lib`, replaced, not followed.
        crate::util::symlink_any(&stock, &lib).unwrap();
        super::mirror_lib(&stock, &lib).unwrap();
        let md = |p: &std::path::Path| std::fs::symlink_metadata(p).unwrap().file_type();
        assert!(md(&lib).is_dir() && md(&lib.join("lean")).is_dir());
        // spec 035 FR10: every directory is the toolchain's own (lean-beam checks that its
        // components are where its toolchain is).
        assert!(md(&lib.join("glibc")).is_dir());
        assert_eq!(
            std::fs::read(lib.join("lean/Init/Prelude.olean")).unwrap(),
            b"p"
        );
        assert_eq!(
            std::fs::read_link(lib.join("libfoo.so")).unwrap(),
            stock.join("libfoo.so")
        );
        // What is written into the mirror stays there.
        std::fs::write(lib.join("lean/.store.slean"), b"s").unwrap();
        std::fs::remove_file(lib.join("lean/Init.olean")).unwrap();
        assert!(!stock.join("lean/.store.slean").exists());
        assert_eq!(std::fs::read(stock.join("lean/Init.olean")).unwrap(), b"i");
        // An unchanged mirror is kept; a changed stock `lib` is mirrored again.
        super::mirror_lib(&stock, &lib).unwrap();
        assert!(lib.join("lean/.store.slean").exists());
        std::fs::write(stock.join("lean/New.olean"), b"n").unwrap();
        super::mirror_lib(&stock, &lib).unwrap();
        assert!(!lib.join("lean/.store.slean").exists());
        assert!(lib.join("lean/Init.olean").exists() && lib.join("lean/New.olean").exists());
        let _ = std::fs::remove_dir_all(d);
    }
    /// spec 004 FR28: no crate depends on a crate that builds a `staticlib` or a `cdylib`. Such an
    /// output needs every dependency codegen'd, so a library crate with one keeps cargo from
    /// starting its dependents on its dependencies' metadata (slean-rt's did, on lean-types', for
    /// every crate past slean-rt); slean-rt-static builds the runtime's archive instead.
    #[test]
    fn no_crate_depends_on_a_static_or_dynamic_library_crate() {
        let crates = crate::util::repo_root().join("crates");
        let manifests: Vec<(String, String)> = std::fs::read_dir(&crates)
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
    /// spec 002 FR28: the multi-call binary links Init, Std and their ported modules' originals,
    /// but none of Lean's, Lake's or LeanExport's compiled code.
    #[test]
    fn the_link_leaves_out_lean_lake_and_leanexport_code() {
        for name in ["Init", "Std", "InitStdOriginals"] {
            assert!(super::archive_linked(name), "{name}");
        }
        for name in [
            "Lean",
            "LeanOriginals",
            "Lake",
            "LakeOriginals",
            "LeanExport",
            "LeanExportOriginals",
        ] {
            assert!(!super::archive_linked(name), "{name}");
        }
        assert!(super::original_kept("Std.Tactic.BVDecide.Reflect"));
        assert!(!super::original_kept("Lake.Build.Job"));
        assert!(!super::original_kept("LeanExport"));
        assert!(!super::original_kept("Lean.Elab.Term"));
        assert!(!super::original_kept("LeanChecker"));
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

    /// spec 004 FR25: the thin-LTO builds carry no debug info unless --debuginfo asks for line
    /// tables; the memcheck and asan builds keep them; `--debuginfo` alone is refused; and the
    /// workspace's `release` profile sets no `debug`, while `release-debug` inherits it with
    /// line tables.
    #[test]
    fn release_builds_have_no_debug_info_unless_asked() {
        use super::toolchain_profile as p;
        assert_eq!(p(false, false, false, false, false), Ok("gate"));
        assert_eq!(p(true, true, false, false, false), Ok("release"));
        assert_eq!(p(true, false, false, false, false), Ok("release"));
        assert_eq!(p(false, false, true, false, false), Ok("release"));
        assert_eq!(p(true, false, false, false, true), Ok("release-debug"));
        assert_eq!(p(true, false, false, true, false), Ok("release-debug"));
        assert_eq!(p(false, false, false, true, false), Ok("release-debug"));
        assert!(p(false, false, false, false, true).is_err());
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

    /// spec 035 FR7: the link arguments of Linux's linkers, and the same link for ld64 on macOS: one
    /// `-force_load` per whole archive, no group, `-u` with the symbol's underscore, `-export_dynamic`.
    #[test]
    fn link_arguments_follow_the_linker() {
        use super::Linker;
        let archives = || ["a/libInit.a".to_string(), "a/libLean.a".to_string()];
        assert_eq!(
            Linker::Gnu.whole_archives(archives()),
            [
                "-Wl,--whole-archive",
                "a/libInit.a",
                "a/libLean.a",
                "-Wl,--no-whole-archive"
            ]
        );
        assert_eq!(Linker::Gnu.export_dynamic(), Some("-rdynamic"));
        assert_eq!(Linker::Gnu.drop_unused_dylibs(), None);
        assert_eq!(
            Linker::Ld64.whole_archives(archives()),
            ["-Wl,-force_load,a/libInit.a", "-Wl,-force_load,a/libLean.a"]
        );
        assert_eq!(Linker::Ld64.export_dynamic(), Some("-Wl,-export_dynamic"));
        assert_eq!(Linker::LldMingw.export_dynamic(), None);
        assert_eq!(
            Linker::Ld64.drop_unused_dylibs(),
            Some("-Wl,-dead_strip_dylibs")
        );
        assert_eq!(
            Linker::host(),
            if cfg!(target_vendor = "apple") {
                Linker::Ld64
            } else {
                Linker::Gnu
            }
        );
    }

    /// spec 004 FR26: the drivers the multi-call binary links keep only their entry symbols
    /// global (module initializers, the renamed C `main`): the symbols two of them define
    /// (`_lean_main`) and their declarations become local, so they neither clash in one link nor
    /// answer by-name lookups; a second call finds the copies fresh.
    #[test]
    fn multicall_drivers_keep_only_entry_symbols_global() {
        use object::{Object, ObjectSymbol};
        let tmp = std::env::temp_dir().join(format!("slean-multicall-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();
        let object = |name: &str, src: &str| -> std::path::PathBuf {
            let rs = tmp.join(format!("{name}.rs"));
            std::fs::write(&rs, src).unwrap();
            let o = tmp.join(format!("{name}.o"));
            let st = std::process::Command::new("rustc")
                .args(["--edition", "2024", "--crate-type", "lib", "--emit", "obj"])
                .args(["-C", "panic=abort", "-O", "--crate-name", name])
                .arg(&rs)
                .arg("-o")
                .arg(&o)
                .status()
                .unwrap();
            assert!(st.success());
            o
        };
        let lake = object(
            "lake",
            "#[unsafe(no_mangle)] pub extern \"C\" fn _lean_main() -> i32 { 1 }\n\
             #[unsafe(no_mangle)] pub extern \"C\" fn slean_lake_main() -> i32 { _lean_main() }\n\
             #[unsafe(no_mangle)] pub extern \"C\" fn runtime_initialize_LakeMain() -> i32 { 0 }\n",
        );
        let export = object(
            "export",
            "#[unsafe(no_mangle)] pub extern \"C\" fn _lean_main() -> i32 { 2 }\n\
             #[unsafe(no_mangle)] pub extern \"C\" fn l_List_mapTR_loop___at___00main_spec__3() -> i32 { 3 }\n\
             #[unsafe(no_mangle)] pub extern \"C\" fn initialize_LeanExport() -> i32 { 0 }\n",
        );
        let drivers = [("lake", lake.as_path()), ("leanexport", export.as_path())];
        let out = tmp.join("out");
        let objects = super::multicall_drivers(&out, &drivers).unwrap();
        let symbols = |p: &std::path::Path, global: bool| -> Vec<String> {
            let data = std::fs::read(p).unwrap();
            let file = object::File::parse(&*data).unwrap();
            let mut v: Vec<String> = file
                .symbols()
                .filter(|s| s.is_definition() && s.is_global() == global)
                .map(|s| s.name().unwrap().to_string())
                .filter(|n| n.starts_with(['_', 'l', 'i', 'r', 's']) && !n.contains("rust"))
                .collect();
            v.sort();
            v
        };
        assert_eq!(objects[0], out.join("obj/multicall/lake.o"));
        assert_eq!(
            symbols(&objects[0], true),
            vec!["runtime_initialize_LakeMain", "slean_lake_main"]
        );
        assert!(symbols(&objects[0], false).contains(&"_lean_main".to_string()));
        assert_eq!(symbols(&objects[1], true), vec!["initialize_LeanExport"]);
        let local = symbols(&objects[1], false);
        assert!(local.contains(&"l_List_mapTR_loop___at___00main_spec__3".to_string()));
        let before = std::fs::metadata(&objects[0]).unwrap().modified().unwrap();
        assert_eq!(super::multicall_drivers(&out, &drivers).unwrap(), objects);
        let after = std::fs::metadata(&objects[0]).unwrap().modified().unwrap();
        assert_eq!(before, after, "a fresh copy is not made again");
        let _ = std::fs::remove_dir_all(&tmp);
    }

    /// spec 004 FR31, spec 035 DEC-9: `--no-stock` links `slean` with host system flags only (zero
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
        assert!(pure_rust_link_flags(Linker::LldMingw).is_empty());
        let tmp = std::env::temp_dir().join(format!("slean-no-stock-args-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        let args = Args::parse(std::iter::empty(), &[]).unwrap();
        let link = write_pure_rust_link_args(&args, &tmp, &BTreeSet::new()).unwrap();
        assert_eq!(link, tmp.join("link-args.txt"));
        assert!(tmp.join("ported.txt").is_file());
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
        use std::os::unix::fs::MetadataExt;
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

    /// spec 004 FR18: a no-op `cargo xtask slean` compiles no crate: the toolchain binaries' build
    /// scripts watch only the link arguments that are files (`-l:libuv.a` names none, and a
    /// missing watched file re-runs the script, recompiling the binary, on every build).
    #[test]
    fn build_scripts_watch_only_paths() {
        for c in ["slean-cli"] {
            let path = crate::util::repo_root()
                .join("crates")
                .join(c)
                .join("build.rs");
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

    /// spec 004 FR18: an object's cache key follows every input (compiler and flags, headers,
    /// the C file) and nothing else (positive control: changing one changes the key).
    #[test]
    fn content_keys_follow_every_input() {
        let k = super::content_key(&[b"clang -O3", b"lean.h v1", b"int f(void);"]);
        assert_eq!(
            k,
            super::content_key(&[b"clang -O3", b"lean.h v1", b"int f(void);"])
        );
        assert_eq!(k.len(), 32);
        assert_ne!(
            k,
            super::content_key(&[b"clang -O2", b"lean.h v1", b"int f(void);"])
        );
        assert_ne!(
            k,
            super::content_key(&[b"clang -O3", b"lean.h v2", b"int f(void);"])
        );
        assert_ne!(
            k,
            super::content_key(&[b"clang -O3", b"lean.h v1", b"int g(void);"])
        );
    }
    use super::resolve_cc_in;

    /// spec 035 FR10: a PIC build's libleanshared is its own link's; a non-PIC one's (thin LTO,
    /// PGO's optimized build on x86-64 Linux, spec 004 FR22) the gate build's; PGO's instrumented
    /// build keeps the stock libraries.
    #[test]
    fn a_non_pic_builds_library_is_the_gate_builds() {
        use super::{SharedFrom, shared_from};
        if !cfg!(any(target_os = "linux", target_os = "macos")) {
            return;
        }
        assert_eq!(shared_from(false, false), SharedFrom::Link);
        assert_eq!(shared_from(true, false), SharedFrom::PicGate);
        assert_eq!(
            shared_from(super::needs_pic_gate_shared(false, true), false),
            SharedFrom::PicGate
        );
        assert_eq!(shared_from(true, true), SharedFrom::Stock);
        assert_eq!(shared_from(false, true), SharedFrom::Stock);
    }

    /// spec 004 FR22: thin-LTO builds (`--lto`, PGO) compile the binaries non-PIC; the gate
    /// profile and the instrumented debug builds keep rustc's default.
    #[test]
    fn thin_lto_builds_compile_non_pic() {
        use super::{Pgo, binary_rustflags};
        // (x86-64 Linux; spec 035 FR7: Apple Silicon executables stay position-independent.)
        let static_reloc: Vec<String> = if super::STATIC_RELOCATION {
            vec!["-Crelocation-model=static".to_string()]
        } else {
            vec![]
        };
        assert_eq!(
            super::STATIC_RELOCATION,
            cfg!(all(target_os = "linux", target_arch = "x86_64"))
        );
        // (every build but the PGO ones also passes the no-op `--cfg slean_no_crosscheck`, FR27)
        let no_crosscheck = vec!["--cfg".to_string(), "slean_no_crosscheck".to_string()];
        assert_eq!(
            binary_rustflags("release", false, &Pgo::Off),
            [static_reloc.clone(), no_crosscheck.clone()].concat()
        );
        assert_eq!(binary_rustflags("gate", false, &Pgo::Off), no_crosscheck);
        assert_eq!(binary_rustflags("release", true, &Pgo::Off), no_crosscheck);
        let mut generate = static_reloc.clone();
        generate.push("-Cprofile-generate".to_string());
        assert_eq!(
            binary_rustflags("release", false, &Pgo::Generate)[..generate.len()],
            generate[..]
        );
        let p = std::path::PathBuf::from("/t/slean.profdata");
        assert_eq!(
            binary_rustflags("release", false, &Pgo::Use(p))[static_reloc.len()],
            "-Cprofile-use=/t/slean.profdata"
        );
    }

    /// spec 004 FR23: the release toolchain (both PGO builds) compiles the port switches out
    /// (`--cfg slean_release`); `--lto`, the gate and the instrumented builds keep them.
    #[test]
    fn release_toolchain_compiles_out_the_port_switches() {
        use super::{Pgo, binary_rustflags};
        let release = |f: &[String]| {
            f.windows(2)
                .any(|w| w[0] == "--cfg" && w[1] == "slean_release")
        };
        let p = std::path::PathBuf::from("/t/slean.profdata");
        assert!(release(&binary_rustflags("release", false, &Pgo::Generate)));
        assert!(release(&binary_rustflags("release", false, &Pgo::Use(p))));
        assert!(!release(&binary_rustflags("release", false, &Pgo::Off)));
        assert!(!release(&binary_rustflags("gate", false, &Pgo::Off)));
        assert!(!release(&binary_rustflags("release", true, &Pgo::Off)));
    }

    /// spec 004 FR18: the gate build's symbol scan builds the libraries under the binaries' own
    /// target and flags (the no-op crosscheck cfg), so the binaries' build compiles none again;
    /// the release, PGO and sanitizer builds read the normal build's libraries (positive control).
    #[test]
    fn the_gate_scan_builds_the_binaries_libraries() {
        use super::{Pgo, binary_rustflags, scan_mirrors_binaries};
        assert!(scan_mirrors_binaries(
            &binary_rustflags("gate", false, &Pgo::Off),
            false
        ));
        assert!(!scan_mirrors_binaries(
            &binary_rustflags("gate", false, &Pgo::Off),
            true
        ));
        assert!(!scan_mirrors_binaries(
            &binary_rustflags("release", false, &Pgo::Generate),
            false
        ));
        assert!(!scan_mirrors_binaries(&[], false));
        if super::STATIC_RELOCATION {
            assert!(!scan_mirrors_binaries(
                &binary_rustflags("release", false, &Pgo::Off),
                false
            ));
        }
    }
    /// spec 004 FR27: every build but the PGO ones keeps passing the no-op `--cfg
    /// slean_no_crosscheck`, so the gate builds keep their codegen flags and target directory; the
    /// PGO builds don't (positive control).
    #[test]
    fn builds_keep_the_no_op_crosscheck_cfg() {
        use super::{Pgo, binary_rustflags};
        let off = |f: &[String]| {
            f.windows(2)
                .any(|w| w[0] == "--cfg" && w[1] == "slean_no_crosscheck")
        };
        assert!(off(&binary_rustflags("gate", false, &Pgo::Off)));
        assert!(off(&binary_rustflags("release", false, &Pgo::Off)));
        assert!(off(&binary_rustflags("release", true, &Pgo::Off)));
        assert!(!off(&binary_rustflags("release", false, &Pgo::Generate)));
    }

    /// spec 004 FR21: PGO builds have their own output directories, pass their profile flags to
    /// the C compiler, and key the objects by the profile's content (a new profile at the same
    /// path recompiles).
    #[test]
    fn pgo_builds_have_their_own_directories_and_profile_flags() {
        use super::{Pgo, out_dir, pgo_cflags, pgo_mode};
        let args = |v: &[&str]| {
            crate::util::Args::parse(v.iter().map(|s| s.to_string()), &["pgo-use"]).unwrap()
        };
        assert_eq!(pgo_mode(&args(&[])).unwrap(), Pgo::Off);
        assert_eq!(pgo_mode(&args(&["--pgo-generate"])).unwrap(), Pgo::Generate);
        assert!(pgo_mode(&args(&["--pgo-generate", "--pgo-use", "/x"])).is_err());
        assert!(pgo_mode(&args(&["--pgo-use", "/nonexistent/slean.profdata"])).is_err());
        assert!(out_dir(&args(&["--pgo-generate"])).ends_with("target/slean-pgo-gen"));
        assert!(out_dir(&args(&["--pgo-use", "/x"])).ends_with("target/slean-pgo"));
        assert!(out_dir(&args(&[])).ends_with("target/slean"));
        assert_eq!(
            pgo_cflags(&Pgo::Generate).unwrap(),
            (vec!["-fprofile-generate".to_string()], String::new())
        );
        // Both `--pgo-generate` and `--pgo-use` use `[profile.release]` (thin LTO, -O3) so
        // cross-crate thin-LTO profile context matches the final binary.
        assert_eq!(
            super::toolchain_profile(true, true, false, false, false).unwrap(),
            "release"
        );
        assert_eq!(
            super::toolchain_profile(true, false, false, false, false).unwrap(),
            "release"
        );
        let dir = std::env::temp_dir().join(format!("slean-pgo-flags-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let p = dir.join("slean.profdata");
        std::fs::write(&p, "one").unwrap();
        let Pgo::Use(p) = pgo_mode(&args(&["--pgo-use", p.to_str().unwrap()])).unwrap() else {
            panic!("--pgo-use is a Use build");
        };
        let (flags, key) = pgo_cflags(&Pgo::Use(p.clone())).unwrap();
        assert_eq!(flags[0], format!("-fprofile-use={}", p.display()));
        std::fs::write(&p, "two").unwrap();
        assert_ne!(pgo_cflags(&Pgo::Use(p.clone())).unwrap().1, key);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 002 FR15: an `--asan` weak compile leaves the replaced zero-initialized globals out of
    /// ASan's instrumentation (no ODR indicator), so their dead C storage does not register next to
    /// the Rust global of the same name; the module's other globals stay instrumented.
    #[test]
    fn asan_ignorelist_leaves_replaced_globals_uninstrumented() {
        let dir = std::env::temp_dir().join(format!("slean-asan-ignore-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let c = dir.join("m.c");
        std::fs::write(&c, "int l_replaced;\nint l_kept;\n").unwrap();
        let ignore = dir.join("ignore.txt");
        std::fs::write(&ignore, super::asan_ignorelist(&["l_replaced".to_string()])).unwrap();
        let o = dir.join("m.o");
        let status = std::process::Command::new("clang")
            .arg("-fsanitize=address")
            .arg(format!("-fsanitize-ignorelist={}", ignore.display()))
            .arg("-c")
            .arg(&c)
            .arg("-o")
            .arg(&o)
            .status()
            .unwrap();
        assert!(status.success());
        let defs = crate::symbols::object_definitions(&o).unwrap();
        let _ = std::fs::remove_dir_all(&dir);
        assert!(defs.contains("__odr_asan_gen_l_kept"));
        assert!(!defs.contains("__odr_asan_gen_l_replaced"));
    }

    /// spec 002 FR15: a bare compiler name resolves past a Lean toolchain's `bin` (`leanc` beside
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

/// A content key (128 bits, hex) of byte strings, for the object cache.
pub(crate) fn content_key(parts: &[&[u8]]) -> String {
    use std::hash::{Hash, Hasher};
    let mut a = std::collections::hash_map::DefaultHasher::new();
    let mut b = std::collections::hash_map::DefaultHasher::new();
    0xa5u8.hash(&mut b);
    for p in parts {
        p.hash(&mut a);
        p.hash(&mut b);
    }
    format!("{:016x}{:016x}", a.finish(), b.finish())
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

/// The C compiler for the gate profile's trap object: `--cc` when given, else `cc`.
fn cc_for_trap(args: &Args) -> String {
    args.value("cc")
        .map(String::from)
        .unwrap_or_else(|| "cc".into())
}

/// spec 036 FR4: the link input that makes each `(old, new)` pair's v4.36 symbol `old` an alias of the
/// target version's `new`, with the linker flag that reads it, as `(file name, text, flag)`. GNU ld
/// and lld read a linker script (`old = new;`, unconditional, not `PROVIDE`). Apple's ld64 takes no
/// linker script (`ld: unknown options: -T`, the v4.35 release build of Dec 15, spec 035 FR7) and
/// reads an alias list instead: `_new _old`, the Mach-O names with their underscore, each alias
/// global as `dlsym` needs.
fn init_alias_link(
    pairs: &[(String, String)],
    apple: bool,
) -> (&'static str, String, &'static str) {
    if apple {
        let mut t = String::new();
        for (old, new) in pairs {
            t.push_str(&format!("_{new} _{old}\n"));
        }
        ("init-aliases.txt", t, "-Wl,-alias_list,")
    } else {
        let mut t = String::from(
            "/* spec 036 FR2, FR4: v4.36 -> target-version initFn hygiene-hash aliases. */\n",
        );
        for (old, new) in pairs {
            t.push_str(&format!("{old} = {new};\n"));
        }
        ("init-aliases.ld", t, "-Wl,-T,")
    }
}

/// The trap every symbol a gate link leaves unresolved aliases: a call aborts, naming the build.
const GATE_TRAP_C: &str = "/* spec 004 FR18: the no-LTO gate build PROVIDEs every symbol its link leaves unresolved as\n   this trap (generated by cargo xtask slean). */\n#include <stdio.h>\n#include <stdlib.h>\nvoid slean_gate_unresolved(void) {\n  fputs(\"slean: called a symbol the no-LTO gate build left unresolved; `cargo xtask slean --lto` links it strictly\\n\", stderr);\n  abort();\n}\n";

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
    cfg!(all(target_os = "linux", target_arch = "x86_64"))
        || (cfg!(all(target_os = "linux", target_arch = "aarch64")) && ld_lld_on_path())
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
    let trap_text = if cfg!(target_vendor = "apple") {
        let mut t = format!("#pragma weak slean_gate_unresolved\n{GATE_TRAP_C}");
        for s in &list {
            t.push_str(&format!(
                "__asm__(\".globl _{s}\\n.set _{s}, _slean_gate_unresolved\");\n"
            ));
        }
        t
    } else if cfg!(windows) {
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
        c.args(MACOS_MIN).args(["-c", "-O2"]);
        if !cfg!(windows) {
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
        let text = if cfg!(target_vendor = "apple") || cfg!(windows) {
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
/// version), which post-merge's versions check type-checks too (spec 004 FR6).
pub(crate) const TOOLCHAIN_LIBRARIES: [&str; 5] = [
    "slean-cli",
    "slean-lake",
    "slean-leanexport",
    "slean-leanir",
    "slean-leanchecker",
];

fn toolchain_cargo_args_for(
    profile: &str,
    features: &[&str],
    packages: &[&str],
    minor: slean_version::LeanMinor,
) -> Vec<String> {
    let mut args: Vec<String> = vec!["build".into(), "--profile".into(), profile.into()];
    if !minor.is_default() {
        args.push("-p".into());
        args.push("slean-version".into());
    }
    for p in packages {
        args.push("-p".into());
        args.push(p.to_string());
    }
    if !minor.is_default() {
        args.push("--no-default-features".into());
    }
    let mut extra_features: Vec<String> = Vec::new();
    if !minor.is_default() {
        let vf = minor.feature_name();
        extra_features.push(format!("slean-version/{vf}"));
        for p in packages {
            extra_features.push(format!("{p}/{vf}"));
        }
    }
    let mut saw_features = false;
    let mut i = 0;
    while i < features.len() {
        if features[i] == "--features" && i + 1 < features.len() {
            saw_features = true;
            let mut qualified: Vec<String> = features[i + 1]
                .split(',')
                .filter(|f| !f.is_empty())
                .flat_map(|f| packages.iter().map(move |p| format!("{p}/{f}")))
                .collect();
            qualified.extend(extra_features.iter().cloned());
            args.push("--features".into());
            args.push(qualified.join(","));
            i += 2;
        } else {
            args.push(features[i].to_string());
            i += 1;
        }
    }
    if !saw_features && !extra_features.is_empty() {
        args.push("--features".into());
        args.push(extra_features.join(","));
    }
    args
}

#[allow(dead_code)]
fn toolchain_cargo_args(profile: &str, features: &[&str], packages: &[&str]) -> Vec<String> {
    toolchain_cargo_args_for(profile, features, packages, slean_version::LeanMinor::V4_36)
}

/// A swapped module's required symbols that Rust does not define (stdlib's "only partly defined"
/// check, shared with `cargo xtask ports-check`): the ones referenced from other objects, its
/// initializers and its public declarations (`missing`), and the `_redArg` forms and boxed wrappers
/// of replaced functions (`missing_new`, warned about only).
pub fn missing_required(
    module: &str,
    defs: &BTreeSet<String>,
    replaced: &BTreeSet<String>,
    referenced: &BTreeSet<String>,
    dead: &std::collections::HashSet<String>,
) -> (Vec<String>, Vec<String>) {
    let init = module.replace('.', "_");
    let is_init = |s: &str| {
        s == format!("initialize_{init}")
            || s == format!("runtime_initialize_{init}")
            || s == format!("meta_initialize_{init}")
    };
    // The native code of the module's public declarations and of their `_redArg` forms, which
    // other modules' C and IR call by name (`l_<mangled name>`, `l_<mangled name>___redArg`, and
    // their `___boxed` wrappers, which the interpreter tries first): falling back to the
    // original would run its own copies of the closed terms, and interpreting the IR would
    // allocate differently. Private names mangle to `l___private_...`, and the compiler's other
    // auxiliary declarations (`._lam_N`, `._spec_N`, `._closed_N`, ...) to a `___` component.
    let is_public_decl = |s: &str| {
        let base = s.strip_suffix("___boxed").unwrap_or(s);
        let base = base.strip_suffix("___redArg").unwrap_or(base);
        base.starts_with("l_") && !base.starts_with("l___private") && !base.contains("___")
    };
    // The boxed wrapper of any function the port replaces: the original's wrapper would call
    // the renamed original.
    let boxed_of_replaced = |s: &str| {
        s.strip_suffix("___boxed")
            .is_some_and(|b| replaced.contains(b))
    };
    let is_new_rule = |s: &str| {
        let base = s.strip_suffix("___boxed").unwrap_or(s);
        base.ends_with("___redArg") || boxed_of_replaced(s)
    };
    // spec 016 FR52: a declaration recorded unreferenced (spec 040 FR33), and its boxed and
    // `_redArg` forms, need no Rust counterpart: its exports keep no forward, nothing calls
    // it, and the original's copy keeps its own definition for a call by name (the
    // interpreter's), as the forward did.
    let is_dead = |s: &str| {
        let base = s.strip_suffix("___boxed").unwrap_or(s);
        let base = base.strip_suffix("___redArg").unwrap_or(base);
        dead.contains(base)
    };
    let (missing, missing_new): (Vec<String>, Vec<String>) = defs
        .iter()
        .filter(|s| {
            (referenced.contains(*s) || is_init(s) || is_public_decl(s) || boxed_of_replaced(s))
                && !replaced.contains(*s)
                && !(is_dead(s) && !referenced.contains(*s))
        })
        .cloned()
        .partition(|s| referenced.contains(s) || is_init(s) || !is_new_rule(s));
    (missing, missing_new)
}
