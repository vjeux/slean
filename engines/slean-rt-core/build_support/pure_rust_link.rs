// What the link of the pure-Rust `slean` needs besides its Rust code, on each system (spec 002 FR28, FR29), said once: `cargo xtask slean`
// (xtask/src/stdlib.rs) writes these arguments down, and slean-cli's build script, which `include!`s this file, gives them to cargo where that links
// `slean` alone (`cargo build --release -p slean-cli`). (With a copy of its own, the build script left the initializers out on macOS: GitHub #64.)

use std::path::Path;

/// The linker that a link's arguments are for (spec 035 FR7, FR11): GNU ld or lld on Linux, Apple's ld64 on macOS, or LLVM-MinGW's ld.lld on Windows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Linker {
    Gnu,
    Ld64,
    LldMingw,
}

impl Linker {
    /// The one for the system that cargo calls `os` (`CARGO_CFG_TARGET_OS`).
    pub fn of(os: &str) -> Option<Linker> {
        match os {
            "linux" => Some(Linker::Gnu),
            "macos" => Some(Linker::Ld64),
            "windows" => Some(Linker::LldMingw),
            _ => None,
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

/// spec 004 FR31, spec 035 DEC-9: host linker flags for the pure-Rust link of `slean`
/// with zero Lean-generated C, zero `.ir`, and zero `leanc --print-ldflags` call.
pub fn pure_rust_link_flags(linker: Linker) -> Vec<String> {
    let first: &[&str] = match linker {
        Linker::Gnu => &["-ldl", "-lm", "-lpthread"],
        Linker::Ld64 => &["-lm", "-lpthread"],
        // (what tells this build from any other, by which slean knows what it has made itself: the other linkers write it without being asked)
        Linker::LldMingw => &["-Wl,--build-id"],
    };
    (first.iter().copied())
        .chain(linker.drop_unused_dylibs())
        .chain(linker.export_dynamic())
        .map(String::from)
        .collect()
}

/// The no-op module initializer (slean-rt-core's `init`).
pub const NOOP: &str = "slean_noop_module_initializer";

/// The initializers that pure Rust needs none of (spec 002 FR29), which `list`, the text of ports/slean-init/gen/noop-initializers.txt, names, one a line.
#[allow(dead_code)] // (`cargo build` alone reads the list by this one: slean-cli's build.rs)
pub fn noop_initializers(list: &str) -> Vec<String> {
    let named = |l: &&str| !l.is_empty() && !l.starts_with('#');
    list.lines().filter(named).map(str::to_string).collect()
}

/// The no-op module initializer every initializer of `syms` ([`noop_initializers`]) resolves to when nothing else defines it: an ELF linker
/// script's `PROVIDE`, written beside the link arguments in `out`, with an `EXTERN`: in Lean 4.37's library most of them are
/// called by nothing here, a linker defines no `PROVIDE` that nobody refers to, and `lld` refuses to export a name that
/// it doesn't define; on Windows lld's `/alternatename`, the
/// same rule for a COFF link (lld's MinGW driver has no linker scripts); on macOS ld64's `-alias`
/// (Mach-O names: a leading underscore), which binds unconditionally, as no Rust code defines
/// these initializers (abi-gen lists only those); each with the no-op pulled out of
/// slean-rt-core's archive, which nothing else references by that name.
pub fn noop_initializer_args(
    linker: Linker,
    syms: &[String],
    out: &Path,
) -> Result<Vec<String>, String> {
    let each = |spelled: &dyn Fn(&String) -> String| syms.iter().map(spelled).collect::<Vec<_>>();
    match linker {
        Linker::Gnu => {
            let script = each(&|s| format!("EXTERN({s})\nPROVIDE({s} = {NOOP});\n")).concat();
            let ld = out.join("noop-initializers.ld");
            if std::fs::read_to_string(&ld).ok().as_ref() != Some(&script) {
                std::fs::write(&ld, script).map_err(|e| format!("{}: {e}", ld.display()))?;
            }
            Ok(vec![format!("-Wl,-u,{NOOP}"), ld.display().to_string()])
        }
        Linker::LldMingw => Ok([
            vec![format!("-Wl,-u,{NOOP}")],
            each(&|s| format!("-Wl,-Xlink=-alternatename:{s}={NOOP}")),
        ]
        .concat()),
        Linker::Ld64 => Ok([
            vec![format!("-Wl,-u,_{NOOP}")],
            each(&|s| format!("-Wl,-alias,_{NOOP},_{s}")),
        ]
        .concat()),
    }
}
