//! `leanc`: port of Lean v4.36.0's `src/Leanc.lean` (Copyright (c) 2022 Sebastian Ullrich;
//! Apache 2.0): the C compiler wrapper Lake and users compile C against Lean with. It runs the
//! toolchain's C compiler (`ROOT/bin/clang`, or `LEAN_CC`) with Lean's include and library
//! flags around the arguments, or prints those flags. The flags are `Lean.Compiler.FFI`'s
//! (`getCFlags`, `getInternalCFlags`, `getLinkerFlags`, `getInternalLinkerFlags`) with the
//! official release's CMake values (`lean_get_leanc_extra_flags` and friends, as slean-frontend's
//! `cpp::config` returns them), so slean's toolchain ships its own `leanc` instead of the
//! release's, which runs on the release's Lean library.
#![forbid(unsafe_code)]

/// `LEANC_CC` of the official release (`@LEANC_CC@` in `Leanc.lean`): the bundled compiler.
#[cfg(not(target_os = "windows"))]
pub const LEANC_CC: &str = "ROOT/bin/clang";
/// `LEANC_CC` of the official Windows release (spec 035 FR11).
#[cfg(target_os = "windows")]
pub const LEANC_CC: &str = "ROOT/bin/clang.exe";

/// `LEANC_EXTRA_CC_FLAGS`: C compiler flags for code including `lean.h` (`getCFlags'`).
#[cfg(not(any(target_os = "macos", target_os = "windows")))]
pub const LEANC_EXTRA_CC_FLAGS: &str = "-fstack-clash-protection -ffp-contract=off -fdata-sections -ffunction-sections -fPIC -fvisibility=hidden";
/// (macOS: the stock darwin_aarch64 toolchain's value, spec 035 FR7.)
#[cfg(target_os = "macos")]
pub const LEANC_EXTRA_CC_FLAGS: &str = "-fstack-clash-protection -ffp-contract=off -fdata-sections -ffunction-sections -fvisibility=hidden";
/// Windows `LEANC_EXTRA_CC_FLAGS` by Lean minor version (`-mno-incremental-linker-compatible` was
/// added in v4.35.0; spec 035 FR11, spec 036 FR3).
#[cfg_attr(not(target_os = "windows"), allow(dead_code))]
const fn windows_extra_cc_flags(minor: u32) -> &'static str {
    if minor >= 35 {
        "-fstack-clash-protection -ffp-contract=off -mno-incremental-linker-compatible -fdata-sections -ffunction-sections"
    } else {
        "-fstack-clash-protection -ffp-contract=off -fdata-sections -ffunction-sections"
    }
}

/// Windows non-default static linker flags by Lean minor version (`-lLeanExport` from v4.35,
/// `-lcadical` from v4.36; spec 035 FR11, spec 036 FR3).
#[cfg_attr(not(target_os = "windows"), allow(dead_code))]
const fn windows_stock_static_linker_flags(minor: u32) -> &'static str {
    if minor >= 36 {
        "-Wl,--start-group -lleancpp -lLean -Wl,--end-group -lStd \
         -Wl,--start-group -lInit -lleanrt -Wl,--end-group -lcadical -lc++ -lc++abi \
         -lLake -lLeanExport -lgmp -luv -lpsapi -luser32 -ladvapi32 -liphlpapi -luserenv \
         -lws2_32 -ldbghelp -lole32 -lshell32 -lssl -lcrypto -lcrypt32 -lgdi32 -lucrtbase \
         -Wl,--stack,104857600 -licu -Wl,--gc-sections -lm -lbcrypt -pthread"
    } else if minor >= 35 {
        "-Wl,--start-group -lleancpp -lLean -Wl,--end-group -lStd \
         -Wl,--start-group -lInit -lleanrt -Wl,--end-group -lc++ -lc++abi \
         -lLake -lLeanExport -lgmp -luv -lpsapi -luser32 -ladvapi32 -liphlpapi -luserenv \
         -lws2_32 -ldbghelp -lole32 -lshell32 -lssl -lcrypto -lcrypt32 -lgdi32 -lucrtbase \
         -Wl,--stack,104857600 -licu -Wl,--gc-sections -lm -lbcrypt -pthread"
    } else {
        "-Wl,--start-group -lleancpp -lLean -Wl,--end-group -lStd \
         -Wl,--start-group -lInit -lleanrt -Wl,--end-group -lc++ -lc++abi \
         -lLake -lgmp -luv -lpsapi -luser32 -ladvapi32 -liphlpapi -luserenv \
         -lws2_32 -ldbghelp -lole32 -lshell32 -lssl -lcrypto -lcrypt32 -lgdi32 -lucrtbase \
         -Wl,--stack,104857600 -licu -Wl,--gc-sections -lm -lbcrypt -pthread"
    }
}

/// Windows non-default shared linker flags by Lean minor version (`-lcadical` from v4.36,
/// `-lleanshared_3` from v4.37; spec 035 FR11, spec 036 FR3).
#[cfg_attr(not(target_os = "windows"), allow(dead_code))]
const fn windows_stock_shared_linker_flags(minor: u32) -> &'static str {
    if minor >= 37 {
        "-lcadical -lc++ -lc++abi -lLake_shared -lInit_shared -lleanshared_3 -lleanshared_2 \
         -lleanshared_1 -lleanshared -lgmp -luv -lpsapi -luser32 -ladvapi32 -liphlpapi -luserenv \
         -lws2_32 -ldbghelp -lole32 -lshell32 -lssl -lcrypto -lcrypt32 -lgdi32 -lucrtbase \
         -Wl,--stack,104857600 -licu -Wl,--gc-sections -lm -lbcrypt -pthread"
    } else if minor >= 36 {
        "-lcadical -lc++ -lc++abi -lLake_shared -lInit_shared -lleanshared_2 -lleanshared_1 \
         -lleanshared -lgmp -luv -lpsapi -luser32 -ladvapi32 -liphlpapi -luserenv -lws2_32 \
         -ldbghelp -lole32 -lshell32 -lssl -lcrypto -lcrypt32 -lgdi32 -lucrtbase \
         -Wl,--stack,104857600 -licu -Wl,--gc-sections -lm -lbcrypt -pthread"
    } else {
        "-lc++ -lc++abi -lLake_shared -lInit_shared -lleanshared_2 -lleanshared_1 \
         -lleanshared -lgmp -luv -lpsapi -luser32 -ladvapi32 -liphlpapi -luserenv -lws2_32 \
         -ldbghelp -lole32 -lshell32 -lssl -lcrypto -lcrypt32 -lgdi32 -lucrtbase \
         -Wl,--stack,104857600 -licu -Wl,--gc-sections -lm -lbcrypt -pthread"
    }
}

/// (Windows: the stock x86_64-w64-windows-gnu toolchain's value, spec 035 FR11.)
#[cfg(target_os = "windows")]
pub const LEANC_EXTRA_CC_FLAGS: &str = windows_extra_cc_flags(slean_version::LEAN_MINOR);

/// Flags for the C compiler bundled with the toolchain (`getInternalCFlags`; `ROOT` is the
/// toolchain directory).
pub const LEANC_INTERNAL_FLAGS: &str = "--sysroot ROOT -nostdinc -isystem ROOT/include/clang";

/// Linker flags for linking against Lean's static libraries (`getLinkerFlags' true`). For the
/// default Lean version, slean's (spec 035 FR10): Lean's `Std` and `Init` over slean's runtime,
/// `libslean_rt_static.a`, in place of stock Lean's C++ runtime and library, GMP and libuv; a
/// program that imports Lean or Lake links against slean's `libleanshared` instead (slean-ir's
/// `exe_link`, which Lake's `compileExe` and leanc's links run). The other versions keep the
/// official release's flags and libraries: their Lake is Lean's compiled code, whose `compileExe`
/// does not plan the link.
#[cfg(not(any(target_os = "macos", target_os = "windows")))]
pub const LEANC_STATIC_LINKER_FLAGS: &str = if slean_version::TARGET.is_default() {
    "-lStd -Wl,--start-group -lInit -lslean_rt_static -Wl,--end-group \
     -Wl,--as-needed -lpthread -ldl -lrt -Wl,--no-as-needed -Wl,--gc-sections -lm -ldl -pthread"
} else {
    STOCK_STATIC_LINKER_FLAGS
};
/// The official release's static linker flags (other Lean versions than the default).
#[cfg(not(any(target_os = "macos", target_os = "windows")))]
const STOCK_STATIC_LINKER_FLAGS: &str = slean_version::if_else_ge_4_36!({
    "-Wl,--start-group -lleancpp -lLean -Wl,--end-group -lStd \
     -Wl,--start-group -lInit -lleanrt -Wl,--end-group -lcadical -Wl,-Bstatic -lc++ -lc++abi -Wl,-Bdynamic \
     -lLake -lLeanExport -Wl,--as-needed -lgmp -luv -lssl -lcrypto -lpthread -ldl -lrt -Wl,--no-as-needed \
     -Wl,--gc-sections -lm -ldl -pthread"
} else {
    slean_version::if_else_ge_4_35!({
        "-Wl,--start-group -lleancpp -lLean -Wl,--end-group -lStd \
         -Wl,--start-group -lInit -lleanrt -Wl,--end-group -Wl,-Bstatic -lc++ -lc++abi -Wl,-Bdynamic \
         -lLake -lLeanExport -Wl,--as-needed -lgmp -luv -lssl -lcrypto -lpthread -ldl -lrt -Wl,--no-as-needed \
         -Wl,--gc-sections -lm -ldl -pthread"
    } else {
        "-Wl,--start-group -lleancpp -lLean -Wl,--end-group -lStd \
         -Wl,--start-group -lInit -lleanrt -Wl,--end-group -Wl,-Bstatic -lc++ -lc++abi -Wl,-Bdynamic \
         -lLake -Wl,--as-needed -lgmp -luv -lssl -lcrypto -lpthread -ldl -lrt -Wl,--no-as-needed \
         -Wl,--gc-sections -lm -ldl -pthread"
    })
});
/// (macOS: the stock darwin_aarch64 toolchain's value, spec 035 FR7.)
/// (macOS, spec 035 FR7: for the default Lean version slean's, without groups: ld64 searches every
/// archive for every symbol; the other versions keep the stock darwin_aarch64 toolchain's value.)
#[cfg(target_os = "macos")]
pub const LEANC_STATIC_LINKER_FLAGS: &str = if slean_version::TARGET.is_default() {
    "-lInit -lStd -lslean_rt_static -Wl,-dead_strip"
} else {
    slean_version::if_else_ge_4_36!({
        "-lleancpp -lInit -lStd -lLean -lleanrt -lcadical -lc++ -lLake -lLeanExport -lgmp -luv -lssl -lcrypto -Wl,-dead_strip"
    } else {
        slean_version::if_else_ge_4_35!({
            "-lleancpp -lInit -lStd -lLean -lleanrt -lc++ -lLake -lLeanExport -lgmp -luv -lssl -lcrypto -Wl,-dead_strip"
        } else {
            "-lleancpp -lInit -lStd -lLean -lleanrt -lc++ -lLake -lgmp -luv -lssl -lcrypto -Wl,-dead_strip"
        })
    })
};
/// (Windows: LLVM-MinGW UCRT, spec 035 FR11 / DEC-8.)
#[cfg(target_os = "windows")]
pub const LEANC_STATIC_LINKER_FLAGS: &str = if slean_version::TARGET.is_default() {
    "-lStd -Wl,--start-group -lInit -lslean_rt_static -Wl,--end-group \
     -lunwind -lntdll -lsynchronization -lpsapi -luser32 -ladvapi32 -liphlpapi -luserenv \
     -lws2_32 -ldbghelp -lole32 -lshell32 -lbcrypt -lucrtbase \
     -Wl,--stack,104857600 -Wl,--gc-sections -lm -pthread"
} else {
    windows_stock_static_linker_flags(slean_version::LEAN_MINOR)
};

/// Linker flags for linking against Lean's shared libraries (`getLinkerFlags' false`): slean's
/// `libleanshared` (spec 035 FR10), which holds Lean, Lake and the runtime; stock Lean's other
/// shared libraries are names of it in the toolchain's `lib/lean`. (Other Lean versions than the
/// default keep the official release's flags, whose `-lLake_shared` names slean's library too.)
#[cfg(not(any(target_os = "macos", target_os = "windows")))]
pub const LEANC_SHARED_LINKER_FLAGS: &str = if slean_version::TARGET.is_default() {
    "-Wl,--as-needed -lleanshared -Wl,--no-as-needed -Wl,-Bsymbolic \
     -Wl,--as-needed -lpthread -ldl -lrt -Wl,--no-as-needed -Wl,--gc-sections -lm -ldl -pthread"
} else {
    slean_version::if_else_ge_4_36!({
        "-lcadical -Wl,-Bstatic -lc++ -lc++abi -Wl,-Bdynamic \
         -Wl,--as-needed -lLake_shared -Wl,--no-as-needed -Wl,-Bsymbolic -Wl,--as-needed -lgmp -luv -lssl \
         -lcrypto -lpthread -ldl -lrt -Wl,--no-as-needed -Wl,--gc-sections -lm -ldl -pthread"
    } else {
        "-Wl,-Bstatic -lc++ -lc++abi -Wl,-Bdynamic \
         -Wl,--as-needed -lLake_shared -Wl,--no-as-needed -Wl,-Bsymbolic -Wl,--as-needed -lgmp -luv -lssl \
         -lcrypto -lpthread -ldl -lrt -Wl,--no-as-needed -Wl,--gc-sections -lm -ldl -pthread"
    })
};
/// (macOS: the stock darwin_aarch64 toolchain's value, spec 035 FR7.)
#[cfg(target_os = "macos")]
pub const LEANC_SHARED_LINKER_FLAGS: &str = if slean_version::TARGET.is_default() {
    "-lleanshared -Wl,-undefined,dynamic_lookup -Wl,-no_fixup_chains -Wl,-dead_strip"
} else {
    slean_version::if_else_ge_4_36!({
        "-lcadical -lc++ -lLake_shared -Wl,-undefined,dynamic_lookup -Wl,-no_fixup_chains -lgmp -luv -lssl -lcrypto -Wl,-dead_strip"
    } else {
        "-lc++ -lLake_shared -Wl,-undefined,dynamic_lookup -Wl,-no_fixup_chains -lgmp -luv -lssl -lcrypto -Wl,-dead_strip"
    })
};
/// (Windows: LLVM-MinGW UCRT, spec 035 FR11 / DEC-8.)
#[cfg(target_os = "windows")]
pub const LEANC_SHARED_LINKER_FLAGS: &str = if slean_version::TARGET.is_default() {
    "-lleanshared -lpsapi -luser32 -ladvapi32 -liphlpapi -luserenv -lws2_32 -ldbghelp \
     -lole32 -lshell32 -lbcrypt -lucrtbase -Wl,--stack,104857600 -Wl,--gc-sections -lm -pthread"
} else {
    windows_stock_shared_linker_flags(slean_version::LEAN_MINOR)
};

/// Flags for the linker bundled with the toolchain (`getInternalLinkerFlags`): stock Lean's,
/// without GMP and libuv for the default Lean version (spec 035 FR10).
#[cfg(not(any(target_os = "macos", target_os = "windows")))]
pub const LEANC_INTERNAL_LINKER_FLAGS: &str = if slean_version::TARGET.is_default() {
    "--sysroot ROOT -L ROOT/lib -L ROOT/lib/glibc -lc -lc_nonshared \
     -Wl,--as-needed -l:ld.so -Wl,--no-as-needed -lpthread_nonshared -Wl,--as-needed -Wl,-Bstatic \
     -lunwind -lssl -lcrypto -Wl,-Bdynamic -Wl,--no-as-needed -fuse-ld=lld"
} else {
    "--sysroot ROOT -L ROOT/lib -L ROOT/lib/glibc -lc -lc_nonshared \
     -Wl,--as-needed -l:ld.so -Wl,--no-as-needed -lpthread_nonshared -Wl,--as-needed -Wl,-Bstatic -lgmp \
     -lunwind -luv -lssl -lcrypto -Wl,-Bdynamic -Wl,--no-as-needed -fuse-ld=lld"
};
/// (macOS: the stock darwin_aarch64 toolchain's value, spec 035 FR7.)
#[cfg(target_os = "macos")]
pub const LEANC_INTERNAL_LINKER_FLAGS: &str =
    "--sysroot ROOT -L ROOT/lib -L ROOT/lib/libc -fuse-ld=lld";
/// (Windows: LLVM-MinGW UCRT, spec 035 FR11 / DEC-8.)
#[cfg(target_os = "windows")]
pub const LEANC_INTERNAL_LINKER_FLAGS: &str = if slean_version::TARGET.is_default() {
    "--sysroot ROOT -L ROOT/lib -Wl,-Bstatic -lunwind -Wl,-Bdynamic -fuse-ld=lld"
} else {
    "--sysroot ROOT -L ROOT/lib -Wl,-Bstatic -lgmp -luv -lpsapi -luser32 -ladvapi32 \
     -liphlpapi -luserenv -lws2_32 -ldbghelp -lole32 -lshell32 -lssl -lcrypto -lunwind \
     -Wl,-Bdynamic -lcrypt32 -lgdi32 -fuse-ld=lld"
};

/// `flagsStringToArray`: the flags split at single spaces, empty ones dropped.
fn flags(s: &str) -> Vec<String> {
    s.split(' ')
        .filter(|f| !f.is_empty())
        .map(str::to_string)
        .collect()
}

/// `FilePath.join`: the two joined by the host separator (`\` on Windows, `/` on Unix), without
/// normalizing.
fn join(p: &str, sub: &str) -> String {
    format!("{p}{}{sub}", std::path::MAIN_SEPARATOR)
}

/// What `main` does: print `stdout` and exit with `code`, or run the C compiler `cc` with `args`
/// and the extra environment `env`, first printing the command to stderr when `verbose`.
#[derive(Debug, PartialEq)]
enum Plan {
    Print {
        stdout: String,
        code: u32,
    },
    Run {
        cc: String,
        args: Vec<String>,
        env: Vec<(String, String)>,
        verbose: bool,
    },
}

/// `main`'s decisions for the arguments `args`, the toolchain directory `root` and the
/// environment `getenv` (`LEAN_CC`, `CC`, `MACOSX_DEPLOYMENT_TARGET`), with the toolchain's C
/// compiler when it has one ([`plan_with`]).
fn plan(args: &[String], root: &str, getenv: &dyn Fn(&str) -> Option<String>) -> Plan {
    let bundled = std::path::Path::new(&LEANC_CC.replace("ROOT", root)).exists();
    plan_with(args, root, getenv, bundled)
}

/// [`plan`] for a toolchain with its own C compiler (`bundled`, `ROOT/bin/clang`), or without:
/// spec 035 FR4, DEC-9, slean's Linux and macOS releases bundle none, as Lean's own builds do not;
/// then `leanc` runs the host's, `CC` or else `cc` on the path, without the bundled compiler's
/// internal flags, as Lake's `LeanInstall.get` does (`setCc`).
fn plan_with(
    args: &[String],
    root: &str,
    getenv: &dyn Fn(&str) -> Option<String>,
    bundled: bool,
) -> Plan {
    let mut cc = if bundled {
        LEANC_CC.replace("ROOT", root)
    } else {
        getenv("CC").unwrap_or_else(|| "cc".to_string())
    };
    if args.is_empty() {
        return Plan::Print {
            stdout: format!(
                "Lean C compiler

A simple wrapper around a C compiler. Defaults to `{cc}`,
which can be overridden with the environment variable `LEAN_CC`. All parameters are passed
as-is to the wrapped compiler.

Interesting options:
* `--print-cflags`: print C compiler flags necessary for building against the Lean runtime and exit
* `--print-ldflags`: print C compiler flags necessary for statically linking against the Lean library and exit
"
            ),
            code: 1,
        };
    }
    // The linker warns that system libraries' versions are newer than the target minimum when
    // it cannot tell the minor version; a deployment target in the far future silences it.
    let env = match getenv("MACOSX_DEPLOYMENT_TARGET") {
        Some(_) => vec![],
        None => vec![("MACOSX_DEPLOYMENT_TARGET".to_string(), "99.0".to_string())],
    };
    let has = |a: &[String], f: &str| a.iter().any(|x| x == f);
    let link_static = !(has(args, "-shared") || has(args, "-leanshared"));
    // `List.erase`: the first occurrence only.
    let mut args = args.to_vec();
    if let Some(i) = args.iter().position(|a| a == "-leanshared") {
        args.remove(i);
    }
    let cflags: Vec<String> = ["-I".to_string(), join(root, "include")]
        .into_iter()
        .chain(flags(LEANC_EXTRA_CC_FLAGS))
        .collect();
    let rooted = |s: &str| -> Vec<String> {
        flags(s)
            .into_iter()
            .map(|f| f.replace("ROOT", root))
            .collect()
    };
    let (mut cflags_internal, mut ldflags_internal) = if bundled {
        (
            rooted(LEANC_INTERNAL_FLAGS),
            rooted(LEANC_INTERNAL_LINKER_FLAGS),
        )
    } else {
        (vec![], vec![])
    };
    let mut ldflags: Vec<String> = ["-L".to_string(), join(&join(root, "lib"), "lean")]
        .into_iter()
        .chain(flags(if link_static {
            LEANC_STATIC_LINKER_FLAGS
        } else {
            LEANC_SHARED_LINKER_FLAGS
        }))
        .collect();
    if cfg!(windows) && !has(&args, "-shared") {
        ldflags.extend(
            [
                "-Wl,--whole-archive",
                "-lleanmanifest",
                "-Wl,--no-whole-archive",
            ]
            .map(String::from),
        );
    }
    for arg in &args {
        match arg.as_str() {
            "--print-cflags" => {
                return Plan::Print {
                    stdout: format!("{}\n", cflags.join(" ")),
                    code: 0,
                };
            }
            "--print-ldflags" => {
                let all: Vec<&String> = cflags.iter().chain(&ldflags).collect();
                let all: Vec<&str> = all.iter().map(|s| s.as_str()).collect();
                return Plan::Print {
                    stdout: format!("{}\n", all.join(" ")),
                    code: 0,
                };
            }
            _ => {}
        }
    }
    if let Some(c) = getenv("LEAN_CC") {
        cc = c;
        // These are for the bundled compiler only.
        cflags_internal.clear();
        ldflags_internal.clear();
    }
    let args: Vec<String> = cflags
        .into_iter()
        .chain(cflags_internal)
        .chain(args)
        .chain(ldflags_internal)
        .chain(ldflags)
        .chain(["-Wno-unused-command-line-argument".to_string()])
        .filter(|a| !a.is_empty())
        .collect();
    let verbose = has(&args, "-v");
    Plan::Run {
        cc,
        args,
        env,
        verbose,
    }
}

/// The toolchain directory: `LEAN_SYSROOT`, else the parent of the executable's directory
/// (`IO.appDir`, the resolved path of the running executable).
fn root() -> String {
    if let Some(r) = std::env::var_os("LEAN_SYSROOT") {
        return r.to_string_lossy().into_owned();
    }
    let exe = std::env::current_exe().unwrap_or_else(|e| {
        eprintln!("uncaught exception: {e}");
        std::process::exit(1)
    });
    let dir = exe.parent().and_then(|d| d.parent()).unwrap_or_else(|| {
        eprintln!("PANIC: Option.get!: value is none");
        std::process::exit(1)
    });
    dir.to_string_lossy().into_owned()
}

/// spec 035 FR10: what a link's arguments become before the C compiler (the first argument) runs
/// them: slean-ir's `exe_link::plan_leanc`, which the multi-call binary sets, moves a program that
/// imports Lean or Lake onto slean's `libleanshared`, with its shim. Unset (this package's own
/// executable), they run as they are.
pub type LinkPlanner = fn(&str, &[String]) -> Result<Vec<String>, String>;

static PLANNER: std::sync::OnceLock<LinkPlanner> = std::sync::OnceLock::new();

/// Sets the [`LinkPlanner`] (once; later calls are ignored).
pub fn set_link_planner(planner: LinkPlanner) {
    let _ = PLANNER.set(planner);
}

/// `Leanc.main`: its result is the process's exit code. The multi-call `lean` started as `leanc`
/// runs it (spec 004 FR26), and so does this package's executable.
pub fn main() -> ! {
    std::process::exit(i32::from(run()))
}

/// `Leanc.main`'s exit code.
fn run() -> u8 {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let code = match plan(&args, &root(), &|v| std::env::var(v).ok()) {
        Plan::Print { stdout, code } => {
            print!("{stdout}");
            code
        }
        Plan::Run {
            cc,
            args,
            env,
            verbose,
        } => {
            // spec 035 FR10: a program importing Lean or Lake links against slean's library.
            let args = match PLANNER.get() {
                Some(plan) => match plan(&cc, &args) {
                    Ok(a) => a,
                    Err(e) => {
                        eprintln!("leanc: {e}");
                        return 1;
                    }
                },
                None => args,
            };
            if verbose {
                eprintln!("{cc} {}", args.join(" "));
            }
            match std::process::Command::new(&cc)
                .args(&args)
                .envs(env)
                .status()
            {
                // `IO.Process.Child.wait`: the exit status, or 128 + the signal (bash's
                // convention) for a child killed by one.
                Ok(s) => s.code().map_or_else(
                    || {
                        #[cfg(unix)]
                        {
                            use std::os::unix::process::ExitStatusExt;
                            128 + s.signal().unwrap_or(0) as u32
                        }
                        #[cfg(not(unix))]
                        {
                            1
                        }
                    },
                    |c| c as u32,
                ),
                Err(e) => {
                    let bundled = std::path::Path::new(&LEANC_CC.replace("ROOT", &root())).exists();
                    if !bundled && e.kind() == std::io::ErrorKind::NotFound {
                        // spec 035 DEC-9: slean's Linux and macOS releases bundle no C compiler.
                        eprintln!(
                            "leanc: no C compiler `{cc}` on the path: this toolchain bundles none and uses the host's; install one (clang or gcc, as `cc`) or name it with LEAN_CC"
                        );
                    } else {
                        eprintln!(
                            "uncaught exception: could not execute external process '{cc}': {e}"
                        );
                    }
                    1
                }
            }
        }
    };
    (code & 0xff) as u8
}

#[cfg(test)]
mod tests {
    use super::*;

    fn s(v: &[&str]) -> Vec<String> {
        v.iter().map(|x| x.to_string()).collect()
    }

    /// `Leanc.main`: the bundled compiler with the internal flags around the arguments, the
    /// first `-leanshared` dropped (and shared linking), `LEAN_CC` replacing the compiler and
    /// the internal flags, `-v` echoing the command.
    /// spec 035 FR10, FR11: slean's `leanc` flags wrap compiler invocations on Linux, macOS and Windows.
    #[test]
    fn the_compiler_runs_with_leans_flags_around_the_arguments() {
        let none = |_: &str| None;
        let Plan::Run {
            cc,
            args,
            env,
            verbose,
        } = plan_with(&s(&["-c", "a.c", "-o", "a.o"]), "/t", &none, true)
        else {
            panic!("a run");
        };
        assert_eq!(cc, LEANC_CC.replace("ROOT", "/t"));
        assert_eq!(args[..2], s(&["-I", &join("/t", "include")]));
        let at = |f: &str| args.iter().position(|a| a == f).unwrap();
        let last = |f: &str| args.iter().rposition(|a| a == f).unwrap();
        // Lean's order: cflags, internal cflags, the arguments, internal ldflags (with their own
        // `-L ROOT/lib`), then `getLinkerFlags` (`-L ROOT/lib/lean` and the libraries).
        assert!(at("--sysroot") < at("-c") && at("a.o") < at("-L"));
        assert_eq!(args[at("--sysroot") + 1], "/t");
        assert_eq!(args[at("-L") + 1], "/t/lib");
        assert_eq!(args[last("-L") + 1], join(&join("/t", "lib"), "lean"));
        assert!(args.contains(&"-lslean_rt_static".to_string()));
        assert_eq!(args.last().unwrap(), "-Wno-unused-command-line-argument");
        assert_eq!(
            env,
            vec![("MACOSX_DEPLOYMENT_TARGET".into(), "99.0".into())]
        );
        assert!(!verbose);
        let lean_cc = |v: &str| (v == "LEAN_CC").then(|| "gcc".to_string());
        let Plan::Run {
            cc, args, verbose, ..
        } = plan_with(
            &s(&["-leanshared", "-v", "-leanshared"]),
            "/t",
            &lean_cc,
            true,
        )
        else {
            panic!("a run");
        };
        assert_eq!(cc, "gcc");
        assert!(!args.contains(&"--sysroot".to_string()));
        assert_eq!(args.iter().filter(|a| *a == "-leanshared").count(), 1);
        assert!(args.contains(&"-lleanshared".to_string()));
        assert!(verbose);
    }

    /// spec 035 FR11: on Windows (`x86_64-pc-windows-gnullvm`), `leanc` uses `clang.exe`,
    /// `-mno-incremental-linker-compatible`, `-lunwind`/`-lntdll`/`-lsynchronization`/`-lucrtbase`
    /// and the manifest archive for executables (and omits the manifest for `-shared`).
    #[test]
    fn windows_leanc_flags_match_llvm_mingw() {
        let none = |_: &str| None;
        let Plan::Print { stdout, code } = plan(&s(&["--print-ldflags"]), "/t", &none) else {
            panic!("a print");
        };
        assert_eq!(code, 0);
        if cfg!(target_os = "windows") {
            assert!(LEANC_CC.ends_with("/bin/clang.exe"));
            assert!(LEANC_EXTRA_CC_FLAGS.contains("-mno-incremental-linker-compatible"));
            assert!(stdout.contains("-lslean_rt_static"));
            assert!(stdout.contains("-lunwind"));
            assert!(stdout.contains("-lntdll"));
            assert!(stdout.contains("-lsynchronization"));
            assert!(stdout.contains("-lucrtbase"));
            assert!(stdout.contains("-lleanmanifest"));
            let Plan::Print { stdout: sh, .. } =
                plan(&s(&["-shared", "--print-ldflags"]), "/t", &none)
            else {
                panic!("a print");
            };
            assert!(sh.contains("-lleanshared"));
            assert!(!sh.contains("-lleanmanifest"));
        } else {
            assert!(LEANC_CC.ends_with("/bin/clang"));
            assert!(!stdout.contains("-lleanmanifest"));
        }
    }

    /// spec 036 FR3: Windows non-default leanc flags gate `-mno-incremental-linker-compatible`
    /// and `-lLeanExport` (>= 4.35), `-lcadical` (>= 4.36), and `-lleanshared_3` (>= 4.37).
    #[test]
    fn windows_non_default_leanc_flags_match_version_gates() {
        for v in [33, 34] {
            assert!(!windows_extra_cc_flags(v).contains("-mno-incremental-linker-compatible"));
            assert!(!windows_stock_static_linker_flags(v).contains("-lLeanExport"));
            assert!(!windows_stock_static_linker_flags(v).contains("-lcadical"));
            assert!(!windows_stock_shared_linker_flags(v).contains("-lcadical"));
            assert!(!windows_stock_shared_linker_flags(v).contains("-lleanshared_3"));
        }
        assert!(windows_extra_cc_flags(35).contains("-mno-incremental-linker-compatible"));
        assert!(windows_stock_static_linker_flags(35).contains("-lLeanExport"));
        assert!(!windows_stock_static_linker_flags(35).contains("-lcadical"));
        assert!(!windows_stock_shared_linker_flags(35).contains("-lcadical"));
        assert!(!windows_stock_shared_linker_flags(35).contains("-lleanshared_3"));

        assert!(windows_stock_static_linker_flags(36).contains("-lLeanExport"));
        assert!(windows_stock_static_linker_flags(36).contains("-lcadical"));
        assert!(windows_stock_shared_linker_flags(36).contains("-lcadical"));
        assert!(!windows_stock_shared_linker_flags(36).contains("-lleanshared_3"));

        assert!(windows_stock_static_linker_flags(37).contains("-lcadical"));
        assert!(windows_stock_shared_linker_flags(37).contains("-lcadical"));
        assert!(windows_stock_shared_linker_flags(37).contains("-lleanshared_3"));
    }

    /// spec 035 FR4, DEC-9: a toolchain without its C compiler (slean's Linux and macOS releases)
    /// runs the host's, `CC` or else `cc`, with Lean's include and library flags but none of the
    /// bundled compiler's (no sysroot, no bundled linker), as Lake's `LeanInstall.get` does;
    /// `LEAN_CC` still names another, and the usage names the compiler it runs.
    #[test]
    fn a_toolchain_without_its_compiler_runs_the_hosts() {
        let none = |_: &str| None;
        let Plan::Run { cc, args, .. } = plan_with(&s(&["-c", "a.c"]), "/t", &none, false) else {
            panic!("a run");
        };
        assert_eq!(cc, "cc");
        assert_eq!(args[..2], s(&["-I", &join("/t", "include")]));
        assert!(args.contains(&join(&join("/t", "lib"), "lean")));
        for bundled_only in ["--sysroot", "-nostdinc", "-fuse-ld=lld"] {
            assert!(!args.contains(&bundled_only.to_string()), "{bundled_only}");
        }
        let cc_env = |v: &str| (v == "CC").then(|| "clang-17".to_string());
        let Plan::Run { cc, .. } = plan_with(&s(&["-c", "a.c"]), "/t", &cc_env, false) else {
            panic!("a run");
        };
        assert_eq!(cc, "clang-17");
        let both = |v: &str| match v {
            "CC" => Some("clang-17".to_string()),
            "LEAN_CC" => Some("gcc".to_string()),
            _ => None,
        };
        let Plan::Run { cc, .. } = plan_with(&s(&["-c", "a.c"]), "/t", &both, false) else {
            panic!("a run");
        };
        assert_eq!(cc, "gcc");
        let Plan::Print { stdout, .. } = plan_with(&[], "/t", &none, false) else {
            panic!("a print");
        };
        assert!(stdout.contains("Defaults to `cc`,"), "{stdout}");
    }

    /// Without arguments it prints its usage and exits 1; the print options print and exit 0.
    #[test]
    fn usage_and_print_options() {
        let none = |_: &str| None;
        let Plan::Print { stdout, code } = plan_with(&[], "/t", &none, true) else {
            panic!("a print");
        };
        assert_eq!(code, 1);
        assert!(stdout.contains(&format!(
            "Defaults to `{}`,",
            LEANC_CC.replace("ROOT", "/t")
        )));
        assert_eq!(
            plan(&s(&["--print-cflags"]), "/t", &none),
            Plan::Print {
                stdout: format!("-I {} {LEANC_EXTRA_CC_FLAGS}\n", join("/t", "include")),
                code: 0
            }
        );
    }

    /// Positive control: the release's `leanc` (`$LEAN_SYSROOT/bin/leanc`) prints the same
    /// usage and flags for the same toolchain directory; on Linux, its linker flags are slean's
    /// own (spec 035 FR10), so only the usage and the C flags are compared there.
    #[test]
    fn prints_what_the_release_prints() {
        let Some(root) = std::env::var_os("LEAN_SYSROOT") else {
            eprintln!("LEAN_SYSROOT is not set: no release leanc to compare with");
            return;
        };
        let root = root.to_string_lossy().into_owned();
        let leanc = std::path::Path::new(&root)
            .join("bin")
            .join(if cfg!(windows) { "leanc.exe" } else { "leanc" });
        let none = |_: &str| None;
        // The linker flags are slean's own for the default Lean version (spec 035 FR10).
        let ldflags = if !slean_version::TARGET.is_default() {
            vec![
                s(&["--print-ldflags"]),
                s(&["-shared", "--print-ldflags"]),
                s(&["-leanshared", "--print-ldflags"]),
            ]
        } else {
            vec![]
        };
        for args in [vec![], s(&["--print-cflags"])].into_iter().chain(ldflags) {
            let out = std::process::Command::new(&leanc)
                .args(&args)
                .env("LEAN_SYSROOT", &root)
                .output()
                .unwrap();
            let Plan::Print { stdout, code } = plan(&args, &root, &none) else {
                panic!("{args:?}: a print");
            };
            assert_eq!(String::from_utf8_lossy(&out.stdout), stdout, "{args:?}");
            assert_eq!(out.status.code(), Some(code as i32), "{args:?}");
        }
    }
}
