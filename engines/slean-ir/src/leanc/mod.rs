//! `leanc`: port of Lean v4.37.0's `src/Leanc.lean` (Copyright (c) 2022 Sebastian Ullrich;
//! Apache 2.0): the C compiler wrapper Lake and users compile C against Lean with. It runs the
//! toolchain's C compiler (`ROOT/bin/clang`, or `LEAN_CC`) with Lean's include and library
//! flags around the arguments, or prints those flags. The flags are `Lean.Compiler.FFI`'s
//! (`getCFlags`, `getInternalCFlags`, `getLinkerFlags`, `getInternalLinkerFlags`) with the
//! official release's CMake values (`lean_get_leanc_extra_flags` and friends, as slean-frontend's
//! `cpp::config` returns them), so slean's toolchain ships its own `leanc` instead of the
//! release's, which runs on the release's Lean library.
#![forbid(unsafe_code)]

use crate::exe_link::{self, Planned, Stopped, planned};
use slean_base::toolchain::Toolchain;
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
/// (Windows: the stock x86_64-w64-windows-gnu toolchain's value, spec 035 FR11.)
#[cfg(target_os = "windows")]
pub const LEANC_EXTRA_CC_FLAGS: &str = "-fstack-clash-protection -ffp-contract=off -mno-incremental-linker-compatible -fdata-sections -ffunction-sections";

/// Flags for the C compiler bundled with the toolchain (`getInternalCFlags`; `ROOT` is the
/// toolchain directory).
pub const LEANC_INTERNAL_FLAGS: &str = "--sysroot ROOT -nostdinc -isystem ROOT/include/clang";

/// Linker flags for linking against Lean's static libraries (`getLinkerFlags' true`, spec 035
/// FR10): Lean's `Std` and `Init` over slean's runtime, `libslean_rt_static.a`, in place of stock
/// Lean's C++ runtime and library, GMP and libuv; a program that needs more of Lean links
/// against slean's `libleanshared` instead (slean-ir's `exe_link`, which Lake's `compileExe` and
/// leanc's links run).
#[cfg(not(any(target_os = "macos", target_os = "windows")))]
pub const LEANC_STATIC_LINKER_FLAGS: &str = "-lStd -Wl,--start-group -lInit -lslean_rt_static -Wl,--end-group \
     -Wl,--as-needed -lpthread -ldl -lrt -Wl,--no-as-needed -Wl,--gc-sections -lm -ldl -pthread";
/// (macOS, spec 035 FR7: without groups: ld64 searches every archive for every symbol.)
#[cfg(target_os = "macos")]
pub const LEANC_STATIC_LINKER_FLAGS: &str = "-lInit -lStd -lslean_rt_static -Wl,-dead_strip";
/// (Windows: LLVM-MinGW UCRT, spec 035 FR11 / DEC-8.)
#[cfg(target_os = "windows")]
pub const LEANC_STATIC_LINKER_FLAGS: &str = "-lStd -Wl,--start-group -lInit -lslean_rt_static -Wl,--end-group \
     -lunwind -lntdll -lsynchronization -lpsapi -luser32 -ladvapi32 -liphlpapi -luserenv \
     -lws2_32 -ldbghelp -lole32 -lshell32 -lbcrypt -lucrtbase \
     -Wl,--stack,104857600 -Wl,--gc-sections -lm -pthread";

/// Linker flags for linking against Lean's shared libraries (`getLinkerFlags' false`): slean's
/// `libleanshared` (spec 035 FR10), which holds Lean, Lake and the runtime; stock Lean's other
/// shared libraries are names of it in the toolchain's `lib/lean`.
#[cfg(not(any(target_os = "macos", target_os = "windows")))]
pub const LEANC_SHARED_LINKER_FLAGS: &str = "-Wl,--as-needed -lleanshared -Wl,--no-as-needed -Wl,-Bsymbolic \
     -Wl,--as-needed -lpthread -ldl -lrt -Wl,--no-as-needed -Wl,--gc-sections -lm -ldl -pthread";
/// (macOS: spec 035 FR7.)
#[cfg(target_os = "macos")]
pub const LEANC_SHARED_LINKER_FLAGS: &str =
    "-lleanshared -Wl,-undefined,dynamic_lookup -Wl,-no_fixup_chains -Wl,-dead_strip";
/// (Windows: LLVM-MinGW UCRT, spec 035 FR11 / DEC-8.)
#[cfg(target_os = "windows")]
pub const LEANC_SHARED_LINKER_FLAGS: &str = "-lLake_shared -lInit_shared -lleanshared_3 -lleanshared_2 -lleanshared_1 -lleanshared \
     -lpsapi -luser32 -ladvapi32 -liphlpapi -luserenv -lws2_32 -ldbghelp \
     -lole32 -lshell32 -lbcrypt -lucrtbase -Wl,--stack,104857600 -Wl,--gc-sections -lm -pthread";

/// Flags for the linker bundled with the toolchain (`getInternalLinkerFlags`, spec 035 FR10):
/// without GMP and libuv.
#[cfg(not(any(target_os = "macos", target_os = "windows")))]
pub const LEANC_INTERNAL_LINKER_FLAGS: &str = "--sysroot ROOT -L ROOT/lib -L ROOT/lib/glibc -lc -lc_nonshared \
     -Wl,--as-needed -l:ld.so -Wl,--no-as-needed -lpthread_nonshared -Wl,--as-needed -Wl,-Bstatic \
     -lunwind -lssl -lcrypto -Wl,-Bdynamic -Wl,--no-as-needed -fuse-ld=lld";
/// (macOS: spec 035 FR7.)
#[cfg(target_os = "macos")]
pub const LEANC_INTERNAL_LINKER_FLAGS: &str =
    "--sysroot ROOT -L ROOT/lib -L ROOT/lib/libc -fuse-ld=lld";
/// (Windows: LLVM-MinGW UCRT, spec 035 FR11 / DEC-8.)
#[cfg(target_os = "windows")]
pub const LEANC_INTERNAL_LINKER_FLAGS: &str =
    "--sysroot ROOT -L ROOT/lib -Wl,-Bstatic -lunwind -Wl,-Bdynamic -fuse-ld=lld";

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

/// spec 003 FR10: what `--print-cflags` prints of `cflags`. A stock Lean that's built with a sanitizer has its flag there, and Lean's own
/// tests ask for it (4.37.0's `tests/misc/thread_stack_size_env.sh`), so slean's build with AddressSanitizer (`sanitizer`) says that it's
/// one, too. No C code is compiled with the flag: only the program that rustc links has the sanitizer.
fn printed(cflags: &[String], sanitizer: bool) -> String {
    let says = if sanitizer { " -fsanitize=address" } else { "" };
    format!("{}{says}\n", cflags.join(" "))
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

/// spec 035 FR4, DEC-9: the host's C compiler, which `leanc` and Lake (`LeanInstall.get`'s
/// `setCc`) run for a toolchain that bundles none: `CC`, else `clang` when the path (`PATH`, read
/// through `getenv`) has one, else `cc`. Lean's releases compile with their bundled clang, and
/// clang compiles Lean's C at `-O3` 2.7 times as fast as gcc (batteries' `ProofWanted.c`: gcc 14
/// 9.45 s, a host clang 23 3.55 s, the stock release's 3.57 s; every `:c.o` of a build waits for
/// it), where `cc` is gcc on most Linux hosts.
pub fn host_cc(getenv: &dyn Fn(&str) -> Option<String>) -> String {
    if let Some(cc) = getenv("CC") {
        return cc;
    }
    match on_path("clang", getenv) {
        Some(_) => "clang",
        None => "cc",
    }
    .to_string()
}

/// The program `name`, a file with this system's suffix for one, in the first directory of `PATH` that has it.
pub(crate) fn on_path(
    name: &str,
    getenv: &dyn Fn(&str) -> Option<String>,
) -> Option<std::path::PathBuf> {
    let path = getenv("PATH")?;
    let file = format!("{name}{}", std::env::consts::EXE_SUFFIX);
    let mut all = std::env::split_paths(&path).map(|d| d.join(&file));
    all.find(|p| executable(p))
}

/// spec 015 FR94: what `leanc` and Lake tell the C compiler `cc` before `args`, somebody's own, where it's the host's
/// ([`host_cc`]) and stands in for the one that Lean's releases bundle: to compile for every CPU of the architecture, as
/// that one does. A system may have it set to newer ones (gcc and clang of CentOS Stream 10 compile for x86-64-v3): a
/// program would end on an older CPU with an illegal instruction, and clang, which has an instruction for `floor` then,
/// would call no function of that name, where stock Lean's program calls a package's own (FR80).
///
/// Nothing where `args` name a CPU or a machine themselves, nor to one that `LEAN_CC` names, as stock Lean: it may compile
/// for another machine. (`lake env` names the host's so to what it runs.)
pub fn told(
    cc: &str,
    args: &[String],
    getenv: &dyn Fn(&str) -> Option<String>,
) -> &'static [&'static str] {
    let names_one = |a: &String| {
        let options = ["-march=", "-mcpu=", "--target="];
        a == "-target" || options.iter().any(|o| a.starts_with(o))
    };
    if cc != host_cc(getenv) || args.iter().any(names_one) {
        return &[];
    }
    match (std::env::consts::OS, std::env::consts::ARCH) {
        // (every Mac of an architecture has what Apple's compiler takes for granted)
        ("macos", _) => &[],
        (_, "x86_64") => &["-march=x86-64"],
        (_, "aarch64") => &["-march=armv8-a"],
        _ => &[],
    }
}

/// Whether `p` is a file this process may run.
fn executable(p: &std::path::Path) -> bool {
    let Ok(m) = slean_base::observe::metadata(p) else {
        return false;
    };
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        m.is_file() && m.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    {
        m.is_file()
    }
}

/// [`plan`] for a toolchain with its own C compiler (`bundled`, `ROOT/bin/clang`), or without:
/// spec 035 FR4, DEC-9, slean's Linux and macOS releases bundle none, as Lean's own builds do not;
/// then `leanc` runs the host's ([`host_cc`]: `CC`, else `clang` on the path, else `cc`), with what it's [`told`] in
/// place of the bundled compiler's internal flags, as Lake's `LeanInstall.get` does (`setCc`).
fn plan_with(
    args: &[String],
    root: &str,
    getenv: &dyn Fn(&str) -> Option<String>,
    bundled: bool,
) -> Plan {
    let mut cc = if bundled {
        LEANC_CC.replace("ROOT", root)
    } else {
        host_cc(getenv)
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
                    stdout: printed(&cflags, cfg!(feature = "asan")),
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
    cflags_internal.extend(told(&cc, &args, getenv).iter().map(|f| f.to_string()));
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

/// The toolchain directory: `LEAN_SYSROOT`, else the parent of the executable's directory.
fn root() -> Result<String, String> {
    let toolchain = Toolchain::of_tool().ok_or("PANIC: Option.get!: value is none")?;
    Ok(toolchain.root().to_string_lossy().into_owned())
}

/// Says that the C compiler `cc` of the toolchain `root` can't be run: the exit code.
fn not_run(cc: &str, root: &str, e: &std::io::Error) -> u32 {
    let bundled = std::path::Path::new(&LEANC_CC.replace("ROOT", root)).exists();
    if !bundled && e.kind() == std::io::ErrorKind::NotFound {
        // spec 035 DEC-9: slean's Linux and macOS releases bundle no C compiler.
        eprintln!(
            "leanc: no C compiler `{cc}` on the path: this toolchain bundles none and uses the host's; install one (clang or gcc, as `cc`) or name it with LEAN_CC"
        );
    } else {
        eprintln!("uncaught exception: could not execute external process '{cc}': {e}");
    }
    1
}

/// `Leanc.main`'s exit code. The multi-call `lean` started as `leanc` runs it (spec 004 FR26).
pub fn main() -> i32 {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let root = match root() {
        Ok(root) => root,
        Err(e) => {
            eprintln!("{e}");
            return 1;
        }
    };
    let getenv = |v: &str| slean_base::env::any(v.as_ref())?.into_string().ok();
    let code = match plan(&args, &root, &getenv) {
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
            let run = |args: Vec<String>, quiet: bool| {
                let mut command = std::process::Command::new(&cc);
                command.args(args).envs(env.iter().cloned());
                if quiet {
                    command.stdout(std::process::Stdio::null());
                    command.stderr(std::process::Stdio::null());
                }
                match slean_base::starts::status(&mut command) {
                    // (`IO.Process.Child.wait`)
                    Ok(s) => match slean_base::exit_code::of(&s) as u32 {
                        0 => Ok(()),
                        code => Err(code),
                    },
                    Err(_) if quiet => Err(1),
                    Err(e) => Err(not_run(&cc, &root, &e)),
                }
            };
            // spec 035 FR43: whether `lld` links it
            let by_lld = |planned: &Planned, line: &[String]| {
                let told = exe_link::by_lld(&cc, &planned.args, &getenv)?;
                let mut command = std::process::Command::new(&cc);
                command.args(told).args(line).envs(env.iter().cloned());
                let ran = || slean_base::starts::output(&mut command, None).ok();
                let done = (!told.is_empty()).then(ran).flatten();
                let Some(done) = done.filter(|done| done.status.success()) else {
                    return Ok(false);
                };
                if verbose {
                    eprintln!("{cc} {} {}", told.join(" "), line.join(" "));
                }
                print!("{}", String::from_utf8_lossy(&done.stdout));
                eprint!("{}", String::from_utf8_lossy(&done.stderr));
                Ok::<_, String>(true)
            };
            let run_planned = |planned: Planned| {
                let args = planned.command_line()?;
                if !by_lld(&planned, &args)? {
                    if verbose {
                        eprintln!("{cc} {}", args.join(" "));
                    }
                    run(args, false).map_err(|code| {
                        let asked = exe_link::bundled::Asked::ByHand;
                        if let Some(why) = planned.when_it_fails(&cc, asked) {
                            eprintln!("leanc: {why}");
                        }
                        Stopped::Compiling(code)
                    })?;
                }
                planned.made().map_err(Stopped::Why)
            };
            match planned(&cc, &args, &mut { run }).and_then(run_planned) {
                Ok(()) => 0,
                Err(Stopped::Compiling(code)) => code,
                // (a compiler that isn't there answers nothing, and that's what to say)
                Err(Stopped::Why(why)) => {
                    match slean_base::starts::output(&mut std::process::Command::new(&cc), None) {
                        Err(e) => not_run(&cc, &root, &e),
                        Ok(_) => {
                            eprintln!("leanc: {why}");
                            1
                        }
                    }
                }
            }
        }
    };
    (code & 0xff) as i32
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

    /// spec 035 FR4, DEC-9: with no `CC`, the host's compiler is `clang` when a directory of the
    /// path has one (an executable file), else `cc`; `CC` wins over both, and `LEAN_CC` over all.
    #[test]
    fn a_toolchain_without_its_compiler_prefers_the_hosts_clang() {
        let dir = std::env::temp_dir().join(format!("slean-leanc-path-{}", std::process::id()));
        let (with, without) = (dir.join("with"), dir.join("without"));
        std::fs::create_dir_all(&with).unwrap();
        std::fs::create_dir_all(&without).unwrap();
        // (what isn't a program is one that nobody may run, and on Windows one without its suffix)
        let clang = format!("clang{}", std::env::consts::EXE_SUFFIX);
        std::fs::write(with.join(&clang), "#!/bin/sh\n").unwrap();
        std::fs::write(without.join("clang"), "not a program").unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            let mode = |p: &std::path::Path, m| {
                std::fs::set_permissions(p, std::fs::Permissions::from_mode(m)).unwrap()
            };
            mode(&with.join(&clang), 0o755);
            mode(&without.join("clang"), 0o644);
        }
        let path = |dirs: &[&std::path::Path]| {
            std::env::join_paths(dirs)
                .unwrap()
                .to_string_lossy()
                .into_owned()
        };
        let cc_of = |env: &dyn Fn(&str) -> Option<String>| {
            let Plan::Run { cc, .. } = plan_with(&s(&["-c", "a.c"]), "/t", env, false) else {
                panic!("a run");
            };
            cc
        };
        let p_with = path(&[&without, &with]);
        let p_without = path(&[&without]);
        assert_eq!(
            cc_of(&|v: &str| (v == "PATH").then(|| p_with.clone())),
            "clang"
        );
        assert_eq!(
            cc_of(&|v: &str| (v == "PATH").then(|| p_without.clone())),
            "cc"
        );
        let cc_set = |v: &str| match v {
            "PATH" => Some(p_with.clone()),
            "CC" => Some("gcc-14".to_string()),
            _ => None,
        };
        assert_eq!(cc_of(&cc_set), "gcc-14");
        let lean_cc = |v: &str| match v {
            "PATH" => Some(p_with.clone()),
            "LEAN_CC" => Some("tcc".to_string()),
            _ => None,
        };
        assert_eq!(cc_of(&lean_cc), "tcc");
        assert_eq!(host_cc(&|_: &str| None), "cc");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 015 FR94: the host's compiler is told to compile for every CPU, also where `lake env` has named it by `LEAN_CC`,
    /// unless an argument names a CPU or a machine. The bundled one needs no telling, and one that somebody named by
    /// `LEAN_CC` gets none.
    #[test]
    fn the_hosts_compiler_compiles_for_every_cpu() {
        let told = |lean_cc: Option<&str>, bundled, own: &[&str]| -> Vec<String> {
            let env = |v: &str| match v {
                "CC" => Some("gcc-14".to_string()),
                "LEAN_CC" => lean_cc.map(str::to_string),
                _ => None,
            };
            let arguments = s(&[&["-c", "a.c"], own].concat());
            let Plan::Run { args, .. } = plan_with(&arguments, "/t", &env, bundled) else {
                panic!("a run");
            };
            let at = args.iter().position(|a| a == "-c").unwrap();
            // (Lean's own flags for Windows have `-mno-incremental-linker-compatible`)
            let marches = args[..at].iter().filter(|a| a.starts_with("-march"));
            marches.cloned().collect()
        };
        let every = match std::env::consts::ARCH {
            _ if cfg!(target_os = "macos") => &[][..],
            "x86_64" => &["-march=x86-64"],
            "aarch64" => &["-march=armv8-a"],
            _ => &[],
        };
        assert_eq!(told(None, false, &["-O3", "-mtune=native"]), every);
        assert_eq!(told(Some("gcc-14"), false, &[]), every);
        assert_eq!(told(Some("gcc-14"), true, &[]), every);
        for own in [
            &["-march=native"][..],
            &["-mcpu=neoverse-n1"],
            &["--target=aarch64-linux-gnu"],
            &["-target", "wasm32"],
        ] {
            assert!(told(None, false, own).is_empty(), "{own:?}");
        }
        assert!(told(Some("emcc"), false, &[]).is_empty());
        assert!(told(None, true, &[]).is_empty());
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

    /// spec 003 FR10: a build with AddressSanitizer says so in the C flags that it prints, no other does.
    #[test]
    fn a_build_with_a_sanitizer_says_so() {
        let flags = s(&["-I", "/t/include", "-fPIC"]);
        assert_eq!(printed(&flags, false), "-I /t/include -fPIC\n");
        let said = printed(&flags, true);
        assert_eq!(said, "-I /t/include -fPIC -fsanitize=address\n");
    }

    /// Positive control: the release's `leanc` (`$LEAN_SYSROOT/bin/leanc`) prints the same
    /// usage and flags for the same toolchain directory; on Linux, its linker flags are slean's
    /// own (spec 035 FR10), so only the usage and the C flags are compared there.
    #[test]
    fn prints_what_the_release_prints() {
        let Some(root) = slean_test_env::stock_lean() else {
            return;
        };
        let root = root.to_string_lossy().into_owned();
        let leanc = std::path::Path::new(&root)
            .join("bin")
            .join(if cfg!(windows) { "leanc.exe" } else { "leanc" });
        let none = |_: &str| None;
        for args in [vec![], s(&["--print-cflags"])] {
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
