//! What Lake does to turn a plan's modules into executables (`lean_exe` targets): each module's
//! C file compiled to an object file (`Module.recBuildLeanCToOExport`, `Internal.buildLeanO` in
//! `lake/Lake/Build/Module.lean` and `Common.lean`), and the objects linked
//! (`LeanExe.recBuildExe`, `recComputeModuleLinkInfo`, `buildLeanExeSync`, `mkLeanLinkArgs`),
//! with the same commands, response files, traces and logs.

use super::hash::{Hash, pure_hash_string_array};
use super::trace::{BuildTrace, LogEntry};
use std::path::{Path, PathBuf};

/// The flags of Lean's C compiler wrapper (`Lean.Compiler.FFI`'s `getCFlags'`,
/// `getInternalCFlags`, `getLinkerFlags'` and `getInternalLinkerFlags`): leanc's, which
/// slean-frontend's `cpp::config` returns for Lean's externs too (spec 035 FR10: on Linux, slean's
/// own runtime and libraries in place of stock Lean's).
pub use slean_leanc::{
    LEANC_EXTRA_CC_FLAGS, LEANC_INTERNAL_FLAGS, LEANC_INTERNAL_LINKER_FLAGS,
    LEANC_STATIC_LINKER_FLAGS,
};

/// `flagsStringToArray`, with `ROOT` replaced by the toolchain directory as the internal flags
/// are.
fn flags(s: &str, sysroot: &Path) -> Vec<String> {
    s.split(' ')
        .filter(|f| !f.is_empty())
        .map(|f| f.replace("ROOT", &sysroot.to_string_lossy()))
        .collect()
}

/// `toString` of an `Array String`: `#[a, b]`.
pub fn lean_array_string(items: &[String]) -> String {
    format!("#[{}]", items.join(", "))
}

/// `addPureTrace args caption` for an `Array String`.
pub fn pure_args_trace(caption: &str, args: &[String]) -> BuildTrace {
    BuildTrace::of_hash(
        pure_hash_string_array(args),
        format!("{caption}: {}", lean_array_string(args)),
    )
}

/// `platformTrace`: `System.Platform.target`, which `lean --version` prints.
pub fn platform_trace(target: &str) -> BuildTrace {
    BuildTrace::of_hash(Hash::of_string(target), target)
}

/// The trace of `Module.cFacetConfig`'s job: the C file's artifact and Lean's trace.
pub fn c_trace(module: &str, c: &Path, c_hash: Hash, lean: &BuildTrace) -> BuildTrace {
    BuildTrace::nil(format!("{module}:c"))
        .mix(BuildTrace::of_hash(c_hash, c.display().to_string()))
        .mix(lean.clone())
}

/// The input trace of `Internal.buildLeanO`'s object file.
pub fn co_trace(
    c_trace: BuildTrace,
    lean: &BuildTrace,
    trace_args: &[String],
    target: &str,
) -> BuildTrace {
    BuildTrace::nil("")
        .mix(c_trace)
        .mix(lean.clone())
        .mix(pure_args_trace("traceArgs", trace_args))
        .mix(platform_trace(target))
}

/// The trace of `recComputeModuleLinkInfo`'s job for `root`: the objects (each its artifact
/// trace), the libraries (none) and the root library's `linkArgs`.
pub fn link_info_trace(root: &str, objs: &[(PathBuf, Hash)], link_args: &[String]) -> BuildTrace {
    let objs_trace = objs
        .iter()
        .fold(BuildTrace::nil("Module.moreLinkObjs"), |t, (path, hash)| {
            t.mix(BuildTrace::of_hash(*hash, path.display().to_string()))
        });
    BuildTrace::nil(format!("{root}:linkInfo"))
        .mix(objs_trace)
        .mix(BuildTrace::nil("Module.moreLinkLibs"))
        .mix(pure_args_trace("Module.moreLinkArgs", link_args))
}

/// The input trace of `LeanExe.recBuildExe`'s executable.
pub fn exe_trace(
    link_info: BuildTrace,
    exe_only_link_args: &[String],
    lean: &BuildTrace,
    target: &str,
) -> BuildTrace {
    BuildTrace::nil("")
        .mix(link_info)
        .mix(pure_args_trace(
            "LeanExe.exeOnlyLinkArgs",
            exe_only_link_args,
        ))
        .mix(lean.clone())
        .mix(platform_trace(target))
}

/// The toolchain's C compiler (`LeanInstall.cc` when `bin/clang` exists, which also selects the
/// internal flags).
pub fn cc(sysroot: &Path) -> PathBuf {
    sysroot.join("bin").join("clang")
}

/// `compileO`'s arguments in `Internal.buildLeanO`: `-c -o oFile srcFile`, the include
/// directory, the toolchain's `ccFlags`, then the weak and the traced arguments.
pub fn compile_args(
    sysroot: &Path,
    o: &Path,
    c: &Path,
    weak: &[String],
    traced: &[String],
) -> Vec<String> {
    let mut args = vec![
        "-c".to_string(),
        "-o".into(),
        o.display().to_string(),
        c.display().to_string(),
        "-I".into(),
        sysroot.join("include").display().to_string(),
    ];
    args.extend(flags(LEANC_EXTRA_CC_FLAGS, sysroot));
    args.push("-Wno-unused-command-line-argument".into());
    args.extend(flags(LEANC_INTERNAL_FLAGS, sysroot));
    args.extend(weak.iter().cloned());
    args.extend(traced.iter().cloned());
    args
}

/// `mkLeanLinkArgs objs #[] args (sharedLean := false)`: the objects, `args`, Lean's library
/// directory and the toolchain's static link flags (the internal linker's first).
pub fn link_args(sysroot: &Path, objs: &[PathBuf], args: &[String]) -> Vec<String> {
    let mut out: Vec<String> = objs.iter().map(|o| o.display().to_string()).collect();
    out.extend(args.iter().cloned());
    out.push("-L".into());
    out.push(sysroot.join("lib").join("lean").display().to_string());
    out.extend(flags(LEANC_INTERNAL_LINKER_FLAGS, sysroot));
    out.extend(flags(LEANC_STATIC_LINKER_FLAGS, sysroot));
    out
}

/// `mkArgs`'s response file: each argument quoted, `\` and `"` escaped, one per line.
pub fn rsp_contents(args: &[String]) -> String {
    let mut s = String::new();
    for a in args {
        s.push('"');
        for c in a.chars() {
            if c == '\\' || c == '"' {
                s.push('\\');
            }
            s.push(c);
        }
        s.push_str("\"\n");
    }
    s
}

/// `mkCmdLog` for a command run in the current directory without extra environment.
pub fn cmd_log(cmd: &Path, args: &[String]) -> String {
    let mut s = format!(".> {}", cmd.display());
    for a in args {
        s.push(' ');
        s.push_str(a);
    }
    s
}

/// `proc`: runs `cmd`, logging the command at trace level and its output (`stdout:`/`stderr:`,
/// trimmed) at info level; a nonzero exit adds Lake's error. Returns the log and whether the
/// command succeeded.
pub fn run_proc(cmd: &Path, args: &[String]) -> (Vec<LogEntry>, bool) {
    run_proc_as(cmd, args, &[], false)
}

/// spec 031 FR83: `proc` with environment variables, logged before the command as Lake logs them
/// (`.> LEAN_PATH=… leanir …`).
pub fn run_proc_env(
    cmd: &Path,
    args: &[String],
    env: &[(String, String)],
) -> (Vec<LogEntry>, bool) {
    run_proc_as(cmd, args, env, false)
}

/// `proc (quiet := true)` (spec 031 FR29: `download`, `untar`): as [`run_proc`], the output of a
/// command that succeeds logged at trace level.
pub fn run_proc_quiet(cmd: &Path, args: &[String]) -> (Vec<LogEntry>, bool) {
    run_proc_as(cmd, args, &[], true)
}

fn run_proc_as(
    cmd: &Path,
    args: &[String],
    env: &[(String, String)],
    quiet: bool,
) -> (Vec<LogEntry>, bool) {
    let vars: String = env.iter().map(|(k, v)| format!("{k}={v} ")).collect();
    let mut log = vec![LogEntry {
        level: "trace".into(),
        message: cmd_log(cmd, args).replacen(".> ", &format!(".> {vars}"), 1),
    }];
    // spec 031 FR22: stopped with the build.
    let out = match crate::children::output(
        std::process::Command::new(cmd)
            .args(args)
            .envs(env.iter().map(|(k, v)| (k, v))),
        &[],
    ) {
        Ok(o) => o,
        Err(e) => {
            log.push(LogEntry {
                level: "error".into(),
                message: format!("failed to execute '{}': {e}", cmd.display()),
            });
            return (log, false);
        }
    };
    let level = if quiet && out.status.success() {
        "trace"
    } else {
        "info"
    };
    for (name, bytes) in [("stdout", &out.stdout), ("stderr", &out.stderr)] {
        let text = String::from_utf8_lossy(bytes);
        let text = text.trim_matches(|c: char| c.is_ascii_whitespace());
        if !bytes.is_empty() {
            log.push(LogEntry {
                level: level.into(),
                message: format!("{name}:\n{text}"),
            });
        }
    }
    if out.status.success() {
        return (log, true);
    }
    let code = out.status.code().map_or(1, |c| c as u32);
    log.push(LogEntry {
        level: "error".into(),
        message: format!(
            "external command '{}' exited with code {code}",
            cmd.display()
        ),
    });
    (log, false)
}

/// `Name.toStringWithSep "-" (escape := false)`: an executable's default file name.
pub fn default_exe_name(components: &[String]) -> String {
    components.join("-")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn h(s: &str) -> Hash {
        Hash::from_hex(s).unwrap()
    }

    fn strings(v: &[&str]) -> Vec<String> {
        v.iter().map(|s| s.to_string()).collect()
    }

    /// spec 031 FR17: the object file and executable traces hash as Lake's do. The values are
    /// those Lake v4.36.0 wrote building Batteries' `runLinter` (its `.trace` files).
    #[test]
    fn executable_traces_hash_as_lakes() {
        let lean = BuildTrace::of_hash(
            h("bd5dd4b1191d6a49"),
            "Lean 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9",
        );
        let target = "x86_64-unknown-linux-gnu";
        assert_eq!(platform_trace(target).hash, h("53a0e8937c307c28"));
        let args = strings(&["-O3", "-DNDEBUG", "-DLEAN_EXPORTING"]);
        assert_eq!(
            pure_args_trace("traceArgs", &args).caption,
            "traceArgs: #[-O3, -DNDEBUG, -DLEAN_EXPORTING]"
        );
        assert_eq!(pure_hash_string_array(&args), h("c1efb66122fb2b9a"));
        let c = PathBuf::from("/w/.lake/build/ir/runLinter.c");
        let t = co_trace(
            c_trace("runLinter", &c, h("57c4cfba0c418e3b"), &lean),
            &lean,
            &args,
            target,
        );
        assert_eq!(t.hash, h("8988d29f476d19c0"));
        assert_eq!(
            t.inputs_json().to_string(),
            "[[\"runLinter:c\",[[\"/w/.lake/build/ir/runLinter.c\",\"57c4cfba0c418e3b\"],[\"Lean 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9\",\"bd5dd4b1191d6a49\"]]],[\"Lean 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9\",\"bd5dd4b1191d6a49\"],[\"traceArgs: #[-O3, -DNDEBUG, -DLEAN_EXPORTING]\",\"c1efb66122fb2b9a\"],[\"x86_64-unknown-linux-gnu\",\"53a0e8937c307c28\"]]"
        );
        let objs: Vec<(PathBuf, Hash)> = [
            "0701a3c67e2e7581",
            "00aee0090b9a20f2",
            "6f08fdea853be3e3",
            "35a8ddb193108add",
            "fd5cf06fb3c01f9e",
            "feb2a5fa84a31853",
            "c7be798be4f211df",
            "5f2b7fd063f8a905",
            "212bddc873b87273",
            "193c410abab3f637",
            "1e70fd78db3176d4",
            "67cdd1ee45325fea",
            "88ac9b23a6af3c2d",
            "69970913a298a22a",
            "ee949fe357b7b239",
            "9a702680787cb476",
            "67b6d33bcb0d8ccb",
            "b46556ef5466ed70",
            "6d7a2d078f64dfcd",
            "b742dfdf3b930809",
            "59b93075f1ebd43d",
            "b87914c9f59179eb",
            "86e221797898e3de",
        ]
        .iter()
        .enumerate()
        .map(|(i, x)| (PathBuf::from(format!("/o{i}")), h(x)))
        .collect();
        let info = link_info_trace("runLinter", &objs, &[]);
        let t = exe_trace(info, &strings(&["-rdynamic"]), &lean, target);
        assert_eq!(t.hash, h("46581c20ae156fe6"));
    }

    /// spec 031 FR17: the commands and the response file are Lake's.
    #[test]
    fn executable_commands_are_lakes() {
        let tc = PathBuf::from("/tc");
        let args = compile_args(
            &tc,
            Path::new("/w/M.c.o.export"),
            Path::new("/w/M.c"),
            &[],
            &strings(&["-O3", "-DNDEBUG", "-DLEAN_EXPORTING"]),
        );
        // The platform's own flags: Lean's macOS build passes no -fPIC (PIC is the default there).
        assert_eq!(
            cmd_log(&cc(&tc), &args),
            format!(
                ".> /tc/bin/clang -c -o /w/M.c.o.export /w/M.c -I /tc/include {LEANC_EXTRA_CC_FLAGS} -Wno-unused-command-line-argument --sysroot /tc -nostdinc -isystem /tc/include/clang -O3 -DNDEBUG -DLEAN_EXPORTING"
            )
        );
        let link = link_args(&tc, &[PathBuf::from("/w/a.o")], &strings(&["-rdynamic"]));
        assert_eq!(
            &link[..5],
            &strings(&["/w/a.o", "-rdynamic", "-L", "/tc/lib/lean", "--sysroot"])
        );
        // The static flags come last: `-pthread` on Linux, `-Wl,-dead_strip` on macOS.
        assert_eq!(
            link.last().map(String::as_str),
            LEANC_STATIC_LINKER_FLAGS.split_whitespace().last()
        );
        assert_eq!(
            rsp_contents(&strings(&["a b", "c\"d\\"])),
            "\"a b\"\n\"c\\\"d\\\\\"\n"
        );
    }
}
