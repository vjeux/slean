//! `cargo xtask link-check [--run-tests]`: the all-Rust finish line (the coordinator's 8am goal,
//! Dec 9). slean is linked without Lean's compiled implementation (libLean.a and
//! libLeanOriginals.a: every module outside Init and Std), and the symbols left unresolved are
//! listed by owner: what the Rust port still needs from Lean's compiled code. With --run-tests the
//! unresolved symbols get stubs (a function prints its name and aborts, a module initializer
//! returns an `IO` success, a datum is a zeroed word), the all-Rust binary is linked with them, and
//! Lean's tests run on it in plain mode: the tests that pass, and the stubs the failing ones hit,
//! by owner. Code nothing in Rust calls (elaborators only an initializer registers) leaves no
//! unresolved symbol; the tests find it.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

pub const USAGE: &str = "  link-check [--run-tests] [--jobs N] [--profile P]
      Links slean (the profile its toolchain was built with, or --profile) without Lean's compiled implementation (libLean.a, libLeanOriginals.a: every
      module outside Init and Std) and lists the unresolved symbols by owner and module: what the
      Rust port still needs from Lean's compiled code. Needs a `cargo xtask slean` build; captures
      slean-cli's link command (`cargo rustc ... -- --print=link-args`) and relinks it with every
      undefined symbol reported. --run-tests links the all-Rust binary with stubs for them (a
      function prints `slean stub: <symbol>` and aborts, a module initializer returns an IO
      success, a datum is a zeroed word) and runs Lean's tests on it in plain mode: how many
      pass, and the stubs the failing ones hit most, by owner.
";

/// The quoted arguments of a printed link command (`KEY="v" "cc" "-m64" ...`): the environment
/// assignments and the arguments.
pub fn parse_command(text: &str) -> (Vec<(String, String)>, Vec<String>) {
    let mut env = vec![];
    let mut args = vec![];
    let mut chars = text.chars().peekable();
    let mut key = String::new();
    while let Some(c) = chars.next() {
        match c {
            '"' => {
                let mut v = String::new();
                while let Some(c) = chars.next() {
                    match c {
                        '\\' => {
                            if let Some(n) = chars.next() {
                                v.push(n);
                            }
                        }
                        '"' => break,
                        _ => v.push(c),
                    }
                }
                if let Some(k) = key.strip_suffix('=') {
                    env.push((k.to_string(), v));
                } else {
                    args.push(v);
                }
                key.clear();
            }
            c if c.is_whitespace() => key.clear(),
            _ => key.push(c),
        }
    }
    (env, args)
}

/// The undefined symbols of an lld error output (`rust-lld: error: undefined symbol: X`).
pub fn undefined_symbols(stderr: &str) -> BTreeSet<String> {
    stderr
        .lines()
        .filter_map(|l| {
            l.split_once("undefined symbol: ")
                .map(|(_, s)| s.trim().to_string())
        })
        .collect()
}

/// The module and nm type of each symbol the objects of `rsp` files define (`obj/Lean/Elab/Term.o`
/// → `Lean.Elab.Term`; `orig/Lean.Elab.Term.o` → `Lean.Elab.Term`).
fn symbol_index(rsps: &[PathBuf]) -> Result<BTreeMap<String, (String, char)>, String> {
    let mut objs: Vec<String> = vec![];
    for r in rsps {
        let text = std::fs::read_to_string(r).map_err(|e| format!("{}: {e}", r.display()))?;
        objs.extend(text.lines().map(|l| l.trim().trim_matches('"').to_string()));
    }
    let module_of = |o: &str| -> String {
        if let Some(i) = o.find("/obj/") {
            o[i + 5..].trim_end_matches(".o").replace('/', ".")
        } else {
            Path::new(o)
                .file_stem()
                .map(|s| s.to_string_lossy().to_string())
                .unwrap_or_default()
        }
    };
    let mut out = BTreeMap::new();
    for chunk in objs.chunks(200) {
        let o = Command::new("nm")
            .args(["-A", "--defined-only", "-g"])
            .args(chunk)
            .output()
            .map_err(|e| format!("nm: {e}"))?;
        for l in String::from_utf8_lossy(&o.stdout).lines() {
            // `path.o:0000000000000000 T symbol` (nm -A: no space after the colon)
            let Some((path, rest)) = l.split_once(':') else {
                continue;
            };
            let mut w = rest.split_whitespace();
            if let (Some(_), Some(t), Some(sym)) = (w.next(), w.next(), w.next()) {
                out.insert(
                    sym.to_string(),
                    (module_of(path), t.chars().next().unwrap_or('T')),
                );
            }
        }
    }
    Ok(out)
}

/// slean-cli's link command without Lean's compiled implementation.
struct NoImplLink {
    linker: String,
    args: Vec<String>,
    env: Vec<(String, String)>,
}

impl NoImplLink {
    /// The command `cargo xtask slean` links slean with (`cargo rustc --print=link-args`, keeping
    /// the codegen units' objects rustc deletes after its own link), minus libLean.a and
    /// libLeanOriginals.a.
    fn capture(root: &Path, profile: &str) -> Result<NoImplLink, String> {
        let link_args = root.join("target/slean/link-args.txt");
        if !link_args.exists() {
            return Err(
                "link-check needs a `cargo xtask slean` build (target/slean/link-args.txt)".into(),
            );
        }
        let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
        let o = Command::new(&cargo)
            .current_dir(root)
            .args([
                "rustc",
                "--profile",
                profile,
                "-p",
                "slean-cli",
                "--bin",
                "slean",
                "--features",
                "slean-runtime",
                "--",
                "--print=link-args",
                "-C",
                "save-temps",
            ])
            .env("SLEAN_LINK_ARGS", &link_args)
            .output()
            .map_err(|e| format!("cargo rustc: {e}"))?;
        let printed = String::from_utf8_lossy(&o.stdout).to_string();
        let line = printed
            .lines()
            .find(|l| l.contains("\"-m64\"") || l.contains("\"cc\""))
            .ok_or("cargo rustc printed no link command")?;
        let (env, args) = parse_command(line);
        let (linker, rest) = args.split_first().ok_or("an empty link command")?;
        let args = rest
            .iter()
            // Lean's compiled implementation goes; Init and Std stay.
            .filter(|a| !a.ends_with("/libLean.a") && !a.ends_with("/libLeanOriginals.a"))
            .cloned()
            .collect();
        Ok(NoImplLink {
            linker: linker.clone(),
            args,
            env,
        })
    }

    /// Links to `out` with `extra` arguments at the end: success, and the linker's errors.
    fn link(&self, out: &Path, extra: &[String]) -> Result<(bool, String), String> {
        let mut args = self.args.clone();
        if let Some(i) = args.iter().position(|a| a == "-o")
            && i + 1 < args.len()
        {
            args[i + 1] = out.to_string_lossy().to_string();
        }
        args.extend(extra.iter().cloned());
        let link = Command::new(&self.linker)
            .args(&args)
            .envs(self.env.iter().map(|(k, v)| (k.as_str(), v.as_str())))
            .output()
            .map_err(|e| format!("{}: {e}", self.linker))?;
        Ok((
            link.status.success(),
            String::from_utf8_lossy(&link.stderr).to_string(),
        ))
    }
}

/// The originals a test's output names as missing: `the original of X (slean_lean_X) is not
/// linked` (a forwarder) and `slean: slean_lean_X is not linked` (a module initializer the
/// root module runs, Dec 10), each as `slean_lean_X`.
fn missing_originals(detail: &str) -> Vec<String> {
    let mut out = vec![];
    for (i, _) in detail.match_indices(" is not linked") {
        let line = &detail[detail[..i].rfind('\n').map_or(0, |p| p + 1)..i];
        let sym: String = if let Some(open) = line.rfind("(slean_lean_") {
            line[open + 1..].chars().take_while(|c| *c != ')').collect()
        } else if let Some(p) = line.rfind("slean_lean_") {
            line[p..]
                .chars()
                .take_while(|c| !c.is_whitespace())
                .collect()
        } else {
            continue;
        };
        out.push(sym);
    }
    out
}

/// Whether a symbol is a module initializer (`initialize_<M>`, `runtime_initialize_<M>`,
/// `meta_initialize_<M>`): its stub returns an `IO` success so the binary starts.
fn is_initializer(s: &str) -> bool {
    s.starts_with("initialize_")
        || s.starts_with("runtime_initialize_")
        || s.starts_with("meta_initialize_")
}

/// A no_std Rust staticlib defining every symbol of `syms` (name, nm type): a function stub
/// writes `slean stub: <name>` and aborts; an initializer returns a static `IO` success (a
/// persistent `EStateM.Result.ok () ()` object); a datum is a zeroed word.
pub fn stubs_source(syms: &[(String, char)]) -> String {
    let mut s = String::from(
        "#![no_std]\n#![allow(non_upper_case_globals, non_snake_case, static_mut_refs)]\n\
         unsafe extern \"C\" {\n    fn write(fd: i32, buf: *const u8, n: usize) -> isize;\n    fn abort() -> !;\n}\n\
         #[panic_handler]\nfn panic(_: &core::panic::PanicInfo) -> ! {\n    unsafe { abort() }\n}\n\
         fn hit(msg: &[u8]) -> ! {\n    unsafe {\n        write(2, msg.as_ptr(), msg.len());\n        abort()\n    }\n}\n\
         /// A persistent (m_rc 0) constructor object, tag 0, two fields `lean_box(0)`: `IO` success.\n\
         #[repr(C, align(8))]\npub struct IoOk([u64; 3]);\n\
         pub static SLEAN_STUB_IO_OK: IoOk = IoOk([0x0002_0018_0000_0000, 1, 1]);\n",
    );
    for (name, t) in syms {
        if is_initializer(name) {
            let _ = writeln!(
                s,
                "#[unsafe(no_mangle)]\npub extern \"C\" fn {name}() -> *const IoOk {{\n    &SLEAN_STUB_IO_OK\n}}"
            );
        } else if matches!(t, 'T' | 't' | 'W' | 'w') {
            let _ = writeln!(
                s,
                "#[unsafe(no_mangle)]\npub extern \"C\" fn {name}() -> ! {{\n    hit(b\"slean stub: {name}\\n\")\n}}"
            );
        } else {
            let _ = writeln!(s, "#[unsafe(no_mangle)]\npub static mut {name}: usize = 0;");
        }
    }
    s
}

/// The stubs' staticlib for `syms` (log mode: a stub records its symbol once per process in the
/// file `SLEAN_STUB_LOG` names, or on stderr, and returns), linked in their place into a copy of
/// the toolchain: the all-Rust binary.
fn build_stubbed(
    root: &Path,
    tmp: &Path,
    link: &NoImplLink,
    syms: &[(String, char)],
    log: bool,
) -> Result<PathBuf, String> {
    let tag = if log { "log" } else { "abort" };
    let src = tmp.join(format!("stubs-{tag}.rs"));
    let text = if log {
        stubs_log_source(syms)
    } else {
        stubs_source(syms)
    };
    std::fs::write(&src, text).map_err(|e| e.to_string())?;
    // One object file, not a staticlib: linked whole (the originals' stubs are found by dlsym, so
    // nothing references them), without the staticlib's core and compiler_builtins objects.
    let stubs = tmp.join(format!("slean_stubs_{tag}.o"));
    let st = Command::new("rustc")
        .args([
            "--edition",
            "2024",
            "--crate-type",
            "lib",
            "--emit",
            "obj",
            "-C",
            "panic=abort",
            "-O",
        ])
        .arg(&src)
        .arg("-o")
        .arg(&stubs)
        .status()
        .map_err(|e| format!("rustc: {e}"))?;
    if !st.success() {
        return Err("link-check: compiling the stubs failed".into());
    }
    // Only the stubs stay global: the staticlib's panic handler and the rest of its core would
    // clash with std's in the binary (`rust_begin_unwind`).
    let keep = tmp.join(format!("keep-{tag}.txt"));
    std::fs::write(
        &keep,
        syms.iter()
            .map(|(s, _)| format!("{s}\n"))
            .collect::<String>(),
    )
    .map_err(|e| e.to_string())?;
    let st = Command::new("objcopy")
        .arg(format!("--keep-global-symbols={}", keep.display()))
        .arg(&stubs)
        .status()
        .map_err(|e| format!("objcopy: {e}"))?;
    if !st.success() {
        return Err("link-check: localizing the stubs' other symbols failed".into());
    }
    let toolchain = tmp.join(format!("toolchain-{tag}"));
    let _ = std::fs::remove_dir_all(&toolchain);
    let st = Command::new("cp")
        .arg("-r")
        .arg(root.join("target/slean-toolchain"))
        .arg(&toolchain)
        .status()
        .map_err(|e| e.to_string())?;
    if !st.success() {
        return Err("link-check: copying target/slean-toolchain failed".into());
    }
    let bin = toolchain.join("bin/lean");
    let _ = std::fs::remove_file(&bin);
    let (ok, err) = link.link(&bin, &[stubs.to_string_lossy().to_string()])?;
    if !ok {
        return Err(format!(
            "link-check: the all-Rust link with stubs failed:\n{}",
            err.lines().take(20).collect::<Vec<_>>().join("\n")
        ));
    }
    Ok(bin)
}

/// The log-mode stubs: a function stub records its symbol once per process (appended to the
/// file `SLEAN_STUB_LOG` names, else written to stderr) and returns a static `IO` success
/// object, which reads as `IO` ok `()` (or `false`, `0`) and as a constructor elsewhere; a datum
/// stub is `lean_box(0)`.
pub fn stubs_log_source(syms: &[(String, char)]) -> String {
    let mut s = String::from(
        "#![no_std]\n#![allow(non_upper_case_globals, non_snake_case, static_mut_refs)]\n\
         use core::sync::atomic::{AtomicBool, Ordering};\n\
         unsafe extern \"C\" {\n    fn write(fd: i32, buf: *const u8, n: usize) -> isize;\n    fn open(path: *const u8, flags: i32, mode: u32) -> i32;\n    fn close(fd: i32) -> i32;\n    fn getenv(name: *const u8) -> *const u8;\n    fn abort() -> !;\n}\n\
         #[panic_handler]\nfn panic(_: &core::panic::PanicInfo) -> ! {\n    unsafe { abort() }\n}\n\
         fn log(seen: &AtomicBool, line: &[u8]) {\n    if seen.swap(true, Ordering::Relaxed) {\n        return;\n    }\n    unsafe {\n        let p = getenv(b\"SLEAN_STUB_LOG\\0\".as_ptr());\n        if p.is_null() {\n            write(2, line.as_ptr(), line.len());\n            return;\n        }\n        // O_WRONLY | O_CREAT | O_APPEND\n        let fd = open(p, 0o2101, 0o644);\n        if fd >= 0 {\n            write(fd, line.as_ptr(), line.len());\n            close(fd);\n        }\n    }\n}\n\
         #[repr(C, align(8))]\npub struct IoOk([u64; 3]);\n\
         pub static SLEAN_STUB_IO_OK: IoOk = IoOk([0x0002_0018_0000_0000, 1, 1]);\n",
    );
    for (i, (name, t)) in syms.iter().enumerate() {
        if matches!(t, 'T' | 't' | 'W' | 'w') || is_initializer(name) {
            let _ = writeln!(
                s,
                "static S{i}: AtomicBool = AtomicBool::new(false);\n#[unsafe(no_mangle)]\npub extern \"C\" fn {name}() -> *const IoOk {{\n    log(&S{i}, b\"{name}\\n\");\n    &SLEAN_STUB_IO_OK\n}}"
            );
        } else {
            let _ = writeln!(s, "#[unsafe(no_mangle)]\npub static mut {name}: usize = 1;");
        }
    }
    s
}

/// `--discover`: the all-Rust binary with log-mode stubs for the unresolved symbols and every
/// original (`slean_lean_*`, which forwarders resolve with dlsym), run on a sample of Lean's
/// elaboration tests (each test's stubs logged to its own file): the originals and unresolved
/// symbols actually reached, ranked by the tests reaching them, per owner.
fn discover_run(
    root: &Path,
    tmp: &Path,
    link: &NoImplLink,
    undefined: &BTreeSet<String>,
    index: &BTreeMap<String, (String, char)>,
    sample: usize,
    stubs: bool,
    owner_of: &dyn Fn(&str) -> String,
) -> Result<(), String> {
    // Without --stubs: the toolchain's own binary (Lean's implementation linked), each original
    // it looks up logged (SLEAN_LOG_ORIGINALS): a run that works end to end shows every
    // original it reaches. With --stubs: the all-Rust binary, log-mode stubs in their place.
    let (bin, log_var) = if stubs {
        (
            build_stubbed_all(root, tmp, link, undefined, index)?,
            "SLEAN_STUB_LOG",
        )
    } else {
        (
            root.join("target/slean-toolchain/bin/lean"),
            "SLEAN_LOG_ORIGINALS",
        )
    };
    discover_tests(&bin, log_var, tmp, undefined, index, sample, owner_of)
}

/// The all-Rust binary with log-mode stubs for the unresolved symbols and every original.
fn build_stubbed_all(
    root: &Path,
    tmp: &Path,
    link: &NoImplLink,
    undefined: &BTreeSet<String>,
    index: &BTreeMap<String, (String, char)>,
) -> Result<PathBuf, String> {
    let mut syms: BTreeMap<String, char> = undefined
        .iter()
        .map(|s| (s.clone(), index.get(s).map_or('T', |(_, t)| *t)))
        .collect();
    for (s, (_, t)) in index {
        if s.starts_with("slean_lean_") {
            syms.entry(s.clone()).or_insert(*t);
        }
    }
    let syms: Vec<(String, char)> = syms.into_iter().collect();
    build_stubbed(root, tmp, link, &syms, true)
}

/// Runs `sample` of Lean's elaboration tests one by one with `bin`, each logging the symbols it
/// reaches to its own file (`log_var`), and ranks them by the tests reaching them, per owner.
fn discover_tests(
    bin: &Path,
    log_var: &str,
    tmp: &Path,
    undefined: &BTreeSet<String>,
    index: &BTreeMap<String, (String, char)>,
    sample: usize,
    owner_of: &dyn Fn(&str) -> String,
) -> Result<(), String> {
    // The sample: every k-th elaboration test, in a copy (tests may write files).
    let shared = crate::oracle::work_dir(None).join("src/lean4/tests");
    let tests = tmp.join("tests");
    let _ = std::fs::remove_dir_all(&tests);
    std::fs::create_dir_all(&tests).map_err(|e| e.to_string())?;
    let st = Command::new("cp")
        .arg("-r")
        .arg(shared.join("elab"))
        .arg(tests.join("elab"))
        .status()
        .map_err(|e| e.to_string())?;
    if !st.success() {
        return Err(format!("copying {} failed", shared.join("elab").display()));
    }
    let mut files: Vec<String> = std::fs::read_dir(tests.join("elab"))
        .map_err(|e| e.to_string())?
        .flatten()
        .map(|e| e.file_name().to_string_lossy().to_string())
        .filter(|n| n.ends_with(".lean"))
        .collect();
    files.sort();
    let step = (files.len() / sample.max(1)).max(1);
    let picked: Vec<String> = files.iter().step_by(step).take(sample).cloned().collect();
    let logs = tmp.join("stub-logs");
    let _ = std::fs::remove_dir_all(&logs);
    std::fs::create_dir_all(&logs).map_err(|e| e.to_string())?;
    let next = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|sc| {
        for _ in 0..16 {
            sc.spawn(|| {
                loop {
                    let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(f) = picked.get(i) else { break };
                    let _ = Command::new("timeout")
                        .arg("60")
                        .arg(&bin)
                        .args([
                            "--root=..",
                            "-DprintMessageEndPos=true",
                            "-Dlinter.all=false",
                            "-DElab.inServer=true",
                            "-Dcompiler.postponeCompile=false",
                        ])
                        .arg(f)
                        .current_dir(tests.join("elab"))
                        .env(log_var, logs.join(format!("{f}.log")))
                        .stdout(std::process::Stdio::null())
                        .stderr(std::process::Stdio::null())
                        .status();
                }
            });
        }
    });
    // symbol -> tests reaching it
    let mut hits: BTreeMap<String, usize> = BTreeMap::new();
    let mut with_log = 0;
    for f in &picked {
        let Ok(text) = std::fs::read_to_string(logs.join(format!("{f}.log"))) else {
            continue;
        };
        with_log += 1;
        // Originals (`slean_lean_*`) and, with stubs, the unresolved symbols; not the other
        // run-time lookups.
        let seen: BTreeSet<&str> = text
            .lines()
            .filter(|l| l.starts_with("slean_lean_") || undefined.contains(*l))
            .collect();
        for s in seen {
            *hits.entry(s.to_string()).or_default() += 1;
        }
    }
    let name_of = |s: &str| s.strip_prefix("slean_lean_").unwrap_or(s).to_string();
    println!(
        "\ndiscovery ({}): {} of Lean's {} elaboration tests run one by one, {with_log} with a log; {} distinct originals or unresolved symbols reached (besides the {} unresolved symbols link-check lists)\n",
        bin.display(),
        picked.len(),
        files.len(),
        hits.len(),
        undefined.len(),
    );
    let mut by_owner: BTreeMap<String, Vec<(&String, &usize)>> = BTreeMap::new();
    for (s, n) in &hits {
        by_owner.entry(owner_of(s)).or_default().push((s, n));
    }
    println!("| owner | symbols reached | most reached (tests) |\n|---|--:|---|");
    let mut rows: Vec<(String, Vec<(&String, &usize)>)> = by_owner.into_iter().collect();
    rows.sort_by_key(|(_, v)| std::cmp::Reverse(v.iter().map(|(_, n)| **n).max().unwrap_or(0)));
    for (owner, mut v) in rows {
        v.sort_by_key(|(_, n)| std::cmp::Reverse(**n));
        println!(
            "| {owner} | {} | {} |",
            v.len(),
            v.iter()
                .take(5)
                .map(|(s, n)| format!("{} ({n})", name_of(s)))
                .collect::<Vec<_>>()
                .join(", ")
        );
    }
    let mut top: Vec<(&String, &usize)> = hits.iter().collect();
    top.sort_by_key(|(_, n)| std::cmp::Reverse(**n));
    println!("\ntop 40 (symbol, tests reaching it, owner, module):");
    for (s, n) in top.iter().take(40) {
        println!(
            "  {} {n} {} {}",
            name_of(s),
            owner_of(s),
            index.get(*s).map_or("?", |(m, _)| m.as_str())
        );
    }
    std::fs::write(
        tmp.join("discovery.tsv"),
        top.iter()
            .map(|(s, n)| format!("{}\t{n}\t{}\n", name_of(s), owner_of(s)))
            .collect::<String>(),
    )
    .map_err(|e| e.to_string())?;
    println!("\nall: {}", tmp.join("discovery.tsv").display());
    Ok(())
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let run_tests = args.iter().any(|a| a == "--run-tests");
    let discover = args.iter().any(|a| a == "--discover");
    let sample: usize = args
        .iter()
        .position(|a| a == "--sample")
        .and_then(|i| args.get(i + 1))
        .and_then(|n| n.parse().ok())
        .unwrap_or(200);
    let jobs = args
        .iter()
        .position(|a| a == "--jobs")
        .and_then(|i| args.get(i + 1))
        .cloned()
        .unwrap_or_else(|| "16".into());
    let root = crate::util::repo_root();
    let lib = root.join("target/slean/lib");
    // The profile of the toolchain `cargo xtask slean` built (`gate` by default: its links take
    // seconds), or --profile; the captured link reuses its artifacts.
    let profile = args
        .iter()
        .position(|a| a == "--profile")
        .and_then(|i| args.get(i + 1))
        .cloned()
        .or_else(|| {
            std::fs::read_to_string(root.join("target/slean-toolchain/slean-profile.txt"))
                .ok()
                .map(|s| s.trim().to_string())
        })
        .filter(|p| !p.is_empty())
        .unwrap_or_else(|| "release".into());
    let link = NoImplLink::capture(&root, &profile)?;
    let tmp = std::env::temp_dir().join(format!("slean-link-check-{}", std::process::id()));
    std::fs::create_dir_all(&tmp).map_err(|e| e.to_string())?;
    let (ok, stderr) = link.link(&tmp.join("slean"), &["-Wl,--error-limit=0".into()])?;
    let undefined = undefined_symbols(&stderr);
    if !ok && undefined.is_empty() {
        return Err(format!(
            "link-check: the link failed without an undefined symbol:\n{}",
            stderr.lines().take(30).collect::<Vec<_>>().join("\n")
        ));
    }
    let head = Command::new("git")
        .args(["rev-parse", "--short=8", "HEAD"])
        .current_dir(&root)
        .output()
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_default();
    if ok && undefined.is_empty() {
        println!("link-check at {head}: slean links without Lean's compiled implementation");
        return Ok(());
    }
    let index = symbol_index(&[lib.join("libLean.rsp"), lib.join("libLeanOriginals.rsp")])?;
    let owner_of = |s: &str| {
        index
            .get(s)
            .map(|(m, _)| crate::porting::owner(m).to_string())
            .unwrap_or_else(|| "(not Lean's)".into())
    };
    // owner -> module -> symbols
    let mut by_owner: BTreeMap<String, BTreeMap<String, usize>> = BTreeMap::new();
    for s in &undefined {
        let module = index
            .get(s)
            .map_or("(not Lean's)".to_string(), |(m, _)| m.clone());
        *by_owner
            .entry(owner_of(s))
            .or_default()
            .entry(module)
            .or_default() += 1;
    }
    println!(
        "link-check at {head}: {} unresolved symbols without Lean's compiled implementation\n\n| owner | symbols | modules | most |\n|---|--:|--:|---|",
        undefined.len()
    );
    let mut rows: Vec<(&String, &BTreeMap<String, usize>)> = by_owner.iter().collect();
    rows.sort_by_key(|(_, m)| std::cmp::Reverse(m.values().sum::<usize>()));
    for (owner, mods) in rows {
        let mut top: Vec<(&String, &usize)> = mods.iter().collect();
        top.sort_by_key(|(_, n)| std::cmp::Reverse(**n));
        println!(
            "| {owner} | {} | {} | {} |",
            mods.values().sum::<usize>(),
            mods.len(),
            top.iter()
                .take(3)
                .map(|(m, n)| format!("{m} {n}"))
                .collect::<Vec<_>>()
                .join(", ")
        );
    }
    if discover {
        let stubs = args.iter().any(|a| a == "--stubs");
        return discover_run(
            &root, &tmp, &link, &undefined, &index, sample, stubs, &owner_of,
        );
    }
    if !run_tests {
        return Ok(());
    }
    // The all-Rust binary: the stubs' staticlib linked in their place.
    let syms: Vec<(String, char)> = undefined
        .iter()
        .map(|s| (s.clone(), index.get(s).map_or('T', |(_, t)| *t)))
        .collect();
    let bin = build_stubbed(&root, &tmp, &link, &syms, false)?;
    let report = tmp.join("lean-tests.json");
    // Its own oracle work directory: Lean's tests run in place in the corpus's run tree, so a
    // second lean-tests run in the shared one deletes and overwrites the files of a run in
    // progress (Dec 9: the nightly's memcheck pass got 124 errors and the all-Rust binary's
    // output from the first --run-tests). The sources, toolchains, tools and reference cache are
    // shared read-mostly through symlinks.
    let work = crate::oracle::isolated_work("slean-oracle-allrust")?;
    let _ = Command::new(std::env::current_exe().map_err(|e| e.to_string())?)
        .current_dir(&root)
        .env("SLEAN_ORACLE_DIR", &work)
        .env("SLEAN_IMAGE_DIR", work.join("images"))
        .args(["oracle", "lean-tests", "--slean"])
        .arg(&bin)
        .args(["-j", &jobs, "--no-latest", "--json"])
        .arg(&report)
        .output()
        .map_err(|e| format!("oracle lean-tests: {e}"))?;
    let text =
        std::fs::read_to_string(&report).map_err(|e| format!("{}: {e}", report.display()))?;
    let json: serde_json::Value = serde_json::from_str(&text).map_err(|e| e.to_string())?;
    let results = json["results"].as_array().cloned().unwrap_or_default();
    let pass = results.iter().filter(|r| r["status"] == "pass").count();
    // The stubs each failing test hit (`slean stub: <symbol>` in its output).
    let mut hits: BTreeMap<String, usize> = BTreeMap::new();
    let mut crashed = 0;
    for r in results.iter().filter(|r| r["status"] != "pass") {
        let detail = r["detail"].as_str().unwrap_or("");
        let mut seen = BTreeSet::new();
        for (i, _) in detail.match_indices("slean stub: ") {
            let sym: String = detail[i + 12..]
                .chars()
                .take_while(|c| !c.is_whitespace())
                .collect();
            seen.insert(sym);
        }
        // A forwarder resolves its original at run time (dlsym) and names it when it is missing.
        for sym in missing_originals(detail) {
            seen.insert(sym);
        }
        if seen.is_empty() {
            crashed += 1;
        }
        // A name the report's output cut short (`l_Lean_init…`) names nothing.
        for s in seen.into_iter().filter(|s| !s.contains('…')) {
            *hits.entry(s).or_default() += 1;
        }
    }
    println!(
        "\nall-Rust binary (stubs for the {} symbols), Lean's tests in plain mode: {pass} of {} pass; {} fail on a stub or a missing original, {crashed} otherwise (a datum stub, a crash or a different output)\n\n| owner | tests failing on its stubs or originals | symbols hit | most hit |\n|---|--:|--:|---|",
        undefined.len(),
        results.len(),
        results.len() - pass - crashed
    );
    let mut by: BTreeMap<String, Vec<(&String, &usize)>> = BTreeMap::new();
    for (s, n) in &hits {
        by.entry(owner_of(s)).or_default().push((s, n));
    }
    let mut rows: Vec<(String, Vec<(&String, &usize)>)> = by.into_iter().collect();
    rows.sort_by_key(|(_, v)| std::cmp::Reverse(v.iter().map(|(_, n)| **n).sum::<usize>()));
    for (owner, mut v) in rows {
        v.sort_by_key(|(_, n)| std::cmp::Reverse(**n));
        println!(
            "| {owner} | {} | {} | {} |",
            v.iter().map(|(_, n)| **n).sum::<usize>(),
            v.len(),
            v.iter()
                .take(3)
                .map(|(s, n)| format!("{s} ({n})"))
                .collect::<Vec<_>>()
                .join(", ")
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR27: the link command is parsed from rustc's printed form, lld's undefined
    /// spec 040 FR27: both forms of a missing original in a test's output are counted.
    #[test]
    fn missing_originals_are_read_in_both_forms() {
        let d = "+slean: slean_lean_runtime_initialize_Lean_Data_PrefixTree is not linked\nslean: the original of l_x (slean_lean_l_x) is not linked\n";
        assert_eq!(
            missing_originals(d),
            vec![
                "slean_lean_runtime_initialize_Lean_Data_PrefixTree".to_string(),
                "slean_lean_l_x".to_string()
            ]
        );
    }

    /// symbols are read from its errors, and the stubs give each kind of symbol its definition.
    #[test]
    fn link_commands_and_undefined_symbols_are_read() {
        let (env, args) = parse_command(
            r#"LC_ALL="C" PATH="/a:/b" "cc" "-m64" "/x/libLean.a" "-o" "/out" "a\"b""#,
        );
        assert_eq!(
            env,
            vec![
                ("LC_ALL".into(), "C".into()),
                ("PATH".into(), "/a:/b".into())
            ]
        );
        assert_eq!(
            args,
            vec!["cc", "-m64", "/x/libLean.a", "-o", "/out", "a\"b"]
        );
        let u = undefined_symbols(
            "rust-lld: error: undefined symbol: l_Lean_foo\n>>> referenced by x.o\n          rust-lld: error: undefined symbol: slean_lean_l_bar\n",
        );
        assert_eq!(
            u.into_iter().collect::<Vec<_>>(),
            vec!["l_Lean_foo".to_string(), "slean_lean_l_bar".to_string()]
        );
        let src = stubs_source(&[
            ("l_Lean_f".into(), 'T'),
            ("initialize_Lean_M".into(), 'T'),
            ("l_Lean_c".into(), 'B'),
        ]);
        assert!(src.contains("fn l_Lean_f() -> ! {\n    hit(b\"slean stub: l_Lean_f\\n\")"));
        assert!(src.contains("fn initialize_Lean_M() -> *const IoOk"));
        assert!(src.contains("pub static mut l_Lean_c: usize = 0;"));
    }
}
