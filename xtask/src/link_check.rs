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

pub const USAGE: &str = "  link-check [--init-std] [--run-tests | --startup-gap | --b0 DIR] [--owner NAME] [--jobs N] [--profile P]
      Links slean (the profile its toolchain was built with, or --profile) without Lean's compiled implementation (libLean.a, libLeanOriginals.a: every
      module outside Init and Std) and lists the unresolved symbols by owner and module: what the
      Rust port still needs from Lean's compiled code. Needs a `cargo xtask slean` build; captures
      slean-cli's link command (`cargo rustc ... -- --print=link-args`) and relinks it with every
      undefined symbol reported. --run-tests links the all-Rust binary with stubs for them (a
      function prints `slean stub: <symbol>` and aborts, a module initializer returns an IO
      success, a datum is a zeroed word) and runs Lean's tests on it in plain mode: how many
      pass, and the stubs the failing ones hit most, by owner. --startup-gap lists, per owner and
      in startup-gap.tsv, what start-up needs from the originals: the alias statics the
      generated glue looks up by name, the initializers of modules no crate ports, and the
      unresolved data symbols (spec 040 FR36). --owner NAME also lists that owner's unresolved
      symbols, by module. The run's directory (/tmp/slean-link-check-<pid>) is removed at the end,
      its reports (unresolved.tsv, startup-gap.tsv, discovery.tsv, link-stderr.txt) copied to
      target/link-check/; --keep keeps it, the all-Rust toolchains it builds included.
      --init-std also leaves out Init's and Std's compiled code (libInit.a, libStd.a,
      libInitStdOriginals.a): the unresolved symbols are the zero-C work left, by slean-init lane
      (spec 002 FR29).

  link-check --hits FILE... [--built DIR] [--ports-from DIR]
      spec 002 FR30: the Init and Std functions a traced zero-C run executed from the cold tail
      (`xtask slean --cold-tail --cold-tail-trace`, files from `SLEAN_LOG=cold-tail-trace=<file>`),
      by lane and module, into target/link-check/bootstrap.tsv. --built DIR (a library build's
      lib/lean): only those first run before their module's .slean was written there, the
      bootstrap closure a build without a stage0 must port. --ports-from DIR counts another
      checkout's ports as ported (what a branch leaves of the closure).";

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
    index_unprefixed(&mut out);
    Ok(out)
}

/// A ported module's original defines the symbols Rust defines as `slean_lean_<symbol>`: each such
/// symbol is also indexed unprefixed, under the original's module (B0's resolution log, spec 002
/// FR31's measuring pass, names an original's data and functions unprefixed).
fn index_unprefixed(index: &mut BTreeMap<String, (String, char)>) {
    let renamed: Vec<(String, (String, char))> = index
        .iter()
        .filter_map(|(s, v)| Some((s.strip_prefix("slean_lean_")?.to_string(), v.clone())))
        .collect();
    for (s, v) in renamed {
        index.entry(s).or_insert(v);
    }
}

/// spec 002 FR28/FR29: every symbol the crates' export glue reaches in a compiled original at run
/// time, with its module: each `module` block's `forward [...]` entries and the names left in its
/// `aliases [...]` and `globals [...]` (a Rust-computed global is a `global X = ...` line instead).
/// `init_std` keeps Init's and Std's modules, otherwise only the others.
fn forwarded_symbols(root: &Path, init_std: bool) -> Vec<(String, String)> {
    let mut out = vec![];
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return out;
    };
    let mut files: Vec<PathBuf> = dirs
        .filter_map(|e| e.ok().map(|e| e.path().join("src/gen/exports.rs")))
        .filter(|p| p.is_file())
        .collect();
    files.sort();
    for f in files {
        let text = std::fs::read_to_string(&f).unwrap_or_default();
        for (module, sym) in glue_forwarded(&text) {
            let in_init_std = module == "Init"
                || module == "Std"
                || module.starts_with("Init.")
                || module.starts_with("Std.");
            if in_init_std == init_std || init_std {
                out.push((module, sym));
            }
        }
    }
    out
}

/// Every IR declaration's C symbol (`l_` mangled) under the library directory `lib` (a toolchain's
/// lib/lean), with its module (its `.ir` file's path).
fn ir_symbol_modules(lib: &Path) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    let mut stack = vec![lib.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else {
            continue;
        };
        for e in entries.flatten() {
            let p = e.path();
            if p.is_dir() {
                stack.push(p);
                continue;
            }
            if p.extension().is_none_or(|x| x != "ir") {
                continue;
            }
            let Ok(rel) = p.strip_prefix(lib) else {
                continue;
            };
            let module = rel
                .with_extension("")
                .components()
                .map(|c| c.as_os_str().to_string_lossy().into_owned())
                .collect::<Vec<_>>()
                .join(".");
            let Ok(ir) = slean_ir::load::read_ir_file(&p) else {
                continue;
            };
            for d in &ir.decls {
                out.entry(d.name().mangle("l_"))
                    .or_insert_with(|| module.clone());
            }
        }
    }
    out
}

/// The C symbols Rust code names (`import!`'s `= "l_x"`, generated constants' imports and globals,
/// lean-calls), outside the export glue's own forwarder, alias and global lists.
fn rust_referenced_symbols(root: &Path) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let mut stack = vec![root.join("crates")];
    while let Some(dir) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else {
            continue;
        };
        for e in entries.flatten() {
            let p = e.path();
            if p.is_dir() {
                if p.file_name().is_some_and(|n| n != "target" && n != "tests") {
                    stack.push(p);
                }
                continue;
            }
            if p.extension().is_none_or(|x| x != "rs") {
                continue;
            }
            let text = std::fs::read_to_string(&p).unwrap_or_default();
            let glue = p.ends_with("gen/exports.rs");
            symbols_named_in(&text, glue, &mut out);
        }
    }
    out
}

/// Adds the quoted `l_` symbols `text` names; in export glue, not those of its `forward [...]`,
/// `aliases [...]` and `globals [...]` lists (which name what the original provides).
fn symbols_named_in(text: &str, glue: bool, out: &mut BTreeSet<String>) {
    let mut in_forward = false;
    for line in text.lines() {
        let t = line.trim();
        if glue {
            if t == "forward [" {
                in_forward = true;
                continue;
            }
            if in_forward {
                if t.starts_with("];") || t == "]" {
                    in_forward = false;
                }
                continue;
            }
            if t.starts_with("aliases [") || t.starts_with("globals [") {
                continue;
            }
        }
        let mut rest = line;
        while let Some(i) = rest.find("\"l_") {
            let tail = &rest[i + 1..];
            let end = tail
                .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .unwrap_or(tail.len());
            out.insert(tail[..end].to_string());
            rest = &tail[end..];
        }
    }
}

/// The (module, symbol) pairs an export glue file reaches in compiled originals (see
/// [`forwarded_symbols`]). A `globals [...]` name that one of the module's `init_steps` stores from
/// a ported function (`init X -> G`, `X` a `fn` of the glue's ports: the Rust initFn of a
/// `register_builtin_option` or other `builtin_initialize`) is computed in Rust, not by the
/// original's initializer, so it is not one of them.
fn glue_forwarded(text: &str) -> Vec<(String, String)> {
    // The functions the glue exports from Rust (`fn <symbol>(` lines of its `port` blocks).
    let ported: BTreeSet<&str> = text
        .lines()
        .filter_map(|l| l.trim().strip_prefix("fn "))
        .filter_map(|r| r.split_once('(').map(|(s, _)| s.trim()))
        .filter(|s| s.starts_with("l_"))
        .collect();
    let mut out = vec![];
    let mut module = String::new();
    let mut in_forward = false;
    // The module's `globals [...]` names, emitted at the module's end (its `init_steps` line
    // comes after them).
    let mut globals: Vec<String> = vec![];
    let mut rust_computed: BTreeSet<String> = BTreeSet::new();
    let flush = |out: &mut Vec<(String, String)>,
                 module: &str,
                 globals: &mut Vec<String>,
                 rust_computed: &mut BTreeSet<String>| {
        for g in globals.drain(..) {
            if !rust_computed.contains(&g) {
                out.push((module.to_string(), g));
            }
        }
        rust_computed.clear();
    };
    for line in text.lines() {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("module ")
            && let Some((_, m)) = rest.split_once(" = \"")
        {
            flush(&mut out, &module, &mut globals, &mut rust_computed);
            module = m.trim_end_matches(';').trim_end_matches('"').to_string();
            in_forward = false;
            continue;
        }
        if t == "forward [" {
            in_forward = true;
            continue;
        }
        if in_forward {
            if t.starts_with("];") || t == "]" {
                in_forward = false;
            } else if let Some((sym, _)) = t.split_once('(')
                && sym.starts_with("l_")
            {
                out.push((module.clone(), sym.trim().to_string()));
            }
            continue;
        }
        if let Some(rest) = t.strip_prefix("aliases [") {
            let names = rest.trim_end_matches(';').trim_end_matches(']');
            for n in names.split(',').map(str::trim).filter(|n| !n.is_empty()) {
                out.push((module.clone(), n.to_string()));
            }
        }
        if let Some(rest) = t.strip_prefix("globals [") {
            let names = rest.trim_end_matches(';').trim_end_matches(']');
            globals.extend(
                names
                    .split(',')
                    .map(str::trim)
                    .filter(|n| !n.is_empty())
                    .map(String::from),
            );
        }
        if t.starts_with("init_steps ") {
            for step in t.split("init ").skip(1) {
                if let Some((sym, rest)) = step.split_once(" -> ")
                    && ported.contains(sym.trim())
                {
                    let g = rest
                        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                        .next()
                        .unwrap_or_default();
                    rust_computed.insert(g.to_string());
                }
            }
        }
    }
    flush(&mut out, &module, &mut globals, &mut rust_computed);
    out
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
    /// libLeanOriginals.a, and with `init_std` minus Init's and Std's compiled code too (spec 002
    /// FR29: libInit.a, libStd.a, libInitStdOriginals.a and Init's and Std's originals).
    fn capture(root: &Path, profile: &str, init_std: bool) -> Result<NoImplLink, String> {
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
            .env("SLEAN_INTERNAL_LINK_ARGS", &link_args)
            .output()
            .map_err(|e| format!("cargo rustc: {e}"))?;
        let printed = String::from_utf8_lossy(&o.stdout).to_string();
        let line = printed
            .lines()
            .find(|l| l.contains("\"-m64\"") || l.contains("\"cc\""))
            .ok_or("cargo rustc printed no link command")?;
        let (env, args) = parse_command(line);
        let (linker, rest) = args.split_first().ok_or("an empty link command")?;
        // Lean's compiled implementation goes; Init and Std stay, the originals of the Std modules a
        // Rust swap still delegates to included (spec 040 FR27: libLeanOriginals.a's Init and Std
        // members).
        let mut args = vec![];
        for a in rest {
            if left_out(a, init_std) {
                continue;
            }
            if let Some(dir) = a.strip_suffix("/libLeanOriginals.a") {
                if !init_std {
                    let rsp = Path::new(dir).join("libLeanOriginals.rsp");
                    let text = std::fs::read_to_string(&rsp)
                        .map_err(|e| format!("{}: {e}", rsp.display()))?;
                    args.extend(kept_originals(&text));
                }
                continue;
            }
            args.push(a.clone());
        }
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

/// Whether link-check's relink leaves out link argument `a`: Lean's compiled implementation
/// (libLean.a) always, and with `init_std` Init's and Std's compiled code too (spec 002 FR29: what
/// still needs it is the zero-C work left).
fn left_out(a: &str, init_std: bool) -> bool {
    a.ends_with("/libLean.a")
        || (init_std
            && [
                "/libInit.a",
                "/libStd.a",
                "/libInitStdOriginals.a",
                "/libInitStdIR.a",
            ]
            .iter()
            .any(|l| a.ends_with(l)))
}

/// spec 040 FR27: the members of libLeanOriginals.a (its response file, one quoted object path per
/// line) that stay in the all-Rust link: the compiled originals of Init and Std modules, which a
/// Rust swap of a Std module may still delegate to.
fn kept_originals(rsp: &str) -> Vec<String> {
    rsp.lines()
        .map(|l| l.trim().trim_matches('"'))
        .filter(|p| {
            let name = Path::new(p)
                .file_name()
                .map(|n| n.to_string_lossy().to_string())
                .unwrap_or_default();
            name.starts_with("Init.") || name.starts_with("Std.")
        })
        .map(String::from)
        .collect()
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
        } else if let Some(p) = line.rfind("slean: ") {
            // `port::resolve`'s form: a symbol the glue resolves by name (an init step).
            line[p + "slean: ".len()..]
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

/// What a failing test died of first, in its output's order (spec 040 FR27): the first stub it
/// hit (`stub <symbol>`), missing original it reached (`original <symbol>`, the forwarders' and
/// `port::resolve`'s messages), Rust panic (`panic <file:line>: <message>`), C++ exception
/// (`abort <what()>`) or signal (`crash <line>`); `None` when the output names none (a different
/// output). Ranking the failing tests by it is what lets owners fix in parallel.
pub fn first_failure(detail: &str) -> Option<String> {
    let word = |s: &str| -> String { s.chars().take_while(|c| !c.is_whitespace()).collect() };
    let mut lines = detail
        .lines()
        .map(|l| l.trim_start_matches(['+', '-', ' ']))
        .peekable();
    while let Some(l) = lines.next() {
        if let Some(rest) = l.strip_prefix("slean stub: ") {
            return Some(format!("stub {}", word(rest)));
        }
        if let Some(rest) = l.strip_prefix("slean: the original of ") {
            return Some(format!("original {}", word(rest)));
        }
        if let Some(sym) = l
            .strip_prefix("slean: ")
            .and_then(|r| r.strip_suffix(" is not linked"))
        {
            return Some(format!(
                "original {}",
                sym.strip_prefix("slean_lean_").unwrap_or(sym)
            ));
        }
        if let Some(i) = l.find("panicked at ") {
            let loc = l[i + "panicked at ".len()..].trim_end_matches(':');
            let msg = lines.peek().map_or("", |m| m.trim());
            return Some(format!(
                "panic {loc}: {}",
                msg.chars().take(100).collect::<String>()
            ));
        }
        if let Some(i) = l.find("what():") {
            return Some(format!("abort {}", l[i + "what():".len()..].trim()));
        }
        if l.contains("Segmentation fault") || l.contains("dumped core") {
            return Some(format!("crash {}", l.trim()));
        }
    }
    None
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
/// persistent `EST.Out.ok ()` object: one field, as `lean_obj::closure::decode_est_out` reads
/// it); a datum is a zeroed word.
pub fn stubs_source(syms: &[(String, char)]) -> String {
    let mut s = String::from(
        "#![no_std]\n#![allow(non_upper_case_globals, non_snake_case, static_mut_refs)]\n\
         unsafe extern \"C\" {\n    fn write(fd: i32, buf: *const u8, n: usize) -> isize;\n    fn abort() -> !;\n}\n\
         #[panic_handler]\nfn panic(_: &core::panic::PanicInfo) -> ! {\n    unsafe { abort() }\n}\n\
         fn hit(msg: &[u8]) -> ! {\n    unsafe {\n        write(2, msg.as_ptr(), msg.len());\n        abort()\n    }\n}\n\
         /// A persistent (m_rc 0) constructor object, tag 0, one field `lean_box(0)`: `IO` success\n\
         /// (`EST.Out.ok ()`).\n\
         #[repr(C, align(8))]\npub struct IoOk([u64; 3]);\n\
         pub static SLEAN_STUB_IO_OK: IoOk = IoOk([0x0001_0010_0000_0000, 1, 1]);\n",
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

/// spec 002 FR30: the B0 stubs (a slean built with no Init/Std C and no cold tail): a function
/// stub calls `slean_resolve_stub` once with its symbol (the function compiled just in time with
/// its module, `slean_ir::jit::shim::resolve_symbol`), keeps the address in a slot of its own and
/// jumps to it with the caller's arguments untouched (a naked trampoline: the argument registers
/// saved across the call, any signature); an initializer returns a static `IO` success (an
/// unported module's constants come from its IR when read); a datum is a zeroed word. x86-64 only.
pub fn stubs_resolve_source(syms: &[(String, char)]) -> String {
    let mut s = String::from(
        "#![no_std]\n#![allow(non_upper_case_globals, non_snake_case, static_mut_refs)]\n\
         unsafe extern \"C\" {\n    fn slean_resolve_stub(symbol: *const u8) -> usize;\n    fn abort() -> !;\n}\n\
         #[panic_handler]\nfn panic(_: &core::panic::PanicInfo) -> ! {\n    unsafe { abort() }\n}\n\
         #[repr(C, align(8))]\npub struct IoOk([u64; 3]);\n\
         pub static SLEAN_STUB_IO_OK: IoOk = IoOk([0x0001_0010_0000_0000, 1, 1]);\n",
    );
    for (i, (name, t)) in syms.iter().enumerate() {
        if name.starts_with("slean_b0_") {
            continue;
        }
        if is_initializer(name) {
            let _ = writeln!(
                s,
                "#[unsafe(no_mangle)]\npub extern \"C\" fn {name}() -> *const IoOk {{\n    &SLEAN_STUB_IO_OK\n}}"
            );
        } else if matches!(t, 'T' | 't' | 'W' | 'w') {
            let _ = writeln!(
                s,
                "static mut SLOT_{i}: usize = 0;\nstatic NAME_{i}: [u8; {n}] = *b\"{name}\\0\";\n\
                 #[unsafe(no_mangle)]\n#[unsafe(naked)]\npub unsafe extern \"C\" fn {name}() {{\n    core::arch::naked_asm!(\n\
                 \"mov rax, qword ptr [rip + {{slot}}]\", \"test rax, rax\", \"jz 2f\", \"jmp rax\", \"2:\",\n\
                 \"push rdi\", \"push rsi\", \"push rdx\", \"push rcx\", \"push r8\", \"push r9\", \"sub rsp, 136\",\n\
                 \"movdqu [rsp], xmm0\", \"movdqu [rsp + 16], xmm1\", \"movdqu [rsp + 32], xmm2\", \"movdqu [rsp + 48], xmm3\",\n\
                 \"movdqu [rsp + 64], xmm4\", \"movdqu [rsp + 80], xmm5\", \"movdqu [rsp + 96], xmm6\", \"movdqu [rsp + 112], xmm7\",\n\
                 \"lea rdi, [rip + {{name}}]\", \"call {{resolve}}\", \"mov qword ptr [rip + {{slot}}], rax\",\n\
                 \"movdqu xmm0, [rsp]\", \"movdqu xmm1, [rsp + 16]\", \"movdqu xmm2, [rsp + 32]\", \"movdqu xmm3, [rsp + 48]\",\n\
                 \"movdqu xmm4, [rsp + 64]\", \"movdqu xmm5, [rsp + 80]\", \"movdqu xmm6, [rsp + 96]\", \"movdqu xmm7, [rsp + 112]\",\n\
                 \"add rsp, 136\", \"pop r9\", \"pop r8\", \"pop rcx\", \"pop rdx\", \"pop rsi\", \"pop rdi\", \"jmp rax\",\n\
                 slot = sym SLOT_{i}, name = sym NAME_{i}, resolve = sym slean_resolve_stub,\n    )\n}}",
                n = name.len() + 1
            );
        } else {
            let _ = writeln!(s, "#[unsafe(no_mangle)]\npub static mut {name}: usize = 0;");
        }
    }
    // spec 002 FR30: the mark by which the binary knows it is B0, and the table of its data stubs
    // (name, slot) by which a global read null is filled from the IR (`lean_obj`'s null-global
    // filler, slean-ir's `resolve::b0_fill_global`).
    let data: Vec<(usize, &String)> = syms
        .iter()
        .enumerate()
        .filter(|(_, (n, t))| {
            !n.starts_with("slean_b0_") && !is_initializer(n) && !matches!(t, 'T' | 't' | 'W' | 'w')
        })
        .map(|(i, (n, _))| (i, n))
        .collect();
    s.push_str(
        "#[unsafe(no_mangle)]\npub static slean_b0_stubs: u8 = 1;\n\
         #[repr(C)]\npub struct DataEntry {\n    name: *const u8,\n    slot: *const usize,\n}\n\
         unsafe impl Sync for DataEntry {}\n",
    );
    for (i, n) in &data {
        let _ = writeln!(s, "static DNAME_{i}: [u8; {}] = *b\"{n}\\0\";", n.len() + 1);
    }
    let _ = writeln!(
        s,
        "#[unsafe(no_mangle)]\npub static slean_b0_data_len: usize = {};\n#[unsafe(no_mangle)]\npub static slean_b0_data: [DataEntry; {}] = [",
        data.len(),
        data.len()
    );
    for (i, n) in &data {
        let _ = writeln!(
            s,
            "    DataEntry {{ name: DNAME_{i}.as_ptr(), slot: &raw const {n} }},"
        );
    }
    s.push_str("];\n");
    s
}

/// The stubs of `syms` as one object file (log mode: a stub records its symbol once per process in
/// the file `SLEAN_STUB_LOG` names, or on stderr, and returns), only the stubs global.
fn stub_object(tmp: &Path, syms: &[(String, char)], log: bool) -> Result<PathBuf, String> {
    let tag = if log { "log" } else { "abort" };
    let text = if log {
        stubs_log_source(syms)
    } else {
        stubs_source(syms)
    };
    stub_object_of(tmp, syms, tag, &text)
}

/// The stub source `text` (of `syms`, tagged `tag`) compiled into one object file, only the stubs
/// global.
fn stub_object_of(
    tmp: &Path,
    syms: &[(String, char)],
    tag: &str,
    text: &str,
) -> Result<PathBuf, String> {
    let src = tmp.join(format!("stubs-{tag}.rs"));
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
    Ok(stubs)
}

/// spec 040 FR43: the symbols the all-Rust link keeps out of the binary's dynamic symbol table:
/// the stubs of `syms` but the originals', and the forwarders of the generated export! blocks
/// whose module's compiled original the link drops ([`crate::originals::forward_symbols`]: such
/// a forwarder can only reach a missing original). They still resolve the static link's
/// references, but a run-time lookup (`dlsym`: slean-ir's interpreter and JIT) misses them, as it
/// misses a native the final all-Rust binary does not provide, and runs the declaration's IR
/// instead, logging the miss to the probe log (spec 015 FR17). The originals' stubs
/// (`slean_lean_*`, log mode), which only the port machinery's `dlsym` reaches, stay visible.
fn all_rust_hidden(root: &Path, syms: &[(String, char)]) -> BTreeSet<String> {
    let mut hidden: BTreeSet<String> = syms
        .iter()
        .map(|(s, _)| s.clone())
        .filter(|s| !s.starts_with("slean_lean_"))
        .collect();
    hidden.extend(crate::originals::forward_symbols(root, original_kept));
    hidden
}

/// Whether the all-Rust link keeps `module`'s compiled original: libLeanOriginals.a's Init and
/// Std members (spec 040 FR27).
fn original_kept(module: &str) -> bool {
    module == "Init" || module == "Std" || module.starts_with("Init.") || module.starts_with("Std.")
}

/// A linker version script keeping every symbol the binary exports (it is linked `-rdynamic`)
/// but `hidden`, which become local: an exact name takes precedence over the `*` pattern.
fn version_script(hidden: &BTreeSet<String>) -> String {
    let mut s = String::from("{\n  global: *;\n");
    if !hidden.is_empty() {
        s.push_str("  local:\n");
        for h in hidden {
            let _ = writeln!(s, "    {h};");
        }
    }
    s.push_str("};\n");
    s
}

/// What the all-Rust relink adds to slean's link (spec 040 FR43): the stub object, and the version
/// script keeping the hidden symbols out of the dynamic symbol table. The script lists the
/// forwards of every crate's glue, also those `lean` does not link (slean-lake's are `lake`'s), so
/// a listed symbol the link lacks is no error.
fn relink_args(stubs: &Path, script: &Path) -> Vec<String> {
    vec![
        stubs.to_string_lossy().to_string(),
        format!("-Wl,--version-script={}", script.display()),
        "-Wl,--undefined-version".to_string(),
    ]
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
    let stubs = stub_object(tmp, syms, log)?;
    let toolchain = tmp.join(format!("toolchain-{tag}"));
    let _ = std::fs::remove_dir_all(&toolchain);
    // A tree of hard links (no copy of the toolchain's ~4 GB: the coordinator, Dec 12, /tmp
    // filled boxes), but real files, so each binary's own path stays in this toolchain; a copy
    // when /tmp is another file system.
    let linked = Command::new("cp")
        .arg("-al")
        .arg(root.join("target/slean-toolchain"))
        .arg(&toolchain)
        .status()
        .is_ok_and(|s| s.success());
    if !linked {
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
    }
    let bin = toolchain.join("bin/lean");
    // spec 004 FR26: the toolchain's other tools are links to its multi-call `lean`; they stay the
    // toolchain's own (Lean's library linked), as when they were binaries of their own, through
    // its binary kept as `lean-hybrid`, while `lean` becomes the all-Rust binary.
    let tools: Vec<&str> = crate::stdlib::MULTICALL_TOOLS
        .iter()
        .copied()
        .filter(|t| std::fs::read_link(toolchain.join("bin").join(t)).is_ok())
        .collect();
    // The link's output replaces the hard link (never writes through it into the toolchain).
    if tools.is_empty() {
        let _ = std::fs::remove_file(&bin);
    } else {
        std::fs::rename(&bin, toolchain.join("bin/lean-hybrid"))
            .map_err(|e| format!("{}: {e}", bin.display()))?;
        crate::stdlib::link_tools(&toolchain.join("bin"), &tools, "lean-hybrid")?;
    }
    // spec 040 FR43: the stubs resolve the link's references only.
    let script = tmp.join(format!("all-rust-{tag}.ver"));
    std::fs::write(&script, version_script(&all_rust_hidden(root, syms)))
        .map_err(|e| format!("{}: {e}", script.display()))?;
    let (ok, err) = link.link(&bin, &relink_args(&stubs, &script))?;
    if !ok {
        return Err(format!(
            "link-check: the all-Rust link with stubs failed:\n{}",
            err.lines().take(20).collect::<Vec<_>>().join("\n")
        ));
    }
    Ok(bin)
}

/// spec 002 FR30: B0, the toolchain at `out` (hard links of target/slean-toolchain) whose `lean` is
/// linked without Init's and Std's compiled code (no C, no cold tail): each unported function is
/// a B0 stub ([`stubs_resolve_source`]) compiled just in time at its first call, each initializer
/// an `IO` success, each datum a zeroed word (the start-up closure ported to Rust covers the data
/// read before a module is built).
fn build_b0(
    root: &Path,
    tmp: &Path,
    link: &NoImplLink,
    syms: &[(String, char)],
    out: &Path,
    index: &BTreeMap<String, (String, char)>,
) -> Result<PathBuf, String> {
    // `slean_b0_stubs`: the mark by which the binary knows it is B0 (slean-ir's `resolve::is_b0`),
    // global and in the dynamic symbol table.
    let mut marked = syms.to_vec();
    for m in ["slean_b0_stubs", "slean_b0_data", "slean_b0_data_len"] {
        marked.push((m.to_string(), 'D'));
    }
    let stubs = stub_object_of(tmp, &marked, "resolve", &stubs_resolve_source(&marked))?;
    let _ = std::fs::remove_dir_all(out);
    let linked = Command::new("cp")
        .arg("-al")
        .arg(root.join("target/slean-toolchain"))
        .arg(out)
        .status()
        .is_ok_and(|s| s.success());
    if !linked {
        let _ = std::fs::remove_dir_all(out);
        let st = Command::new("cp")
            .arg("-r")
            .arg(root.join("target/slean-toolchain"))
            .arg(out)
            .status()
            .map_err(|e| e.to_string())?;
        if !st.success() {
            return Err("link-check: copying target/slean-toolchain failed".into());
        }
    }
    let bin = out.join("bin/lean");
    let tools: Vec<&str> = crate::stdlib::MULTICALL_TOOLS
        .iter()
        .copied()
        .filter(|t| std::fs::read_link(out.join("bin").join(t)).is_ok())
        .collect();
    if tools.is_empty() {
        let _ = std::fs::remove_file(&bin);
    } else {
        std::fs::rename(&bin, out.join("bin/lean-hybrid"))
            .map_err(|e| format!("{}: {e}", bin.display()))?;
        crate::stdlib::link_tools(&out.join("bin"), &tools, "lean-hybrid")?;
    }
    let script = tmp.join("all-rust-resolve.ver");
    std::fs::write(&script, version_script(&all_rust_hidden(root, syms)))
        .map_err(|e| format!("{}: {e}", script.display()))?;
    let (ok, err) = link.link(&bin, &relink_args(&stubs, &script))?;
    if !ok {
        return Err(format!(
            "link-check: the B0 link failed:\n{}",
            err.lines().take(20).collect::<Vec<_>>().join("\n")
        ));
    }
    // The runtime functions Init and Std define in Lean (`@[export lean_string_contains]`,
    // `lean_float_of_nat`, ...), which no Rust code references but externs name: stubs too, left
    // in the dynamic symbol table, so that compiled code and the interpreter reach them by their C
    // name (an extern's boxed wrapper compiled from IR would otherwise call itself).
    let defined: BTreeSet<String> = Command::new("nm")
        .args(["-D", "--defined-only"])
        .arg(&bin)
        .output()
        .map(|o| {
            String::from_utf8_lossy(&o.stdout)
                .lines()
                .filter_map(|l| l.split_whitespace().nth(2).map(str::to_string))
                .collect()
        })
        .unwrap_or_default();
    let exports: Vec<(String, char)> = index
        .iter()
        .filter(|(s, (_, t))| {
            s.starts_with("lean_")
                && matches!(t, 'T' | 'W')
                && !defined.contains(*s)
                && !marked.iter().any(|(m, _)| m == *s)
        })
        .map(|(s, _)| (s.clone(), 'T'))
        .collect();
    if exports.is_empty() {
        return Ok(bin);
    }
    marked.extend(exports);
    let stubs = stub_object_of(
        tmp,
        &marked,
        "resolve-exports",
        &stubs_resolve_source(&marked),
    )?;
    let _ = std::fs::remove_file(&bin);
    let (ok, err) = link.link(&bin, &relink_args(&stubs, &script))?;
    if !ok {
        return Err(format!(
            "link-check: the B0 link with the exports' stubs failed:\n{}",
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
         pub static SLEAN_STUB_IO_OK: IoOk = IoOk([0x0001_0010_0000_0000, 1, 1]);\n",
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
    // it looks up logged (SLEAN_LOG=originals): a run that works end to end shows every
    // original it reaches. With --stubs: the all-Rust binary, log-mode stubs in their place.
    let (bin, log_var) = if stubs {
        (
            build_stubbed_all(root, tmp, link, undefined, index)?,
            Some("SLEAN_STUB_LOG"),
        )
    } else {
        (root.join("target/slean-toolchain/bin/lean"), None)
    };
    discover_tests(&bin, log_var, tmp, undefined, index, sample, owner_of)
}

/// `SLEAN_LOG` for one discovery run (spec 007 FR4): the probe log, and with `originals` the
/// compiled originals looked up, both into `log`.
fn log_areas(originals: bool, log: &Path) -> String {
    let p = log.display();
    if originals {
        format!("originals={p},probe={p}")
    } else {
        format!("probe={p}")
    }
}

/// The all-Rust binary with log-mode stubs for the unresolved symbols and every original.
fn build_stubbed_all(
    root: &Path,
    tmp: &Path,
    link: &NoImplLink,
    undefined: &BTreeSet<String>,
    index: &BTreeMap<String, (String, char)>,
) -> Result<PathBuf, String> {
    let syms = stub_symbols(undefined, index);
    build_stubbed(root, tmp, link, &syms, true)
}

/// The symbols the all-Rust binary gets log-mode stubs for: the unresolved ones and every
/// original (`slean_lean_*`) but those of Init and Std modules, which the link keeps (spec 040
/// FR27: a stub beside a kept original is a duplicate symbol).
fn stub_symbols(
    undefined: &BTreeSet<String>,
    index: &BTreeMap<String, (String, char)>,
) -> Vec<(String, char)> {
    let mut syms: BTreeMap<String, char> = undefined
        .iter()
        .map(|s| (s.clone(), index.get(s).map_or('T', |(_, t)| *t)))
        .collect();
    for (s, (module, t)) in index {
        let kept = module.starts_with("Std.") || module.starts_with("Init.");
        if s.starts_with("slean_lean_") && !kept {
            syms.entry(s.clone()).or_insert(*t);
        }
    }
    syms.into_iter().collect()
}

/// Runs `sample` of Lean's elaboration tests one by one with `bin`, each logging the symbols it
/// reaches to its own file (`log_var`), and ranks them by the tests reaching them, per owner.
fn discover_tests(
    bin: &Path,
    log_var: Option<&str>,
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
                        .envs(log_var.map(|v| (v, logs.join(format!("{f}.log")))))
                        // spec 015 FR17: the natives slean-ir's lookups miss (the hidden stubs,
                        // spec 040 FR43), in the same log; without stubs, the originals looked up.
                        .env(
                            "SLEAN_LOG",
                            log_areas(log_var.is_none(), &logs.join(format!("{f}.log"))),
                        )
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
        // Originals (`slean_lean_*`) and, with stubs, the unresolved symbols (a stub's own line,
        // or the probe log's `native-miss` line of a lookup the hidden stub left unresolved); not
        // the other run-time lookups.
        let seen: BTreeSet<&str> = text
            .lines()
            .map(|l| {
                l.strip_prefix("native-miss\t")
                    .and_then(|r| r.split('\t').next())
                    .unwrap_or(l)
            })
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

/// One `lean_obj::export!` block of a crate's generated exports: its module and the original's
/// symbols its initializer needs at run time (`dlsym`, so no link error names them).
#[derive(Default, Debug)]
pub(crate) struct GlueModule {
    krate: String,
    pub(crate) module: String,
    /// Statics the port takes from the original's globals (`__alias_statics`: `original_global`).
    aliases: Vec<String>,
    /// The port's own globals, copied into the original's after the port's initializer ran
    /// (`__share_globals`: `set_original_global`, `original_addr`).
    shared: usize,
    /// The initializer steps' functions (`init_steps ... [init <initFn> -> <global>]`), which the
    /// module initializer resolves by name at run time (`resolve`).
    init_fns: Vec<String>,
    /// Whether the block has `init_steps`: without them the module's initializer runs the
    /// compiled original's (spec 040 FR36; an init-gap keeps one of its constants compiled).
    init_steps: bool,
    /// The `builtin <fn> "<decl>" <Kind>` registrations of its init steps: (fn, decl, kind). Each
    /// resolves through `lean_obj::builtin::find(module, decl, kind)` first, by name only when no
    /// registry entry exists.
    pub(crate) builtins: Vec<(String, String, String)>,
}

/// The `aliases [...]`, `globals [...]` and `scalar_globals [...]` of every generated module block.
fn glue_modules(root: &Path) -> Vec<GlueModule> {
    let mut out = vec![];
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return out;
    };
    let mut dirs: Vec<PathBuf> = dirs.flatten().map(|e| e.path()).collect();
    dirs.sort();
    for dir in dirs {
        let krate = dir
            .file_name()
            .map(|n| n.to_string_lossy().to_string())
            .unwrap_or_default();
        if let Ok(text) = std::fs::read_to_string(dir.join("src/gen/exports.rs")) {
            out.extend(glue_modules_of(&krate, &text));
        }
    }
    out
}

/// The module blocks of one crate's generated exports (`text`).
pub(crate) fn glue_modules_of(krate: &str, text: &str) -> Vec<GlueModule> {
    let list = |line: &str, key: &str| -> Option<Vec<String>> {
        let rest = line.strip_prefix(key)?.trim_start();
        let rest = rest.strip_prefix('[')?;
        let body = rest.split(']').next().unwrap_or("");
        Some(
            body.split(',')
                .map(|x| x.trim().to_string())
                .filter(|x| !x.is_empty())
                .collect(),
        )
    };
    let mut out = vec![];
    let mut cur: Option<GlueModule> = None;
    for line in text.lines() {
        let t = line.trim_start();
        if let Some(rest) = t.strip_prefix("module ")
            && let Some((_, m)) = rest.split_once(" = \"")
        {
            out.extend(cur.take());
            cur = Some(GlueModule {
                krate: krate.to_string(),
                module: m.trim_end_matches("\";").to_string(),
                ..Default::default()
            });
        } else if let Some(g) = cur.as_mut() {
            if let Some(v) = list(t, "aliases") {
                g.aliases.extend(v);
            } else if let Some(v) = list(t, "scalar_globals") {
                g.shared += v.len();
            } else if let Some(v) = list(t, "globals") {
                g.shared += v.len();
            } else if t.starts_with("init_steps ") {
                g.init_steps = true;
                // `builtin <fn> "<decl>" <Kind>` registrations resolve through the builtin registry
                // first and by name only without an entry (elaborator core, Dec 12): kept apart.
                for part in t.split("builtin ").skip(1) {
                    let mut w = part.splitn(2, ' ');
                    let sym = w.next().unwrap_or("").to_string();
                    let rest = w.next().unwrap_or("");
                    if let Some((_, r)) = rest.split_once('"')
                        && let Some((decl, r)) = r.split_once('"')
                    {
                        let kind: String = r
                            .trim_start()
                            .chars()
                            .take_while(|c| c.is_ascii_alphanumeric())
                            .collect();
                        if !sym.is_empty() && !kind.is_empty() {
                            g.builtins.push((sym, decl.to_string(), kind));
                        }
                    }
                }
                // `init <initFn> -> <global>`: resolved by name at run time.
                for part in t.split("init ").skip(1) {
                    let sym: String = part
                        .chars()
                        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                        .collect();
                    if !sym.is_empty() {
                        g.init_fns.push(sym);
                    }
                }
            }
        }
    }
    out.extend(cur);
    out
}

/// The function symbols the generated exports define (`fn l_…(` in their port blocks).
pub(crate) fn glue_functions(root: &Path) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return out;
    };
    for dir in dirs.flatten() {
        let Ok(text) = std::fs::read_to_string(dir.path().join("src/gen/exports.rs")) else {
            continue;
        };
        out.extend(glue_functions_of(&text));
    }
    out
}

/// The Lean symbols one exports file's port blocks define.
fn glue_functions_of(text: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    // `extern_boxed [l_X___boxed = lean_c(…) -> …; …]` (spec 016 FR35): an extern's boxed form
    // built in Rust over its C symbol (compiler-ir, Dec 12).
    let mut in_extern_boxed = false;
    {
        for line in text.lines() {
            let t = line.trim_start();
            let body = if let Some(r) = t.strip_prefix("extern_boxed [") {
                in_extern_boxed = !r.trim_end().ends_with("];");
                Some(r)
            } else if in_extern_boxed {
                if t.trim_end().ends_with("];") || t.starts_with(']') {
                    in_extern_boxed = false;
                }
                Some(t)
            } else {
                None
            };
            for entry in body.into_iter().flat_map(|b| b.split(';')) {
                if let Some((name, _)) = entry.split_once(" = ") {
                    let n = name.trim().trim_start_matches('[').trim();
                    if n.starts_with("l_") {
                        out.insert(n.to_string());
                    }
                }
            }
            if let Some(rest) = t.strip_prefix("fn ")
                && let Some((name, _)) = rest.split_once('(')
            {
                out.insert(name.to_string());
            }
            // A port block's `boxed X;` and `red_arg X(…) [boxed Y];`: export! defines the boxed
            // wrapper and the `_redArg` form over the port (compiler-ir, Dec 12: 520 of 536
            // "missing" aux symbols were these). Forward entries never start with these words.
            if let Some(rest) = t
                .strip_prefix("boxed ")
                .or_else(|| t.strip_prefix("red_arg "))
            {
                for name in rest
                    .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                    .filter(|n| n.starts_with("l_") || n.starts_with("lean_"))
                {
                    out.insert(name.to_string());
                }
            }
        }
    }
    out
}

/// `--startup-gap`: what keeps the all-Rust binary from starting, as one list (the coordinator,
/// Dec 11): every module initializer runs at start-up, so each item blocks every test.
/// - glue that looks up the original's globals by name at run time (no link error names them):
///   a module's `aliases` (statics the port takes from the original) and its shared `globals`;
/// - the initializers of modules no crate ports (link-check's stubs return success, so their
///   globals stay zero and their builtin registrations never run);
/// - the unresolved data symbols (zeroed-word stubs) Rust code reads.
fn startup_gap_report(
    root: &Path,
    tmp: &Path,
    head: &str,
    undefined: &BTreeSet<String>,
    index: &BTreeMap<String, (String, char)>,
) -> Result<(), String> {
    let glue = glue_modules(root);
    let owner = |m: &str| crate::porting::owner(m).to_string();
    // (kind, owner, module, symbol, crate whose glue needs it)
    let mut rows: Vec<(String, String, String, String, String)> = vec![];
    let shared_modules: Vec<&GlueModule> = glue.iter().filter(|g| g.shared > 0).collect();
    let defined = glue_functions(root);
    let registry = builtin_registry(root);
    for g in &glue {
        for f in &g.init_fns {
            if !defined.contains(f) {
                rows.push((
                    "init-step".into(),
                    owner(&g.module),
                    g.module.clone(),
                    f.clone(),
                    g.krate.clone(),
                ));
            }
        }
        // A builtin registration blocks start-up only with neither a registry entry for
        // (module, decl, kind) nor a port defining its function (elaborator core, Dec 12); the
        // n-th step of a kind for one declaration (a key of a declaration registered under
        // several) needs the entry of that ordinal (spec 002 FR19).
        for (sym, decl, kind, ord_kind) in with_ordinals(&g.builtins) {
            if !defined.contains(sym)
                && !registry.contains(&(g.module.clone(), decl.clone(), ord_kind.clone()))
            {
                rows.push((
                    "init-step".into(),
                    owner(&g.module),
                    g.module.clone(),
                    format!("{sym} ({decl}: {kind})"),
                    g.krate.clone(),
                ));
            }
        }
        for a in &g.aliases {
            rows.push((
                "alias".into(),
                owner(&g.module),
                g.module.clone(),
                a.clone(),
                g.krate.clone(),
            ));
        }
    }
    // Modules whose glue runs the compiled initializer (no `init_steps`): a start-up blocker by
    // name, not an abstract init-gaps count (elaborator core, Dec 11: PersistentHashMap's
    // shift/branching/maxDepth weren't global ports, so its initializer called the original's).
    for g in &glue {
        if !g.init_steps {
            rows.push((
                "compiled-initializer".into(),
                owner(&g.module),
                g.module.clone(),
                "(the original's initializer: see `abi-gen --exports --init-gaps`)".into(),
                g.krate.clone(),
            ));
        }
    }
    for s in undefined {
        let module = index.get(s).map(|(m, _)| m.clone());
        if is_initializer(s) {
            if s.starts_with("initialize_") {
                let m =
                    module.unwrap_or_else(|| s.trim_start_matches("initialize_").replace('_', "."));
                rows.push((
                    "unported-module".into(),
                    owner(&m),
                    m,
                    s.clone(),
                    String::new(),
                ));
            }
            continue;
        }
        if let Some((m, t)) = index.get(s)
            && matches!(t, 'D' | 'd' | 'B' | 'b' | 'R' | 'r' | 'V' | 'v' | 'C')
        {
            rows.push(("data".into(), owner(m), m.clone(), s.clone(), String::new()));
        }
    }
    // Hand-written Rust delegating to the compiled original (`exports::<m>::originals::<f>`):
    // a stub in the all-Rust binary (frontend, Dec 12: FL17 stopped on modifyStateCore's).
    for (m, f, at) in delegations(root, &glue) {
        rows.push(("delegation".into(), owner(&m), m, f, at));
    }
    let count = |k: &str| rows.iter().filter(|r| r.0 == k).count();
    println!(
        "\nstartup gap at {head} (every module initializer runs at start-up, so each item blocks every test):\n\
         - glue sharing the port's globals into the original's (`__share_globals`, `set_original_global`): {} modules, {} globals. The all-Rust binary has no originals, so the first such module aborts; a missing original should be skipped there (slean-leanobj, frontend), not ported;\n\
         - initializer steps whose function no port defines (`init_steps`, resolved by name at run time; builtin_initialize refs, options, attributes and registrations): {} in {} modules;\n\
         - alias statics the glue takes from the original (`__alias_statics`, `original_global`): {} symbols in {} modules (each needs a Rust value: a `global` entry);\n\
         - modules no crate ports, their initializers stubbed (no globals, no builtin registrations): {};\n\
         - swapped modules whose glue runs the compiled initializer (no `init_steps`: an init-gap keeps a computed constant compiled; `abi-gen --exports --init-gaps` names it): {};\n\
         - unresolved data symbols (zeroed-word stubs): {};\n\
         - hand-written Rust delegating to a compiled original (`exports::<module>::originals::<fn>`, a stub in the all-Rust binary): {}\n",
        shared_modules.len(),
        shared_modules.iter().map(|g| g.shared).sum::<usize>(),
        count("init-step"),
        rows.iter()
            .filter(|r| r.0 == "init-step")
            .map(|r| r.2.as_str())
            .collect::<BTreeSet<_>>()
            .len(),
        count("alias"),
        glue.iter().filter(|g| !g.aliases.is_empty()).count(),
        count("unported-module"),
        count("compiled-initializer"),
        count("data"),
        count("delegation"),
    );
    // owner -> kind -> (count, modules)
    let mut by_owner: BTreeMap<String, BTreeMap<String, BTreeMap<String, usize>>> = BTreeMap::new();
    for (k, o, m, _, _) in &rows {
        *by_owner
            .entry(o.clone())
            .or_default()
            .entry(k.clone())
            .or_default()
            .entry(m.clone())
            .or_default() += 1;
    }
    println!(
        "| owner | init steps | alias statics | unported modules | compiled initializers | data symbols | delegations | most (module: items) |\n|---|--:|--:|--:|--:|--:|--:|---|"
    );
    let mut owners: Vec<(&String, &BTreeMap<String, BTreeMap<String, usize>>)> =
        by_owner.iter().collect();
    let total = |v: &BTreeMap<String, BTreeMap<String, usize>>| -> usize {
        v.values().map(|m| m.values().sum::<usize>()).sum()
    };
    owners.sort_by_key(|(_, v)| std::cmp::Reverse(total(v)));
    for (o, kinds) in owners {
        let n = |k: &str| kinds.get(k).map_or(0, |m| m.values().sum::<usize>());
        let mut mods: BTreeMap<&String, usize> = BTreeMap::new();
        for m in kinds.values() {
            for (name, c) in m {
                *mods.entry(name).or_default() += c;
            }
        }
        let mut top: Vec<(&&String, &usize)> = mods.iter().collect();
        top.sort_by_key(|(_, c)| std::cmp::Reverse(**c));
        println!(
            "| {o} | {} | {} | {} | {} | {} | {} | {} |",
            n("init-step"),
            n("alias"),
            n("unported-module"),
            n("compiled-initializer"),
            n("data"),
            n("delegation"),
            top.iter()
                .take(4)
                .map(|(m, c)| format!("{m}: {c}"))
                .collect::<Vec<_>>()
                .join(", ")
        );
    }
    let tsv: String = rows
        .iter()
        .map(|(k, o, m, s, c)| format!("{k}\t{o}\t{m}\t{s}\t{c}\n"))
        .collect();
    let path = tmp.join("startup-gap.tsv");
    std::fs::write(&path, tsv).map_err(|e| e.to_string())?;
    println!(
        "\nall items (kind, owner, module, symbol, crate whose glue needs it): {}",
        path.display()
    );
    Ok(())
}

/// One hit of a cold-tail trace.
#[derive(Debug, PartialEq)]
struct Hit {
    sym: String,
    /// The first run, CLOCK_REALTIME ns (0 when the trace has no time).
    ns: u128,
    /// The process (0 when the trace has no pid).
    pid: u32,
    /// The archive module initializer running then (its module), if any.
    init: Option<String>,
}

/// The hit lines of a cold-tail trace: `symbol`, then optionally `<TAB>ns`, `<TAB>pid` and
/// `<TAB>initializing module` (`-` for none); `#` lines are process headers.
fn parse_hits(text: &str) -> Vec<Hit> {
    text.lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(|l| {
            let mut f = l.split('\t');
            let sym = f.next().unwrap_or_default().to_string();
            let ns = f.next().and_then(|n| n.trim().parse().ok()).unwrap_or(0);
            let pid = f.next().and_then(|n| n.trim().parse().ok()).unwrap_or(0);
            let init = f
                .next()
                .map(str::trim)
                .filter(|m| !m.is_empty() && *m != "-")
                .map(String::from);
            Hit { sym, ns, pid, init }
        })
        .collect()
}

/// The process headers of a cold-tail trace (`#<pid><TAB><argv>`): pid -> the module the process
/// elaborated, from the first `.lean` argument (`.../Init/Prelude.lean` is `Init.Prelude`, a
/// Lake source under `lake/` is named from below it).
fn trace_modules(text: &str) -> BTreeMap<u32, String> {
    let mut out = BTreeMap::new();
    for l in text.lines() {
        let Some(rest) = l.strip_prefix('#') else {
            continue;
        };
        let Some((pid, argv)) = rest.split_once('\t') else {
            continue;
        };
        let Ok(pid) = pid.trim().parse::<u32>() else {
            continue;
        };
        let Some(file) = argv.split_whitespace().find(|a| a.ends_with(".lean")) else {
            continue;
        };
        out.insert(pid, module_of_source(file));
    }
    out
}

/// The module of a library source path: the part below the last `src/lean/` (or `lake/`, for
/// Lake's sources), dots for slashes, without `.lean`.
fn module_of_source(file: &str) -> String {
    let rel = file
        .rsplit_once("/lake/")
        .or_else(|| file.rsplit_once("/src/lean/"))
        .or_else(|| file.rsplit_once("/src/"))
        .map_or(file, |(_, r)| r);
    rel.trim_end_matches(".lean").replace('/', ".")
}

/// The symbols Rust ports define: those a `port` block of a crate's export glue names (the full
/// form, `_redArg` and boxed wrappers alike).
fn ported_symbols(root: &Path) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return out;
    };
    for dir in dirs.flatten() {
        let Ok(text) = std::fs::read_to_string(dir.path().join("src/gen/exports.rs")) else {
            continue;
        };
        out.extend(ported_in(&text));
    }
    out
}

/// [`ported_symbols`] of one export glue file: in each `port "<declaration>" = … { … }` block, the
/// symbol each line defines: `fn <symbol>(…)` (an `l_` name, or the declaration's `@[export]`
/// name), `red_arg <symbol>(…)` and `boxed <symbol>;` (the reduced-arity and boxed entries the
/// glue generates with the port).
fn ported_in(text: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let mut depth: Option<usize> = None;
    for line in text.lines() {
        let indent = line.len() - line.trim_start().len();
        let t = line.trim();
        match depth {
            None if t.starts_with("port \"") && t.ends_with('{') => depth = Some(indent),
            Some(d) if t == "}" && indent == d => depth = None,
            Some(_) => {
                let Some((kw, rest)) = t.split_once(' ') else {
                    continue;
                };
                if !matches!(kw, "fn" | "red_arg" | "boxed") {
                    continue;
                }
                let end = rest
                    .find(|c: char| !(c.is_alphanumeric() || c == '_'))
                    .unwrap_or(rest.len());
                if end > 0 {
                    out.insert(rest[..end].to_string());
                }
            }
            None => {}
        }
    }
    out
}

/// The symbols of `hits` (one per line in the trace files; an original's `slean_lean_<symbol>`
/// counted as `<symbol>`) grouped by lane and module through `index` (symbol -> module).
fn group_hits(
    hits: &BTreeSet<String>,
    index: &BTreeMap<String, (String, char)>,
) -> BTreeMap<String, BTreeMap<String, Vec<String>>> {
    let mut out: BTreeMap<String, BTreeMap<String, Vec<String>>> = BTreeMap::new();
    for h in hits {
        let s = h.strip_prefix("slean_lean_").unwrap_or(h);
        let (owner, module) = match index.get(s) {
            Some((m, _)) => (crate::porting::owner(m).to_string(), m.clone()),
            None => ("(not Init's or Std's)".to_string(), "-".to_string()),
        };
        out.entry(owner)
            .or_default()
            .entry(module)
            .or_default()
            .push(s.to_string());
    }
    out
}

/// spec 002 FR30: `link-check --hits FILE...`: the Init and Std functions a traced zero-C run
/// executed from the cold tail (`xtask slean --cold-tail --cold-tail-trace`, its files
/// `SLEAN_LOG=cold-tail-trace=<file>.<pid>`), by lane and module, written to
/// target/link-check/bootstrap.tsv (owner, module, symbol).
fn hits_report(
    root: &Path,
    ports_from: Option<&Path>,
    files: &[PathBuf],
    built: Option<&Path>,
) -> Result<(), String> {
    if files.is_empty() {
        return Err("link-check --hits: name the trace files".into());
    }
    // symbol -> its earliest first run (CLOCK_REALTIME ns; 0 when the trace has no time) outside
    // the process elaborating the symbol's own module, whose in-memory IR serves it (a macro, a
    // splitter or a specialization run right after its definition).
    let lib = root.join("target/slean/lib");
    let index = symbol_index(
        &["libInit.rsp", "libStd.rsp", "libInitStdOriginals.rsp"]
            .map(|r| lib.join(r))
            .into_iter()
            .filter(|r| r.is_file())
            .collect::<Vec<_>>(),
    )?;
    // --ports-from DIR: another checkout's ports (what a branch would leave of this closure).
    let ported = ported_symbols(ports_from.unwrap_or(root));
    let mut first: BTreeMap<String, u128> = BTreeMap::new();
    let (mut own, mut already, mut in_init) = (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
    for f in files {
        let text = std::fs::read_to_string(f).map_err(|e| format!("{}: {e}", f.display()))?;
        let modules = trace_modules(&text);
        for Hit { sym, ns, pid, init } in parse_hits(&text) {
            // Run by an archive module initializer: a module a stage0-free build leaves unported
            // has no initializer, its constants coming from its IR when first used.
            if init.is_some() {
                in_init.insert(sym);
                continue;
            }
            let base = sym.strip_prefix("slean_lean_").unwrap_or(&sym);
            let base = base.strip_suffix("___boxed").unwrap_or(base);
            if ported.contains(base) {
                already.insert(sym);
                continue;
            }
            let module = index.get(base).map(|(m, _)| m.as_str());
            if module.is_some() && modules.get(&pid).map(String::as_str) == module {
                own.insert(sym);
                continue;
            }
            let e = first.entry(sym).or_insert(ns);
            *e = (*e).min(ns);
        }
    }
    own.retain(|s| !first.contains_key(s));
    in_init.retain(|s| !first.contains_key(s) && !already.contains(s) && !own.contains(s));
    println!(
        "link-check --hits: {} already ported, {} run only in their own module's process (its in-memory IR serves them), {} only by archive module initializers",
        already.len(),
        own.len(),
        in_init.len()
    );
    let mut hits: BTreeSet<String> = first.keys().cloned().collect();
    // --built DIR (the library build's `lib/lean`): only the functions first run before their
    // module's `.slean` was written, which the build's own IR could not have served.
    if let Some(dir) = built {
        let all = hits.len();
        hits.retain(|h| {
            let s = h.strip_prefix("slean_lean_").unwrap_or(h);
            let Some((m, _)) = index.get(s) else {
                return true;
            };
            let path = dir.join(format!("{}.slean", m.replace('.', "/")));
            let Ok(written) = std::fs::metadata(&path).and_then(|md| md.modified()) else {
                return true;
            };
            let written = written
                .duration_since(std::time::UNIX_EPOCH)
                .map_or(0, |d| d.as_nanos());
            first.get(h).is_none_or(|&ns| ns < written)
        });
        println!(
            "link-check --hits: {} of {all} executed functions ran before their module's .slean was written ({})",
            hits.len(),
            dir.display()
        );
    }
    let grouped = group_hits(&hits, &index);
    let total: usize = grouped
        .values()
        .flat_map(|m| m.values())
        .map(Vec::len)
        .sum();
    println!(
        "link-check --hits: {total} functions of the cold tail executed ({} trace files)\n\n| owner | functions | modules | most |\n|---|--:|--:|---|",
        files.len()
    );
    let mut rows: Vec<_> = grouped.iter().collect();
    rows.sort_by_key(|(_, m)| std::cmp::Reverse(m.values().map(Vec::len).sum::<usize>()));
    let mut tsv = String::new();
    for (owner, mods) in rows {
        let mut top: Vec<(&String, usize)> = mods.iter().map(|(m, v)| (m, v.len())).collect();
        top.sort_by_key(|(_, n)| std::cmp::Reverse(*n));
        println!(
            "| {owner} | {} | {} | {} |",
            mods.values().map(Vec::len).sum::<usize>(),
            mods.len(),
            top.iter()
                .take(3)
                .map(|(m, n)| format!("{m} {n}"))
                .collect::<Vec<_>>()
                .join(", ")
        );
        for (m, syms) in mods {
            for s in syms {
                tsv.push_str(&format!("{owner}\t{m}\t{s}\n"));
            }
        }
    }
    let out = root.join("target/link-check");
    std::fs::create_dir_all(&out).map_err(|e| e.to_string())?;
    std::fs::write(out.join("bootstrap.tsv"), tsv).map_err(|e| e.to_string())?;
    println!("\nlink-check --hits: target/link-check/bootstrap.tsv");
    Ok(())
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let value = |flag: &str| {
        args.iter()
            .position(|a| a == flag)
            .and_then(|i| args.get(i + 1))
            .cloned()
    };
    if let Some(dir) = value("--downstream") {
        let root = crate::util::repo_root();
        let lean_c = value("--lean-c")
            .map(PathBuf::from)
            .unwrap_or_else(|| root.join("target/lean4/build/release/stage1/lib/temp"));
        let refs_out = value("--refs-out").map(PathBuf::from);
        return downstream_report(&root, Path::new(&dir), &lean_c, refs_out.as_deref());
    }
    // spec 002 FR30: `--hits FILE...`: the cold-tail functions a traced run executed
    // (`--cold-tail-trace`), by lane and module: the bootstrap closure a stage0-free build ports.
    if let Some(i) = args.iter().position(|a| a == "--hits") {
        let files: Vec<PathBuf> = args[i + 1..]
            .iter()
            .take_while(|a| !a.starts_with("--"))
            .map(PathBuf::from)
            .collect();
        let root = crate::util::repo_root();
        return hits_report(
            &root,
            value("--ports-from").map(PathBuf::from).as_deref(),
            &files,
            value("--built").map(PathBuf::from).as_deref(),
        );
    }
    let run_tests = args.iter().any(|a| a == "--run-tests");
    let discover = args.iter().any(|a| a == "--discover");
    let startup_gap = args.iter().any(|a| a == "--startup-gap");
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
    // spec 002 FR29: `--init-std` also leaves out Init's and Std's compiled code, so what is left
    // unresolved is the zero-C work: the Init and Std code Rust still calls, by lane.
    let init_std = args.iter().any(|a| a == "--init-std");
    let link = NoImplLink::capture(&root, &profile, init_std)?;
    let tmp = std::env::temp_dir().join(format!("slean-link-check-{}", std::process::id()));
    std::fs::create_dir_all(&tmp).map_err(|e| e.to_string())?;
    // The run's directory goes when link-check returns, its reports copied to
    // target/link-check/ first; `--keep` keeps it (the all-Rust toolchains in it included).
    let _cleanup = TmpRun {
        tmp: tmp.clone(),
        reports: root.join("target/link-check"),
        keep: args.iter().any(|a| a == "--keep"),
    };
    let (ok, stderr) = link.link(&tmp.join("slean"), &["-Wl,--error-limit=0".into()])?;
    // The linker's report, kept beside unresolved.tsv: its `>>> referenced by` lines name the
    // Rust function (or generated glue) behind each unresolved symbol.
    std::fs::write(tmp.join("link-stderr.txt"), &stderr).map_err(|e| e.to_string())?;
    let mut undefined = undefined_symbols(&stderr);
    if !ok && undefined.is_empty() {
        return Err(format!(
            "link-check: the link failed without an undefined symbol:\n{}",
            stderr.lines().take(30).collect::<Vec<_>>().join("\n")
        ));
    }
    // spec 002 FR28/FR29: a swapped module's forwarders (`forward [...]`), alias statics and
    // original-computed globals reach its compiled original at run time (`original_addr`), not at
    // link time, so the link never names them; an all-Rust binary aborts on each. They are
    // unported as surely as an unresolved symbol (runtime's catch, Dec 15).
    // Only those Rust code reaches count: a forwarder that only another compiled original calls
    // has no caller once no original is linked.
    let referenced = rust_referenced_symbols(&root);
    let forwarded = forwarded_symbols(&root, init_std);
    let forwarded_module: BTreeMap<String, String> = forwarded
        .iter()
        .filter(|(_, s)| referenced.contains(s))
        .map(|(m, s)| (s.clone(), m.clone()))
        .collect();
    let n_forwarded = forwarded_module
        .keys()
        .filter(|s| !undefined.contains(*s))
        .count();
    undefined.extend(forwarded_module.keys().cloned());
    let head = Command::new("git")
        .args(["rev-parse", "--short=8", "HEAD"])
        .current_dir(&root)
        .output()
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_default();
    let without = if init_std {
        "Lean's compiled implementation, Init's and Std's included"
    } else {
        "Lean's compiled implementation"
    };
    if ok && undefined.is_empty() {
        println!("link-check at {head}: slean links without {without}");
        // spec 040 FR36: a clean link still leaves the run-time lookups (init steps, alias
        // statics, delegations to originals), which --startup-gap reports and --discover and
        // --run-tests reach by running the binary (the link went clean at 1ddb61cf, Dec 12).
        if !continue_after_clean_link(startup_gap, discover, run_tests) {
            return Ok(());
        }
    }
    let index = if init_std {
        symbol_index(
            &["libInit.rsp", "libStd.rsp", "libInitStdOriginals.rsp"]
                .map(|r| lib.join(r))
                .into_iter()
                .filter(|r| r.is_file())
                .collect::<Vec<_>>(),
        )?
    } else {
        symbol_index(&[lib.join("libLean.rsp"), lib.join("libLeanOriginals.rsp")])?
    };
    // A symbol no compiled object of the build names (a compiler-made helper only Rust's generated
    // code reaches, once no original is linked) is attributed by the IR of the toolchain's library:
    // the module whose IR declares it.
    let unattributed = undefined
        .iter()
        .any(|s| !index.contains_key(s) && !forwarded_module.contains_key(s));
    let ir_modules = if unattributed {
        ir_symbol_modules(&root.join("target/slean-toolchain/lib/lean"))
    } else {
        BTreeMap::new()
    };
    let module_of = |s: &str| -> Option<String> {
        index
            .get(s)
            .map(|(m, _)| m.clone())
            .or_else(|| forwarded_module.get(s).cloned())
            .or_else(|| {
                let base = s.strip_suffix("___boxed").unwrap_or(s);
                ir_modules.get(base).cloned()
            })
    };
    let owner_of = |s: &str| {
        module_of(s)
            .map(|m| crate::porting::owner(&m).to_string())
            .unwrap_or_else(|| "(not Lean's)".into())
    };
    // owner -> module -> symbols
    let mut by_owner: BTreeMap<String, BTreeMap<String, usize>> = BTreeMap::new();
    for s in &undefined {
        let module = module_of(s).unwrap_or_else(|| "(not Lean's)".to_string());
        *by_owner
            .entry(owner_of(s))
            .or_default()
            .entry(module)
            .or_default() += 1;
    }
    println!(
        "link-check at {head}: {} unresolved symbols without {without} ({n_forwarded} of them reached only through a swapped module's forwarders, alias statics or original globals)\n\n| owner | symbols | modules | most |\n|---|--:|--:|---|",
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
    // Every unresolved symbol with its owner and module, for each owner's own list (the
    // coordinator, Dec 11: one run, sliced per owner, instead of a relink per `--owner`).
    let all: String = {
        let mut rows: Vec<(String, String, &String)> = undefined
            .iter()
            .map(|s| (owner_of(s).to_string(), module_of(s).unwrap_or_default(), s))
            .collect();
        rows.sort();
        rows.iter()
            .map(|(o, m, s)| format!("{o}\t{m}\t{s}\n"))
            .collect()
    };
    std::fs::write(tmp.join("unresolved.tsv"), all).map_err(|e| e.to_string())?;
    println!(
        "\nall unresolved symbols (owner, module, symbol): {}",
        tmp.join("unresolved.tsv").display()
    );
    println!(
        "the linker's report (who references each symbol): {}",
        tmp.join("link-stderr.txt").display()
    );
    if startup_gap {
        return startup_gap_report(&root, &tmp, &head, &undefined, &index);
    }
    // `--owner NAME`: that owner's unresolved symbols, by module.
    if let Some(who) = args
        .iter()
        .position(|a| a == "--owner")
        .and_then(|i| args.get(i + 1))
    {
        let mut mine: Vec<(String, &String)> = undefined
            .iter()
            .filter(|s| owner_of(s) == *who)
            .map(|s| (index.get(s).map_or(String::new(), |(m, _)| m.clone()), s))
            .collect();
        mine.sort();
        println!("\n{who}'s unresolved symbols (module, symbol):");
        for (m, s) in mine {
            println!("{m}\t{s}");
        }
    }
    if discover {
        let stubs = args.iter().any(|a| a == "--stubs");
        return discover_run(
            &root, &tmp, &link, &undefined, &index, sample, stubs, &owner_of,
        );
    }
    // spec 002 FR30: `--b0 DIR`: B0 (`xtask bootstrap`), its unported functions compiled just in time.
    if let Some(out) = value("--b0") {
        let syms: Vec<(String, char)> = undefined
            .iter()
            .map(|s| (s.clone(), index.get(s).map_or('T', |(_, t)| *t)))
            .collect();
        let data: Vec<&String> = syms
            .iter()
            .filter(|(s, t)| !is_initializer(s) && !matches!(t, 'T' | 't' | 'W' | 'w'))
            .map(|(s, _)| s)
            .collect();
        let funcs = syms
            .iter()
            .filter(|(s, t)| !is_initializer(s) && matches!(t, 'T' | 't' | 'W' | 'w'))
            .count();
        std::fs::write(
            tmp.join("b0-data.txt"),
            data.iter().map(|s| format!("{s}\n")).collect::<String>(),
        )
        .map_err(|e| e.to_string())?;
        let bin = build_b0(&root, &tmp, &link, &syms, Path::new(&out), &index)?;
        println!(
            "\nB0: {} (functions compiled just in time: {funcs}; initializers: {}; data with no Rust value, null until ported: {}, listed in {})",
            bin.display(),
            syms.iter().filter(|(s, _)| is_initializer(s)).count(),
            data.len(),
            tmp.join("b0-data.txt").display()
        );
        return Ok(());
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
        .env(
            "XDG_CACHE_HOME",
            crate::util::cache_home_owning(&work.join("cache-home"), &["images"])?,
        )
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
    // What each failing test died of first, ranked: the list owners fix in parallel.
    let mut first: BTreeMap<String, (usize, String)> = BTreeMap::new();
    let mut unnamed = 0;
    for r in results.iter().filter(|r| r["status"] != "pass") {
        match first_failure(r["detail"].as_str().unwrap_or("")) {
            Some(f) => {
                let e = first
                    .entry(f)
                    .or_insert_with(|| (0, r["id"].as_str().unwrap_or("").to_string()));
                e.0 += 1;
            }
            None => unnamed += 1,
        }
    }
    let mut ranked: Vec<(String, (usize, String))> = first.into_iter().collect();
    ranked.sort_by_key(|(_, (n, _))| std::cmp::Reverse(*n));
    println!(
        "\nfirst failure per failing test ({} named, {unnamed} with a different output only):\n\n| tests | first failure | owner | example test |\n|--:|---|---|---|",
        ranked.iter().map(|(_, (n, _))| n).sum::<usize>()
    );
    for (f, (n, example)) in ranked.iter().take(40) {
        let owner = match f.split_once(' ') {
            Some(("stub" | "original", sym)) => {
                owner_of(sym.strip_prefix("slean_lean_").unwrap_or(sym))
            }
            Some((_, loc)) => loc
                .strip_prefix("crates/")
                .and_then(|p| p.split('/').next())
                .map_or_else(String::new, |c| format!("(crate {c})")),
            None => String::new(),
        };
        println!("| {n} | {f} | {owner} | {example} |");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    /// spec 002 FR30: a cold-tail trace line is a symbol and, after a tab, its first run.
    #[test]
    fn a_trace_line_is_a_symbol_and_its_first_run() {
        let hit = |sym: &str, ns, pid, init: Option<&str>| super::Hit {
            sym: sym.into(),
            ns,
            pid,
            init: init.map(String::from),
        };
        assert_eq!(
            super::parse_hits(
                "#7\tlean /s/src/lean/Init/Core.lean\nl_a\t17\t7\t-\nl_c\t18\t7\tInit.Data.Float\nl_b\n\n"
            ),
            vec![
                hit("l_a", 17, 7, None),
                hit("l_c", 18, 7, Some("Init.Data.Float")),
                hit("l_b", 0, 0, None)
            ]
        );
        let m = super::trace_modules(
            "#7\tlean -R /s/src/lean /s/src/lean/Init/Core.lean -o x\n#8\tlean /s/src/lean/lake/Lake/Load.lean\n",
        );
        assert_eq!(m[&7], "Init.Core");
        assert_eq!(m[&8], "Lake.Load");
    }

    /// spec 002 FR30: the symbols a `port` block of the export glue names are Rust's; a forwarded
    /// one is not.
    #[test]
    fn a_port_block_names_the_symbols_rust_defines() {
        let glue = "export! {\n    module m = \"M\";\n    forward [\n        l_fwd(x0: O) -> O,\n    ]\n    port \"f\" = crate::f {\n        fn l_f(x0: _ O) -> _ O;\n        red_arg l_f___redArg(x0);\n        boxed l_f___boxed;\n    }\n    port \"String.Internal.trimImpl\" = crate::trim {\n        fn lean_string_trim(x0: O) -> O;\n    }\n}\n";
        let p = super::ported_in(glue);
        let want = ["l_f", "l_f___redArg", "l_f___boxed", "lean_string_trim"];
        assert_eq!(p, want.into_iter().map(String::from).collect(), "{p:?}");
    }

    /// spec 002 FR29: only the symbols Rust code names count (a forwarder only originals call has no
    /// caller in an all-Rust binary).
    #[test]
    fn only_rust_s_named_symbols_count() {
        let mut out = std::collections::BTreeSet::new();
        super::symbols_named_in(
            "    forward [\n        l_fwd(O) -> O;\n    ];\n    aliases [l_al];\n    fn f(a: O) -> O = \"l_used\";\n",
            true,
            &mut out,
        );
        super::symbols_named_in("pap fn p() -> Closure = \"l_pap\" / 2;", false, &mut out);
        assert_eq!(
            out.into_iter().collect::<Vec<_>>(),
            vec!["l_pap".to_string(), "l_used".to_string()]
        );
    }

    /// spec 002 FR29: the glue's forwarders, alias statics and original globals count as unported
    /// (they reach the compiled original at run time, so the link never names them).
    #[test]
    fn the_glue_s_forwarders_count_as_unported() {
        let text = "lean_obj::export! {\n    module init_core = \"Init.Core\";\n    forward [\n        \
                    l_And_elim(O, O) -> O; // And.elim\n    ];\n    aliases [l_a, l_b];\n    \
                    globals [];\n    global l_c = crate::gen_constants::c_l_c;\n}\n";
        let got = super::glue_forwarded(text);
        assert_eq!(
            got,
            vec![
                ("Init.Core".to_string(), "l_And_elim".to_string()),
                ("Init.Core".to_string(), "l_a".to_string()),
                ("Init.Core".to_string(), "l_b".to_string()),
            ]
        );
    }

    /// spec 002 FR28/FR29: a global that the module's init steps store from a ported initFn is
    /// computed in Rust: only the globals the original's initializer computes (no step, or a step
    /// whose function is a forwarder to the original) are reached in it.
    #[test]
    fn globals_a_ported_init_step_stores_are_rust_s() {
        let text = "lean_obj::export! {\n    module m = \"Lean.M\";\n    forward [\n        \
                    l_initFn_b() -> O;\n    ];\n    aliases [];\n    \
                    globals [l_a, l_b, l_c];\n    \
                    init_steps runtime [init l_initFn_a -> l_a, init l_initFn_b -> l_b, constant l_c];\n    \
                    port \"M.initFn_a\" = crate::m::init_fn_a {\n        \
                    fn l_initFn_a(x0: void) -> eio O;\n    }\n}\n";
        assert_eq!(
            super::glue_forwarded(text),
            vec![
                ("Lean.M".to_string(), "l_initFn_b".to_string()),
                ("Lean.M".to_string(), "l_b".to_string()),
                ("Lean.M".to_string(), "l_c".to_string()),
            ]
        );
    }

    /// spec 002 FR31: an original's renamed definition (`slean_lean_<symbol>`) indexes the
    /// unprefixed symbol under its module, without replacing a module's own definition.
    #[test]
    fn an_original_s_renamed_symbol_names_its_module() {
        let mut index: BTreeMap<String, (String, char)> = [
            (
                "slean_lean_l_Array_instFunctor",
                "Init.Data.Array.Basic",
                'D',
            ),
            ("slean_lean_l_Nat_gcd", "Init.Data.Nat.Gcd", 'T'),
            ("l_Nat_gcd", "Rust", 'T'),
        ]
        .into_iter()
        .map(|(s, m, k)| (s.to_string(), (m.to_string(), k)))
        .collect();
        super::index_unprefixed(&mut index);
        assert_eq!(index["l_Array_instFunctor"].0, "Init.Data.Array.Basic");
        assert_eq!(index["l_Nat_gcd"].0, "Rust");
    }

    /// spec 002 FR30: traced cold-tail functions group by lane and module; an original's
    /// `slean_lean_` name counts as its symbol, and an unknown one is not Init's or Std's.
    #[test]
    fn traced_functions_group_by_lane_and_module() {
        let index: BTreeMap<String, (String, char)> = [
            ("l_List_foldl", "Init.Prelude"),
            ("l_Nat_gcd", "Init.Data.Nat.Gcd"),
        ]
        .into_iter()
        .map(|(s, m)| (s.to_string(), (m.to_string(), 'T')))
        .collect();
        let hits: BTreeSet<String> = ["slean_lean_l_List_foldl", "l_Nat_gcd", "lean_foo"]
            .into_iter()
            .map(String::from)
            .collect();
        let g = super::group_hits(&hits, &index);
        let prelude = crate::porting::owner("Init.Prelude");
        assert_eq!(g[prelude]["Init.Prelude"], vec!["l_List_foldl".to_string()]);
        let gcd = crate::porting::owner("Init.Data.Nat.Gcd");
        assert_eq!(g[gcd]["Init.Data.Nat.Gcd"], vec!["l_Nat_gcd".to_string()]);
        assert_eq!(
            g["(not Init's or Std's)"]["-"],
            vec!["lean_foo".to_string()]
        );
    }

    use super::*;

    /// spec 040 FR27: no stub stands beside a kept Init or Std original (a duplicate symbol in the
    /// stubbed relink); the unresolved symbols and the other originals get stubs (positive
    /// controls).
    #[test]
    fn stubs_skip_the_kept_std_originals() {
        let mut index = BTreeMap::new();
        index.insert(
            "slean_lean_l_Std_Tactic_BVDecide_Reflect_verifyBVExpr".to_string(),
            ("Std.Tactic.BVDecide.Reflect".to_string(), 'T'),
        );
        index.insert(
            "slean_lean_l_Lean_f".to_string(),
            ("Lean.AddDecl".to_string(), 'T'),
        );
        let undefined: BTreeSet<String> = ["l_Lean_g".to_string()].into_iter().collect();
        let names: Vec<String> = stub_symbols(&undefined, &index)
            .into_iter()
            .map(|(s, _)| s)
            .collect();
        assert_eq!(
            names,
            vec!["l_Lean_g".to_string(), "slean_lean_l_Lean_f".to_string()]
        );
    }

    /// spec 040 FR27: the all-Rust link keeps libLeanOriginals.a's Init and Std members (the
    /// originals a Rust swap of a Std module still delegates to, e.g. verifyBVExpr) and drops its
    /// Lean, Lake and LeanExport ones.
    #[test]
    fn the_all_rust_link_keeps_the_init_and_std_originals() {
        let rsp = "\"/o/orig/Lean.AddDecl.o\"\n\"/o/orig/Std.Tactic.BVDecide.Reflect.o\"\n\"/o/orig/Lake.Load.o\"\n\"/o/orig/Init.Data.Foo.o\"\n\"/o/orig/LeanExport.Parse.o\"\n";
        assert_eq!(
            kept_originals(rsp),
            vec![
                "/o/orig/Std.Tactic.BVDecide.Reflect.o",
                "/o/orig/Init.Data.Foo.o"
            ]
        );
    }

    /// spec 040 FR36: the start-up gap reads each generated module block's alias statics (looked
    /// up by name at run time) and counts the globals it shares into the originals.
    #[test]
    fn startup_gap_reads_aliases_and_shared_globals() {
        let text = "lean_obj::export! {\n    module lean_a = \"Lean.A\";\n    forward [\n    ];\n    aliases [l_Lean_A_x, l_Lean_A_y];\n    globals [l_Lean_A_g];\n    scalar_globals [l_Lean_A_s: u8];\n    init_steps runtime [init l_Lean_A_initFn -> l_Lean_A_g] meta [];\n}\n\nlean_obj::export! {\n    module lean_b = \"Lean.B\";\n    aliases [];\n    globals [];\n    scalar_globals [];\n}\n";
        let g = glue_modules_of("slean-x", text);
        assert_eq!(g.len(), 2);
        assert_eq!(
            (g[0].krate.as_str(), g[0].module.as_str()),
            ("slean-x", "Lean.A")
        );
        assert_eq!(g[0].aliases, ["l_Lean_A_x", "l_Lean_A_y"]);
        assert_eq!(g[0].shared, 2);
        assert_eq!(g[0].init_fns, ["l_Lean_A_initFn"]);
        assert_eq!(g[1].module, "Lean.B");
        assert!(g[1].aliases.is_empty());
        assert_eq!(g[1].shared, 0);
    }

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
        // `port::resolve`'s form (an init step resolved by name).
        assert_eq!(
            missing_originals("+slean: l_Lean_reg__1 is not linked\n"),
            vec!["l_Lean_reg__1".to_string()]
        );
    }

    /// spec 040 FR27: a failing test is ranked by what it died of first, in output order: a stub,
    /// a missing original (each message form), a Rust panic with its message, a C++ exception;
    /// output differences alone name nothing.
    #[test]
    fn first_failures_are_read_in_output_order() {
        let d = "+slean: missing compiled original global l_Lean_inst (alias dummy)\n+slean: l_Lean_reg__1 is not linked\n+slean stub: l_Lean_f\n";
        assert_eq!(first_failure(d).as_deref(), Some("original l_Lean_reg__1"));
        assert_eq!(
            first_failure("+slean stub: l_Lean_f\n+slean: the original of l_x (slean_lean_l_x) is not linked\n").as_deref(),
            Some("stub l_Lean_f")
        );
        assert_eq!(
            first_failure("slean: the original of l_x (slean_lean_l_x) is not linked\n").as_deref(),
            Some("original l_x")
        );
        assert_eq!(
            first_failure("+slean: slean_lean_l_y is not linked\n").as_deref(),
            Some("original l_y")
        );
        assert_eq!(
            first_failure("+slean: Rust panic in thread 'main': panicked at crates/slean-a/src/b.rs:3:5:\n+not a LeanEnvironment\n").as_deref(),
            Some("panic crates/slean-a/src/b.rs:3:5: not a LeanEnvironment")
        );
        assert_eq!(
            first_failure("terminate called after throwing an instance of 'lean::exception'\n  what():  not an IO.Ref\n").as_deref(),
            Some("abort not an IO.Ref")
        );
        assert_eq!(first_failure("-expected\n+actual\n"), None);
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

    /// spec 040 FR27: a stub's `IO` success is `EST.Out.ok ()` as v4.36 lays it out, one object
    /// field (m_other 1, 16 bytes, tag 0), in both stub libraries; the earlier two-field object
    /// made `decode_est_out` panic on every stubbed `IO` function the log-mode probe reached.
    #[test]
    fn stub_io_success_is_a_one_field_est_out() {
        let syms = [("l_Lean_f".to_string(), 'T')];
        for src in [stubs_source(&syms), stubs_log_source(&syms)] {
            let pat = "IoOk = IoOk([";
            let start = src.find(pat).expect("the IO success object") + pat.len();
            let word = src[start..]
                .split(',')
                .next()
                .unwrap()
                .trim()
                .replace('_', "");
            let header = u64::from_str_radix(word.trim_start_matches("0x"), 16).unwrap();
            // m_rc (bits 0-31), m_cs_sz (32-47), m_other = number of object fields (48-55),
            // m_tag (56-63)
            assert_eq!(header & 0xffff_ffff, 0, "persistent: {src}");
            assert_eq!((header >> 32) & 0xffff, 16, "header and one field: {src}");
            assert_eq!((header >> 48) & 0xff, 1, "one object field: {src}");
            assert_eq!(header >> 56, 0, "tag 0 (ok): {src}");
        }
    }
}

#[cfg(test)]
mod compiled_initializer_tests {
    /// spec 040 FR36: a swapped module without `init_steps` is recorded (its glue runs the
    /// compiled initializer), one with them is not (positive control).
    #[test]
    fn modules_without_init_steps_are_found() {
        let text = "export! {\n    module M = \"Lean.A\";\n    init_steps runtime [init l_Lean_A_initFn -> l_Lean_A_x, builtin l_Lean_A_reg_docString__1 \"Lean.A.f\" DocString] meta [];\n    module N = \"Lean.B\";\n    aliases [l_Lean_B_y];\n}\n";
        let g = super::glue_modules_of("slean-x", text);
        let a = g.iter().find(|m| m.module == "Lean.A").unwrap();
        let b = g.iter().find(|m| m.module == "Lean.B").unwrap();
        assert!(a.init_steps && !b.init_steps, "{g:?}");
        // A builtin registration is kept with its declaration and kind (the registry decides).
        assert!(a.init_fns.iter().any(|f| f == "l_Lean_A_initFn"), "{g:?}");
        assert!(
            a.builtins
                .iter()
                .any(|(s, d, k)| s == "l_Lean_A_reg_docString__1"
                    && d == "Lean.A.f"
                    && k == "DocString"),
            "{g:?}"
        );
    }
}

/// The builtin registry the Rust attributes fill (`#[builtin_x(…)]` / `#[lean_obj::builtin_x(…)]`
/// outside generated code, lean-obj-macros/src/builtin.rs): (module, decl, kind). The module is
/// `lean_src`'s path; every keyed attribute registers `Declare` (`builtin_doc` does not), the bare
/// `doc` flag `DocString`, `range` with `selection` `DeclRange`; simproc-style attributes their
/// own kinds (all of a family counted, so a step is never flagged wrongly).
/// The glue's builtin steps with each one's registry kind: `kind` for the first step of that
/// kind of its declaration, `kind#n` for the n-th after it (spec 002 FR19's ordinals: a
/// declaration Lean registers under several keys has one Declare step per key).
pub(crate) fn with_ordinals(
    steps: &[(String, String, String)],
) -> Vec<(&String, &String, &String, String)> {
    let mut seen: std::collections::HashMap<(&str, &str), u32> = std::collections::HashMap::new();
    steps
        .iter()
        .map(|(sym, decl, kind)| {
            let n = seen.entry((decl.as_str(), kind.as_str())).or_insert(0);
            // A later doc string or ranges step re-registers the declaration's (lean-obj's
            // `builtin::find`): its ordinal-0 entry covers it.
            let ord_kind = if *n == 0 || matches!(kind.as_str(), "DocString" | "DeclRange") {
                kind.clone()
            } else {
                format!("{kind}#{n}")
            };
            *n += 1;
            (sym, decl, kind, ord_kind)
        })
        .collect()
}

pub(crate) fn builtin_registry(root: &Path) -> BTreeSet<(String, String, String)> {
    let mut out = BTreeSet::new();
    let mut files = vec![];
    crate::util::walk(&root.join("crates"), &mut files);
    for f in files.iter().filter(|f| {
        // Generated sources are skipped but the generated constants, which carry the
        // attributes of the constants Lean registers (`abi-gen --constants`).
        f.extension().is_some_and(|e| e == "rs")
            && (!f.components().any(|c| c.as_os_str() == "gen")
                || f.file_name().is_some_and(|n| n == "constants.rs"))
    }) {
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        out.extend(registry_entries(&text));
    }
    out
}

fn registry_entries(text: &str) -> Vec<(String, String, String)> {
    let mut out = vec![];
    let mut rest = text;
    while let Some(i) = rest.find("#[") {
        rest = &rest[i + 2..];
        let head = rest.trim_start();
        let head = head.strip_prefix("lean_obj::").unwrap_or(head);
        let Some(after) = head.strip_prefix("builtin_") else {
            continue;
        };
        let name: String = after
            .chars()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
            .collect();
        let Some(open) = after.find('(') else {
            continue;
        };
        // The arguments up to the matching parenthesis.
        let mut depth = 0usize;
        let mut end = None;
        for (j, c) in after[open..].char_indices() {
            match c {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth == 0 {
                        end = Some(open + j);
                        break;
                    }
                }
                _ => {}
            }
        }
        let Some(end) = end else { continue };
        let args = &after[open + 1..end];
        let value = |key: &str| -> Option<String> {
            let k = args.find(&format!("{key} = \""))?;
            let v = &args[k + key.len() + 4..];
            v.split_once('"').map(|(s, _)| s.to_string())
        };
        let (Some(decl), Some(src)) = (value("decl"), value("lean_src")) else {
            continue;
        };
        // The registry finds a macro-declared declaration by its name without the macro scope,
        // the name the glue's steps give it (lean-obj's `builtin::find`).
        let decl = decl
            .split_once("._@.")
            .map_or(decl.clone(), |(base, _)| base.to_string());
        let module = src
            .split(':')
            .next()
            .unwrap_or("")
            .trim_end_matches(".lean")
            .trim_start_matches("lake/")
            .replace('/', ".");
        let words: Vec<&str> = args
            .split(|c: char| c == ',' || c == '=' || c.is_whitespace())
            .filter(|w| !w.is_empty())
            .collect();
        let mut kinds: Vec<&str> = match name.as_str() {
            "doc" => vec!["DocString"],
            "simproc" | "dsimproc" => {
                vec!["Declare", "SimprocDecl", "SimprocAttr", "SEvalprocAttr"]
            }
            "cbv_simproc" => vec!["Declare", "CbvSimprocDecl", "CbvSimprocAttr"],
            "grind_propagator" => vec!["Declare", "GrindUpPropagator", "GrindDownPropagator"],
            _ => vec!["Declare"],
        };
        if words.contains(&"doc") {
            kinds.push("DocString");
        }
        if words.contains(&"range") && words.contains(&"selection") {
            kinds.push("DeclRange");
        }
        // `ordinal = "N"`: the attribute's key is the declaration's N-th Declare step.
        let ord: u32 = value("ordinal").and_then(|s| s.parse().ok()).unwrap_or(0);
        for k in kinds {
            let k = if k == "Declare" && ord > 0 {
                format!("Declare#{ord}")
            } else {
                k.to_string()
            };
            out.push((module.clone(), decl.clone(), k));
        }
    }
    out
}

#[cfg(test)]
mod registry_tests {
    /// spec 002 FR19: the n-th step of a kind for a declaration reads the registry entry of
    /// ordinal n (`kind#n`), and an attribute's `ordinal = "N"` registers that one (positive
    /// control: the first step and an attribute without an ordinal are `kind`).
    #[test]
    fn steps_and_attributes_count_by_ordinal() {
        let s = |sym: &str, decl: &str, kind: &str| (sym.into(), decl.into(), kind.into());
        let steps: Vec<(String, String, String)> = vec![
            s("a1", "D", "Declare"),
            s("a2", "D", "DeclRange"),
            s("a3", "D", "Declare"),
            s("b1", "E", "Declare"),
            s("a4", "D", "Declare"),
            // `builtin_doc` re-registering D's ranges: the same entry.
            s("a5", "D", "DeclRange"),
        ];
        let kinds: Vec<String> = super::with_ordinals(&steps)
            .into_iter()
            .map(|(_, _, _, k)| k)
            .collect();
        assert_eq!(
            kinds,
            [
                "Declare",
                "DeclRange",
                "Declare#1",
                "Declare",
                "Declare#2",
                "DeclRange"
            ]
        );
        let text = "#[lean_obj::builtin_term_elab(\"k1\", decl = \"M.d\", lean_src = \"M.lean:1\")]\nfn d() {}\n#[lean_obj::builtin_term_elab(\"k2\", decl = \"M.d\", lean_src = \"M.lean:1\", ordinal = \"1\")]\nfn e() {}\n";
        let e = super::registry_entries(text);
        assert!(e.contains(&("M".into(), "M.d".into(), "Declare".into())));
        assert!(e.contains(&("M".into(), "M.d".into(), "Declare#1".into())));
        assert_eq!(e.len(), 2);
    }

    /// spec 040 FR36: a builtin step is satisfied by a registry entry for (module, decl, kind):
    /// `builtin_doc` with `doc` registers DocString, not Declare; a keyed attribute registers
    /// Declare and, with `range` and `selection`, DeclRange (positive controls: other kinds and
    /// declarations are not registered).
    #[test]
    fn registry_entries_come_from_the_attributes() {
        let text = "#[lean_obj::builtin_doc(decl = \"Lean.Parser.withCache\", lean_src = \"Lean/Parser/Types.lean:572\", doc)]\nfn with_cache() {}\n#[builtin_term_elab(\n    decl = \"Lean.Elab.Term.elabX\",\n    lean_src = \"Lean/Elab/X.lean:10\",\n    range = (1, 2),\n    selection = (3, 4),\n)]\nfn elab_x() {}\n";
        let e = super::registry_entries(text);
        let has = |m: &str, d: &str, k: &str| e.iter().any(|(a, b, c)| a == m && b == d && c == k);
        assert!(
            has("Lean.Parser.Types", "Lean.Parser.withCache", "DocString"),
            "{e:?}"
        );
        assert!(
            !has("Lean.Parser.Types", "Lean.Parser.withCache", "Declare"),
            "{e:?}"
        );
        assert!(
            has("Lean.Elab.X", "Lean.Elab.Term.elabX", "Declare"),
            "{e:?}"
        );
        assert!(
            has("Lean.Elab.X", "Lean.Elab.Term.elabX", "DeclRange"),
            "{e:?}"
        );
        assert!(
            !has("Lean.Elab.X", "Lean.Elab.Term.elabX", "DocString"),
            "{e:?}"
        );
    }
}

/// `--downstream <dir>` (spec 040 FR27): the Lean-core symbols that downstream compiled objects
/// (Mathlib and its packages' `.c`, under `dir`, symlinks followed) call, against what the all-Rust
/// binary provides: a port's function, a glue global, or a swapped module's initializer. Init and
/// Std stay compiled in every binary; any other module's symbol without a Rust provider is missing
/// (the coordinator, Dec 12: downstream code calls `Lean.*` by symbol and nothing checked it).
fn downstream_report(
    root: &Path,
    dir: &Path,
    lean_c: &Path,
    refs_out: Option<&Path>,
) -> Result<(), String> {
    let mut core: BTreeMap<String, String> = BTreeMap::new();
    for f in walk_following(lean_c) {
        if f.extension().is_none_or(|e| e != "c") {
            continue;
        }
        let Ok(rel) = f.strip_prefix(lean_c) else {
            continue;
        };
        let module = rel.with_extension("").to_string_lossy().replace('/', ".");
        let Ok(text) = std::fs::read_to_string(&f) else {
            continue;
        };
        for s in core_definitions(&text) {
            core.insert(s, module.clone());
        }
    }
    if core.is_empty() {
        return Err(format!("no Lean C under {} (--lean-c)", lean_c.display()));
    }
    let provided = rust_provided(root);
    let mut needed: BTreeSet<String> = BTreeSet::new();
    let mut files = 0usize;
    for f in walk_following(dir) {
        if f.extension().is_none_or(|e| e != "c") {
            continue;
        }
        let Ok(text) = std::fs::read_to_string(&f) else {
            continue;
        };
        files += 1;
        needed.extend(references(&text).into_iter().filter(|s| {
            core.get(s).is_some_and(|m| {
                !m.starts_with("Init.") && !m.starts_with("Std.") && m != "Init" && m != "Std"
            })
        }));
    }
    let missing = missing_downstream(&needed, &provided);
    // `--refs-out FILE`: every Lean-core symbol the downstream objects call (module, symbol), the
    // input of abi-gen's downstream exports (compiler-ir, Dec 12).
    if let Some(p) = refs_out {
        let mut t = String::from(
            "# Lean-core symbols downstream compiled objects call (link-check --downstream --refs-out): module, symbol\n",
        );
        for s in &needed {
            t.push_str(&format!("{}\t{s}\n", core[s]));
        }
        std::fs::write(p, t).map_err(|e| format!("{}: {e}", p.display()))?;
    }
    let head = git_head(root);
    let mut tsv = String::new();
    let mut by_owner: BTreeMap<String, [usize; 3]> = BTreeMap::new();
    for s in &missing {
        let m = &core[s];
        let owner = crate::porting::owner(m).to_string();
        let kind = symbol_kind(s);
        let e = by_owner.entry(owner.clone()).or_default();
        e[match kind {
            "declaration" => 0,
            "aux" => 1,
            _ => 2,
        }] += 1;
        tsv.push_str(&format!("{owner}\t{m}\t{s}\t{kind}\n"));
    }
    let out = root.join("target/downstream.tsv");
    std::fs::write(&out, tsv).map_err(|e| format!("{}: {e}", out.display()))?;
    println!(
        "downstream at {head}: {} compiled files call {} Lean-core symbols; {} have no Rust provider (all-Rust, they fail to load)",
        files,
        needed.len(),
        missing.len()
    );
    println!(
        "| owner | missing | declarations | aux (boxed, redArg, lam, closed) | specializations |"
    );
    println!("|---|--:|--:|--:|--:|");
    let mut rows: Vec<_> = by_owner.into_iter().collect();
    rows.sort_by_key(|(_, c)| std::cmp::Reverse(c.iter().sum::<usize>()));
    for (o, c) in rows {
        println!(
            "| {o} | {} | {} | {} | {} |",
            c.iter().sum::<usize>(),
            c[0],
            c[1],
            c[2]
        );
    }
    println!(
        "all missing symbols (owner, module, symbol, kind): {}",
        out.display()
    );
    Ok(())
}

fn git_head(root: &Path) -> String {
    Command::new("git")
        .args(["rev-parse", "--short=8", "HEAD"])
        .current_dir(root)
        .output()
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_default()
}

/// Files under `dir`, following symlinked directories (a Mathlib scan dir links its packages).
fn walk_following(dir: &Path) -> Vec<PathBuf> {
    let mut out = vec![];
    let mut stack = vec![(dir.to_path_buf(), 0usize)];
    while let Some((d, depth)) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&d) else {
            continue;
        };
        for e in entries.flatten() {
            let p = e.path();
            match std::fs::metadata(&p) {
                Ok(m) if m.is_dir() && depth < 24 => stack.push((p, depth + 1)),
                Ok(m) if m.is_file() => out.push(p),
                _ => {}
            }
        }
    }
    out
}

/// The `LEAN_EXPORT` functions and variables a Lean C file defines (`l_…`, `initialize_…`).
fn core_definitions(text: &str) -> Vec<String> {
    text.lines()
        .filter_map(|l| l.strip_prefix("LEAN_EXPORT "))
        .filter_map(|r| {
            let head = r.split(['(', '=', ';']).next()?;
            let name = head.trim().rsplit([' ', '*']).next()?;
            (name.starts_with("l_") || name.starts_with("initialize_")).then(|| name.to_string())
        })
        .collect()
}

/// The `l_…` / `initialize_…` identifiers a C file mentions.
fn references(text: &str) -> BTreeSet<String> {
    text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .filter(|t| t.starts_with("l_") || t.starts_with("initialize_"))
        .map(str::to_string)
        .collect()
}

/// What the all-Rust binary defines for Lean's symbols: port functions, glue globals and the
/// swapped modules' initializers.
pub(crate) fn rust_provided(root: &Path) -> BTreeSet<String> {
    let mut out = glue_functions(root);
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return out;
    };
    for dir in dirs.flatten() {
        let Ok(text) = std::fs::read_to_string(dir.path().join("src/gen/exports.rs")) else {
            continue;
        };
        for line in text.lines() {
            let t = line.trim();
            if t.starts_with("globals [")
                || t.starts_with("scalar_globals [")
                || t.starts_with("global ")
            {
                out.extend(references(t).into_iter().filter(|s| s.starts_with("l_")));
            }
            if let Some(rest) = t.strip_prefix("module ")
                && let Some((_, r)) = rest.split_once('"')
                && let Some((m, _)) = r.split_once('"')
            {
                out.insert(format!("initialize_{}", m.replace('.', "_")));
            }
        }
    }
    out
}

fn missing_downstream(needed: &BTreeSet<String>, provided: &BTreeSet<String>) -> Vec<String> {
    needed.difference(provided).cloned().collect()
}

/// A missing symbol's kind: a compiler specialization (`…___at___…`, `_spec_N`), an aux symbol
/// of a declaration (`___boxed`, `___redArg`, `_lam_N`, `_closed_N`), or the declaration itself.
fn symbol_kind(s: &str) -> &'static str {
    if s.contains("___at___") || s.contains("_spec__") {
        "specialization"
    } else if s.ends_with("___boxed")
        || s.contains("___redArg")
        || s.contains("___lam__")
        || s.contains("___closed__")
    {
        "aux"
    } else {
        "declaration"
    }
}

#[cfg(test)]
mod downstream_tests {
    use std::collections::BTreeSet;

    /// spec 040 FR27: a Lean-core symbol a downstream object calls is missing in the all-Rust
    /// binary unless a port function, a glue global or a swapped module's initializer provides it
    /// (positive control: the provided ones are not reported).
    #[test]
    fn downstream_symbols_without_a_rust_provider_are_found() {
        let c = "LEAN_EXPORT lean_object* l_Lean_f(lean_object* x_1) {\nLEAN_EXPORT lean_object* l_Lean_f___boxed(lean_object* x_1) {\nLEAN_EXPORT lean_object* l_Lean_g;\nLEAN_EXPORT lean_object* initialize_Lean_A(uint8_t builtin) {\nstatic lean_object* l_Lean_private(lean_object* x) {\n";
        let defs = super::core_definitions(c);
        assert_eq!(
            defs,
            [
                "l_Lean_f",
                "l_Lean_f___boxed",
                "l_Lean_g",
                "initialize_Lean_A"
            ]
        );
        let downstream = "x = l_Lean_f(y); z = l_Lean_f___boxed(w); v = l_Lean_g; initialize_Lean_A(1); l_Mathlib_h(q);";
        let refs = super::references(downstream);
        let needed: BTreeSet<String> = refs.into_iter().filter(|s| defs.contains(s)).collect();
        let provided: BTreeSet<String> = ["l_Lean_f", "initialize_Lean_A"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        assert_eq!(
            super::missing_downstream(&needed, &provided),
            ["l_Lean_f___boxed", "l_Lean_g"]
        );
        assert_eq!(super::symbol_kind("l_Lean_f___boxed"), "aux");
        assert_eq!(
            super::symbol_kind("l_Lean_f___at___00Lean_g_spec__1"),
            "specialization"
        );
        assert_eq!(super::symbol_kind("l_Lean_g"), "declaration");
    }
}

#[cfg(test)]
mod glue_function_tests {
    /// spec 040 FR27: a port block defines its `fn`, its `boxed` wrapper and its `red_arg` forms
    /// (with their own boxed wrappers); a `forward [...]` entry defines nothing (positive control).
    #[test]
    fn boxed_and_red_arg_forms_are_defined_by_the_glue() {
        let text = "export! {\n    module m = \"Lean.M\";\n    port \"Lean.M.f\" = crate::m::f {\n        fn l_Lean_M_f(x: O) -> O;\n        boxed l_Lean_M_f___boxed;\n        red_arg l_Lean_M_f___redArg(x0) [boxed l_Lean_M_f___redArg___boxed];\n    }\n    extern_boxed [\n        l_Lean_M_e___boxed = lean_c(l_Lean_M_e) -> O;\n    ];\n    forward [\n        l_Lean_M_g(O) -> O; // Lean.M.g def\n    ];\n}\n";
        let d = super::glue_functions_of(text);
        for s in [
            "l_Lean_M_f",
            "l_Lean_M_f___boxed",
            "l_Lean_M_f___redArg",
            "l_Lean_M_f___redArg___boxed",
            "l_Lean_M_e___boxed",
        ] {
            assert!(d.contains(s), "{s}: {d:?}");
        }
        assert!(!d.contains("l_Lean_M_g"), "{d:?}");
    }
}

/// Hand-written Rust calls of a compiled original through the generated imports
/// (`exports::<module ident>::originals::<fn>`, linked as `slean_lean_<symbol>`): (module, fn,
/// file:line). A call inside a macro (`originals::$f`) is listed as `$f`.
fn delegations(root: &Path, glue: &[GlueModule]) -> Vec<(String, String, String)> {
    let idents: BTreeMap<String, String> = module_idents(root);
    let _ = glue;
    let mut files = vec![];
    crate::util::walk(&root.join("crates"), &mut files);
    let mut out = vec![];
    for f in files.iter().filter(|f| {
        f.extension().is_some_and(|e| e == "rs") && !f.components().any(|c| c.as_os_str() == "gen")
    }) {
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        let rel = f.strip_prefix(root).unwrap_or(f).display().to_string();
        for (n, line) in text.lines().enumerate() {
            for (ident, func) in delegation_calls(line) {
                let module = idents.get(&ident).cloned().unwrap_or(ident);
                out.push((module, func, format!("{rel}:{}", n + 1)));
            }
        }
    }
    out
}

/// The `exports::<ident>::originals::<fn>` paths a line names: (ident, fn).
fn delegation_calls(line: &str) -> Vec<(String, String)> {
    let mut out = vec![];
    let mut rest = line;
    while let Some(p) = rest.find("::originals::") {
        let before = &rest[..p];
        let ident: String = before
            .chars()
            .rev()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
            .collect::<String>()
            .chars()
            .rev()
            .collect();
        let after = &rest[p + "::originals::".len()..];
        let func: String = after
            .chars()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '$')
            .collect();
        if before.trim_end_matches(&ident).ends_with("exports::")
            && !ident.is_empty()
            && !func.is_empty()
        {
            out.push((ident, func));
        }
        rest = after;
    }
    out
}

/// Each export block's module ident and Lean module (`module lean_namespace = "Lean.Namespace";`).
fn module_idents(root: &Path) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return out;
    };
    for d in dirs.flatten() {
        let Ok(text) = std::fs::read_to_string(d.path().join("src/gen/exports.rs")) else {
            continue;
        };
        for l in text.lines() {
            if let Some(rest) = l.trim().strip_prefix("module ")
                && let Some((ident, r)) = rest.split_once(" = \"")
                && let Some((m, _)) = r.split_once('"')
            {
                out.insert(ident.trim().to_string(), m.to_string());
            }
        }
    }
    out
}

#[cfg(test)]
mod delegation_tests {
    /// spec 040 FR36: a hand-written call `crate::exports::<m>::originals::<f>(…)` is a delegation
    /// to the compiled original, a macro's `originals::$f` too (positive control: a path that is
    /// not under `exports::` is not).
    #[test]
    fn delegations_to_originals_are_found() {
        assert_eq!(
            super::delegation_calls(
                "        crate::exports::lean_namespace::originals::register_namespace(env, n)"
            ),
            [(
                "lean_namespace".to_string(),
                "register_namespace".to_string()
            )]
        );
        assert_eq!(
            super::delegation_calls("crate::exports::lean_monadenv::originals::$f($($a),*)"),
            [("lean_monadenv".to_string(), "$f".to_string())]
        );
        assert!(super::delegation_calls("other::originals::f()").is_empty());
    }
}

#[cfg(test)]
mod stub_visibility_tests {
    use super::*;

    /// The names of the dynamic symbols an ELF executable defines.
    fn dynamic_symbols(path: &Path) -> BTreeSet<String> {
        use object::read::{Object, ObjectSymbol};
        let data = std::fs::read(path).unwrap();
        let file = object::read::elf::ElfFile64::<object::Endianness>::parse(&*data).unwrap();
        file.dynamic_symbols()
            .filter(|s| s.is_definition())
            .filter_map(|s| s.name().ok().map(str::to_string))
            .collect()
    }

    /// spec 002 FR30: B0's stubs: a function is a trampoline through `slean_resolve_stub` with a
    /// slot of its own, an initializer an `IO` success, a datum a word listed in the data table
    /// (filled from the IR at its first read), and the B0 mark is defined; the source compiles
    /// to an object whose stubs, mark and table stay global.
    #[test]
    fn b0_stubs_resolve_functions_and_list_data() {
        let mut syms = vec![
            ("l_f".to_string(), 'T'),
            ("initialize_M".to_string(), 'T'),
            ("l_c".to_string(), 'D'),
        ];
        for m in ["slean_b0_stubs", "slean_b0_data", "slean_b0_data_len"] {
            syms.push((m.to_string(), 'D'));
        }
        let s = stubs_resolve_source(&syms);
        assert!(s.contains("pub unsafe extern \"C\" fn l_f()"));
        assert!(s.contains("resolve = sym slean_resolve_stub"));
        assert!(s.contains("pub extern \"C\" fn initialize_M() -> *const IoOk"));
        assert!(s.contains("pub static mut l_c: usize = 0;"));
        assert!(s.contains("pub static slean_b0_data_len: usize = 1;"));
        assert!(s.contains("slot: &raw const l_c"));
        assert!(s.contains("pub static slean_b0_stubs: u8 = 1;"));
        assert!(!s.contains("pub static mut slean_b0_data"));
        if cfg!(target_arch = "x86_64") {
            let tmp = std::env::temp_dir().join(format!("slean-b0-stubs-{}", std::process::id()));
            std::fs::create_dir_all(&tmp).unwrap();
            let obj = stub_object_of(&tmp, &syms, "resolve", &s).expect("the B0 stub object");
            let nm = Command::new("nm").arg(&obj).output().unwrap();
            let out = String::from_utf8_lossy(&nm.stdout);
            for g in [
                "T l_f",
                "T initialize_M",
                "slean_b0_stubs",
                "slean_b0_data_len",
            ] {
                assert!(out.contains(g), "{g} in:\n{out}");
            }
            let _ = std::fs::remove_dir_all(&tmp);
        }
    }

    /// spec 040 FR43: the all-Rust stubs resolve link-time references only. An executable linked
    /// `-rdynamic` with the stub object, as the all-Rust binary is, exports every stub (the
    /// control); under link-check's version script, none but the originals' (`slean_lean_*`,
    /// which only the port machinery's `dlsym` reaches) is in its dynamic symbol table, so
    /// `dlsym` misses them, while everything else stays exported. Both stub modes.
    #[test]
    fn stubs_resolve_link_time_references_only() {
        let tmp =
            std::env::temp_dir().join(format!("slean-stub-visibility-{}", std::process::id()));
        std::fs::create_dir_all(&tmp).unwrap();
        let syms: Vec<(String, char)> = [
            ("l_Lean_Foo_bar", 'T'),
            ("initialize_Lean_Foo", 'T'),
            ("l_Lean_Foo_datum", 'D'),
            ("slean_lean_l_Lean_Foo_baz", 'T'),
        ]
        .iter()
        .map(|(s, t)| (s.to_string(), *t))
        .collect();
        let main = tmp.join("main.rs");
        std::fs::write(&main, "fn main() {}\n").unwrap();
        let script = tmp.join("all-rust.ver");
        // Also a name the link lacks (another binary's forward): no error.
        let mut hidden = all_rust_hidden(&tmp, &syms);
        hidden.insert("l_Lake_not_in_this_binary".to_string());
        std::fs::write(&script, version_script(&hidden)).unwrap();
        for log in [false, true] {
            let stubs = stub_object(&tmp, &syms, log).expect("the stub object");
            let link = |out: &str, with_script: bool| {
                let out = tmp.join(out);
                let mut c = Command::new("rustc");
                c.args(["--edition", "2024", "-C", "link-arg=-rdynamic"]);
                if with_script {
                    for a in relink_args(&stubs, &script) {
                        c.arg("-C").arg(format!("link-arg={a}"));
                    }
                } else {
                    c.arg("-C").arg(format!("link-arg={}", stubs.display()));
                }
                let st = c.arg(&main).arg("-o").arg(&out).status().expect("rustc");
                assert!(st.success(), "linking {} (log={log})", out.display());
                dynamic_symbols(&out)
            };
            let control = link("control", false);
            let linked = link("linked", true);
            for (s, _) in &syms {
                assert!(
                    control.contains(s),
                    "{s}: the control exports it (log={log})"
                );
                assert_eq!(
                    linked.contains(s),
                    s.starts_with("slean_lean_"),
                    "{s} (log={log})"
                );
            }
            assert!(
                linked.contains("main"),
                "the rest stays exported (log={log})"
            );
        }
        let _ = std::fs::remove_dir_all(&tmp);
    }

    /// spec 040 FR43: the version script hides exactly the stubs but the originals'.
    #[test]
    fn version_script_lists_the_hidden_stubs() {
        let syms: Vec<(String, char)> = [("l_b", 'T'), ("slean_lean_l_c", 'T'), ("l_a", 'D')]
            .iter()
            .map(|(s, t)| (s.to_string(), *t))
            .collect();
        assert_eq!(
            version_script(&all_rust_hidden(Path::new("/nonexistent"), &syms)),
            "{\n  global: *;\n  local:\n    l_a;\n    l_b;\n};\n"
        );
        assert_eq!(version_script(&BTreeSet::new()), "{\n  global: *;\n};\n");
    }

    /// spec 040 FR43: a forwarder of a generated export! block whose module's original the link
    /// drops (Lake) is hidden: under the version script `dlsym` (the interpreter's lookup) misses
    /// it while the link still resolves calls to it; a kept module's (Std) stays visible.
    #[test]
    fn a_hidden_forward_is_not_found_by_dlsym() {
        let tmp = std::env::temp_dir().join(format!("slean-hidden-fwd-{}", std::process::id()));
        let gen_dir = tmp.join("crates/c/src/gen");
        std::fs::create_dir_all(&gen_dir).unwrap();
        std::fs::write(
            gen_dir.join("exports.rs"),
            "lean_obj::export! {\n    module a = \"Lake.Config.Glob\";\n    forward [\n        slean_fwd_probe_lake() -> u32; // Lake\n    ];\n}\nlean_obj::export! {\n    module b = \"Std.Data.X\";\n    forward [\n        slean_fwd_probe_std() -> u32; // Std\n    ];\n}\n",
        )
        .unwrap();
        let hidden = all_rust_hidden(&tmp, &[]);
        assert_eq!(hidden, BTreeSet::from(["slean_fwd_probe_lake".to_string()]));
        let script = tmp.join("all-rust.ver");
        std::fs::write(&script, version_script(&hidden)).unwrap();
        let src = tmp.join("probe.rs");
        std::fs::write(
            &src,
            "use std::ffi::{c_char, c_void};\n\
             unsafe extern \"C\" {\n    fn dlsym(h: *mut c_void, s: *const c_char) -> *mut c_void;\n}\n\
             #[unsafe(no_mangle)]\npub extern \"C\" fn slean_fwd_probe_lake() -> u32 {\n    1\n}\n\
             #[unsafe(no_mangle)]\npub extern \"C\" fn slean_fwd_probe_std() -> u32 {\n    2\n}\n\
             fn main() {\n    // RTLD_DEFAULT\n    let l = unsafe { dlsym(std::ptr::null_mut(), c\"slean_fwd_probe_lake\".as_ptr()) };\n    let s = unsafe { dlsym(std::ptr::null_mut(), c\"slean_fwd_probe_std\".as_ptr()) };\n    println!(\"{} {} {}\", !l.is_null(), !s.is_null(), slean_fwd_probe_lake() + slean_fwd_probe_std());\n}\n",
        )
        .unwrap();
        let bin = tmp.join("probe");
        let st = Command::new("rustc")
            .args(["--edition", "2024", "-O", "-C", "link-arg=-rdynamic"])
            .arg("-C")
            .arg(format!(
                "link-arg=-Wl,--version-script={}",
                script.display()
            ))
            .arg(&src)
            .arg("-o")
            .arg(&bin)
            .status()
            .expect("rustc");
        assert!(st.success(), "linking the probe");
        let out = Command::new(&bin).output().expect("the probe runs");
        let _ = std::fs::remove_dir_all(&tmp);
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "false true 3");
    }
}

/// spec 040 FR36: whether link-check goes on after slean links cleanly: only to report or reach
/// the run-time lookups (--startup-gap, --discover, --run-tests).
fn continue_after_clean_link(startup_gap: bool, discover: bool, run_tests: bool) -> bool {
    startup_gap || discover || run_tests
}

#[cfg(test)]
mod init_std_tests {
    /// spec 002 FR29: `--init-std` leaves Init's and Std's compiled code out of the relink, as
    /// link-check always leaves Lean's; their originals stay otherwise.
    #[test]
    fn init_std_leaves_out_init_and_std_code() {
        for a in ["/t/lib/libLean.a"] {
            assert!(super::left_out(a, false) && super::left_out(a, true), "{a}");
        }
        for a in [
            "/t/lib/libInit.a",
            "/t/lib/libStd.a",
            "/t/lib/libInitStdOriginals.a",
        ] {
            assert!(
                !super::left_out(a, false) && super::left_out(a, true),
                "{a}"
            );
        }
        for a in [
            "/t/lib/libslean_rt.a",
            "-lm",
            "/t/lib/libLeanOriginals.a",
            "/t/libStdx.a",
        ] {
            assert!(!super::left_out(a, true), "{a}");
        }
    }
}

#[cfg(test)]
mod clean_link_tests {
    /// spec 040 FR36: a clean link still reports the start-up gap and runs --discover and
    /// --run-tests; a plain link-check stops there (positive control).
    #[test]
    fn a_clean_link_still_reports_the_run_time_lookups() {
        assert!(super::continue_after_clean_link(true, false, false));
        assert!(super::continue_after_clean_link(false, true, false));
        assert!(super::continue_after_clean_link(false, false, true));
        assert!(!super::continue_after_clean_link(false, false, false));
    }
}

/// spec 040 FR27: a link-check run's temporary directory, removed when the run ends (its small
/// reports copied to `reports` first) unless `keep` (`--keep`): each run left ~4 GB in /tmp
/// (the coordinator, Dec 12: 31 GB on one box).
struct TmpRun {
    tmp: PathBuf,
    reports: PathBuf,
    keep: bool,
}

/// The reports a run leaves in its directory, copied out before it goes.
const RUN_REPORTS: &[&str] = &[
    "unresolved.tsv",
    "startup-gap.tsv",
    "discovery.tsv",
    "link-stderr.txt",
];

impl Drop for TmpRun {
    fn drop(&mut self) {
        let _ = std::fs::create_dir_all(&self.reports);
        for r in RUN_REPORTS {
            let from = self.tmp.join(r);
            if from.is_file() {
                let _ = std::fs::copy(&from, self.reports.join(r));
            }
        }
        if self.keep {
            eprintln!("link-check: kept {} (--keep)", self.tmp.display());
        } else {
            let _ = std::fs::remove_dir_all(&self.tmp);
            eprintln!(
                "link-check: reports in {}; {} removed (--keep keeps it)",
                self.reports.display(),
                self.tmp.display()
            );
        }
    }
}

#[cfg(test)]
mod tmp_run_tests {
    /// spec 040 FR27: a run's directory goes when the run ends, its reports copied out first;
    /// `--keep` keeps it (positive control).
    #[test]
    fn a_run_cleans_its_directory_unless_kept() {
        let base = std::env::temp_dir().join(format!("slean-tmprun-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let tmp = base.join("run");
        let reports = base.join("reports");
        std::fs::create_dir_all(tmp.join("toolchain-log/bin")).unwrap();
        std::fs::write(tmp.join("unresolved.tsv"), "x\n").unwrap();
        std::fs::write(tmp.join("toolchain-log/bin/lean"), "big").unwrap();
        drop(super::TmpRun {
            tmp: tmp.clone(),
            reports: reports.clone(),
            keep: false,
        });
        assert!(!tmp.exists());
        assert_eq!(
            std::fs::read_to_string(reports.join("unresolved.tsv")).unwrap(),
            "x\n"
        );
        std::fs::create_dir_all(&tmp).unwrap();
        drop(super::TmpRun {
            tmp: tmp.clone(),
            reports,
            keep: true,
        });
        assert!(tmp.exists());
        let _ = std::fs::remove_dir_all(&base);
    }
}
