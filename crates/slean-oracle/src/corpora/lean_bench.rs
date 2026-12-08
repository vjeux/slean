//! lean-bench (https://github.com/vjeux/lean-bench): Lean programs that each stress one part
//! of Lean (tactics, elaboration, the kernel, the interpreter, compiled code, Lake, Mathlib).
//!
//! - elab mode: each program run by both sides as lean-bench's runner runs it (`lean <file>`,
//!   `lean <file>` with the Mathlib project's `LEAN_PATH`, `lake build` in a fresh copy of a
//!   project, a compiled executable), comparing exit codes and output; the reference must also
//!   print the strings `bench.toml` expects.
//! - kernel mode: each program exported like `lean-bench kernels export` does (the constants
//!   of its own modules, examples given names, and their dependency closure), for
//!   `slean check`.
//! - decls mode: the same constants exported by `slean export` from the same `.olean` files,
//!   compared declaration by declaration.
//!
//! The export steps are ported from lean-bench's `runner/src/kernels.rs` (Apache-2.0,
//! Copyright 2026 Christopher Chedeau).

use super::{Corpus, Options, Prepared};
use crate::corpus::{
    CmdTask, Ctx, DeclsTask, Item, KernelTask, OleansTask, Outcome, OutputMode, Program, Step,
    Task, Tool,
};
use crate::fetch;
use crate::hash::KeyBuilder;
use crate::pool::{self, Job};
use crate::process::{self, Exit, Spec};
use serde::{Deserialize, Serialize};
use std::path::{Path, PathBuf};
use std::time::Duration;

pub const URL: &str = "https://github.com/vjeux/lean-bench";
/// lean-bench's main on 7 December 2026.
pub const REV: &str = "05164e870ec2639d46b4e937f2c5a067ac39e1ec";
/// The Lake project of the `mathlib/…` programs for Lean v4.36.0 (Mathlib fc4f59e).
const MATHLIB_DIR: &str = "mathlib-v4.36.0";
/// Bump to rebuild the exports after a change to how they are made.
const EXPORT_VERSION: u64 = 1;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    bench: Vec<Bench>,
}

#[derive(Deserialize, Serialize, Clone, Debug)]
#[serde(deny_unknown_fields)]
struct Bench {
    name: String,
    category: String,
    /// `lean`, `mathlib`, `lake-build` or `lake-exe`.
    kind: String,
    path: String,
    #[serde(default)]
    args: Vec<String>,
    #[serde(default)]
    exe: Option<String>,
    #[serde(default)]
    expect: Vec<String>,
    #[serde(default = "default_timeout")]
    timeout_s: u64,
    source: String,
    description: String,
}

fn default_timeout() -> u64 {
    900
}

pub struct LeanBench;

/// What `prepare` records about an export, so that later runs reuse it.
#[derive(Serialize, Deserialize, Clone, Debug)]
struct ExportRecord {
    key: String,
    modules: Vec<String>,
    roots: Vec<String>,
    lean_path: Vec<PathBuf>,
}

impl Corpus for LeanBench {
    fn name(&self) -> &'static str {
        "lean-bench"
    }

    fn description(&self) -> &'static str {
        "lean-bench's programs: output (elab), exports (kernel), declarations (decls)"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        let root = ctx.work.join("src").join("lean-bench");
        fetch::git_checkout(URL, REV, &root, &ctx.logs)?;
        let text = std::fs::read_to_string(root.join("bench.toml")).map_err(|e| e.to_string())?;
        let manifest: Manifest = toml::from_str(&text).map_err(|e| format!("bench.toml: {e}"))?;
        let benches: Vec<Bench> = manifest
            .bench
            .into_iter()
            .filter(|b| opts.selects(&b.name))
            .collect();
        let mut notes = vec![];
        let mathlib_path = if benches.iter().any(|b| b.kind == "mathlib") {
            Some(prepare_mathlib(ctx, &root)?)
        } else {
            None
        };
        let proj = ctx.work.join("lean-bench").join("mathlib");
        let mut items = vec![];
        for b in &benches {
            let timeout = Duration::from_secs(b.timeout_s);
            let task = match b.kind.as_str() {
                "lean" => {
                    let file = root.join(&b.path);
                    let mut args = b.args.clone();
                    args.push(file.to_string_lossy().to_string());
                    CmdTask {
                        dir: file.parent().unwrap().to_path_buf(),
                        copy: false,
                        lean_path: vec![],
                        setup: vec![],
                        step: Step {
                            program: Program::Tool(Tool::Lean),
                            args,
                        },
                        expect: b.expect.clone(),
                        output: OutputMode::Exact,
                        inputs: vec![file],
                        timeout,
                    }
                }
                "mathlib" => {
                    let rel = b
                        .path
                        .strip_prefix("mathlib/")
                        .ok_or_else(|| format!("{}: a mathlib program outside mathlib/", b.name))?;
                    let file = proj.join(rel);
                    let mut args = b.args.clone();
                    args.push(file.to_string_lossy().to_string());
                    CmdTask {
                        dir: proj.clone(),
                        copy: false,
                        lean_path: mathlib_path.clone().unwrap_or_default(),
                        setup: vec![],
                        step: Step {
                            program: Program::Tool(Tool::Lean),
                            args,
                        },
                        expect: b.expect.clone(),
                        output: OutputMode::Exact,
                        inputs: vec![file],
                        timeout,
                    }
                }
                "lake-build" | "lake-exe" => {
                    let dir = root.join(&b.path);
                    let mut inputs = vec![];
                    let mut rel = vec![];
                    fetch::files_under(&dir, Path::new(""), &[".lake"], &mut rel)?;
                    inputs.extend(rel.iter().map(|r| dir.join(r)));
                    let lake_build = Step {
                        program: Program::Tool(Tool::Lake),
                        args: vec!["build".into()],
                    };
                    if b.kind == "lake-build" {
                        let mut args = vec!["build".to_string()];
                        args.extend(b.args.iter().cloned());
                        CmdTask {
                            dir,
                            copy: true,
                            lean_path: vec![],
                            setup: vec![],
                            step: Step {
                                program: Program::Tool(Tool::Lake),
                                args,
                            },
                            expect: b.expect.clone(),
                            output: OutputMode::Lake,
                            inputs,
                            timeout,
                        }
                    } else {
                        let exe = b
                            .exe
                            .as_ref()
                            .ok_or_else(|| format!("{}: lake-exe without exe", b.name))?;
                        CmdTask {
                            dir,
                            copy: true,
                            lean_path: vec![],
                            setup: vec![lake_build],
                            step: Step {
                                program: Program::Exe(
                                    Path::new(".lake").join("build").join("bin").join(exe),
                                ),
                                args: b.args.clone(),
                            },
                            expect: b.expect.clone(),
                            output: OutputMode::Exact,
                            inputs,
                            timeout,
                        }
                    }
                }
                k => return Err(format!("{}: unknown kind {k:?}", b.name)),
            };
            items.push(Item {
                id: b.name.clone(),
                task: Task::Cmd(task),
                cost: b.timeout_s as f64,
                serial: false,
            });
        }
        // Exports, for the kernel and decls modes.
        let out_dir = ctx.work.join("lean-bench").join("exports");
        std::fs::create_dir_all(&out_dir).map_err(|e| e.to_string())?;
        let lister = out_dir.join("lister.lean");
        std::fs::write(&lister, LISTER).map_err(|e| e.to_string())?;
        let jobs: Vec<Job<&Bench>> = benches
            .iter()
            .map(|b| Job {
                item: b,
                cost: b.timeout_s as f64,
                serial: false,
            })
            .collect();
        let exports = pool::run("lean-bench exports", jobs, ctx.jobs, |b| {
            export_one(
                ctx,
                &root,
                &proj,
                mathlib_path.as_deref(),
                b,
                &out_dir,
                &lister,
            )
        });
        for (b, r) in benches.iter().zip(exports) {
            match r {
                Ok((path, rec)) => {
                    let timeout = Duration::from_secs(3600);
                    items.push(Item {
                        id: b.name.clone(),
                        task: Task::Kernel(KernelTask {
                            export: path.clone(),
                            expected: Outcome::Accept,
                            timeout,
                        }),
                        cost: std::fs::metadata(&path)
                            .map(|m| m.len() as f64 / 1e7)
                            .unwrap_or(1.0),
                        serial: false,
                    });
                    items.push(Item {
                        id: b.name.clone(),
                        task: Task::Decls(DeclsTask {
                            reference: path.clone(),
                            modules: rec.modules,
                            constants: rec.roots,
                            lean_path: rec.lean_path,
                            timeout,
                        }),
                        cost: 10.0,
                        serial: false,
                    });
                    // The program compiled by slean (unless it only re-checks its imports).
                    let source = source_of(&root, &proj, b);
                    let rechecks = !source.is_dir()
                        && std::fs::read_to_string(&source)
                            .is_ok_and(|t| kernel_recheck(&t).is_some());
                    if !rechecks {
                        let (root2, proj2, b2, lister2) =
                            (root.clone(), proj.clone(), b.clone(), lister.clone());
                        let mpath = mathlib_path.clone();
                        let stem = b.name.replace('/', "-");
                        let build: crate::corpus::OleansBuild =
                            std::sync::Arc::new(move |ctx: &Ctx, bin: &Path, out: &Path| {
                                let dir =
                                    ctx.work.join("lean-bench").join("build-slean").join(&stem);
                                build_export(
                                    ctx,
                                    &root2,
                                    &proj2,
                                    mpath.as_deref(),
                                    &b2,
                                    bin,
                                    &dir,
                                    out,
                                    &lister2,
                                )
                                .map(|_| ())
                            });
                        items.push(Item {
                            id: b.name.clone(),
                            task: Task::Oleans(OleansTask {
                                reference: path,
                                build,
                                inputs: program_inputs(&source)?,
                            }),
                            cost: b.timeout_s as f64,
                            serial: false,
                        });
                    }
                }
                Err(e) => notes.push(format!(
                    "{}: no export (so no kernel or decls item): {e}",
                    b.name
                )),
            }
        }
        Ok(Prepared {
            items,
            script_tree: None,
            notes,
        })
    }
}

/// Makes `<work>/lean-bench/mathlib` a built copy of the suite's Mathlib project for v4.36.0
/// (Mathlib's prebuilt oleans from its cache, then the vendored grh library) and returns its
/// `LEAN_PATH`.
fn prepare_mathlib(ctx: &Ctx, root: &Path) -> Result<Vec<PathBuf>, String> {
    let proj = ctx.work.join("lean-bench").join("mathlib");
    let key = KeyBuilder::new("lean-bench-mathlib")
        .str(REV)
        .hash(ctx.reference_id)
        .finish()
        .hex();
    let marker = proj.join(".oracle-ready");
    let logs = ctx.logs.join("lean-bench-mathlib");
    std::fs::create_dir_all(&logs).map_err(|e| e.to_string())?;
    if !std::fs::read_to_string(&marker).is_ok_and(|s| s.trim() == key) {
        eprintln!("oracle: preparing lean-bench's Mathlib project (downloads Mathlib's oleans)");
        fetch::remove_tree(&proj)?;
        fetch::copy_tree(&root.join(MATHLIB_DIR), &proj, &[".lake"])?;
        let long = Duration::from_secs(4 * 3600);
        process::run_checked(
            &ctx.reference
                .spec("lake", &proj)
                .args(["exe", "cache", "get"])
                .timeout(long),
            &logs.join("cache-get.log"),
            "lake exe cache get",
        )?;
        process::run_checked(
            &ctx.reference.spec("lake", &proj).arg("build").timeout(long),
            &logs.join("build.log"),
            "lake build",
        )?;
        std::fs::write(&marker, &key).map_err(|e| e.to_string())?;
    }
    let out = std::process::Command::new(ctx.reference.bin("lake"))
        .args(["env", "printenv", "LEAN_PATH"])
        .current_dir(&proj)
        .env("PATH", ctx.reference.path_var())
        .env_remove("LEAN_PATH")
        .output()
        .map_err(|e| format!("lake env: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "lake env printenv LEAN_PATH failed: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let s = String::from_utf8_lossy(&out.stdout).trim().to_string();
    if s.is_empty() {
        return Err("lake env printed an empty LEAN_PATH".into());
    }
    Ok(s.split(':').map(PathBuf::from).collect())
}

/// Lists the constants that the modules given as arguments declare themselves (their
/// `ModuleData.constNames`), one per line: `R <name>` for a root of the export, `I <name>` for
/// an internal name, `U <name>` for a name that `leanexport`'s command line cannot express.
/// From lean-bench's runner/src/kernels.rs.
const LISTER: &str = r#"import Lean
open Lean

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mods := args.toArray.map fun m => (Syntax.decodeNameLit ("`" ++ m)).get!
  let env ← importModules (mods.map fun m => { module := m }) {} (loadExts := false)
  for m in mods do
    let some idx := env.getModuleIdx? m
      | throw (IO.userError s!"module {m} is not imported")
    for n in env.header.moduleData[idx.toNat]!.constNames do
      let s := n.toString (escape := true)
      if n.isInternal then
        IO.println s!"I {s}"
      else if Syntax.decodeNameLit ("`" ++ s) == some n then
        IO.println s!"R {s}"
      else
        IO.println s!"U {repr n}"
  return 0
"#;

/// Gives every top-level `example` a name, so that its term becomes a constant of the module:
/// a line whose first token is `example` (outside block comments) becomes
/// `theorem lean_bench_example_<line>` (`noncomputable def …` if the example has no type).
fn name_examples(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 1024);
    let mut depth = 0usize;
    for (i, line) in text.split_inclusive('\n').enumerate() {
        let trimmed = line.trim_start();
        let indent = &line[..line.len() - trimmed.len()];
        let is_example = depth == 0
            && trimmed.starts_with("example")
            && trimmed["example".len()..]
                .chars()
                .next()
                .is_none_or(|c| c.is_whitespace() || "({[:".contains(c));
        if is_example {
            let rest = &trimmed["example".len()..];
            let kind = if rest.trim_start().starts_with(":=") {
                "noncomputable def"
            } else {
                "theorem"
            };
            out.push_str(indent);
            out.push_str(&format!("{kind} lean_bench_example_{}", i + 1));
            out.push_str(rest);
        } else {
            out.push_str(line);
        }
        let b = line.as_bytes();
        let mut k = 0;
        while k < b.len() {
            if depth == 0 && b[k] == b'-' && k + 1 < b.len() && b[k + 1] == b'-' {
                break;
            } else if depth == 0 && b[k] == b'"' {
                k += 1;
                while k < b.len() && b[k] != b'"' {
                    if b[k] == b'\\' {
                        k += 1;
                    }
                    k += 1;
                }
            } else if b[k] == b'/' && k + 1 < b.len() && b[k + 1] == b'-' {
                depth += 1;
                k += 1;
            } else if depth > 0 && b[k] == b'-' && k + 1 < b.len() && b[k + 1] == b'/' {
                depth -= 1;
                k += 1;
            }
            k += 1;
        }
    }
    out
}

/// For a program that re-checks theorems of its imports with `#kernel_recheck`: its imports and
/// those theorems.
fn kernel_recheck(text: &str) -> Option<(Vec<String>, Vec<String>)> {
    let lines: Vec<&str> = text.lines().collect();
    let start = lines
        .iter()
        .position(|l| l.trim_end() == "#kernel_recheck" || l.starts_with("#kernel_recheck "))?;
    let mut ids: Vec<String> = lines[start]["#kernel_recheck".len()..]
        .split_whitespace()
        .map(String::from)
        .collect();
    for l in &lines[start + 1..] {
        if l.trim().is_empty() || !l.starts_with(char::is_whitespace) {
            break;
        }
        ids.extend(l.split_whitespace().map(String::from));
    }
    let imports = lines
        .iter()
        .filter_map(|l| l.strip_prefix("import "))
        .map(|m| m.trim().to_string())
        .collect();
    Some((imports, ids))
}

/// Module names of the `.lean` files of a Lake project, without the configuration file.
fn project_modules(root: &Path) -> Result<Vec<String>, String> {
    let mut files = vec![];
    fetch::files_under(root, Path::new(""), &[".lake"], &mut files)?;
    Ok(files
        .into_iter()
        .filter(|f| f.extension().is_some_and(|x| x == "lean"))
        .map(|f| f.with_extension("").to_string_lossy().replace('/', "."))
        .filter(|m| m != "lakefile")
        .collect())
}

fn join(ps: &[PathBuf]) -> Result<std::ffi::OsString, String> {
    std::env::join_paths(ps).map_err(|e| e.to_string())
}

/// What building and exporting a program produced.
struct Built {
    modules: Vec<String>,
    roots: Vec<String>,
    lean_path: Vec<PathBuf>,
}

/// The source of a program: its file, or its Lake project's directory.
fn source_of(root: &Path, proj: &Path, b: &Bench) -> PathBuf {
    match b.kind.as_str() {
        "mathlib" => proj.join(b.path.strip_prefix("mathlib/").unwrap_or(&b.path)),
        _ => root.join(&b.path),
    }
}

/// Compiles program `b` with the toolchain whose `bin` directory is `bin` (the reference's, or
/// a test toolchain whose `lean` is slean) into the fresh directory `dir`, lists the constants
/// of its own modules and exports them and their dependencies with the reference's
/// `leanexport` to `out`.
#[allow(clippy::too_many_arguments)]
fn build_export(
    ctx: &Ctx,
    root: &Path,
    proj: &Path,
    mathlib_path: Option<&[PathBuf]>,
    b: &Bench,
    bin: &Path,
    dir: &Path,
    out: &Path,
    lister: &Path,
) -> Result<Built, String> {
    let source = source_of(root, proj, b);
    fetch::remove_tree(dir)?;
    std::fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    let long = Duration::from_secs(4 * 3600);
    let mut path = std::ffi::OsString::from(bin);
    if let Some(p) = std::env::var_os("PATH") {
        path.push(":");
        path.push(p);
    }
    let tool = |name: &str, cwd: &Path| {
        crate::toolchain::clean_env(Spec::new(bin.join(name), cwd))
            .env("PATH", &path)
            .timeout(long)
    };
    let mut lean_path: Vec<PathBuf> = vec![];
    let modules: Vec<String>;
    let mut explicit_roots = None;
    match b.kind.as_str() {
        "lean" | "mathlib" => {
            let text = std::fs::read_to_string(&source)
                .map_err(|e| format!("{}: {e}", source.display()))?;
            if b.kind == "mathlib" {
                lean_path.extend(mathlib_path.unwrap_or_default().iter().cloned());
            }
            if let Some((imports, ids)) = kernel_recheck(&text) {
                modules = imports;
                explicit_roots = Some(ids);
            } else {
                let file_stem = source.file_stem().unwrap().to_string_lossy().to_string();
                let module = format!("LeanBench.{file_stem}");
                let src = dir.join("src");
                std::fs::create_dir_all(src.join("LeanBench")).map_err(|e| e.to_string())?;
                let lean_file = src.join("LeanBench").join(format!("{file_stem}.lean"));
                std::fs::write(&lean_file, name_examples(&text)).map_err(|e| e.to_string())?;
                lean_path.insert(0, src.clone());
                let log = dir.join("compile.log");
                process::run_checked(
                    &tool("lean", &src)
                        .args(&b.args)
                        .arg("-R")
                        .arg(&src)
                        .arg("-o")
                        .arg(src.join("LeanBench").join(format!("{file_stem}.olean")))
                        .arg(&lean_file)
                        .env("LEAN_PATH", join(&lean_path)?),
                    &log,
                    &format!("compiling {}", b.name),
                )?;
                let out = std::fs::read_to_string(&log).unwrap_or_default();
                if out.contains("declaration uses 'sorry'")
                    || out.contains("declaration uses `sorry`")
                {
                    return Err(format!("{} uses sorry after naming its examples", b.name));
                }
                modules = vec![module];
            }
        }
        _ => {
            let pdir = dir.join("proj");
            fetch::copy_tree(&source, &pdir, &[".lake"])?;
            for m in project_modules(&pdir)? {
                let p = pdir.join(m.replace('.', "/")).with_extension("lean");
                let text = std::fs::read_to_string(&p).map_err(|e| e.to_string())?;
                std::fs::write(&p, name_examples(&text)).map_err(|e| e.to_string())?;
            }
            process::run_checked(
                &tool("lake", &pdir).arg("build"),
                &dir.join("compile.log"),
                &format!("lake build for {}", b.name),
            )?;
            modules = project_modules(&pdir)?;
            lean_path.push(pdir.join(".lake").join("build").join("lib").join("lean"));
        }
    }
    let roots = match explicit_roots {
        Some(ids) => ids,
        None => {
            let log = dir.join("constants.log");
            let o = process::run(
                &ctx.reference
                    .spec("lean", dir)
                    .arg("--run")
                    .arg(lister)
                    .args(&modules)
                    .env("LEAN_PATH", join(&lean_path)?)
                    .timeout(long),
                &log,
            )?;
            let text = std::fs::read_to_string(&log).unwrap_or_default();
            if o.exit != Exit::Code(0) {
                return Err(format!(
                    "listing the constants of {} failed ({}): {text}",
                    b.name, o.exit
                ));
            }
            let (mut roots, mut bad) = (vec![], vec![]);
            for l in text.lines() {
                match l.split_once(' ') {
                    Some(("R", n)) => roots.push(n.to_string()),
                    Some(("I", _)) => {}
                    Some(("U", n)) => bad.push(n.to_string()),
                    _ => return Err(format!("unexpected line from the lister: {l}")),
                }
            }
            if !bad.is_empty() {
                return Err(format!(
                    "constants with names leanexport cannot express: {}",
                    bad.join(", ")
                ));
            }
            roots.sort();
            roots
        }
    };
    if roots.is_empty() {
        return Err(format!("{} declares no exportable constants", b.name));
    }
    let tmp = out.with_extension("ndjson.tmp");
    let log = dir.join("export.log");
    let spec: Spec = ctx
        .reference
        .spec("leanexport", dir)
        .args(&modules)
        .arg("--")
        .args(&roots)
        .env("LEAN_PATH", join(&lean_path)?)
        .timeout(long);
    let o = process::run_split(&spec, &tmp, &log)?;
    if o.exit != Exit::Code(0) {
        return Err(format!(
            "leanexport failed for {} ({}): {}",
            b.name,
            o.exit,
            process::tail(&log, 20)
        ));
    }
    std::fs::rename(&tmp, out).map_err(|e| e.to_string())?;
    Ok(Built {
        modules,
        roots,
        lean_path,
    })
}

/// The reference export of one program (built or reused): its path and what produced it.
fn export_one(
    ctx: &Ctx,
    root: &Path,
    proj: &Path,
    mathlib_path: Option<&[PathBuf]>,
    b: &Bench,
    out_dir: &Path,
    lister: &Path,
) -> Result<(PathBuf, ExportRecord), String> {
    let stem = b.name.replace('/', "-");
    let out = out_dir.join(format!("{stem}.ndjson"));
    let record_path = out_dir.join(format!("{stem}.json"));
    let key = export_key(ctx, root, proj, mathlib_path, b)?;
    if let Ok(text) = std::fs::read(&record_path)
        && let Ok(rec) = serde_json::from_slice::<ExportRecord>(&text)
        && rec.key == key
        && out.is_file()
    {
        return Ok((out, rec));
    }
    let dir = ctx.work.join("lean-bench").join("build").join(&stem);
    let built = build_export(
        ctx,
        root,
        proj,
        mathlib_path,
        b,
        &ctx.reference.dir.join("bin"),
        &dir,
        &out,
        lister,
    )?;
    let rec = ExportRecord {
        key,
        modules: built.modules,
        roots: built.roots,
        lean_path: built.lean_path,
    };
    crate::cache::write_atomic(&record_path, &serde_json::to_vec_pretty(&rec).unwrap())?;
    Ok((out, rec))
}

/// Everything a program's export depends on.
fn export_key(
    ctx: &Ctx,
    root: &Path,
    proj: &Path,
    mathlib_path: Option<&[PathBuf]>,
    b: &Bench,
) -> Result<String, String> {
    let source = source_of(root, proj, b);
    let mut k = KeyBuilder::new("lean-bench-export");
    k.u64(EXPORT_VERSION)
        .hash(ctx.reference_id)
        .str(&serde_json::to_string(b).unwrap());
    for f in program_inputs(&source)? {
        k.str(&f.to_string_lossy()).hash(ctx.file_hash(&f)?);
    }
    if let Some(p) = mathlib_path {
        for d in p {
            k.str(&d.to_string_lossy());
        }
    }
    Ok(k.finish().hex())
}

/// The files of a program: the file itself, or every file of its project.
fn program_inputs(source: &Path) -> Result<Vec<PathBuf>, String> {
    if source.is_dir() {
        let mut files = vec![];
        fetch::files_under(source, Path::new(""), &[".lake"], &mut files)?;
        Ok(files.into_iter().map(|f| source.join(f)).collect())
    } else {
        Ok(vec![source.to_path_buf()])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn examples_get_names() {
        let text = "example : True := trivial\n/- example : False := sorry -/\n  example (n : Nat) : n = n := rfl\nexample := 1\nexamples\n";
        let out = name_examples(text);
        assert_eq!(
            out,
            "theorem lean_bench_example_1 : True := trivial\n/- example : False := sorry -/\n  theorem lean_bench_example_3 (n : Nat) : n = n := rfl\nnoncomputable def lean_bench_example_4 := 1\nexamples\n"
        );
    }

    #[test]
    fn kernel_recheck_lists_theorems() {
        let text = "import A.B\n#kernel_recheck\n  x y\n  z\n\nfoo";
        let (imports, ids) = kernel_recheck(text).unwrap();
        assert_eq!(imports, vec!["A.B"]);
        assert_eq!(ids, vec!["x", "y", "z"]);
    }
}
