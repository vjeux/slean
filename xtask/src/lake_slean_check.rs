//! `cargo xtask lake-slean-check`: slean's `lake build` in native mode keeps modules as `.slean`
//! files and builds as it does with `.olean` files (spec 038 FR2).

use crate::util::{Args, repo_root};
use std::path::{Path, PathBuf};
use std::process::Command;

/// `cargo xtask lake-slean-check [--slean BIN]`.
pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["slean"])?;
    run(&args)
}

pub const USAGE: &str = "  lake-slean-check [--slean BIN]
      Checks spec 038 FR2 on a generated workspace (module-system modules with public, meta and
      `import all` imports, a non-module file, `#eval`s of imported definitions, a path
      dependency): slean's `lake build` (native mode, the default) must write each module as its
      own `.slean` and no `.olean`, report what the same build with `.olean` files (SLEAN_OLEAN=1)
      reports (exit code, messages, built and replayed modules), write the same traces (each module's depHash and
      part hashes; its content id beside them), replay everything when nothing changed, and
      rebuild after an edit what the `.olean` build rebuilds (a proof-only edit stops at the public
      part); with SLEAN_OLEAN=1 as well, and with `lake build --olean`, `.olean` files; and Lake's own build (a workspace that
      goes to it) must write `.slean` files too, report and trace as with `.olean` files, and find
      them built (a no-op, `--no-build`), and a module's artifact archive (`:ltar`) must hold its
      `.slean` and restore it; traces in Lake's old format (the dependency hash, a number) must be
      accepted with `--no-build`, and a postponed module's IR (`compiler.postponeCompile`) must be
      `leanir`'s files beside its `.slean`, from which an importer's `leanir` reads it; and an
      import's public change must rebuild its importer, an executable then running the new code
      (Lake's tests/lake/tests/rebuild); a module named with an escaped component (`Num.«3d»`)
      must be built and replayed; SIGTERM to a building `lake` must stop its `lean` (exit 143,
      the child gone, no temporary file left); a failing rebuild must leave no `.slean` of the
      module, natively and through stock Lake's build; and a failed module's
      report and its dependents' module-system warnings must be Lake's own build's; a no-op must
      run on a handful of threads whatever the core count; and `lake build --ansi` (a terminal's
      mode) must run natively and show what Lake's own build shows; and the log-level options
      (`--wfail`, `--iofail`, `--fail-level`, `--log-level`, `-q`) must run natively and report as
      Lake's own build does, a replay included; and a bare build with no default targets must
      print Lake's warning and summary natively; and Lake's artifact cache holding only another
      project's entries must leave a build native; `-K`/`-R` builds must run natively; and a
      described library's default facets must come from Lake's description; `lake exe` must
      build and run the executable natively as Lake does; a library's static facet must build
      natively; and an `extern_lib` must send a build to Lake only when it needs its native
      code; and slean-lake-runner's loader must load such a workspace in the lake process, and
      answer slean's probes, and load once, printing as Lake's own build does, for `build` and
      `setup-file` alike; and SLEAN_LOG=import-bases must report a plan's fork-server bases; and a
      build Lake runs after slean described the workspace must refresh its region archive; and
      `lake new` and `lake init` must create, natively, what Lake's own CLI creates; and
      `lake update`, `lake resolve-deps` and `lake translate-config` must run natively as
      Lake's own do; and `lake shake` must report and fix, `lake query` answer, `lake
      self-check` report, and `lake lean`, `query-kind`, `comparator`, `check` and
      `samply` run as Lake's own do; and a Reservoir requirement must update as Lake's own
      does, with `LAKE_PKG_URL_MAP` and package overrides read as Lake's own reads them.
      BIN is a
      slean toolchain's lake (default
      target/slean-toolchain/bin/lake).
";

struct Outcome {
    code: i32,
    out: String,
    err: String,
}

/// An outcome to compare across two copies of a workspace: its exit code and its output with the
/// copy's directory as `<ws>` and the monitor's durations (` (167ms)`) cut, which no two runs
/// share; streams and order kept.
fn without_durations(o: &Outcome, dir: &Path) -> (i32, String, String) {
    let d = dir.to_string_lossy();
    let cut = |s: &str| -> String {
        s.replace(&*d, "<ws>")
            .lines()
            .map(|l| match l.rfind(" (") {
                Some(i) if l.ends_with(')') && l[i + 2..l.len() - 1].ends_with('s') => {
                    l[..i].to_string()
                }
                _ => l.to_string(),
            })
            .collect::<Vec<_>>()
            .join("\n")
    };
    (o.code, cut(&o.out), cut(&o.err))
}

/// Stock Lake v4.36.0, the reference these checks compare slean's native path with ("Lake's
/// own"): the reference toolchain's `lake` (`LEAN_SYSROOT`, else elan's copy), which slean-lake's
/// port of Lake stood in for before its deletion. It runs with its own toolchain's `lean`.
fn reference_lake() -> Result<PathBuf, String> {
    let lake = crate::downstream_summary::reference_sysroot()?
        .join("bin")
        .join(if cfg!(windows) { "lake.exe" } else { "lake" });
    if lake.is_file() {
        Ok(lake)
    } else {
        Err(format!("stock Lake not found at {}", lake.display()))
    }
}

/// The marker among a command's environment that asks for Lake's own command: stock Lake runs it
/// ([`run_in`]); it is never passed on.
const REFERENCE: (&str, &str) = ("", "stock lake");

/// Runs `exe args` in `dir` with `env`. [`REFERENCE`] among `env` asks for Lake's own command:
/// stock Lake ([`reference_lake`]) runs it instead, and its output names slean's toolchain (the
/// `LEAN_SYSROOT` among `env`) where it names its own (see [`as_slean_toolchain`]).
fn run_in(dir: &Path, exe: &Path, args: &[&str], env: &[(&str, &str)]) -> Result<Outcome, String> {
    let own = env.contains(&REFERENCE);
    let reference;
    let exe = if own {
        reference = reference_lake()?;
        reference.as_path()
    } else {
        exe
    };
    let env: Vec<(&str, &str)> = env.iter().copied().filter(|&kv| kv != REFERENCE).collect();
    let o = Command::new(exe)
        .args(args)
        .current_dir(dir)
        // No CDN (spec 037 FR4: on by default): these checks build everything themselves; and no
        // proof-term cache (spec 038 DEC-3), whose hits and misses would make builds compared here
        // differ (spec 040 FR54's parity defaults).
        .env("SLEAN_CDN", "0")
        .env("SLEAN_PROOF_CACHE", "0")
        .env_remove("SLEAN_OLEAN")
        .env_remove("SLEAN_DAEMON")
        .env_remove("SLEAN_OFF")
        .envs(env.iter().copied())
        .output()
        .map_err(|e| format!("{}: {e}", exe.display()))?;
    let mut outcome = Outcome {
        code: o.status.code().unwrap_or(-1),
        out: String::from_utf8_lossy(&o.stdout).into_owned(),
        err: String::from_utf8_lossy(&o.stderr).into_owned(),
    };
    if own && let Some(&(_, slean)) = env.iter().find(|&&(k, _)| k == "LEAN_SYSROOT") {
        let stock = exe.parent().and_then(Path::parent).unwrap_or(exe);
        outcome.out = as_slean_toolchain(&outcome.out, stock, Path::new(slean));
        outcome.err = as_slean_toolchain(&outcome.err, stock, Path::new(slean));
    }
    Ok(outcome)
}

/// A native outcome as stock Lake would name its module artifacts: slean's native build keeps a
/// module as its `.slean` file where Lake keeps `.olean` files (spec 038 FR2), so setups and
/// queries name `X.slean` where stock Lake's name `X.olean`.
fn olean_named(o: Outcome) -> Outcome {
    Outcome {
        code: o.code,
        out: o.out.replace(".slean\"", ".olean\""),
        err: o.err.replace(".slean\"", ".olean\""),
    }
}

/// An outcome of `lake self-check` without the link flags of the Lean installation it prints
/// (`linkStaticFlags`, `linkSharedFlags`, `ccLinkStaticFlags`, `ccLinkSharedFlags`): slean's
/// toolchain links its own runtime libraries where stock Lean's links `leancpp`, `Lean`, `Lake`,
/// GMP and libuv (DIFFERENCES.md, "Rust runtime libraries").
fn without_link_flags(o: Outcome) -> Outcome {
    let cut = |s: &str| -> String {
        let mut out = Vec::new();
        let mut depth = 0i32;
        for l in s.lines() {
            let t = l.trim_start();
            if depth == 0
                && [
                    "linkStaticFlags",
                    "linkSharedFlags",
                    "ccLinkStaticFlags",
                    "ccLinkSharedFlags",
                ]
                .iter()
                .any(|f| t.starts_with(&format!("{f} := ")) || t.starts_with(&format!("\"{f}\":")))
            {
                depth = l.matches('[').count() as i32 - l.matches(']').count() as i32;
                continue;
            }
            if depth > 0 {
                depth += l.matches('[').count() as i32 - l.matches(']').count() as i32;
                continue;
            }
            out.push(l);
        }
        out.join("\n")
    };
    Outcome {
        code: o.code,
        out: cut(&o.out),
        err: cut(&o.err),
    }
}

/// Stock Lake's output `s` with its toolchain `stock` (as given and canonical) named as slean's,
/// `slean`: the paths into a toolchain that the two outputs share otherwise.
fn as_slean_toolchain(s: &str, stock: &Path, slean: &Path) -> String {
    let slean = slean.to_string_lossy();
    let mut s = s.to_string();
    let mut forms = vec![stock.to_path_buf()];
    if let Ok(c) = std::fs::canonicalize(stock) {
        forms.push(c);
    }
    // The longest first, so that a canonical path containing the given one is replaced whole.
    forms.sort_by_key(|f| std::cmp::Reverse(f.as_os_str().len()));
    for f in forms {
        let f = f.to_string_lossy();
        if !f.is_empty() && f != slean {
            s = s.replace(f.as_ref(), &slean);
        }
    }
    s
}

fn write(path: &Path, text: &str) -> Result<(), String> {
    if let Some(d) = path.parent() {
        std::fs::create_dir_all(d).map_err(|e| format!("{}: {e}", d.display()))?;
    }
    std::fs::write(path, text).map_err(|e| format!("{}: {e}", path.display()))
}

/// Copies the directory tree `from` into `to` (created), files with their permissions.
fn copy_tree_into(from: &Path, to: &Path) -> Result<(), String> {
    std::fs::create_dir_all(to).map_err(|e| format!("{}: {e}", to.display()))?;
    for e in std::fs::read_dir(from).map_err(|e| format!("{}: {e}", from.display()))? {
        let e = e.map_err(|e| e.to_string())?;
        let (src, dst) = (e.path(), to.join(e.file_name()));
        if src.is_dir() {
            copy_tree_into(&src, &dst)?;
        } else {
            std::fs::copy(&src, &dst).map_err(|e| format!("{}: {e}", src.display()))?;
        }
    }
    Ok(())
}

/// Each file under `dir` (none when it is missing), as `<label>/<relative path>` and its bytes,
/// sorted.
fn tree_files(dir: &Path, label: &str) -> Result<Vec<(String, Vec<u8>)>, String> {
    let mut out = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else {
            continue;
        };
        for e in rd.flatten() {
            let path = e.path();
            if path.is_dir() {
                stack.push(path);
            } else {
                let rel = path
                    .strip_prefix(dir)
                    .unwrap_or(&path)
                    .to_string_lossy()
                    .into_owned();
                let bytes = std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
                out.push((format!("{label}/{rel}"), bytes));
            }
        }
    }
    out.sort();
    Ok(out)
}

/// The workspace: `foo`, requiring `bar` by path.
fn fixture(root: &Path) -> Result<PathBuf, String> {
    let toolchain = "leanprover/lean4:v4.36.0\n";
    let bar = root.join("bar");
    write(&bar.join("lean-toolchain"), toolchain)?;
    write(
        &bar.join("lakefile.toml"),
        "name = \"bar\"\nversion = \"0.2.0\"\n\n[[lean_lib]]\nname = \"Bar\"\n",
    )?;
    write(
        &bar.join("Bar.lean"),
        "module\n\npublic def Bar.x : Nat := 41\n",
    )?;
    let ws = root.join("foo");
    write(&ws.join("lean-toolchain"), toolchain)?;
    write(
        &ws.join("lakefile.toml"),
        "name = \"foo\"\nversion = \"0.1.0\"\ndefaultTargets = [\"Foo\"]\n\n[[require]]\nname = \"bar\"\npath = \"../bar\"\n\n[[lean_lib]]\nname = \"Foo\"\nglobs = [\"Foo.*\"]\n",
    )?;
    write(
        &ws.join("Foo.lean"),
        "module\n\npublic import Foo.Basic\npublic import Bar\n\npublic def z := Bar.x + 1\n",
    )?;
    write(
        &ws.join("Foo/Basic.lean"),
        "module\n\npublic def hello := \"world\"\ntheorem t : 1 + 1 = 2 := rfl\nprivate def secret := 7\n",
    )?;
    write(
        &ws.join("Foo/Legacy.lean"),
        "import Foo.Basic\n\ndef legacy := hello\n#eval legacy\n",
    )?;
    write(
        &ws.join("Foo/Meta.lean"),
        "module\n\nmeta import Foo.Basic\nimport all Foo.Basic\n\ndef y := secret + 2\n#eval y\n",
    )?;
    Ok(ws)
}

/// The files under `dir` with extension `ext`.
fn files_with(dir: &Path, ext: &str, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for e in entries.flatten() {
        let p = e.path();
        if p.is_dir() {
            files_with(&p, ext, out);
        } else if p.extension().is_some_and(|x| x == ext) {
            out.push(p);
        }
    }
}

/// Each module's trace (its `.trace` file under `dir`, by path relative to `dir`): its depHash and
/// the part hashes of its outputs descriptor, and its content id (`s`) apart.
fn traces(dir: &Path) -> Result<Vec<(String, String, Option<String>)>, String> {
    let mut files = Vec::new();
    files_with(dir, "trace", &mut files);
    files.sort();
    let mut out = Vec::new();
    for f in files {
        let text = std::fs::read_to_string(&f).map_err(|e| format!("{}: {e}", f.display()))?;
        let v: serde_json::Value =
            serde_json::from_str(&text).map_err(|e| format!("{}: {e}", f.display()))?;
        let mut o = v.get("outputs").cloned().unwrap_or_default();
        let s = o
            .as_object_mut()
            .and_then(|o| o.remove("s"))
            .and_then(|s| s.as_str().map(str::to_string));
        let rel = f.strip_prefix(dir).unwrap_or(&f).display().to_string();
        out.push((rel, format!("{} {}", v["depHash"], o), s));
    }
    Ok(out)
}

/// What a build reports that must match: its exit code, and its output's lines with the fixture's
/// workspace's directory as `<ws>`, job numbers and durations cut, sorted (independent jobs finish in any
/// order).
fn comparable(o: &Outcome, ws: &Path) -> (i32, Vec<String>) {
    // The fixture's directory (the workspace's and its dependency's parent).
    let ws = ws.parent().unwrap_or(ws).to_string_lossy();
    let mut lines: Vec<String> = format!("{}{}", o.out, o.err)
        .replace(ws.as_ref(), "<ws>")
        .lines()
        .map(|l| {
            let l = match l.rfind(" (") {
                Some(i) if l.ends_with(')') && l[i + 2..l.len() - 1].ends_with('s') => &l[..i],
                _ => l,
            };
            // A job's `[k/N]`: Lake numbers jobs as they finish.
            match (l.find('['), l.find('/'), l.find(']')) {
                (Some(a), Some(s), Some(b))
                    if a < s && s < b && l[a + 1..s].bytes().all(|c| c.is_ascii_digit()) =>
                {
                    format!("{}[_{}", &l[..a], &l[s..])
                }
                _ => l.to_string(),
            }
        })
        .collect();
    lines.sort();
    (o.code, lines)
}

/// [`comparable`]'s lines with each job's total blanked too (`[_/_]`): Lake's monitor prints a
/// job that finishes early with the total registered so far (`✔ [0/3] Ran root:extraDep` in a
/// build of 8 jobs), slean's native report knows it from the start; the last line still compares
/// the totals (`Build completed successfully (8 jobs).`).
fn without_totals((code, lines): (i32, Vec<String>)) -> (i32, Vec<String>) {
    let mut lines: Vec<String> = lines
        .into_iter()
        .map(|l| match (l.find("[_/"), l.find(']')) {
            (Some(a), Some(b)) if a + 3 < b && l[a + 3..b].bytes().all(|c| c.is_ascii_digit()) => {
                format!("{}[_/_]{}", &l[..a], &l[b + 1..])
            }
            _ => l,
        })
        .collect();
    lines.sort();
    (code, lines)
}

fn count(o: &Outcome, word: &str) -> usize {
    o.out
        .lines()
        .chain(o.err.lines())
        .filter(|l| l.contains(word))
        .count()
}

pub fn run(args: &Args) -> Result<(), String> {
    let lake = args
        .value("slean")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo_root().join("target/slean-toolchain/bin/lake"));
    let lake = std::path::absolute(&lake).map_err(|e| format!("{}: {e}", lake.display()))?;
    let sysroot = lake
        .parent()
        .and_then(Path::parent)
        .ok_or("--slean: a toolchain's bin/lake")?
        .to_string_lossy()
        .into_owned();
    let scratch = repo_root().join("target/lake-slean-check");
    let _ = std::fs::remove_dir_all(&scratch);
    let native_ws = fixture(&scratch.join("native"))?;
    let olean_ws = fixture(&scratch.join("olean"))?;
    // Native mode is the default (spec 038 FR2, DEC-1); the `.olean` build asks for its files.
    let native_env = [("LEAN_SYSROOT", sysroot.as_str())];
    let olean_env = [("SLEAN_OLEAN", "1"), ("LEAN_SYSROOT", sysroot.as_str())];
    // The manifests first, the dependency's too (a workspace missing one goes to Lake's own build,
    // which writes `.olean` files).
    let update = |ws: &Path| -> Result<(), String> {
        for dir in [ws.parent().unwrap_or(ws).join("bar"), ws.to_path_buf()] {
            let u = run_in(&dir, &lake, &["update"], &olean_env)?;
            if u.code != 0 {
                return Err(format!(
                    "lake update in {}:\n{}{}",
                    dir.display(),
                    u.out,
                    u.err
                ));
            }
        }
        Ok(())
    };
    update(&native_ws)?;
    update(&olean_ws)?;
    let mut failures = Vec::new();
    let mut step = |k: usize, what: &str, ok: bool, detail: String| {
        println!(" {k}. {what:<46} {}", if ok { "ok" } else { "WRONG" });
        if !ok {
            failures.push(format!("{what}:\n{detail}"));
        }
    };
    // 1. The first builds.
    let n1 = run_in(&native_ws, &lake, &["build"], &native_env)?;
    let o1 = run_in(&olean_ws, &lake, &["build"], &olean_env)?;
    step(
        1,
        "first build: as with .olean files",
        n1.code == 0 && comparable(&n1, &native_ws) == comparable(&o1, &olean_ws),
        format!(
            "native:\n{}{}\n.olean:\n{}{}",
            n1.out, n1.err, o1.out, o1.err
        ),
    );
    let (mut sleans, mut oleans) = (Vec::new(), Vec::new());
    for dir in [native_ws.join(".lake"), scratch.join("native/bar/.lake")] {
        files_with(&dir, "slean", &mut sleans);
        files_with(&dir, "olean", &mut oleans);
    }
    step(
        2,
        "native: each module its own .slean, no .olean",
        sleans.len() == 5 && oleans.is_empty(),
        format!(".slean: {sleans:?}\n.olean: {oleans:?}"),
    );
    // 3. The same traces, the content id aside.
    let (nt, ot) = (
        traces(&native_ws.join(".lake"))?,
        traces(&olean_ws.join(".lake"))?,
    );
    let strip = |t: &[(String, String, Option<String>)]| -> Vec<(String, String)> {
        t.iter().map(|(f, h, _)| (f.clone(), h.clone())).collect()
    };
    let ids = nt.iter().filter(|(_, _, s)| s.is_some()).count();
    step(
        3,
        "traces: Lake's, with each module's content id",
        strip(&nt) == strip(&ot) && ids == nt.len() && !nt.is_empty(),
        format!("native: {nt:#?}\n.olean: {ot:#?}"),
    );
    // 4. A no-op build replays everything.
    let n2 = run_in(&native_ws, &lake, &["build"], &native_env)?;
    step(
        4,
        "no-op: nothing built",
        n2.code == 0 && count(&n2, "Built") == 0,
        format!("{}{}", n2.out, n2.err),
    );
    // 5. A proof-only edit: the public part is unchanged.
    let edit = "module\n\npublic def hello := \"world\"\ntheorem t : 1 + 1 = 2 := by decide\nprivate def secret := 7\n";
    write(&native_ws.join("Foo/Basic.lean"), edit)?;
    write(&olean_ws.join("Foo/Basic.lean"), edit)?;
    let n3 = run_in(&native_ws, &lake, &["build"], &native_env)?;
    let o3 = run_in(&olean_ws, &lake, &["build"], &olean_env)?;
    step(
        5,
        "proof-only edit: rebuilds what .olean's rebuilds",
        n3.code == 0 && comparable(&n3, &native_ws) == comparable(&o3, &olean_ws),
        format!(
            "native:\n{}{}\n.olean:\n{}{}",
            n3.out, n3.err, o3.out, o3.err
        ),
    );
    // 6. SLEAN_OLEAN=1 overrides the native default.
    let compat_ws = fixture(&scratch.join("compat"))?;
    update(&compat_ws)?;
    let c1 = run_in(
        &compat_ws,
        &lake,
        &["build"],
        &[("SLEAN_OLEAN", "1"), ("LEAN_SYSROOT", sysroot.as_str())],
    )?;
    let (mut cs, mut co) = (Vec::new(), Vec::new());
    files_with(&compat_ws.join(".lake"), "slean", &mut cs);
    files_with(&compat_ws.join(".lake"), "olean", &mut co);
    // ... and so does `lake build --olean`.
    let flag_ws = fixture(&scratch.join("flag"))?;
    update(&flag_ws)?;
    let f1 = run_in(&flag_ws, &lake, &["build", "--olean"], &native_env)?;
    let (mut fs, mut fo) = (Vec::new(), Vec::new());
    files_with(&flag_ws.join(".lake"), "slean", &mut fs);
    files_with(&flag_ws.join(".lake"), "olean", &mut fo);
    step(
        6,
        "SLEAN_OLEAN=1, --olean: .olean files",
        c1.code == 0
            && cs.is_empty()
            && co.len() == 4
            && f1.code == 0
            && fs.is_empty()
            && fo.len() == 4,
        format!(
            "SLEAN_OLEAN=1:\n{}{}\n.slean: {cs:?}\n.olean: {co:?}\n--olean:\n{}{}\n.slean: {fs:?}\n.olean: {fo:?}",
            c1.out, c1.err, f1.out, f1.err
        ),
    );
    // 7. Lake's own build (a workspace whose path dependency has no manifest goes to it), natively.
    let lake_ws = fixture(&scratch.join("lake-native"))?;
    let lake_olean_ws = fixture(&scratch.join("lake-olean"))?;
    let l1 = run_in(&lake_ws, &lake, &["build"], &native_env)?;
    let l2 = run_in(&lake_olean_ws, &lake, &["build"], &olean_env)?;
    let (mut ls, mut lo) = (Vec::new(), Vec::new());
    for dir in [lake_ws.join(".lake"), scratch.join("lake-native/bar/.lake")] {
        files_with(&dir, "slean", &mut ls);
        files_with(&dir, "olean", &mut lo);
    }
    let same_traces =
        strip(&traces(&lake_ws.join(".lake"))?) == strip(&traces(&lake_olean_ws.join(".lake"))?);
    step(
        7,
        "Lake's own build: .slean files, as with .olean",
        l1.code == 0
            && comparable(&l1, &lake_ws) == comparable(&l2, &lake_olean_ws)
            && ls.len() == 5
            && lo.is_empty()
            && same_traces,
        format!(
            "native:\n{}{}\n.olean:\n{}{}\n.slean: {ls:?}\n.olean: {lo:?}\nsame traces: {same_traces}",
            l1.out, l1.err, l2.out, l2.err
        ),
    );
    // 8. ... and its no-op, and `--no-build`, find them built.
    let l3 = run_in(&lake_ws, &lake, &["build"], &native_env)?;
    let l4 = run_in(&lake_ws, &lake, &["build", "--no-build"], &native_env)?;
    step(
        8,
        "Lake's own build: no-op and --no-build",
        l3.code == 0 && count(&l3, "Built") == 0 && l4.code == 0,
        format!(
            "no-op:\n{}{}\n--no-build:\n{}{}",
            l3.out, l3.err, l4.out, l4.err
        ),
    );
    // 9. A module's artifact archive (`:ltar`) holds its `.slean`, and restores it.
    let l5 = run_in(&lake_ws, &lake, &["build", "+Foo.Basic:ltar"], &native_env)?;
    let ltar = lake_ws.join(".lake/build/ir/Foo/Basic.ltar");
    let own = lake_ws.join(".lake/build/lib/lean/Foo/Basic.slean");
    let packed = l5.code == 0 && ltar.is_file();
    let _ = std::fs::remove_file(&own);
    let l6 = run_in(&lake_ws, &lake, &["build"], &native_env)?;
    let restored = l6.code == 0 && own.is_file();
    step(
        9,
        "an archive (:ltar) holds and restores the .slean",
        packed && restored,
        format!(
            "pack (archive {}):\n{}{}\nrestore (.slean {}):\n{}{}",
            ltar.is_file(),
            l5.out,
            l5.err,
            own.is_file(),
            l6.out,
            l6.err
        ),
    );
    // 10. A trace in Lake's old format (the dependency hash alone, a number) is accepted with
    // `--no-build`: the module's part hashes come from its `.slean` (Lake's tests/lake/tests/trace;
    // decoding them inside a build job had deadlocked).
    let traces = {
        let mut v = Vec::new();
        files_with(&native_ws.join(".lake/build/lib/lean"), "trace", &mut v);
        v
    };
    let numeric = traces.iter().all(|t| {
        let Ok(text) = std::fs::read_to_string(t) else {
            return false;
        };
        let hash = text
            .split("\"depHash\":")
            .nth(1)
            .and_then(|r| r.trim_start().strip_prefix('"'))
            .and_then(|r| r.split('"').next())
            .and_then(|h| u64::from_str_radix(h, 16).ok());
        hash.is_some_and(|h| std::fs::write(t, format!("{h}\n")).is_ok())
    });
    let t1 = run_in(&native_ws, &lake, &["build", "--no-build"], &native_env)?;
    step(
        10,
        "traces in Lake's old format: --no-build",
        !traces.is_empty() && numeric && t1.code == 0,
        format!(
            "{} traces rewritten: {numeric}\n{}{}",
            traces.len(),
            t1.out,
            t1.err
        ),
    );
    // 11. Postponed code generation (`compiler.postponeCompile`): a module's IR is `leanir`'s files
    // beside its `.slean`, from which an importer's `leanir` reads it (Lake's
    // tests/lake/tests/moduleCodegen).
    let pc_ws = scratch.join("postponed");
    let write = |rel: &str, text: &str| -> Result<(), String> {
        let f = pc_ws.join(rel);
        std::fs::create_dir_all(f.parent().unwrap_or(&pc_ws)).map_err(|e| e.to_string())?;
        std::fs::write(&f, text).map_err(|e| format!("{}: {e}", f.display()))
    };
    write(
        "lakefile.toml",
        "name = \"pc\"\n\n[leanOptions]\nexperimental.module = true\ncompiler.postponeCompile = true\n\n[[lean_lib]]\nname = \"Pc\"\n",
    )?;
    write(
        "Pc/A.lean",
        "module\n\npublic def twice (n : Nat) : Nat := n + n\n",
    )?;
    write(
        "Pc/B.lean",
        "module\n\nimport Pc.A\n\npublic def viaImport (n : Nat) : Nat := twice n\n",
    )?;
    let pu = run_in(&pc_ws, &lake, &["update"], &olean_env)?;
    let p1 = run_in(&pc_ws, &lake, &["build", "Pc.B:c"], &native_env)?;
    let lib = pc_ws.join(".lake/build/lib/lean/Pc");
    let laid_out = lib.join("A.slean").is_file()
        && !lib.join("A.olean").exists()
        && lib.join("A.ir.sig").is_file()
        && lib.join("A.ir").is_file();
    step(
        11,
        "postponed codegen: IR files beside the .slean",
        pu.code == 0 && p1.code == 0 && laid_out,
        format!(
            "update:\n{}{}\nbuild (A.slean, A.ir.sig, A.ir and no A.olean: {laid_out}):\n{}{}",
            pu.out, pu.err, p1.out, p1.err
        ),
    );
    // 12. An importer is built again when its import's public part changes, and the executable
    // linked from it runs the new code (Lake's tests/lake/tests/rebuild, through Lake's own build:
    // the workspace has an executable). Right after a module's build its trace on disk is the
    // previous build's, which must not give the new `.slean`'s part hashes.
    let rb_ws = scratch.join("rebuild");
    let rb_write = |rel: &str, text: &str| -> Result<(), String> {
        let f = rb_ws.join(rel);
        std::fs::create_dir_all(f.parent().unwrap_or(&rb_ws)).map_err(|e| e.to_string())?;
        std::fs::write(&f, text).map_err(|e| format!("{}: {e}", f.display()))
    };
    rb_write(
        "lakefile.toml",
        "name = \"foo\"\ndefaultTargets = [\"foo\"]\n\n[[lean_lib]]\nname = \"Foo\"\n\n[[lean_exe]]\nname = \"foo\"\nroot = \"Main\"\n",
    )?;
    rb_write("Foo/Test.lean", "def a := \"a\"\n")?;
    rb_write("Foo.lean", "import Foo.Test def hello := a\n")?;
    rb_write(
        "Main.lean",
        "import Foo\n\ndef main : IO Unit :=\n  IO.println s!\"Hello, {hello}!\"\n",
    )?;
    let exe = rb_ws.join(".lake/build/bin/foo");
    let run_exe = || -> String {
        Command::new(&exe)
            .output()
            .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
            .unwrap_or_default()
    };
    let r1 = run_in(&rb_ws, &lake, &["build"], &native_env)?;
    let first = run_exe();
    rb_write("Foo/Test.lean", "def b := \"b\"\n")?;
    rb_write("Foo.lean", "import Foo.Test def hello := b\n")?;
    let r2 = run_in(&rb_ws, &lake, &["build", "Foo"], &native_env)?;
    let r3 = run_in(&rb_ws, &lake, &["build"], &native_env)?;
    let second = run_exe();
    let native = rb_ws.join(".lake/build/lib/lean/Foo.slean").is_file()
        && !rb_ws.join(".lake/build/lib/lean/Foo.olean").exists();
    step(
        12,
        "an import's public change rebuilds its importer",
        r1.code == 0
            && r2.code == 0
            && r3.code == 0
            && native
            && first == "Hello, a!"
            && second == "Hello, b!",
        format!(
            "runs: {first:?} then {second:?} (native: {native})\nfirst build:\n{}{}\nlake build Foo:\n{}{}\nlake build:\n{}{}",
            r1.out, r1.err, r2.out, r2.err, r3.out, r3.err
        ),
    );
    // 13. A module whose name has a component Lean escapes (`Num.«3d»`, a leading digit) is held in
    // its own `.slean` under its name's components (`Num.3d`), as importers look it up
    // (formal-conjectures' `FormalConjecturesForMathlib.Geometry.«3d»`).
    let dg_ws = scratch.join("digit");
    let dg_write = |rel: &str, text: &str| -> Result<(), String> {
        let f = dg_ws.join(rel);
        std::fs::create_dir_all(f.parent().unwrap_or(&dg_ws)).map_err(|e| e.to_string())?;
        std::fs::write(&f, text).map_err(|e| format!("{}: {e}", f.display()))
    };
    dg_write(
        "lakefile.toml",
        "name = \"num\"\ndefaultTargets = [\"Num\"]\n\n[[lean_lib]]\nname = \"Num\"\n",
    )?;
    dg_write("Num/3d.lean", "def three : Nat := 3\n")?;
    dg_write("Num.lean", "import Num.«3d»\n#eval three\n")?;
    let d1 = run_in(&dg_ws, &lake, &["build"], &native_env)?;
    let d2 = run_in(&dg_ws, &lake, &["build"], &native_env)?;
    let held = dg_ws.join(".lake/build/lib/lean/Num/3d.slean").is_file();
    step(
        13,
        "a module named with an escaped component (Num.«3d»)",
        d1.code == 0 && held && d2.code == 0 && count(&d2, "Built") == 0,
        format!(
            "first build (Num/3d.slean: {held}):\n{}{}\nno-op:\n{}{}",
            d1.out, d1.err, d2.out, d2.err
        ),
    );
    // 14. SIGTERM to `lake` stops the `lean` it runs (spec 031 FR22): lake exits with 128 + 15,
    // its child is gone at once instead of elaborating on unseen, and nothing half-written stays.
    let st_ws = scratch.join("stop");
    let st_write = |rel: &str, text: &str| -> Result<(), String> {
        let f = st_ws.join(rel);
        std::fs::create_dir_all(f.parent().unwrap_or(&st_ws)).map_err(|e| e.to_string())?;
        std::fs::write(&f, text).map_err(|e| format!("{}: {e}", f.display()))
    };
    st_write(
        "lakefile.toml",
        "name = \"slow\"\ndefaultTargets = [\"Slow\"]\n\n[[lean_lib]]\nname = \"Slow\"\n",
    )?;
    st_write("Slow.lean", "#eval IO.sleep 120000\n")?;
    let (ok, detail) = stop_check(&st_ws, &lake, &native_env)?;
    step(14, "SIGTERM to lake stops its lean", ok, detail);
    // 15. A rebuild that fails leaves no `.slean` of the module (Lake leaves no `.olean`: it clears
    // a module's outputs before its `lean` runs; slean-lake's own build once kept phase 1's,
    // tests/pkg/ver_clash). Native only: stock Lake writes no `.slean`.
    for (k, (what, env)) in [("native", native_env.to_vec())].into_iter().enumerate() {
        let fl_ws = scratch.join(format!("fail-{k}"));
        let fl_write = |rel: &str, text: &str| -> Result<(), String> {
            let f = fl_ws.join(rel);
            std::fs::create_dir_all(f.parent().unwrap_or(&fl_ws)).map_err(|e| e.to_string())?;
            std::fs::write(&f, text).map_err(|e| format!("{}: {e}", f.display()))
        };
        fl_write(
            "lakefile.toml",
            "name = \"fail\"\ndefaultTargets = [\"Fail\"]\n\n[[lean_lib]]\nname = \"Fail\"\n",
        )?;
        fl_write("Fail.lean", "def x : Nat := 1\n")?;
        let f1 = run_in(&fl_ws, &lake, &["build"], &env)?;
        let held = fl_ws.join(".lake/build/lib/lean/Fail.slean");
        let first = held.is_file();
        fl_write("Fail.lean", "def x : Nat := \"no\"\n")?;
        let f2 = run_in(&fl_ws, &lake, &["build"], &env)?;
        let olean = fl_ws.join(".lake/build/lib/lean/Fail.olean");
        step(
            15,
            &format!("a failing rebuild leaves no .slean ({what})"),
            f1.code == 0 && first && f2.code != 0 && !held.exists() && !olean.exists(),
            format!(
                "first build exit {} (Fail.slean: {first}); failing rebuild exit {} (Fail.slean left: {}, Fail.olean: {}):\n{}{}",
                f1.code,
                f2.code,
                held.exists(),
                olean.exists(),
                f2.out,
                f2.err
            ),
        );
    }
    // 16. A build where a module fails: its report starts with `fetchImportInfo`'s module-system
    // warnings, and a module importing it is shown as run with its own (real-closed-field), as
    // Lake's own build reports them (the trace lines aside).
    let fw = scratch.join("fw");
    let fw_write = |rel: &str, text: &str| -> Result<(), String> {
        let f = fw.join(rel);
        std::fs::create_dir_all(f.parent().unwrap_or(&fw)).map_err(|e| e.to_string())?;
        std::fs::write(&f, text).map_err(|e| format!("{}: {e}", f.display()))
    };
    fw_write(
        "msys/lakefile.toml",
        "name = \"msys\"\nrequiresModuleSystem = true\n\n[[lean_lib]]\nname = \"Msys\"\n",
    )?;
    fw_write("msys/Msys/A.lean", "module\npublic def a : Nat := 1\n")?;
    fw_write(
        "root/lakefile.toml",
        "name = \"fw\"\ndefaultTargets = [\"Fw\"]\n\n[[require]]\nname = \"msys\"\npath = \"../msys\"\n\n[[lean_lib]]\nname = \"Fw\"\n",
    )?;
    fw_write(
        "root/Fw/Bad.lean",
        "import Msys.A\ndef bad : Nat := \"no\"\n",
    )?;
    fw_write(
        "root/Fw/Next.lean",
        "import Fw.Bad\nimport Msys.A\ndef next : Nat := a\n",
    )?;
    fw_write("root/Fw.lean", "import Fw.Next\n")?;
    let fw_root = fw.join("root");
    run_in(&fw_root, &lake, &["update"], &native_env)?;
    let shown = |o: &Outcome| -> (i32, Vec<String>) {
        let (code, lines) = comparable(o, &fw_root);
        let lines = lines
            .into_iter()
            .filter(|l| !l.starts_with("trace:") && !l.starts_with("info:"))
            .collect();
        (code, lines)
    };
    let clean = || {
        let _ = std::fs::remove_dir_all(fw_root.join(".lake/build"));
        let _ = std::fs::remove_dir_all(fw.join("msys/.lake/build"));
    };
    clean();
    let lake_own = run_in(&fw_root, &lake, &["build"], &[native_env[0], REFERENCE])?;
    clean();
    let native = run_in(&fw_root, &lake, &["build"], &native_env)?;
    let (want, got) = (shown(&lake_own), shown(&native));
    let ran_next = got
        .1
        .iter()
        .any(|l| l.starts_with("⚠ [_/") && l.ends_with("] Ran Fw.Next"));
    step(
        16,
        "a failed module's dependents' warnings, as Lake's own build",
        want == got && want.0 != 0 && ran_next,
        format!(
            "Lake's own build (exit {}):\n{}\nnative (exit {}):\n{}",
            want.0,
            want.1.join("\n"),
            got.0,
            got.1.join("\n")
        ),
    );
    // 17. A no-op starts no pool of threads (spec 030 FR17): `lake`'s workers start as nodes become
    // ready, so a no-op of the native fixture runs on a handful of threads whatever the machine's
    // core count (rayon's pool of `available_parallelism` threads made a 192-core machine's no-op
    // take 330 MB).
    let (code, threads) = max_threads(&native_ws, &lake, &native_env)?;
    step(
        17,
        "a no-op starts no pool of threads",
        code == 0 && threads <= 6,
        format!("no-op exit {code}, at most {threads} threads"),
    );
    // 18. Lake's ANSI mode (`--ansi`, as on a terminal) natively (spec 031 FR23): the same
    // reports as Lake's own build in that mode, colored, only jobs with output, the spinner line
    // cleared before each (compared as a terminal shows them: each line's text after its last
    // carriage return, the clear-line sequence and leftover spinner lines dropped).
    clean();
    let ansi_log = scratch.join("ansi-native.log");
    let ansi_log_s = ansi_log.to_string_lossy().into_owned();
    let lake_log = format!("lake-native={ansi_log_s}");
    let own = run_in(
        &fw_root,
        &lake,
        &["build", "--ansi"],
        &[native_env[0], REFERENCE],
    )?;
    clean();
    let native = run_in(
        &fw_root,
        &lake,
        &["build", "--ansi"],
        &[native_env[0], ("SLEAN_LOG", lake_log.as_str())],
    )?;
    let on_terminal = |o: &Outcome| -> (i32, Vec<String>) {
        let shown = |s: &str| -> String {
            s.lines()
                .map(|l| l.rsplit('\r').next().unwrap_or("").replace("\x1b[2K", ""))
                .filter(|l| {
                    !l.is_empty()
                        && !['⣾', '⣷', '⣯', '⣟', '⡿', '⢿', '⣻', '⣽']
                            .iter()
                            .any(|c| l.starts_with(*c))
                })
                .collect::<Vec<_>>()
                .join("\n")
                + "\n"
        };
        let o = Outcome {
            code: o.code,
            out: shown(&o.out),
            err: shown(&o.err),
        };
        let (code, lines) = comparable(&o, &fw_root);
        let lines = lines
            .into_iter()
            .filter(|l| !l.contains("trace:") && !l.starts_with("info:"))
            .collect();
        (code, lines)
    };
    let (want, got) = (on_terminal(&own), on_terminal(&native));
    let path = std::fs::read_to_string(&ansi_log).unwrap_or_default();
    let colored = got.1.iter().any(|l| l.contains("\x1b[1;31m✖"));
    step(
        18,
        "lake build --ansi natively, as Lake's own build",
        path.lines().any(|l| l.starts_with("native:")) && want == got && colored,
        format!(
            "lake path: {path}\nLake's own build (exit {}):\n{}\nnative (exit {}):\n{}",
            want.0,
            want.1.join("\n"),
            got.0,
            got.1.join("\n")
        ),
    );
    // 19. Log levels natively (spec 031 FR24): `--wfail`, `--iofail`, `--fail-level` fail the jobs
    // whose logs reach the level (shown whole, with the failing verb, listed, exit 1; a replay
    // fails them again), `--log-level` and `-q` hide lower entries: each as Lake's own build
    // reports it (trace lines aside), and natively.
    let lv = scratch.join("lv");
    let lv_write = |rel: &str, text: &str| -> Result<(), String> {
        let f = lv.join(rel);
        std::fs::create_dir_all(f.parent().unwrap_or(&lv)).map_err(|e| e.to_string())?;
        std::fs::write(&f, text).map_err(|e| format!("{}: {e}", f.display()))
    };
    lv_write(
        "msys/lakefile.toml",
        "name = \"msys\"\nrequiresModuleSystem = true\n\n[[lean_lib]]\nname = \"Msys\"\n",
    )?;
    lv_write("msys/Msys/A.lean", "module\npublic def a : Nat := 1\n")?;
    lv_write(
        "root/lakefile.toml",
        "name = \"lv\"\ndefaultTargets = [\"Lv\"]\n\n[[require]]\nname = \"msys\"\npath = \"../msys\"\n\n[[lean_lib]]\nname = \"Lv\"\n",
    )?;
    lv_write(
        "root/Lv/W.lean",
        "import Msys.A\ndef w (x : Nat) : Nat := 1\n#eval 1 + 1\n",
    )?;
    lv_write("root/Lv/P.lean", "def plain (y : Nat) : Nat := 2\n")?;
    lv_write("root/Lv/I.lean", "#eval 2 + 2\n")?;
    lv_write("root/Lv.lean", "import Lv.W\nimport Lv.P\nimport Lv.I\n")?;
    let lv_root = lv.join("root");
    run_in(&lv_root, &lake, &["update"], &native_env)?;
    let lv_clean = || {
        let _ = std::fs::remove_dir_all(lv_root.join(".lake/build"));
        let _ = std::fs::remove_dir_all(lv.join("msys/.lake/build"));
    };
    let lv_log = scratch.join("lv-native.log");
    let lv_log_arg = format!("lake-native={}", lv_log.to_string_lossy());
    let without_traces = |o: &Outcome| -> (i32, Vec<String>) {
        let (code, lines) = comparable(o, &lv_root);
        (
            code,
            lines
                .into_iter()
                .filter(|l| !l.starts_with("trace:"))
                .collect(),
        )
    };
    let mut lv_wrong = Vec::new();
    for args in [
        vec!["--wfail"],
        vec!["--iofail"],
        vec!["--fail-level=warning"],
        vec!["--log-level=warning"],
        vec!["-q"],
    ] {
        let mut cmd = vec!["build"];
        cmd.extend(args.iter().copied());
        let mut want = Vec::new();
        lv_clean();
        for _ in 0..2 {
            let o = run_in(&lv_root, &lake, &cmd, &[native_env[0], REFERENCE])?;
            want.push(without_traces(&o));
        }
        lv_clean();
        let _ = std::fs::remove_file(&lv_log);
        let mut got = Vec::new();
        for _ in 0..2 {
            let o = run_in(
                &lv_root,
                &lake,
                &cmd,
                &[native_env[0], ("SLEAN_LOG", lv_log_arg.as_str())],
            )?;
            got.push(without_traces(&o));
        }
        let native = std::fs::read_to_string(&lv_log)
            .unwrap_or_default()
            .lines()
            .filter(|l| l.starts_with("native:"))
            .count();
        if want != got || native != 2 {
            lv_wrong.push(format!(
                "lake {}: {native} of 2 runs native\nLake's own build:\n{:?}\nnative:\n{:?}",
                cmd.join(" "),
                want,
                got
            ));
        }
    }
    step(
        19,
        "log levels (--wfail, --iofail, --fail-level, --log-level, -q) natively",
        lv_wrong.is_empty(),
        lv_wrong.join("\n\n"),
    );
    // 20. A bare `lake build` where the root package has no default targets: Lake's warning (none
    // with `--allow-empty`), "Nothing to build." (none under `-q`), exit 1 when warnings fail
    // (`--wfail`), natively and as Lake's own build prints it.
    let nt = scratch.join("nodefault");
    std::fs::create_dir_all(nt.join("Foo")).map_err(|e| e.to_string())?;
    std::fs::write(
        nt.join("lakefile.toml"),
        "name = \"nt\"\n\n[[lean_lib]]\nname = \"Foo\"\n",
    )
    .map_err(|e| e.to_string())?;
    std::fs::write(nt.join("Foo.lean"), "def a := 1\n").map_err(|e| e.to_string())?;
    run_in(&nt, &lake, &["update"], &native_env)?;
    let nt_log = scratch.join("nodefault-native.log");
    let nt_log_arg = format!("lake-native={}", nt_log.to_string_lossy());
    let mut nt_wrong = Vec::new();
    for args in [
        vec![],
        vec!["-v"],
        vec!["-q"],
        vec!["--no-build"],
        vec!["--wfail"],
        vec!["--allow-empty"],
    ] {
        let mut cmd = vec!["build"];
        cmd.extend(args.iter().copied());
        let own = run_in(&nt, &lake, &cmd, &[native_env[0], REFERENCE])?;
        let _ = std::fs::remove_file(&nt_log);
        let native = run_in(
            &nt,
            &lake,
            &cmd,
            &[native_env[0], ("SLEAN_LOG", nt_log_arg.as_str())],
        )?;
        let ran_native = std::fs::read_to_string(&nt_log)
            .unwrap_or_default()
            .lines()
            .any(|l| l.starts_with("native:"));
        if (own.code, &own.out, &own.err) != (native.code, &native.out, &native.err) || !ran_native
        {
            nt_wrong.push(format!(
                "lake {} (native: {ran_native}): Lake's own build exit {}:\n{}{}\nnative exit {}:\n{}{}",
                cmd.join(" "),
                own.code,
                own.out,
                own.err,
                native.code,
                native.out,
                native.err
            ));
        }
    }
    step(
        20,
        "no default targets: Lake's warning and Nothing to build, natively",
        nt_wrong.is_empty(),
        nt_wrong.join("\n\n"),
    );
    // 21. Lake's artifact cache holding another project's entries leaves the build native (Lake
    // looks a stale artifact up under its own package's scope only); an entry under the
    // workspace's own package leaves an up-to-date build native too (Lake looks up only what it
    // rebuilds), and an out-of-date module whose input the cache has no entry for is built
    // natively (spec 031 FR15, FR47: slean's build looks it up itself).
    let ac = scratch.join("artcache");
    std::fs::create_dir_all(ac.join("Ac")).map_err(|e| e.to_string())?;
    std::fs::write(
        ac.join("lakefile.toml"),
        "name = \"ac\"\ndefaultTargets = [\"Ac\"]\n\n[[lean_lib]]\nname = \"Ac\"\n",
    )
    .map_err(|e| e.to_string())?;
    std::fs::write(ac.join("Ac.lean"), "def a := 1\n").map_err(|e| e.to_string())?;
    let cache = scratch.join("artcache-cache");
    for (f, text) in [
        ("artifacts/0123.olean", "x"),
        ("outputs/other/12ab.json", "{}"),
    ] {
        let p = cache.join(f);
        std::fs::create_dir_all(p.parent().unwrap_or(&cache)).map_err(|e| e.to_string())?;
        std::fs::write(&p, text).map_err(|e| e.to_string())?;
    }
    let cache_s = cache.to_string_lossy().into_owned();
    let ac_log = scratch.join("artcache.log");
    let ac_log_arg = format!("lake-native={}", ac_log.to_string_lossy());
    let ac_env = [
        native_env[0],
        ("LAKE_CACHE_DIR", cache_s.as_str()),
        ("SLEAN_LOG", ac_log_arg.as_str()),
    ];
    run_in(&ac, &lake, &["update"], &native_env)?;
    let a1 = run_in(&ac, &lake, &["build"], &ac_env)?;
    let first = std::fs::read_to_string(&ac_log).unwrap_or_default();
    std::fs::create_dir_all(cache.join("outputs/ac")).map_err(|e| e.to_string())?;
    std::fs::write(cache.join("outputs/ac/34cd.json"), "{}").map_err(|e| e.to_string())?;
    let _ = std::fs::remove_file(&ac_log);
    let a2 = run_in(&ac, &lake, &["build"], &ac_env)?;
    let second = std::fs::read_to_string(&ac_log).unwrap_or_default();
    std::fs::write(ac.join("Ac.lean"), "def a := 2\n").map_err(|e| e.to_string())?;
    let _ = std::fs::remove_file(&ac_log);
    let a3 = run_in(&ac, &lake, &["build"], &ac_env)?;
    let third = std::fs::read_to_string(&ac_log).unwrap_or_default();
    step(
        21,
        "another project's artifact cache entries leave the build native",
        a1.code == 0
            && first.lines().any(|l| l.starts_with("native:"))
            && a2.code == 0
            && second.lines().any(|l| l.starts_with("native:"))
            && a3.code == 0
            && third.lines().any(|l| l.starts_with("native:"))
            && a3.out.contains("Built Ac"),
        format!(
            "with another project's entries: {first}with the workspace's own: {second}its module edited: {third}"
        ),
    );
    // 22. `-K` and `-R` run natively (spec 031 FR1): a `lakefile.lean` reading `get_config?` is
    // elaborated by Lake's loader with them, so the native build passes what they select; a
    // `lakefile.toml` reads neither.
    let kr = scratch.join("kopts");
    std::fs::create_dir_all(kr.join("K")).map_err(|e| e.to_string())?;
    std::fs::write(
        kr.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\n\npackage kopts\n\n@[default_target]\nlean_lib K where\n  moreLeanArgs := if (get_config? flag).isSome then #[\"-DmaxRecDepth=1234\"] else #[]\n",
    )
    .map_err(|e| e.to_string())?;
    std::fs::write(kr.join("K.lean"), "def k := 1\n").map_err(|e| e.to_string())?;
    run_in(&kr, &lake, &["update"], &native_env)?;
    let kr_log = scratch.join("kopts.log");
    let kr_log_arg = format!("lake-native={}", kr_log.to_string_lossy());
    let k1 = run_in(
        &kr,
        &lake,
        &["build", "-v", "-R", "-Kflag=1"],
        &[native_env[0], ("SLEAN_LOG", kr_log_arg.as_str())],
    )?;
    let k_path = std::fs::read_to_string(&kr_log).unwrap_or_default();
    let toml_ws = scratch.join("nodefault");
    let _ = std::fs::remove_file(&kr_log);
    let k2 = run_in(
        &toml_ws,
        &lake,
        &["build", "Foo", "-R", "-Kx=y"],
        &[native_env[0], ("SLEAN_LOG", kr_log_arg.as_str())],
    )?;
    let t_path = std::fs::read_to_string(&kr_log).unwrap_or_default();
    step(
        22,
        "-K and -R run natively",
        k1.code == 0
            && k_path.lines().any(|l| l.starts_with("native:"))
            && format!("{}{}", k1.out, k1.err).contains("-DmaxRecDepth=1234")
            && k2.code == 0
            && t_path.lines().any(|l| l.starts_with("native:")),
        format!(
            "lakefile.lean -R -Kflag=1 (exit {}): {k_path}{}{}\nlakefile.toml -R -Kx=y (exit {}): {t_path}{}{}",
            k1.code, k1.out, k1.err, k2.code, k2.out, k2.err
        ),
    );
    // 23. A `lakefile.lean` library's default facets come from Lake's description (full names):
    // an unqualified facet, which Lake's TOML encoding writes as `[anonymous]` (a TOML that does
    // not decode), is declined for what it is, and Lake reports its unknown facet (spec 031 FR25).
    let bf = scratch.join("beamfacets");
    std::fs::create_dir_all(&bf).map_err(|e| e.to_string())?;
    std::fs::write(
        bf.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\n\npackage beam\n\n@[default_target]\nlean_lib Beam where\n  defaultFacets := #[`shared]\n",
    )
    .map_err(|e| e.to_string())?;
    std::fs::write(bf.join("Beam.lean"), "def b := 1\n").map_err(|e| e.to_string())?;
    let bf_log = scratch.join("beamfacets.log");
    let bf_log_arg = format!("lake-native={}", bf_log.to_string_lossy());
    let b1 = run_in(
        &bf,
        &lake,
        &["build"],
        &[native_env[0], ("SLEAN_LOG", bf_log_arg.as_str())],
    )?;
    let bf_path = std::fs::read_to_string(&bf_log).unwrap_or_default();
    step(
        23,
        "described default facets: an unqualified facet declined for what it is",
        b1.code == 1
            && bf_path.contains("default facets")
            && !bf_path.contains("expected name")
            && format!("{}{}", b1.out, b1.err).contains("unknown facet 'shared'"),
        format!("exit {}: {bf_path}{}{}", b1.code, b1.out, b1.err),
    );
    // 24. `lake exe` natively (spec 031 FR27): the executable built as Lake's own build builds it
    // (its monitor on standard error, no success summary), then run with the arguments after it
    // verbatim, under Lake's augmented environment, its exit code Lake's; the same cold, as a
    // no-op, and for a lakefile.lean workspace from its recorded description, whose `lake env`
    // runs natively too (FR10).
    let exe_ws = |name: &str, lean: bool| -> Result<PathBuf, String> {
        let d = scratch.join(name);
        let config = if lean {
            (
                "lakefile.lean",
                "import Lake\nopen Lake DSL\n\npackage exews\n\nlean_lib Foo\n\n@[default_target]\nlean_exe app where\n  root := `Main\n",
            )
        } else {
            (
                "lakefile.toml",
                "name = \"exews\"\ndefaultTargets = [\"main\"]\n\n[[lean_lib]]\nname = \"Foo\"\n\n[[lean_exe]]\nname = \"main\"\nroot = \"Main\"\n",
            )
        };
        self::write(&d.join(config.0), config.1)?;
        self::write(&d.join("Foo.lean"), "def greeting := \"hi\"\n")?;
        self::write(
            &d.join("Main.lean"),
            "import Foo\ndef main (args : List String) : IO UInt32 := do\n  IO.println s!\"{greeting} {args} {(← IO.getEnv \"LAKE\").isSome}\"\n  return if args.contains \"fail\" then 3 else 0\n",
        )?;
        run_in(&d, &lake, &["update"], &native_env)?;
        Ok(d)
    };
    let own_ws = exe_ws("exe-own", false)?;
    let nat_ws = exe_ws("exe-native", false)?;
    let ex_log = scratch.join("exe.log");
    let ex_log_arg = format!("lake-native={}", ex_log.to_string_lossy());
    let ex_native = [native_env[0], ("SLEAN_LOG", ex_log_arg.as_str())];
    let ex_own = [native_env[0], REFERENCE];
    let mut ex_wrong = Vec::new();
    for args in [
        vec!["exe", "main", "a", "-v", "b"],
        vec!["exe", "main", "x"],
        vec!["exec", "main", "fail"],
    ] {
        let own = run_in(&own_ws, &lake, &args, &ex_own)?;
        let _ = std::fs::remove_file(&ex_log);
        let native = run_in(&nat_ws, &lake, &args, &ex_native)?;
        let ran_native = std::fs::read_to_string(&ex_log)
            .unwrap_or_default()
            .lines()
            .any(|l| l.starts_with("native:"));
        // The executable's output exactly; the build's monitor (standard error) as `comparable`
        // compares builds (durations and finishing order aside).
        let monitor = |o: &Outcome, ws: &Path| {
            comparable(
                &Outcome {
                    code: o.code,
                    out: String::new(),
                    err: o.err.clone(),
                },
                ws,
            )
        };
        if (own.code, &own.out) != (native.code, &native.out)
            || monitor(&own, &own_ws) != monitor(&native, &nat_ws)
            || !ran_native
        {
            ex_wrong.push(format!(
                "lake {} (native: {ran_native}): Lake's own build exit {}:\n{}{}\nnative exit {}:\n{}{}",
                args.join(" "),
                own.code,
                own.out,
                own.err,
                native.code,
                native.out,
                native.err
            ));
        }
    }
    let lean_ws = exe_ws("exe-lean", true)?;
    run_in(&lean_ws, &lake, &["build"], &native_env)?;
    let _ = std::fs::remove_file(&ex_log);
    // (A `lakefile.lean` cannot name a target `main`: its declaration would be the lakefile's.)
    let rec = run_in(&lean_ws, &lake, &["exe", "app", "q"], &ex_native)?;
    let rec_path = std::fs::read_to_string(&ex_log).unwrap_or_default();
    if rec.code != 0
        || rec.out != "hi [q] true\n"
        || !rec_path.lines().any(|l| l.starts_with("native:"))
    {
        ex_wrong.push(format!(
            "lakefile.lean, recorded description: exit {}: {rec_path}{}{}",
            rec.code, rec.out, rec.err
        ));
    }
    // spec 031 FR10: `lake env` of the same recorded workspace natively, as Lake's own prints it.
    let _ = std::fs::remove_file(&ex_log);
    let env_native = run_in(
        &lean_ws,
        &lake,
        &["env", "printenv", "LEAN_PATH"],
        &ex_native,
    )?;
    let env_path = std::fs::read_to_string(&ex_log).unwrap_or_default();
    let env_own = run_in(&lean_ws, &lake, &["env", "printenv", "LEAN_PATH"], &ex_own)?;
    if (env_native.code, &env_native.out) != (env_own.code, &env_own.out)
        || !env_path.lines().any(|l| l.starts_with("native: lake env"))
    {
        ex_wrong.push(format!(
            "lakefile.lean, recorded description, lake env: {env_path}native exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
            env_native.code, env_native.out, env_native.err, env_own.code, env_own.out, env_own.err
        ));
    }
    step(
        24,
        "lake exe natively, as Lake runs it",
        ex_wrong.is_empty(),
        ex_wrong.join("\n\n"),
    );
    // 25. A library whose default facets are `static` builds natively as stock Lake's build does
    // (its object files and `lib<libName>.a`, the monitor the same, durations and finishing order
    // aside), and a native no-op then replays it all (spec 031 FR28).
    let static_ws = |name: &str| -> Result<PathBuf, String> {
        let d = scratch.join(name);
        self::write(
            &d.join("lakefile.toml"),
            "name = \"st\"\ndefaultTargets = [\"Foo\"]\n\n[[lean_lib]]\nname = \"Foo\"\ndefaultFacets = [\"static\"]\n",
        )?;
        self::write(&d.join("Foo.lean"), "import Foo.A\ndef b := a + 1\n")?;
        self::write(&d.join("Foo/A.lean"), "def a := 1\n")?;
        run_in(&d, &lake, &["update"], &native_env)?;
        Ok(d)
    };
    let st_own = static_ws("static-own")?;
    let st_nat = static_ws("static-native")?;
    let st_log = scratch.join("static.log");
    let st_log_arg = format!("lake-native={}", st_log.to_string_lossy());
    let own = run_in(
        &st_own,
        &lake,
        &["build", "-v"],
        &[native_env[0], REFERENCE],
    )?;
    let native = run_in(
        &st_nat,
        &lake,
        &["build", "-v"],
        &[native_env[0], ("SLEAN_LOG", st_log_arg.as_str())],
    )?;
    let st_path = std::fs::read_to_string(&st_log).unwrap_or_default();
    let shown = |o: &Outcome, ws: &Path| {
        let (code, lines) = comparable(o, ws);
        let lines: Vec<String> = lines
            .into_iter()
            .filter(|l| !l.starts_with("trace:") && !l.starts_with("info:"))
            .collect();
        (code, lines)
    };
    let archive = st_nat.join(".lake/build/lib/libst_Foo.a");
    let replay = run_in(&st_nat, &lake, &["build"], &native_env)?;
    step(
        25,
        "a static library natively, as Lake's own build makes it",
        own.code == 0
            && shown(&own, &st_own) == shown(&native, &st_nat)
            && st_path.lines().any(|l| l.starts_with("native:"))
            && archive.is_file()
            && replay.code == 0
            && !replay.out.contains("Built"),
        format!(
            "Lake's own build exit {}:\n{}{}\nnative exit {} ({st_path}):\n{}{}\narchive: {}\nnative no-op after: {}{}",
            own.code,
            own.out,
            own.err,
            native.code,
            native.out,
            native.err,
            archive.is_file(),
            replay.out,
            replay.err
        ),
    );
    // 26. An `extern_lib` in a `lakefile.lean` is described as a target, not declined (spec 031
    // FR25): a plain library of its package builds natively; a precompiled one needs its native
    // code, so that build goes to Lake, the `extern_lib` named in the reason.
    let el = scratch.join("externlib");
    std::fs::create_dir_all(&el).map_err(|e| e.to_string())?;
    std::fs::write(
        el.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\n\npackage ffidemo\n\nextern_lib ffi pkg := do\n  return Job.pure (pkg.buildDir / \"lib\" / \"libffi.a\")\n\n@[default_target]\nlean_lib Plain\n\nlean_lib Pre where\n  precompileModules := true\n",
    )
    .map_err(|e| e.to_string())?;
    std::fs::write(el.join("Plain.lean"), "def plain := 1\n").map_err(|e| e.to_string())?;
    std::fs::write(el.join("Pre.lean"), "def pre := 2\n").map_err(|e| e.to_string())?;
    let el_log = scratch.join("externlib.log");
    let el_log_arg = format!("lake-native={}", el_log.to_string_lossy());
    let e1 = run_in(
        &el,
        &lake,
        &["build"],
        &[native_env[0], ("SLEAN_LOG", el_log_arg.as_str())],
    )?;
    let plain_path = std::fs::read_to_string(&el_log).unwrap_or_default();
    let _ = std::fs::remove_file(&el_log);
    let e2 = run_in(
        &el,
        &lake,
        &["build", "Pre"],
        &[native_env[0], ("SLEAN_LOG", el_log_arg.as_str())],
    )?;
    let pre_path = std::fs::read_to_string(&el_log).unwrap_or_default();
    step(
        26,
        "an extern_lib sends a build to Lake only when it needs its native code",
        e1.code == 0
            && plain_path.lines().any(|l| l.starts_with("native:"))
            && pre_path
                .lines()
                .any(|l| l.starts_with("delegated") && l.contains("extern_lib ffi")),
        format!(
            "plain library (exit {}): {plain_path}{}{}\nprecompiled library (exit {}): {pre_path}{}{}",
            e1.code, e1.out, e1.err, e2.code, e2.out, e2.err
        ),
    );
    // 27. slean-lake-runner's loader (spec 031 FR35: in the lake process): the same workspace,
    // loaded by Lake's own exported loader: the plain library builds natively; the precompiled one goes to Lake's own CLI, which builds it
    // (or fails) as in step 26.
    let er = scratch.join("externlib-entry");
    std::fs::create_dir_all(&er).map_err(|e| e.to_string())?;
    for f in ["lakefile.lean", "Plain.lean", "Pre.lean"] {
        std::fs::copy(el.join(f), er.join(f)).map_err(|e| e.to_string())?;
    }
    let er_log = scratch.join("externlib-entry.log");
    let er_log_arg = format!("lake-native={}", er_log.to_string_lossy());
    let entry_env = [native_env[0], ("SLEAN_LOG", er_log_arg.as_str())];
    let r1 = run_in(&er, &lake, &["build"], &entry_env)?;
    let entry_plain = std::fs::read_to_string(&er_log).unwrap_or_default();
    let _ = std::fs::remove_file(&er_log);
    let r2 = run_in(&er, &lake, &["build", "Pre"], &entry_env)?;
    let entry_pre = std::fs::read_to_string(&er_log).unwrap_or_default();
    step(
        27,
        "the runner's loader loads a lakefile.lean workspace in process",
        r1.code == 0
            && entry_plain.lines().any(|l| l.starts_with("native:"))
            && entry_pre
                .lines()
                .any(|l| l.starts_with("delegated") && l.contains("extern_lib ffi"))
            && r2.code == e2.code,
        format!(
            "plain library (exit {}): {entry_plain}{}{}\nprecompiled library (exit {}, step 26's {}): {entry_pre}{}{}",
            r1.code, r1.out, r1.err, r2.code, e2.code, r2.out, r2.err
        ),
    );
    // 28. `SLEAN_LOG=import-bases` (spec 030 FR28): a native build's plan reports each root
    // module's dependency import prefix and the fork-server bases serving them (root modules
    // importing D.B, D.B and D.C, and D.C: the base [D.A, D.B] serves two of them first).
    let ib = scratch.join("import-bases");
    self::write(
        &ib.join("dep/lakefile.toml"),
        "name = \"dep\"\n\n[[lean_lib]]\nname = \"D\"\nglobs = [\"D.+\"]\n",
    )?;
    self::write(&ib.join("dep/D/A.lean"), "def a := 1\n")?;
    self::write(&ib.join("dep/D/B.lean"), "import D.A\ndef b := a\n")?;
    self::write(&ib.join("dep/D/C.lean"), "def c := 3\n")?;
    let ib_root = ib.join("root");
    self::write(
        &ib_root.join("lakefile.toml"),
        "name = \"root\"\n\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n\n[[lean_lib]]\nname = \"R\"\nglobs = [\"R.+\"]\n",
    )?;
    self::write(&ib_root.join("R/X.lean"), "import D.B\ndef x := b\n")?;
    self::write(
        &ib_root.join("R/Y.lean"),
        "import D.B\nimport D.C\ndef y := b + c\n",
    )?;
    self::write(&ib_root.join("R/Z.lean"), "import D.C\ndef z := c\n")?;
    run_in(&ib_root, &lake, &["update"], &native_env)?;
    let ib_log = scratch.join("import-bases.log");
    let ib_log_arg = format!("import-bases={}", ib_log.to_string_lossy());
    let ib_run = run_in(
        &ib_root,
        &lake,
        &["build", "R"],
        &[native_env[0], ("SLEAN_LOG", ib_log_arg.as_str())],
    )?;
    let report = std::fs::read_to_string(&ib_log).unwrap_or_default();
    step(
        28,
        "import-bases: a plan's fork-server bases reported",
        ib_run.code == 0
            && report.contains("3 root modules, 3 dependency modules; dependency-prefix imports over all root modules 6")
            && report.contains("base 1: 2 modules (ends at D.B), serves 2 root modules, +4 imports"),
        format!("exit {}: {report}{}{}", ib_run.code, ib_run.out, ib_run.err),
    );
    // 29. The runner's loader answers slean's probes (spec 031 FR20, FR35): a library that needs a custom
    // target, built once, then a no-op is native (the probe found its target
    // fresh), with the output of the same no-op through stock Lake's build.
    let pr_entry = scratch.join("probe-entry");
    let pr_cli = scratch.join("probe-cli");
    crate::lake_custom_check::generate_custom(&pr_entry)?;
    crate::lake_custom_check::generate_custom(&pr_cli)?;
    let pr_log = scratch.join("probe-entry.log");
    let pr_log_arg = format!("lake-native={}", pr_log.to_string_lossy());
    let with_entry = [native_env[0], ("SLEAN_LOG", pr_log_arg.as_str())];
    let p1 = run_in(&pr_entry, &lake, &["build"], &with_entry)?;
    let _ = std::fs::remove_file(&pr_log);
    let p2 = run_in(&pr_entry, &lake, &["build"], &with_entry)?;
    let entry_noop = std::fs::read_to_string(&pr_log).unwrap_or_default();
    run_in(&pr_cli, &lake, &["build"], &[native_env[0], REFERENCE])?;
    let c2 = run_in(&pr_cli, &lake, &["build"], &[native_env[0], REFERENCE])?;
    let same = |o: &Outcome, dir: &Path| {
        let d = dir.to_string_lossy();
        (
            o.code,
            o.out.replace(&*d, "<ws>"),
            o.err.replace(&*d, "<ws>"),
        )
    };
    step(
        29,
        "the runner's loader answers slean's probes: a no-op with a custom target is native",
        p1.code == 0
            && entry_noop.lines().any(|l| l.starts_with("native:"))
            && same(&p2, &pr_entry) == same(&c2, &pr_cli),
        format!(
            "first build (exit {}): {}{}\nno-op through the entry (exit {}): {entry_noop}{}{}\nno-op through Lake's own build (exit {}): {}{}",
            p1.code, p1.out, p1.err, p2.code, p2.out, p2.err, c2.code, c2.out, c2.err
        ),
    );
    // 30. The runner's loader loads once, printing as Lake's own `build` does (spec 031 FR35): a fresh
    // workspace with a path dependency and no manifest (whose load writes one and says so), and a
    // lakefile that logs a warning, natively and through Lake's own build (its CLI, no
    // native path: stock Lake), the same
    // exit code, standard output and error in each case: a first build, a first build with `-q`,
    // and a build with `--wfail`.
    let once = |name: &str| -> Result<PathBuf, String> {
        let ws = scratch.join(name);
        std::fs::create_dir_all(ws.join("dep")).map_err(|e| e.to_string())?;
        std::fs::write(
            ws.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\n\npackage once\n\nrequire dep from \"dep\"\n\nrun_cmd Lean.logWarning \"careful\"\n\n@[default_target]\nlean_lib Once\n",
        )
        .map_err(|e| e.to_string())?;
        std::fs::write(ws.join("Once.lean"), "def once := 1\n").map_err(|e| e.to_string())?;
        std::fs::write(
            ws.join("dep/lakefile.toml"),
            "name = \"dep\"\n\n[[lean_lib]]\nname = \"Dep\"\n",
        )
        .map_err(|e| e.to_string())?;
        std::fs::write(ws.join("dep/Dep.lean"), "def dep := 2\n").map_err(|e| e.to_string())?;
        Ok(ws)
    };
    let mut once_wrong = Vec::new();
    for (label, args) in [
        ("first build", &["build"][..]),
        ("first build, -q", &["build", "-q"][..]),
        ("--wfail", &["build", "--wfail"][..]),
        ("--update", &["build", "--update"][..]),
        ("-U", &["build", "-U"][..]),
        ("--old", &["build", "--old"][..]),
    ] {
        let tag = label.replace([' ', ',', '-'], "");
        let (we, wc) = (
            once(&format!("once-entry-{tag}"))?,
            once(&format!("once-cli-{tag}"))?,
        );
        let e = run_in(&we, &lake, args, &[native_env[0]])?;
        let c = run_in(&wc, &lake, args, &[native_env[0], REFERENCE])?;
        if without_durations(&e, &we) != without_durations(&c, &wc) {
            once_wrong.push(format!(
                "{label}: through the entry exit {}:\n{}{}\nthrough Lake's own build exit {}:\n{}{}",
                e.code, e.out, e.err, c.code, c.out, c.err
            ));
        }
    }
    step(
        30,
        "the runner's loader loads once, printing as Lake's own build does",
        once_wrong.is_empty(),
        once_wrong.join("\n\n"),
    );
    // 31. The fork-server (spec 030 FR29, `SLEAN_DEBUG=fork-server`): the root package's modules
    // built again in it (every job waiting for it: `SLEAN_TUNE=fork-server-start=wait`) give the
    // same files, output and exit status as a build of them in fresh processes; and no child reads
    // a part the server preloaded (SLEAN_LOG=part-memo: no other process reads it again).
    // Each build with empty caches of its own (`XDG_CACHE_HOME`): the server's walk is a cold
    // import, whose files are validated on workers (spec 017 FR28) that it stops before forking.
    let root_build = ib_root.join(".lake/build");
    let _ = std::fs::remove_dir_all(&root_build);
    let cold_cache = |name: &str| {
        let d = scratch.join(name);
        let _ = std::fs::remove_dir_all(&d);
        d.to_string_lossy().into_owned()
    };
    let (fresh_cache, fs_cache) = (cold_cache("cache-fresh"), cold_cache("cache-fork-server"));
    let fresh_run = run_in(
        &ib_root,
        &lake,
        &["build", "R"],
        &[native_env[0], ("XDG_CACHE_HOME", fresh_cache.as_str())],
    )?;
    let fresh_files = tree_bytes(&root_build);
    let _ = std::fs::remove_dir_all(&root_build);
    let fs_log = scratch.join("fork-server.log");
    let pm_log = scratch.join("part-memo.log");
    let fs_log_arg = format!(
        "fork-server={},part-memo={}",
        fs_log.to_string_lossy(),
        pm_log.to_string_lossy()
    );
    let fs_run = run_in(
        &ib_root,
        &lake,
        &["build", "R"],
        &[
            native_env[0],
            ("SLEAN_DEBUG", "fork-server"),
            ("SLEAN_TUNE", "fork-server-start=wait"),
            ("SLEAN_LOG", fs_log_arg.as_str()),
            ("XDG_CACHE_HOME", fs_cache.as_str()),
        ],
    )?;
    let served_files = tree_bytes(&root_build);
    let fs_report = std::fs::read_to_string(&fs_log).unwrap_or_default();
    // `… by pid <pid>[, walked twice …]`
    let server_pid = fs_report
        .split(" by pid ")
        .nth(1)
        .and_then(|s| s.split(|c: char| !c.is_ascii_digit()).next())
        .filter(|s| !s.is_empty())
        .unwrap_or("?")
        .to_string();
    // `part-memo: <pid> read <module> <kind> <files>`. A child may read a module the server never
    // read (a dependency module built after the server started: the server reads nothing after
    // its preload), but none the server preloaded.
    let pm_text = std::fs::read_to_string(&pm_log).unwrap_or_default();
    let read_part = |l: &str| {
        let w: Vec<&str> = l.split_whitespace().collect();
        (w.len() >= 5).then(|| (w[1].to_string(), format!("{} {}", w[3], w[4])))
    };
    let preloaded: std::collections::HashSet<String> = pm_text
        .lines()
        .filter_map(read_part)
        .filter(|(pid, _)| *pid == server_pid)
        .map(|(_, part)| part)
        .collect();
    let child_reads: Vec<String> = pm_text
        .lines()
        .filter(|l| {
            read_part(l).is_some_and(|(pid, part)| pid != server_pid && preloaded.contains(&part))
        })
        .map(String::from)
        .collect();
    let differing: Vec<&String> = fresh_files
        .keys()
        .chain(served_files.keys())
        .filter(|k| fresh_files.get(*k) != served_files.get(*k))
        .collect();
    step(
        31,
        "fork-server: modules built in its children as in fresh processes",
        fresh_run.code == 0
            && fs_report.contains(" modules preloaded ")
            && !fs_report.contains("fresh process")
            && server_pid != "?"
            && child_reads.is_empty()
            && !fresh_files.is_empty()
            && differing.is_empty()
            && comparable(&fs_run, &ib_root) == comparable(&fresh_run, &ib_root),
        format!(
            "exit {} (fresh: {}); files differing: {differing:?}; reads by children: {child_reads:?}\n{fs_report}{}{}",
            fs_run.code, fresh_run.code, fs_run.out, fs_run.err
        ),
    );
    // 32. `lake setup-file` through the runner's loader (spec 031 FR14, FR35): the same fresh workspace,
    // its root module's setup asked twice (the first load writes the manifest, the second is
    // slean's), natively and through stock Lake's CLI: the same
    // exit code, setup JSON
    // and messages each time.
    let (se, sc) = (once("setup-entry")?, once("setup-cli")?);
    let mut setup_wrong = Vec::new();
    for round in ["first", "second"] {
        let e = olean_named(run_in(
            &se,
            &lake,
            &["setup-file", "Once.lean"],
            &[native_env[0]],
        )?);
        let c = run_in(
            &sc,
            &lake,
            &["setup-file", "Once.lean"],
            &[native_env[0], REFERENCE],
        )?;
        if e.code != 0 || without_durations(&e, &se) != without_durations(&c, &sc) {
            setup_wrong.push(format!(
                "{round} setup-file: through the entry exit {}:\n{}{}\nthrough Lake's own CLI exit {}:\n{}{}",
                e.code, e.out, e.err, c.code, c.out, c.err
            ));
        }
    }
    // And one that goes to Lake: a module whose library needs a custom target with an edited
    // input (the entry builds its imports with `setupServerModule`).
    let (ce, cc) = (
        scratch.join("setup-custom-entry"),
        scratch.join("setup-custom-cli"),
    );
    for (dir, env) in [
        (&ce, &[native_env[0]][..]),
        (&cc, &[native_env[0], REFERENCE][..]),
    ] {
        crate::lake_custom_check::generate_custom(dir)?;
        run_in(dir, &lake, &["build"], env)?;
        std::fs::write(dir.join("data.txt"), "two\n").map_err(|e| e.to_string())?;
    }
    let e = olean_named(run_in(
        &ce,
        &lake,
        &["setup-file", "Custom.lean"],
        &[native_env[0]],
    )?);
    let c = run_in(
        &cc,
        &lake,
        &["setup-file", "Custom.lean"],
        &[native_env[0], REFERENCE],
    )?;
    if e.code != 0 || without_durations(&e, &ce) != without_durations(&c, &cc) {
        setup_wrong.push(format!(
            "setup-file of a stale custom target's module: through the entry exit {}:\n{}{}\nthrough Lake's own CLI exit {}:\n{}{}",
            e.code, e.out, e.err, c.code, c.out, c.err
        ));
    }
    step(
        32,
        "setup-file through the runner's loader gives what Lake's own CLI gives",
        setup_wrong.is_empty(),
        setup_wrong.join("\n\n"),
    );
    // 33. A dependency's GitHub release (`preferReleaseBuild`, spec 031 FR18), fetched by the
    // native build (spec 031 FR29; step 35 compares its output with stock Lake's): the archive's
    // native binary removed, its other files kept, the build directory marked.
    let fr = scratch.join("fr18");
    let fr_dep = fr.join("dep");
    self::write(
        &fr_dep.join("lakefile.toml"),
        &format!(
            "name = \"dep\"\ndefaultTargets = [\"Dep\"]\npreferReleaseBuild = true\nreleaseRepo = \"file://{}\"\n\n[[lean_lib]]\nname = \"Dep\"\n",
            fr.join("repo").display()
        ),
    )?;
    self::write(&fr_dep.join("Dep.lean"), "def d := 1\n")?;
    for args in [
        &["init", "-q"][..],
        &["add", "-A"],
        &[
            "-c",
            "user.name=t",
            "-c",
            "user.email=t@t",
            "commit",
            "-qm",
            "dep",
        ],
        &["tag", "v1"],
    ] {
        git(&fr_dep, args)?;
    }
    // The release: a build directory holding a native binary beside a text file.
    let staged = fr.join("staged");
    self::write(&staged.join("lib/lean/fake.so"), "not code\n")?;
    self::write(&staged.join("lib/lean/note.txt"), "kept\n")?;
    let release = fr
        .join("repo/releases/download/v1")
        .join(format!("dep-{}.tar.gz", lean_target()));
    std::fs::create_dir_all(release.parent().unwrap()).map_err(|e| e.to_string())?;
    let tar = Command::new("tar")
        .arg("-czf")
        .arg(&release)
        .arg("-C")
        .arg(&staged)
        .arg(".")
        .status()
        .map_err(|e| format!("tar: {e}"))?;
    if !tar.success() {
        return Err(format!("tar: {tar}"));
    }
    let fr_root = fr.join("root");
    self::write(
        &fr_root.join("lakefile.toml"),
        &format!(
            "name = \"root\"\ndefaultTargets = [\"R\"]\n\n[[require]]\nname = \"dep\"\ngit = \"{}\"\nrev = \"v1\"\n\n[[lean_lib]]\nname = \"R\"\n",
            fr_dep.display()
        ),
    )?;
    self::write(&fr_root.join("R.lean"), "import Dep\ndef r := d\n")?;
    run_in(&fr_root, &lake, &["update"], &native_env)?;
    let fr_run = run_in(&fr_root, &lake, &["build"], &native_env)?;
    let fr_build = fr_root.join(".lake/packages/dep/.lake/build");
    step(
        33,
        "a dependency's release fetched in a build keeps no native binary (FR18)",
        fr_run.code == 0
            && fr_build.join("lib/lean/note.txt").is_file()
            && !fr_build.join("lib/lean/fake.so").exists()
            && fr_build.join(".slean-archive").is_file(),
        format!(
            "exit {}; note.txt {}, fake.so {}, marker {}\n{}{}",
            fr_run.code,
            fr_build.join("lib/lean/note.txt").is_file(),
            fr_build.join("lib/lean/fake.so").exists(),
            fr_build.join(".slean-archive").is_file(),
            fr_run.out,
            fr_run.err
        ),
    );
    // 34. Lake's artifact cache, natively (spec 031 FR15, FR47): a dependency that writes it
    // (`enableArtifactCache`) has its modules' outputs saved by a native build (its mappings
    // under its scope, its artifacts), an edited module saved again; with its first version
    // back and its build directory gone, its module is restored from the cache (not built), the
    // root's importer rebuilt; mappings of another scope restore nothing.
    let ac = scratch.join("artifact-cache");
    let (ac_dep, ac_root, ac_cache) = (ac.join("dep"), ac.join("root"), ac.join("lake-cache"));
    self::write(
        &ac_dep.join("lakefile.toml"),
        "name = \"dep\"\ndefaultTargets = [\"Dep\"]\nenableArtifactCache = true\n\n[[lean_lib]]\nname = \"Dep\"\n",
    )?;
    self::write(&ac_dep.join("Dep.lean"), "def d := 1\n")?;
    self::write(
        &ac_root.join("lakefile.toml"),
        "name = \"root\"\ndefaultTargets = [\"R\"]\n\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n\n[[lean_lib]]\nname = \"R\"\n",
    )?;
    self::write(&ac_root.join("R.lean"), "import Dep\ndef r := d\n")?;
    let ac_log = ac.join("native.log");
    let ac_log_arg = format!("lake-native={}", ac_log.to_string_lossy());
    let ac_cache_s = ac_cache.to_string_lossy().into_owned();
    let ac_env = [
        native_env[0],
        ("LAKE_CACHE_DIR", ac_cache_s.as_str()),
        ("SLEAN_LOG", ac_log_arg.as_str()),
    ];
    let ac_build = |what: &str| -> Result<(Outcome, String), String> {
        let _ = std::fs::remove_file(&ac_log);
        let o = run_in(&ac_root, &lake, &["build"], &ac_env)?;
        let path = std::fs::read_to_string(&ac_log)
            .unwrap_or_default()
            .lines()
            .last()
            .unwrap_or("")
            .to_string();
        let log = format!("{what}: exit {}, {path}\n{}{}", o.code, o.out, o.err);
        Ok((o, log))
    };
    let mapped = |scope: &str| {
        std::fs::read_dir(ac_cache.join("outputs").join(scope))
            .map(|rd| rd.flatten().count())
            .unwrap_or(0)
    };
    run_in(&ac_root, &lake, &["update"], &native_env)?;
    // Mappings of another scope.
    self::write(
        &ac_cache.join("outputs/other/0123456789abcdef.json"),
        "{}\n",
    )?;
    let (first, first_log) = ac_build("first build")?;
    let first_saved = mapped("dep") == 1 && mapped("root") == 0;
    self::write(&ac_dep.join("Dep.lean"), "def d := 2\n")?;
    let (edited, edited_log) = ac_build("dependency edited")?;
    let edited_saved = mapped("dep") == 2;
    self::write(&ac_dep.join("Dep.lean"), "def d := 1\n")?;
    let _ = std::fs::remove_dir_all(ac_dep.join(".lake/build"));
    let (restored, restored_log) = ac_build("first version back, its build directory gone")?;
    let native = |log: &str| log.contains(", native: lake build");
    step(
        34,
        "Lake's artifact cache natively: outputs saved and restored (FR15, FR47)",
        first.code == 0
            && native(&first_log)
            && first_saved
            && edited.code == 0
            && native(&edited_log)
            && edited.out.contains("Built Dep")
            && edited_saved
            && restored.code == 0
            && native(&restored_log)
            && !restored.out.contains("Built Dep")
            && restored.out.contains("Built R"),
        format!(
            "{first_log}(saved: {first_saved})\n{edited_log}(saved: {edited_saved})\n{restored_log}"
        ),
    );
    // 35. A dependency's build cache fetched natively (spec 031 FR29): a dependency without a
    // build directory that prefers its GitHub release has it fetched (`dep:optRelease`, then
    // unpacked, stripped and marked, FR18) or, at a revision no tag names, fails to (`extraDep`
    // warns, the dependency is built from source), natively and with Lake's own build's output.
    let bc = scratch.join("fetch");
    let bc_dep = bc.join("dep");
    self::write(
        &bc_dep.join("lakefile.toml"),
        &format!(
            "name = \"dep\"\ndefaultTargets = [\"Dep\"]\npreferReleaseBuild = true\nreleaseRepo = \"file://{}\"\n\n[[lean_lib]]\nname = \"Dep\"\n",
            bc.join("repo").display()
        ),
    )?;
    self::write(&bc_dep.join("Dep.lean"), "def d := 1\n")?;
    let commit = [
        "-c",
        "user.name=t",
        "-c",
        "user.email=t@t",
        "commit",
        "-qm",
        "c",
    ];
    for args in [&["init", "-q"][..], &["add", "-A"], &commit, &["tag", "v1"]] {
        git(&bc_dep, args)?;
    }
    self::write(&bc_dep.join("Extra.lean"), "def e := 2\n")?;
    git(&bc_dep, &["add", "-A"])?;
    git(&bc_dep, &commit)?;
    let untagged = Command::new("git")
        .args(["rev-parse", "HEAD"])
        .current_dir(&bc_dep)
        .output()
        .map_err(|e| format!("git: {e}"))?;
    let untagged = String::from_utf8_lossy(&untagged.stdout).trim().to_string();
    let bc_staged = bc.join("staged");
    self::write(&bc_staged.join("lib/lean/fake.so"), "not code\n")?;
    self::write(&bc_staged.join("lib/lean/note.txt"), "kept\n")?;
    let bc_release = bc
        .join("repo/releases/download/v1")
        .join(format!("dep-{}.tar.gz", lean_target()));
    std::fs::create_dir_all(bc_release.parent().unwrap()).map_err(|e| e.to_string())?;
    let tar = Command::new("tar")
        .arg("-czf")
        .arg(&bc_release)
        .arg("-C")
        .arg(&bc_staged)
        .arg(".")
        .status()
        .map_err(|e| format!("tar: {e}"))?;
    if !tar.success() {
        return Err(format!("tar: {tar}"));
    }
    let bc_root = |side: &str, rev: &str| -> Result<PathBuf, String> {
        let d = bc.join(side).join("root");
        self::write(
            &d.join("lakefile.toml"),
            &format!(
                "name = \"root\"\ndefaultTargets = [\"R\"]\n\n[[require]]\nname = \"dep\"\ngit = \"{}\"\nrev = \"{rev}\"\n\n[[lean_lib]]\nname = \"R\"\n",
                bc_dep.display()
            ),
        )?;
        self::write(&d.join("R.lean"), "import Dep\ndef r := d\n")?;
        run_in(&d, &lake, &["update"], &native_env)?;
        Ok(d)
    };
    let bc_log = bc.join("native.log");
    let bc_log_arg = format!("lake-native={}", bc_log.to_string_lossy());
    let mut bc_wrong = Vec::new();
    for (case, rev, args) in [
        ("tagged", "v1", &["build", "-v"][..]),
        ("untagged", untagged.as_str(), &["build"][..]),
        ("untagged-v", untagged.as_str(), &["build", "-v"][..]),
    ] {
        let native_ws = bc_root(&format!("{case}-native"), rev)?;
        let own_ws = bc_root(&format!("{case}-own"), rev)?;
        let _ = std::fs::remove_file(&bc_log);
        let native = run_in(
            &native_ws,
            &lake,
            args,
            &[native_env[0], ("SLEAN_LOG", bc_log_arg.as_str())],
        )?;
        let path = std::fs::read_to_string(&bc_log).unwrap_or_default();
        let own = run_in(&own_ws, &lake, args, &[native_env[0], REFERENCE])?;
        let build = native_ws.join(".lake/packages/dep/.lake/build");
        let fetched = case == "tagged";
        let files_ok = !fetched
            || (build.join(".slean-archive").is_file()
                && build.join("lib/lean/note.txt").is_file()
                && !build.join("lib/lean/fake.so").exists());
        // (A module's `lean` command line is slean's own in native mode: `.slean` outputs.)
        let shown = |o: &Outcome, ws: &Path| {
            let (code, lines) = without_totals(comparable(o, ws));
            let lines: Vec<String> = lines
                .into_iter()
                .filter(|l| !l.starts_with("trace: .> LEAN_PATH="))
                .collect();
            (code, lines)
        };
        if shown(&native, &native_ws) != shown(&own, &own_ws)
            || native.code != 0
            || !path
                .lines()
                .last()
                .is_some_and(|l| l.starts_with("native:"))
            || !files_ok
        {
            bc_wrong.push(format!(
                "{case} (lake {}): {path}files {files_ok}\nnative exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
                args.join(" "),
                native.code,
                native.out,
                native.err,
                own.code,
                own.out,
                own.err
            ));
        }
    }
    // A dependency whose library precompiles its modules, its release built by Lake's own build
    // (per-module `.so` files and their hashes, no library-level one): fetched, stripped and
    // marked natively too, its modules replayed (their traces Lake's, the recorded hashes standing
    // for the stripped libraries, spec 015 FR21), the root's built natively.
    let pc_dep = bc.join("dep2");
    self::write(
        &pc_dep.join("lakefile.toml"),
        &format!(
            "name = \"dep2\"\ndefaultTargets = [\"Dep2\"]\npreferReleaseBuild = true\nreleaseRepo = \"file://{}\"\n\n[[lean_lib]]\nname = \"Dep2\"\nprecompileModules = true\n",
            bc.join("repo2").display()
        ),
    )?;
    self::write(&pc_dep.join("Dep2.lean"), "import Dep2.A\ndef d2 := a2\n")?;
    self::write(&pc_dep.join("Dep2/A.lean"), "def a2 := 1\n")?;
    for args in [&["init", "-q"][..], &["add", "-A"], &commit, &["tag", "v1"]] {
        git(&pc_dep, args)?;
    }
    let pc_own_build = run_in(&pc_dep, &lake, &["build"], &[native_env[0], REFERENCE])?;
    let pc_release = bc
        .join("repo2/releases/download/v1")
        .join(format!("dep2-{}.tar.gz", lean_target()));
    std::fs::create_dir_all(pc_release.parent().unwrap()).map_err(|e| e.to_string())?;
    let tar = Command::new("tar")
        .arg("-czf")
        .arg(&pc_release)
        .arg("-C")
        .arg(pc_dep.join(".lake/build"))
        .arg(".")
        .status()
        .map_err(|e| format!("tar: {e}"))?;
    if !tar.success() {
        return Err(format!("tar: {tar}"));
    }
    let pc_root = bc.join("precompiled").join("root");
    self::write(
        &pc_root.join("lakefile.toml"),
        &format!(
            "name = \"root\"\ndefaultTargets = [\"R\"]\n\n[[require]]\nname = \"dep2\"\ngit = \"{}\"\nrev = \"v1\"\n\n[[lean_lib]]\nname = \"R\"\n",
            pc_dep.display()
        ),
    )?;
    self::write(&pc_root.join("R.lean"), "import Dep2\ndef r := d2\n")?;
    run_in(&pc_root, &lake, &["update"], &native_env)?;
    let _ = std::fs::remove_file(&bc_log);
    let pc = run_in(
        &pc_root,
        &lake,
        &["build"],
        &[native_env[0], ("SLEAN_LOG", bc_log_arg.as_str())],
    )?;
    let pc_path = std::fs::read_to_string(&bc_log).unwrap_or_default();
    let pc_build = pc_root.join(".lake/packages/dep2/.lake/build");
    let pc_stripped = pc_build.join(".slean-archive").is_file()
        && pc_build.join("lib/lean").read_dir().is_ok_and(|rd| {
            let names: Vec<String> = rd
                .flatten()
                .map(|e| e.file_name().to_string_lossy().into_owned())
                .collect();
            names.iter().any(|n| n.ends_with(".so.hash"))
                && !names.iter().any(|n| n.ends_with(".so"))
        });
    if pc_own_build.code != 0
        || pc.code != 0
        || !pc_path
            .lines()
            .last()
            .is_some_and(|l| l.starts_with("native:"))
        || count(&pc, "Built Dep2") != 0
        || count(&pc, "Built R") != 1
        || !pc_stripped
    {
        bc_wrong.push(format!(
            "precompiled release (its own build exit {}): {pc_path}stripped and marked {pc_stripped}\nnative exit {}:\n{}{}",
            pc_own_build.code, pc.code, pc.out, pc.err
        ));
    }
    step(
        35,
        "a dependency's build cache fetched natively, as stock Lake's build fetches it (FR29)",
        bc_wrong.is_empty(),
        bc_wrong.join("\n\n"),
    );
    // 37. A precompiled library whose shared libraries stock Lake built (spec 015 FR21, spec 031
    // FR18): after stock Lake's build (`.so` files and their hashes), a no-op is native and builds
    // nothing; an edited importer is rebuilt natively, its trace mixing in the library's recorded
    // hash as Lake's does (a native no-op then builds nothing; stock Lake cannot read the
    // `.slean` file it wrote); an edited module of the library goes to Lake, which links the
    // library again.
    let pd = scratch.join("lake-dynlibs");
    self::write(
        &pd.join("dep/lakefile.toml"),
        "name = \"dep\"\ndefaultTargets = [\"Dep\"]\n\n[[lean_lib]]\nname = \"Dep\"\nprecompileModules = true\n",
    )?;
    self::write(&pd.join("dep/Dep.lean"), "import Dep.A\ndef d := a\n")?;
    self::write(&pd.join("dep/Dep/A.lean"), "def a := 1\n")?;
    let pd_root = pd.join("root");
    self::write(
        &pd_root.join("lakefile.toml"),
        "name = \"root\"\ndefaultTargets = [\"R\"]\n\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n\n[[lean_lib]]\nname = \"R\"\n",
    )?;
    self::write(&pd_root.join("R.lean"), "import Dep\ndef r := d\n")?;
    run_in(&pd_root, &lake, &["update"], &native_env)?;
    let pd_own = [native_env[0], REFERENCE];
    let pd_log = pd.join("native.log");
    let pd_log_arg = format!("lake-native={}", pd_log.to_string_lossy());
    let pd_native = [native_env[0], ("SLEAN_LOG", pd_log_arg.as_str())];
    let pd_run = |env: &[(&str, &str)]| -> Result<(Outcome, String), String> {
        let _ = std::fs::remove_file(&pd_log);
        let o = run_in(&pd_root, &lake, &["build"], env)?;
        let path = std::fs::read_to_string(&pd_log)
            .unwrap_or_default()
            .lines()
            .last()
            .unwrap_or("")
            .to_string();
        Ok((o, path))
    };
    let built = |o: &Outcome| count(o, "Built ");
    let (own1, _) = pd_run(&pd_own)?;
    let so_built = pd
        .join("dep/.lake/build/lib/lean")
        .read_dir()
        .into_iter()
        .flatten()
        .flatten()
        .any(|e| e.file_name().to_string_lossy().ends_with(".so.hash"));
    let (noop, noop_path) = pd_run(&pd_native)?;
    self::write(&pd_root.join("R.lean"), "import Dep\ndef r := d + 1\n")?;
    let (edit, edit_path) = pd_run(&pd_native)?;
    let (own2, _) = pd_run(&pd_native)?;
    self::write(&pd.join("dep/Dep/A.lean"), "def a := 2\n")?;
    let (dep_edit, dep_path) = pd_run(&pd_native)?;
    step(
        37,
        "a precompiled library whose shared libraries Lake built: no-ops and importers native, its modules Lake's",
        own1.code == 0
            && so_built
            && noop.code == 0
            && noop_path.starts_with("native:")
            && built(&noop) == 0
            && edit.code == 0
            && edit_path.starts_with("native:")
            && built(&edit) == 1
            && own2.code == 0
            && built(&own2) == 0
            && dep_edit.code == 0
            && dep_path.contains("shared libraries Lake built needs building"),
        format!(
            "Lake's own build (exit {}, .so hashes {so_built}):\n{}{}\nno-op (exit {}): {noop_path}\n{}{}\nedited importer (exit {}): {edit_path}\n{}{}\nnative no-op after it (exit {}):\n{}{}\nedited library module (exit {}): {dep_path}\n{}{}",
            own1.code,
            own1.out,
            own1.err,
            noop.code,
            noop.out,
            noop.err,
            edit.code,
            edit.out,
            edit.err,
            own2.code,
            own2.out,
            own2.err,
            dep_edit.code,
            dep_edit.out,
            dep_edit.err
        ),
    );
    // 36. A build Lake runs after slean described the workspace refreshes its library
    // directory's region archive (spec 038 FR7), as a native build does: a lakefile.lean
    // workspace built natively, then given a library `moreLinkObjs` (which slean build leaves to
    // Lake; a module's `.ltar` archive, the trigger before, is native since spec 031 FR57), whose
    // no-op Lake runs; the archive, removed before, must be current again.
    let fr7 = scratch.join("fr7-delegated");
    self::write(
        &fr7.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\n\npackage fr7\n\n@[default_target]\nlean_lib Fr7\n",
    )?;
    self::write(&fr7.join("Fr7.lean"), "def fr7 : Nat := 7\n")?;
    let fr7_log = scratch.join("fr7-delegated.log");
    let fr7_log_arg = format!("lake-native={}", fr7_log.to_string_lossy());
    let fr7_env = [
        native_env[0],
        ("SLEAN_LOG", fr7_log_arg.as_str()),
        ("SLEAN_TUNE", "region-archives=build"),
    ];
    let f1 = run_in(&fr7, &lake, &["build"], &fr7_env)?;
    let lib = fr7.join(".lake/build/lib/lean");
    let _ = std::fs::remove_file(lib.join(".slean-regions"));
    let _ = std::fs::remove_file(&fr7_log);
    self::write(
        &fr7.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\n\npackage fr7\n\ntarget obj pkg : System.FilePath := do\n  return .pure (pkg.dir / \"Fr7.lean\")\n\n@[default_target]\nlean_lib Fr7 where\n  moreLinkObjs := #[obj]\n",
    )?;
    let f2 = run_in(&fr7, &lake, &["build"], &fr7_env)?;
    let fr7_how = std::fs::read_to_string(&fr7_log).unwrap_or_default();
    step(
        36,
        "a build Lake runs after slean described it refreshes the region archive (spec 038 FR7)",
        f1.code == 0
            && f2.code == 0
            && fr7_how.lines().any(|l| l.starts_with("delegated"))
            && slean_olean::archive::is_current(&lib),
        format!(
            "first build (exit {}): {}{}\nwith an artifact archive (exit {}): {fr7_how}{}{}\narchive current: {}",
            f1.code,
            f1.out,
            f1.err,
            f2.code,
            f2.out,
            f2.err,
            slean_olean::archive::is_current(&lib)
        ),
    );
    // 50. A precompiled library whose code needs C (spec 015 FR21): an extern implemented in C,
    // linked into its shared library through `moreLinkObjs` (a custom target compiling it). The
    // first build is Lake's (it compiles and links the C); then an edited importer, whose
    // elaboration runs the C (`#eval`), is built natively, loading the library Lake built as Lake
    // loads it (its setup's plugins); a no-op after it builds nothing; and an edited module of the
    // library goes to Lake, which links the library again. (Every run is slean's: stock Lake
    // cannot read the `.slean` files slean's builds write.)
    let cx = scratch.join("c-externs");
    let cx_dep = cx.join("dep");
    self::write(
        &cx_dep.join("lakefile.lean"),
        "import Lake\nopen Lake DSL System\n\npackage dep\n\ntarget ffi.o pkg : FilePath := do\n  let oFile := pkg.buildDir / \"c\" / \"ffi.o\"\n  let srcJob ← inputTextFile <| pkg.dir / \"c\" / \"ffi.c\"\n  let weakArgs := #[\"-I\", (← getLeanIncludeDir).toString]\n  buildO oFile srcJob weakArgs #[\"-fPIC\"] \"cc\" getLeanTrace\n\ntarget libffi pkg : FilePath := do\n  let ffiO ← ffi.o.fetch\n  buildStaticLib (pkg.staticLibDir / nameToStaticLib \"ffi\") #[ffiO]\n\nlean_lib Dep where\n  precompileModules := true\n  moreLinkObjs := #[libffi]\n",
    )?;
    self::write(
        &cx_dep.join("c/ffi.c"),
        "#include <lean/lean.h>\nuint32_t my_add(uint32_t a, uint32_t b) { return a + b; }\n",
    )?;
    self::write(
        &cx_dep.join("Dep.lean"),
        "@[extern \"my_add\"] opaque myAdd : UInt32 → UInt32 → UInt32\ndef three : UInt32 := myAdd 1 2\n",
    )?;
    let cx_root = cx.join("root");
    self::write(
        &cx_root.join("lakefile.toml"),
        "name = \"root\"\ndefaultTargets = [\"R\"]\n\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n\n[[lean_lib]]\nname = \"R\"\n",
    )?;
    self::write(&cx_root.join("R.lean"), "import Dep\n#eval three\n")?;
    run_in(&cx_root, &lake, &["update"], &native_env)?;
    let cx_log = cx.join("native.log");
    let cx_log_arg = format!("lake-native={}", cx_log.to_string_lossy());
    let cx_native = [native_env[0], ("SLEAN_LOG", cx_log_arg.as_str())];
    let cx_own = cx_native;
    let cx_run = |env: &[(&str, &str)]| -> Result<(Outcome, String), String> {
        let _ = std::fs::remove_file(&cx_log);
        let o = run_in(&cx_root, &lake, &["build"], env)?;
        let path = std::fs::read_to_string(&cx_log)
            .unwrap_or_default()
            .lines()
            .last()
            .unwrap_or("")
            .to_string();
        Ok((o, path))
    };
    let (cx1, cx1_path) = cx_run(&cx_native)?;
    self::write(&cx_root.join("R.lean"), "import Dep\n#eval three + 1\n")?;
    let (cx2, cx2_path) = cx_run(&cx_native)?;
    let cx_setup =
        std::fs::read_to_string(cx_root.join(".lake/build/ir/R.setup.json")).unwrap_or_default();
    let (cx3, _) = cx_run(&cx_own)?;
    self::write(
        &cx_dep.join("Dep.lean"),
        "@[extern \"my_add\"] opaque myAdd : UInt32 → UInt32 → UInt32\ndef three : UInt32 := myAdd 1 2\ndef four : UInt32 := myAdd 2 2\n",
    )?;
    let (cx4, cx4_path) = cx_run(&cx_native)?;
    // The library's build directory as a downloaded archive leaves it (spec 031 FR18: its native
    // binaries removed, the directory marked), Lake's own build after it: an edited importer that
    // runs none of the C goes to Lake, whose build links and traces around the archive's library
    // (veil's lean-smt, linked without lean-cvc5's release: native traces differed).
    let (cx5, _) = cx_run(&cx_own)?;
    let cx_build = cx_dep.join(".lake/build");
    let mut stack = vec![cx_build.clone()];
    while let Some(d) = stack.pop() {
        for e in std::fs::read_dir(&d).map_err(|e| e.to_string())?.flatten() {
            let path = e.path();
            if path.is_dir() {
                stack.push(path);
            } else if path
                .extension()
                .is_some_and(|x| x == "so" || x == "a" || x == "o")
            {
                std::fs::remove_file(&path).map_err(|e| e.to_string())?;
            }
        }
    }
    self::write(
        &cx_build.join(".slean-archive"),
        "https://example.invalid/dep.tgz\n",
    )?;
    self::write(&cx_root.join("R.lean"), "import Dep\ndef r : Nat := 1\n")?;
    let (cx6, cx6_path) = cx_run(&cx_native)?;
    let cx6_setup =
        std::fs::read_to_string(cx_root.join(".lake/build/ir/R.setup.json")).unwrap_or_default();
    // A no-op after Lake's own build there (veil's, whose lean-cvc5 is a downloaded release): Lake's,
    // with Lake's own no-op output.
    let (cx7, _) = cx_run(&cx_own)?;
    let (cx8, cx8_path) = cx_run(&cx_native)?;
    let (cx9, _) = cx_run(&cx_own)?;
    step(
        50,
        "a precompiled library whose code needs C: importers built natively, loading Lake's library",
        cx1.code == 0
            && cx1.out.contains('3')
            && cx2.code == 0
            && cx2_path.starts_with("native:")
            && count(&cx2, "Built R") == 1
            && cx2.out.contains("info: R.lean:2:0: 4")
            && cx_setup.contains("libdep_Dep.so")
            && cx3.code == 0
            && count(&cx3, "Built ") == 0
            && cx4.code == 0
            && cx4_path.contains("needs building")
            && cx5.code == 0
            && cx6.code == 0
            && cx6_path.contains("never loaded (FR18)")
            && cx7.code == 0
            && cx8_path.contains("never loaded (FR18)")
            && (cx8.code, &cx8.out, &cx8.err) == (cx9.code, &cx9.out, &cx9.err),
        format!(
            "first build (exit {}): {cx1_path}\n{}{}\nedited importer (exit {}): {cx2_path}\n{}{}\nsetup: {cx_setup}\nno-op after it (exit {}):\n{}{}\nedited library module (exit {}): {cx4_path}\n{}{}\nas an archive (exit {}): {cx6_path}\n{}{}\nsetup: {cx6_setup}\nits no-op (exit {}): {cx8_path}\n{}{}\nanother no-op (exit {}):\n{}{}",
            cx1.code,
            cx1.out,
            cx1.err,
            cx2.code,
            cx2.out,
            cx2.err,
            cx3.code,
            cx3.out,
            cx3.err,
            cx4.code,
            cx4.out,
            cx4.err,
            cx6.code,
            cx6.out,
            cx6.err,
            cx8.code,
            cx8.out,
            cx8.err,
            cx9.code,
            cx9.out,
            cx9.err
        ),
    );
    // 51. `lake test` and `lake lint` natively (spec 031 FR30): a library test driver built as
    // `lake build` builds it (on standard output, no summary), an executable test driver built and
    // run with its configured arguments and those after `--` (its exit code Lake's), an executable
    // lint driver the same way; each natively, with the output and exit code of Lake's own.
    let td = scratch.join("test-drivers");
    let mut td_wrong = Vec::new();
    let td_case = |name: &str, lakefile: &str| -> Result<PathBuf, String> {
        let mut dirs = Vec::new();
        for side in ["native", "own"] {
            let d = td.join(name).join(side);
            self::write(&d.join("lakefile.toml"), lakefile)?;
            self::write(&d.join("T.lean"), "def t := 1\n")?;
            self::write(
                &d.join("Main.lean"),
                "def main (args : List String) : IO UInt32 := do\n  IO.println s!\"args {args}\"\n  return 3\n",
            )?;
            run_in(&d, &lake, &["update"], &native_env)?;
            dirs.push(d);
        }
        Ok(td.join(name))
    };
    let td_log = td.join("native.log");
    let td_log_arg = format!("lake-native={}", td_log.to_string_lossy());
    for (name, lakefile, cmd) in [
        (
            "lib",
            "name = \"t\"\ntestDriver = \"T\"\n\n[[lean_lib]]\nname = \"T\"\n",
            &["test"][..],
        ),
        (
            "exe",
            "name = \"t\"\ntestDriver = \"tst\"\ntestDriverArgs = [\"x\"]\n\n[[lean_exe]]\nname = \"tst\"\nroot = \"Main\"\n",
            &["test", "--", "y", "z"][..],
        ),
        (
            "lint",
            "name = \"t\"\nlintDriver = \"t/lnt\"\n\n[[lean_exe]]\nname = \"lnt\"\nroot = \"Main\"\n",
            &["lint", "--", "q"][..],
        ),
    ] {
        let base = td_case(name, lakefile)?;
        for round in ["first", "again"] {
            let _ = std::fs::remove_file(&td_log);
            let native = run_in(
                &base.join("native"),
                &lake,
                cmd,
                &[native_env[0], ("SLEAN_LOG", td_log_arg.as_str())],
            )?;
            let path = std::fs::read_to_string(&td_log).unwrap_or_default();
            let own = run_in(&base.join("own"), &lake, cmd, &[native_env[0], REFERENCE])?;
            let same = without_totals(comparable(&native, &base.join("native")))
                == without_totals(comparable(&own, &base.join("own")))
                && native.code == own.code;
            if !same
                || !path
                    .lines()
                    .last()
                    .is_some_and(|l| l.starts_with("native:"))
            {
                td_wrong.push(format!(
                    "{name} ({round}, lake {}): {path}native exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
                    cmd.join(" "),
                    native.code,
                    native.out,
                    native.err,
                    own.code,
                    own.out,
                    own.err
                ));
            }
        }
    }
    step(
        51,
        "lake test and lake lint natively, with Lake's own output (FR30)",
        td_wrong.is_empty(),
        td_wrong.join("\n\n"),
    );
    // 52. `lake clean` and the `check-*` commands natively (spec 031 FR30): each answers as Lake's
    // own does (output and exit code), natively; `lake clean dep` removes only the dependency's
    // build directory, `lake clean` every package's.
    let cl = scratch.join("clean");
    let cl_dep = cl.join("dep");
    self::write(
        &cl_dep.join("lakefile.toml"),
        "name = \"dep\"\ndefaultTargets = [\"Dep\"]\n\n[[lean_lib]]\nname = \"Dep\"\n",
    )?;
    self::write(&cl_dep.join("Dep.lean"), "def d := 1\n")?;
    let mut cl_wrong = Vec::new();
    let cl_log = cl.join("native.log");
    let cl_log_arg = format!("lake-native={}", cl_log.to_string_lossy());
    let mut roots = Vec::new();
    for side in ["native", "own"] {
        let d = cl.join(side);
        self::write(
            &d.join("lakefile.toml"),
            "name = \"root\"\ndefaultTargets = [\"R\"]\ntestDriver = \"R\"\n\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n\n[[lean_lib]]\nname = \"R\"\n",
        )?;
        self::write(&d.join("R.lean"), "import Dep\ndef r := d\n")?;
        run_in(&d, &lake, &["update"], &native_env)?;
        roots.push(d);
    }
    for cmd in [
        &["check-build"][..],
        &["check-test"],
        &["check-lint"],
        &["clean", "dep"],
        &["clean"],
    ] {
        // Built first, so that there is something to clean.
        for d in &roots {
            run_in(d, &lake, &["build"], &native_env)?;
        }
        let dep_build = cl_dep.join(".lake/build");
        let _ = std::fs::remove_file(&cl_log);
        let native = run_in(
            &roots[0],
            &lake,
            cmd,
            &[native_env[0], ("SLEAN_LOG", cl_log_arg.as_str())],
        )?;
        let path = std::fs::read_to_string(&cl_log).unwrap_or_default();
        let after_native = (roots[0].join(".lake/build").exists(), dep_build.exists());
        for d in &roots {
            run_in(d, &lake, &["build"], &native_env)?;
        }
        let own = run_in(&roots[1], &lake, cmd, &[native_env[0], REFERENCE])?;
        let after_own = (roots[1].join(".lake/build").exists(), dep_build.exists());
        if (native.code, &native.out, &native.err) != (own.code, &own.out, &own.err)
            || after_native != after_own
            || !path
                .lines()
                .last()
                .is_some_and(|l| l.starts_with("native:"))
        {
            cl_wrong.push(format!(
                "lake {}: {path}native exit {} (root build, dep build after: {after_native:?}):\n{}{}\nLake's own exit {} ({after_own:?}):\n{}{}",
                cmd.join(" "),
                native.code,
                native.out,
                native.err,
                own.code,
                own.out,
                own.err
            ));
        }
    }
    step(
        52,
        "lake clean and the check commands natively, as Lake's own (FR30)",
        cl_wrong.is_empty(),
        cl_wrong.join("\n\n"),
    );
    // 38. `lake new` and `lake init` natively (spec 031 FR33): every template and configuration
    // language (the math ones `--offline`), names Lake escapes or camel-cases, `init` naming the
    // package after its directory, an initialized package, and Lake's argument errors, as Lake's
    // own CLI runs them (stock Lake): the same exit code, standard output and error,
    // and the same files (a `.git` directory's presence, not its contents). Git looks no higher
    // than the check's directory, so each new package gets its repository.
    let init_dir = scratch.join("init");
    let _ = std::fs::remove_dir_all(&init_dir);
    let init_ceiling = init_dir.to_string_lossy().to_string();
    let init_cases: &[(&str, &[&str])] = &[
        ("std", &["new", "hello"]),
        ("stdlean", &["new", "hello", "std.lean"]),
        ("exe", &["new", "my_tool", "exe"]),
        ("exelean", &["new", "my_tool", "EXE.Lean"]),
        ("lib", &["new", "my-lib", "lib"]),
        ("liblean", &["new", "Foo.Bar", "lib.lean"]),
        ("math", &["new", "mathy", "math", "--offline"]),
        ("mathlean", &["new", "mathy", "math.lean", "--offline"]),
        ("mathlax", &["new", "laxy", "math-lax", "--offline"]),
        (
            "mathlaxlean",
            &["new", "laxy", "math-lax.lean", "--offline"],
        ),
        ("escaped", &["new", "1 weird", "std.lean"]),
        ("initdir", &["init"]),
        ("initnamed", &["init", "named", "exe"]),
        ("reserved", &["new", "Lake"]),
        ("illegal", &["new", "a/b"]),
        ("dots", &["new", ".."]),
        ("template", &["new", "x", "web"]),
        ("language", &["new", "x", "lib.yaml"]),
        ("noname", &["new"]),
        ("extra", &["new", "x", "lib", "extra"]),
    ];
    let mut init_wrong = Vec::new();
    for (label, args) in init_cases {
        let (n, o) = (
            init_dir.join("native").join(label),
            init_dir.join("own").join(label),
        );
        std::fs::create_dir_all(&n).map_err(|e| e.to_string())?;
        std::fs::create_dir_all(&o).map_err(|e| e.to_string())?;
        let git = ("GIT_CEILING_DIRECTORIES", init_ceiling.as_str());
        let mut rounds = vec![args.to_vec()];
        if *label == "initnamed" {
            // A second `init`: the package is initialized already.
            rounds.push(args.to_vec());
        }
        for (round, a) in rounds.iter().enumerate() {
            let rn = run_in(&n, &lake, a, &[native_env[0], git])?;
            let ro = run_in(&o, &lake, a, &[native_env[0], git, REFERENCE])?;
            let shown = |r: &Outcome, d: &Path| {
                let d = d.to_string_lossy();
                (
                    r.code,
                    r.out.replace(&*d, "<ws>"),
                    r.err.replace(&*d, "<ws>"),
                )
            };
            if shown(&rn, &n) != shown(&ro, &o) {
                init_wrong.push(format!(
                    "{label} (run {round}): natively exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
                    rn.code, rn.out, rn.err, ro.code, ro.out, ro.err
                ));
            }
        }
        let files = |d: &Path| {
            let mut t = tree_bytes(d);
            let git_dirs: Vec<String> = t
                .keys()
                .filter(|k| k.starts_with(".git/") || k.contains("/.git/"))
                .cloned()
                .collect();
            let has_git = !git_dirs.is_empty();
            for k in git_dirs {
                t.remove(&k);
            }
            (t, has_git)
        };
        let (fnat, fown) = (files(&n), files(&o));
        if fnat != fown {
            let names = |t: &(std::collections::BTreeMap<String, Vec<u8>>, bool)| {
                t.0.keys().cloned().collect::<Vec<_>>().join(", ") + &format!(" (git {})", t.1)
            };
            let differing: Vec<&String> = fnat
                .0
                .iter()
                .filter(|(k, v)| fown.0.get(*k) != Some(v))
                .map(|(k, _)| k)
                .collect();
            init_wrong.push(format!(
                "{label}: files natively [{}], Lake's own [{}]; differing: {differing:?}",
                names(&fnat),
                names(&fown)
            ));
        }
    }
    step(
        38,
        "lake new and lake init natively, as Lake's own CLI (FR33)",
        init_wrong.is_empty(),
        init_wrong.join("\n\n"),
    );
    // 39. `lake update` natively (spec 031 FR34), against stock Lake's in
    // a copy of the same workspace, step by step: a `lakefile.toml` root requiring a Git package
    // (which requires another, inherited), a path package and a Git `lakefile.lean` package with a
    // `post_update` hook (loaded and run in process, FR35); a first update, a no-op one, one after
    // an upstream commit, a verbose one, a selective one (`lake update b`), an unknown package, a
    // `lakefile.lean` root with its own hook (with `-K`, and verbose), and a dependency asking for a
    // newer toolchain (written, then exit 4: no Elan). Each the same
    // exit code, standard output and error (the copies' directory names aside), manifest and
    // `lean-toolchain`. Git looks no higher than the check's directory.
    let upd = scratch.join("update");
    let _ = std::fs::remove_dir_all(&upd);
    let upd_s = upd.to_string_lossy().to_string();
    let git_env = |dir: &Path, args: &[&str]| -> Result<(), String> {
        let s = Command::new("git")
            .args([
                "-c",
                "user.name=t",
                "-c",
                "user.email=t@t",
                "-c",
                "init.defaultBranch=main",
            ])
            .args(args)
            .current_dir(dir)
            .env("GIT_CEILING_DIRECTORIES", &upd_s)
            .stdout(std::process::Stdio::null())
            .status()
            .map_err(|e| format!("git: {e}"))?;
        if s.success() {
            Ok(())
        } else {
            Err(format!("git {}: {s}", args.join(" ")))
        }
    };
    let toolchain_line = "leanprover/lean4:v4.36.0\n";
    let repo = |name: &str, files: &[(&str, &str)]| -> Result<PathBuf, String> {
        let d = upd.join(name);
        for (f, text) in files {
            self::write(&d.join(f), text)?;
        }
        self::write(&d.join("lean-toolchain"), toolchain_line)?;
        git_env(&d, &["init", "-q"])?;
        git_env(&d, &["add", "-A"])?;
        git_env(&d, &["commit", "-qm", "one"])?;
        Ok(d)
    };
    let a = repo(
        "a",
        &[
            (
                "lakefile.toml",
                "name = \"a\"\n\n[[lean_lib]]\nname = \"A\"\n",
            ),
            ("A.lean", "def a := 1\n"),
        ],
    )?;
    let b = repo(
        "b",
        &[
            (
                "lakefile.toml",
                "name = \"b\"\n\n[[require]]\nname = \"a\"\ngit = \"../a\"\nrev = \"main\"\n\n[[lean_lib]]\nname = \"B\"\n",
            ),
            ("B.lean", "def b := 1\n"),
        ],
    )?;
    repo(
        "c",
        &[
            (
                "lakefile.lean",
                "import Lake\nopen Lake DSL\n\npackage c\n\npost_update pkg do\n  IO.println s!\"hook ran for {pkg.name}\"\n\nlean_lib C\n",
            ),
            ("C.lean", "def c := 1\n"),
        ],
    )?;
    self::write(
        &upd.join("p/lakefile.toml"),
        "name = \"p\"\n\n[[lean_lib]]\nname = \"P\"\n",
    )?;
    self::write(&upd.join("p/P.lean"), "def p := 1\n")?;
    let root_toml = format!(
        "name = \"w\"\n\n[[require]]\nname = \"b\"\ngit = \"{upd_s}/b\"\nrev = \"main\"\n\n[[require]]\nname = \"p\"\npath = \"../p\"\n\n[[require]]\nname = \"c\"\ngit = \"{upd_s}/c\"\nrev = \"main\"\n\n[[lean_lib]]\nname = \"W\"\n"
    );
    let (wn, wo) = (upd.join("w"), upd.join("w-own"));
    for w in [&wn, &wo] {
        self::write(&w.join("lakefile.toml"), &root_toml)?;
        self::write(&w.join("lean-toolchain"), toolchain_line)?;
        self::write(&w.join("W.lean"), "def w := 1\n")?;
    }
    let mut upd_wrong = Vec::new();
    // Without `ELAN_HOME`, Lake finds no Elan (`findElanInstall?`): a toolchain update exits with 4.
    // Lake's own: stock Lake (see `run_in`).
    let run_upd = |dir: &Path, args: &[&str], own: bool| -> Result<Outcome, String> {
        let reference;
        let exe = if own {
            reference = reference_lake()?;
            reference.as_path()
        } else {
            lake.as_path()
        };
        let mut c = Command::new(exe);
        c.args(args)
            .current_dir(dir)
            .env("SLEAN_CDN", "0")
            .env("GIT_CEILING_DIRECTORIES", &upd_s)
            .env_remove("ELAN_HOME")
            .env_remove("SLEAN_OFF")
            .envs([native_env[0]]);
        let o = c.output().map_err(|e| format!("{}: {e}", exe.display()))?;
        let mut o = Outcome {
            code: o.status.code().unwrap_or(-1),
            out: String::from_utf8_lossy(&o.stdout).into_owned(),
            err: String::from_utf8_lossy(&o.stderr).into_owned(),
        };
        if own {
            let stock = exe.parent().and_then(Path::parent).unwrap_or(exe);
            let slean = Path::new(native_env[0].1);
            o.out = as_slean_toolchain(&o.out, stock, slean);
            o.err = as_slean_toolchain(&o.err, stock, slean);
        }
        Ok(o)
    };
    let upd_check = |wrong: &mut Vec<String>,
                     (wn, wo): (&Path, &Path),
                     label: &str,
                     args: &[&str]|
     -> Result<(), String> {
        let rn = run_upd(wn, args, false)?;
        let ro = run_upd(wo, args, true)?;
        let own_name = wo.to_string_lossy().to_string();
        let native_name = wn.to_string_lossy().to_string();
        let same = |s: &str| s.replace(&own_name, &native_name);
        let read = |w: &Path, f: &str| std::fs::read_to_string(w.join(f)).unwrap_or_default();
        let (mn, mo) = (
            read(&wn, "lake-manifest.json"),
            read(&wo, "lake-manifest.json"),
        );
        let (tn, to) = (read(&wn, "lean-toolchain"), read(&wo, "lean-toolchain"));
        if (rn.code, &rn.out, &rn.err) != (ro.code, &same(&ro.out), &same(&ro.err))
            || mn != same(&mo)
            || tn != to
        {
            wrong.push(format!(
                "{label}: natively exit {}:\n{}{}\nmanifest:\n{mn}\nLake's own exit {}:\n{}{}\nmanifest:\n{mo}",
                rn.code, rn.out, rn.err, ro.code, ro.out, ro.err
            ));
        }
        Ok(())
    };
    upd_check(&mut upd_wrong, (&wn, &wo), "first update", &["update"])?;
    upd_check(&mut upd_wrong, (&wn, &wo), "no-op update", &["update"])?;
    self::write(&a.join("A.lean"), "def a := 2\n")?;
    git_env(&a, &["commit", "-qam", "two"])?;
    upd_check(&mut upd_wrong, (&wn, &wo), "upstream commit", &["update"])?;
    self::write(&a.join("A.lean"), "def a := 3\n")?;
    git_env(&a, &["commit", "-qam", "three"])?;
    upd_check(&mut upd_wrong, (&wn, &wo), "verbose", &["update", "-v"])?;
    self::write(&a.join("A.lean"), "def a := 4\n")?;
    git_env(&a, &["commit", "-qam", "four"])?;
    upd_check(&mut upd_wrong, (&wn, &wo), "selective", &["update", "b"])?;
    upd_check(
        &mut upd_wrong,
        (&wn, &wo),
        "unknown package",
        &["update", "zzz"],
    )?;
    // A `lakefile.lean` root (loaded by Lake's loader, FR35), its own `post_update` hook reading
    // `-K` through `get_config?`.
    let (ln, lo) = (upd.join("l"), upd.join("l-own"));
    let lean_root = format!(
        "import Lake\nopen Lake DSL\n\npackage l\n\nrequire b from git \"{upd_s}/b\" @ \"main\"\nrequire c from git \"{upd_s}/c\" @ \"main\"\n\npost_update pkg do\n  IO.println s!\"root hook for {{pkg.prettyName}}\"\n  IO.println ((get_config? flag).getD \"none\")\n\nlean_lib L\n"
    );
    for l in [&ln, &lo] {
        self::write(&l.join("lakefile.lean"), &lean_root)?;
        self::write(&l.join("lean-toolchain"), toolchain_line)?;
        self::write(&l.join("L.lean"), "def l := 1\n")?;
    }
    upd_check(
        &mut upd_wrong,
        (&ln, &lo),
        "lakefile.lean root",
        &["update", "-Kflag=on"],
    )?;
    upd_check(
        &mut upd_wrong,
        (&ln, &lo),
        "lakefile.lean root, verbose",
        &["update", "-v"],
    )?;
    self::write(&b.join("lean-toolchain"), "leanprover/lean4:v4.37.0\n")?;
    git_env(&b, &["commit", "-qam", "toolchain"])?;
    upd_check(&mut upd_wrong, (&wn, &wo), "newer toolchain", &["update"])?;
    step(
        39,
        "lake update natively, as Lake's own (FR34)",
        upd_wrong.is_empty(),
        upd_wrong.join("\n\n"),
    );
    // 53. `lake cache clean` and `lake cache services` natively (spec 031 FR31): the workspace's
    // cache directory removed (the environment's, `LAKE_CACHE_DIR`; with it empty, the root
    // package's `.lake/cache`), and no services listed without a system configuration; each
    // natively, with Lake's own output, exit code and remaining directories.
    let cc = scratch.join("cache-cmd");
    let mut cc_wrong = Vec::new();
    let cc_log = cc.join("native.log");
    let cc_log_arg = format!("lake-native={}", cc_log.to_string_lossy());
    let cc_home = cc.join("home");
    std::fs::create_dir_all(&cc_home).map_err(|e| e.to_string())?;
    let cc_home_s = cc_home.to_string_lossy().into_owned();
    for (case, cmd) in [
        ("env-dir", &["cache", "clean"][..]),
        ("local", &["cache", "clean"]),
        ("services", &["cache", "services"]),
    ] {
        let mut outcomes = Vec::new();
        for side in ["native", "own"] {
            let d = cc.join(case).join(side);
            self::write(&d.join("lakefile.toml"), "name = \"c\"\n")?;
            let env_dir = cc.join(case).join(format!("{side}-cache"));
            self::write(&env_dir.join("artifacts/x.art"), "x")?;
            self::write(&d.join(".lake/cache/artifacts/y.art"), "y")?;
            let env_dir_s = env_dir.to_string_lossy().into_owned();
            let cache_dir = if case == "env-dir" {
                env_dir_s.as_str()
            } else {
                ""
            };
            let _ = std::fs::remove_file(&cc_log);
            let mut env = vec![
                native_env[0],
                ("LAKE_CACHE_DIR", cache_dir),
                ("HOME", cc_home_s.as_str()),
            ];
            if side == "native" {
                env.push(("SLEAN_LOG", cc_log_arg.as_str()));
            } else {
                env.push(REFERENCE);
            }
            let o = run_in(&d, &lake, cmd, &env)?;
            let path = std::fs::read_to_string(&cc_log).unwrap_or_default();
            let left = (env_dir.exists(), d.join(".lake/cache").exists());
            outcomes.push((o, path, left));
        }
        let (n, own) = (&outcomes[0], &outcomes[1]);
        if (n.0.code, &n.0.out, &n.0.err, n.2) != (own.0.code, &own.0.out, &own.0.err, own.2)
            || !n.1.lines().last().is_some_and(|l| l.starts_with("native:"))
        {
            cc_wrong.push(format!(
                "{case} (lake {}): {}native exit {} (env cache, local cache left: {:?}):\n{}{}\nLake's own exit {} ({:?}):\n{}{}",
                cmd.join(" "),
                n.1,
                n.0.code,
                n.2,
                n.0.out,
                n.0.err,
                own.0.code,
                own.2,
                own.0.out,
                own.0.err
            ));
        }
    }
    step(
        53,
        "lake cache clean and services natively, as Lake's own (FR31)",
        cc_wrong.is_empty(),
        cc_wrong.join("\n\n"),
    );
    // 54. `lake cache stage`, `unstage` and `add` natively (spec 031 FR31): each case starts from
    // the same state (the cache Lake's own build filled, restored before each side) and ends, natively,
    // with Lake's own output, exit code, cache directory and staging directories.
    let cs = scratch.join("cache-stage");
    let cs_w = cs.join("w");
    let cs_cache = cs.join("cache");
    let cs_cache0 = cs.join("cache0");
    let cs_cache_s = cs_cache.to_string_lossy().into_owned();
    self::write(
        &cs_w.join("lakefile.toml"),
        "name = \"cs\"\nenableArtifactCache = true\ndefaultTargets = [\"Cs\"]\n\n[[lean_lib]]\nname = \"Cs\"\n",
    )?;
    self::write(&cs_w.join("Cs.lean"), "def cs := 1\n")?;
    let cs_own_env = [
        native_env[0],
        ("LAKE_CACHE_DIR", cs_cache_s.as_str()),
        REFERENCE,
    ];
    let cs_build = run_in(
        &cs_w,
        &lake,
        &["build", "-o", ".lake/outputs.jsonl"],
        &cs_own_env,
    )?;
    let _ = std::fs::remove_dir_all(&cs_cache0);
    copy_tree_into(&cs_cache, &cs_cache0)?;
    let cs_log = cs.join("native.log");
    let cs_log_arg = format!("lake-native={}", cs_log.to_string_lossy());
    let cs_native_env = [
        native_env[0],
        ("LAKE_CACHE_DIR", cs_cache_s.as_str()),
        ("SLEAN_LOG", cs_log_arg.as_str()),
    ];
    // The state a case starts from: the cache as Lake's build left it, no staging directory.
    let cs_reset = || -> Result<(), String> {
        let _ = std::fs::remove_dir_all(&cs_cache);
        for d in ["staging", "staging-fail", "staging-empty"] {
            let _ = std::fs::remove_dir_all(cs_w.join(".lake").join(d));
        }
        copy_tree_into(&cs_cache0, &cs_cache)
    };
    let stage_own = || -> Result<(), String> {
        run_in(
            &cs_w,
            &lake,
            &["cache", "stage", ".lake/outputs.jsonl", ".lake/staging"],
            &cs_own_env,
        )
        .map(|_| ())
    };
    let mut cs_wrong = Vec::new();
    if cs_build.code != 0 {
        cs_wrong.push(format!(
            "Lake's own build:\n{}{}",
            cs_build.out, cs_build.err
        ));
    }
    type Prep<'a> = Box<dyn Fn() -> Result<(), String> + 'a>;
    let cases: Vec<(&str, Prep, &[&str])> = vec![
        (
            "stage",
            Box::new(|| cs_reset()),
            &["cache", "stage", ".lake/outputs.jsonl", ".lake/staging"],
        ),
        (
            "unstage into an emptied cache",
            Box::new(|| {
                cs_reset()?;
                stage_own()?;
                let _ = std::fs::remove_dir_all(cs_cache.join("artifacts"));
                let _ = std::fs::remove_dir_all(cs_cache.join("outputs"));
                Ok(())
            }),
            &["cache", "unstage", ".lake/staging"],
        ),
        (
            "stage, the artifacts missing from the cache",
            Box::new(|| {
                cs_reset()?;
                let _ = std::fs::remove_dir_all(cs_cache.join("artifacts"));
                Ok(())
            }),
            &[
                "cache",
                "stage",
                ".lake/outputs.jsonl",
                ".lake/staging-fail",
            ],
        ),
        (
            "unstage, the artifacts missing from the staging directory",
            Box::new(|| {
                cs_reset()?;
                let empty = cs_w.join(".lake/staging-empty");
                std::fs::create_dir_all(&empty).map_err(|e| e.to_string())?;
                std::fs::copy(
                    cs_w.join(".lake/outputs.jsonl"),
                    empty.join("outputs.jsonl"),
                )
                .map_err(|e| e.to_string())?;
                Ok(())
            }),
            &[
                "cache",
                "unstage",
                ".lake/staging-empty",
                "--force-overwrite",
            ],
        ),
        (
            "unstage over the cache's read-only artifacts",
            Box::new(|| {
                cs_reset()?;
                stage_own()
            }),
            &["cache", "unstage", ".lake/staging", "--force-overwrite"],
        ),
        (
            "add",
            Box::new(|| {
                cs_reset()?;
                let _ = std::fs::remove_dir_all(cs_cache.join("outputs"));
                Ok(())
            }),
            &["cache", "add", ".lake/outputs.jsonl"],
        ),
        (
            "add --no-overwrite, the package named",
            Box::new(|| cs_reset()),
            &[
                "cache",
                "add",
                ".lake/outputs.jsonl",
                "--no-overwrite",
                "--package",
                "cs",
            ],
        ),
    ];
    for (case, prep, cmd) in &cases {
        let mut sides = Vec::new();
        for native in [false, true] {
            prep()?;
            let _ = std::fs::remove_file(&cs_log);
            let env: &[(&str, &str)] = if native { &cs_native_env } else { &cs_own_env };
            let o = run_in(&cs_w, &lake, cmd, env)?;
            let path = std::fs::read_to_string(&cs_log).unwrap_or_default();
            let mut files = tree_files(&cs_cache, "cache")?;
            for d in ["staging", "staging-fail", "staging-empty"] {
                files.extend(tree_files(&cs_w.join(".lake").join(d), d)?);
            }
            sides.push((o, path, files));
        }
        let (own, n) = (&sides[0], &sides[1]);
        if (n.0.code, &n.0.out, &n.0.err, &n.2) != (own.0.code, &own.0.out, &own.0.err, &own.2)
            || !n.1.lines().last().is_some_and(|l| l.starts_with("native:"))
        {
            let names = |f: &Vec<(String, Vec<u8>)>| {
                f.iter()
                    .map(|(p, b)| format!("{p} ({} bytes)", b.len()))
                    .collect::<Vec<_>>()
                    .join(", ")
            };
            cs_wrong.push(format!(
                "{case} (lake {}): {}native exit {}: {}\n{}{}\nLake's own exit {}: {}\n{}{}",
                cmd.join(" "),
                n.1,
                n.0.code,
                names(&n.2),
                n.0.out,
                n.0.err,
                own.0.code,
                names(&own.2),
                own.0.out,
                own.0.err
            ));
        }
    }
    step(
        54,
        "lake cache stage, unstage and add natively, as Lake's own (FR31)",
        cs_wrong.is_empty(),
        cs_wrong.join("\n\n"),
    );
    // 55. `lake serve` natively (spec 031 FR36): `lean --server` run with the root package's
    // `moreGlobalServerArgs` and the arguments after `--` (an option Lean does not know makes the
    // server say so and exit, showing what it was given), and with none (the server sees its
    // input closed); natively, with Lake's own output and exit code. (The environment it gets is
    // `lake env`'s, checked there.)
    let sv = scratch.join("serve");
    let mut sv_wrong = Vec::new();
    let sv_log = sv.join("native.log");
    let sv_log_arg = format!("lake-native={}", sv_log.to_string_lossy());
    for (case, config, cmd) in [
        (
            "server arguments",
            "name = \"sv\"\nmoreGlobalServerArgs = [\"--bogus-global\"]\n\n[[lean_lib]]\nname = \"Sv\"\n",
            &["serve", "--", "--bogus-sub"][..],
        ),
        (
            "plain",
            "name = \"sv\"\n\n[[lean_lib]]\nname = \"Sv\"\n",
            &["serve"],
        ),
    ] {
        let d = sv.join(case.replace(' ', "-"));
        self::write(&d.join("lakefile.toml"), config)?;
        self::write(&d.join("Sv.lean"), "def sv := 1\n")?;
        let _ = std::fs::remove_file(&sv_log);
        let native = run_in(
            &d,
            &lake,
            cmd,
            &[native_env[0], ("SLEAN_LOG", sv_log_arg.as_str())],
        )?;
        let path = std::fs::read_to_string(&sv_log).unwrap_or_default();
        // The same start for Lake's own: no manifest (each creates it, saying so).
        let _ = std::fs::remove_file(d.join("lake-manifest.json"));
        let own = run_in(&d, &lake, cmd, &[native_env[0], REFERENCE])?;
        if (native.code, &native.out, &native.err) != (own.code, &own.out, &own.err)
            || !path
                .lines()
                .last()
                .is_some_and(|l| l.starts_with("native:"))
        {
            sv_wrong.push(format!(
                "{case} (lake {}): {path}native exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
                cmd.join(" "),
                native.code,
                native.out,
                native.err,
                own.code,
                own.out,
                own.err
            ));
        }
    }
    step(
        55,
        "lake serve natively, as Lake's own (FR36)",
        sv_wrong.is_empty(),
        sv_wrong.join("\n\n"),
    );
    // 56. Lake's usage, version and help natively (spec 031 FR41): `lake`, `lake --version`, `lake
    // -h`, `lake help` and `lake help <cmd>` for every command Lake has help for (and one it has
    // not), `lake <cmd> --help` and `lake <cmd> -h` with leading options; each natively, with
    // Lake's own output and exit code.
    let hp = scratch.join("help");
    std::fs::create_dir_all(&hp).map_err(|e| e.to_string())?;
    let mut hp_wrong = Vec::new();
    let hp_log = hp.join("native.log");
    let hp_log_arg = format!("lake-native={}", hp_log.to_string_lossy());
    let mut hp_cases: Vec<Vec<String>> = [
        &[][..],
        &["--version"],
        &["-h"],
        &["--help"],
        &["help"],
        &["help", "bogus"],
        &["-v", "help", "exe"],
        &["build", "--help"],
        &["cache", "-h"],
        &["--quiet", "test", "--help"],
    ]
    .iter()
    .map(|c| c.iter().map(|s| s.to_string()).collect())
    .collect();
    for cmd in [
        "new",
        "init",
        "build",
        "check-build",
        "query",
        "update",
        "upgrade",
        "pack",
        "unpack",
        "upload",
        "cache",
        "test",
        "check-test",
        "lint",
        "check-lint",
        "clean",
        "shake",
        "comparator",
        "check",
        "script",
        "scripts",
        "run",
        "serve",
        "env",
        "exe",
        "exec",
        "samply",
        "lean",
        "translate-config",
    ] {
        hp_cases.push(vec!["help".to_string(), cmd.to_string()]);
    }
    for case in &hp_cases {
        let cmd: Vec<&str> = case.iter().map(String::as_str).collect();
        let _ = std::fs::remove_file(&hp_log);
        let native = run_in(
            &hp,
            &lake,
            &cmd,
            &[native_env[0], ("SLEAN_LOG", hp_log_arg.as_str())],
        )?;
        let path = std::fs::read_to_string(&hp_log).unwrap_or_default();
        let own = run_in(&hp, &lake, &cmd, &[native_env[0], REFERENCE])?;
        if (native.code, &native.out, &native.err) != (own.code, &own.out, &own.err)
            || !path
                .lines()
                .last()
                .is_some_and(|l| l.starts_with("native:"))
        {
            hp_wrong.push(format!(
                "lake {}: {path}native exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
                cmd.join(" "),
                native.code,
                native.out,
                native.err,
                own.code,
                own.out,
                own.err
            ));
        }
    }
    step(
        56,
        "lake's usage, version and help natively, as Lake's own (FR41)",
        hp_wrong.is_empty(),
        hp_wrong.join("\n\n"),
    );
    // 57. `lake pack`, `lake unpack` and `lake upload` natively (spec 031 FR42): the build
    // directory archived (to the default `.lake/<buildArchive>`, and verbosely to a file named),
    // unpacked into an emptied build directory, a missing archive's failure (`tar`'s output and
    // Lake's error), and an upload whose `gh` fails (a `gh` that is `false`, so nothing leaves the
    // machine); each natively, with Lake's own output, exit code and build directory.
    let pk = scratch.join("pack");
    self::write(
        &pk.join("lakefile.toml"),
        "name = \"pk\"\ndefaultTargets = [\"Pk\"]\n\n[[lean_lib]]\nname = \"Pk\"\n",
    )?;
    self::write(&pk.join("Pk.lean"), "def pk := 1\n")?;
    run_in(&pk, &lake, &["build"], &native_env)?;
    let pk_bin = pk.join("bin");
    std::fs::create_dir_all(&pk_bin).map_err(|e| e.to_string())?;
    let _ = std::fs::remove_file(pk_bin.join("gh"));
    let false_bin = ["/usr/bin/false", "/bin/false"]
        .into_iter()
        .find(|p| Path::new(p).exists())
        .ok_or("no `false` to stand for `gh`")?;
    crate::util::symlink_any(Path::new(false_bin), &pk_bin.join("gh"))
        .map_err(|e| e.to_string())?;
    let pk_path = format!(
        "{}:{}",
        pk_bin.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let pk_log = pk.join("native.log");
    let pk_log_arg = format!("lake-native={}", pk_log.to_string_lossy());
    let pk_build = pk.join(".lake/build");
    let pk_build0 = pk.join("build0");
    let _ = std::fs::remove_dir_all(&pk_build0);
    copy_tree_into(&pk_build, &pk_build0)?;
    let mut pk_wrong = Vec::new();
    for (case, cmd, empty_build) in [
        ("pack", &["pack"][..], false),
        (
            "pack verbosely to a file",
            &["pack", "-v", "named.tgz"],
            false,
        ),
        (
            "unpack into an emptied build directory",
            &["unpack", "named.tgz"],
            true,
        ),
        ("unpack a missing archive", &["unpack", "nope.tgz"], true),
        ("upload, gh failing", &["upload", "v1"], false),
    ] {
        let mut sides = Vec::new();
        for native in [false, true] {
            let _ = std::fs::remove_dir_all(&pk_build);
            if !empty_build {
                copy_tree_into(&pk_build0, &pk_build)?;
            }
            let _ = std::fs::remove_file(&pk_log);
            let mut env = vec![native_env[0], ("PATH", pk_path.as_str())];
            if native {
                env.push(("SLEAN_LOG", pk_log_arg.as_str()));
            } else {
                env.push(REFERENCE);
            }
            let o = run_in(&pk, &lake, cmd, &env)?;
            let path = std::fs::read_to_string(&pk_log).unwrap_or_default();
            sides.push((o, path, tree_files(&pk_build, "build")?));
        }
        let (own, n) = (&sides[0], &sides[1]);
        if (n.0.code, &n.0.out, &n.0.err, &n.2) != (own.0.code, &own.0.out, &own.0.err, &own.2)
            || !n.1.lines().last().is_some_and(|l| l.starts_with("native:"))
        {
            pk_wrong.push(format!(
                "{case} (lake {}): {}native exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
                cmd.join(" "),
                n.1,
                n.0.code,
                n.0.out,
                n.0.err,
                own.0.code,
                own.0.out,
                own.0.err
            ));
        }
    }
    step(
        57,
        "lake pack, unpack and upload natively, as Lake's own (FR42)",
        pk_wrong.is_empty(),
        pk_wrong.join("\n\n"),
    );
    // 58. `lake script`, `lake scripts` and `lake run` natively for `lakefile.toml` packages
    // (spec 031 FR32): nothing listed or run, Lake's errors for a script named (unknown, of a
    // package of the workspace, too many `/`, no name to `doc`), the help subcommand and option;
    // each from a workspace without its manifest, natively, with Lake's own output and exit code.
    let sc = scratch.join("script");
    let sc_dep = sc.join("dep");
    self::write(
        &sc_dep.join("lakefile.toml"),
        "name = \"dep\"\n\n[[lean_lib]]\nname = \"Dep\"\n",
    )?;
    self::write(&sc_dep.join("Dep.lean"), "def d := 1\n")?;
    let sc_root = sc.join("root");
    self::write(
        &sc_root.join("lakefile.toml"),
        "name = \"root\"\n\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n\n[[lean_lib]]\nname = \"R\"\n",
    )?;
    self::write(&sc_root.join("R.lean"), "def r := 1\n")?;
    run_in(&sc_root, &lake, &["update"], &native_env)?;
    let sc_log = sc.join("native.log");
    let sc_log_arg = format!("lake-native={}", sc_log.to_string_lossy());
    let mut sc_wrong = Vec::new();
    for cmd in [
        &["script", "list"][..],
        &["scripts"],
        &["script", "run"],
        &["run"],
        &["script", "run", "x"],
        &["run", "x", "a", "-v"],
        &["run", "dep/x"],
        &["script", "run", "a/b/c"],
        &["script", "doc", "x"],
        &["script", "doc"],
        &["script", "help"],
        &["script", "help", "run"],
        &["script", "run", "--help"],
    ] {
        let _ = std::fs::remove_file(&sc_log);
        let native = run_in(
            &sc_root,
            &lake,
            cmd,
            &[native_env[0], ("SLEAN_LOG", sc_log_arg.as_str())],
        )?;
        let path = std::fs::read_to_string(&sc_log).unwrap_or_default();
        let own = run_in(&sc_root, &lake, cmd, &[native_env[0], REFERENCE])?;
        if (native.code, &native.out, &native.err) != (own.code, &own.out, &own.err)
            || !path
                .lines()
                .last()
                .is_some_and(|l| l.starts_with("native:"))
        {
            sc_wrong.push(format!(
                "lake {}: {path}native exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
                cmd.join(" "),
                native.code,
                native.out,
                native.err,
                own.code,
                own.out,
                own.err
            ));
        }
    }
    // Without its manifest: created, as Lake says, before the script's error.
    let sc_fresh = sc.join("fresh");
    self::write(&sc_fresh.join("lakefile.toml"), "name = \"fresh\"\n")?;
    let mut fresh = Vec::new();
    for native in [true, false] {
        let _ = std::fs::remove_file(sc_fresh.join("lake-manifest.json"));
        let env: &[(&str, &str)] = if native {
            &[native_env[0], ("SLEAN_LOG", sc_log_arg.as_str())]
        } else {
            &[native_env[0], REFERENCE]
        };
        fresh.push(run_in(&sc_fresh, &lake, &["run", "x"], env)?);
    }
    if (fresh[0].code, &fresh[0].out, &fresh[0].err)
        != (fresh[1].code, &fresh[1].out, &fresh[1].err)
    {
        sc_wrong.push(format!(
            "lake run x without a manifest: native exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
            fresh[0].code, fresh[0].out, fresh[0].err, fresh[1].code, fresh[1].out, fresh[1].err
        ));
    }
    step(
        58,
        "lake script natively for lakefile.toml packages, as Lake's own (FR32)",
        sc_wrong.is_empty(),
        sc_wrong.join("\n\n"),
    );
    // 59. `lake version-tags` and `lake reservoir-config` natively for a `lakefile.toml` root
    // (spec 031 FR43): its version-like Git tags (`v` and a digit, in `git tag`'s order) and its
    // Reservoir configuration (every field configured, a license file and the README present,
    // one listed license file missing), and with every field at its default; each natively, with
    // Lake's own output and exit code.
    let rv = scratch.join("reservoir");
    let rv_full = rv.join("full");
    self::write(
        &rv_full.join("lakefile.toml"),
        "name = \"rv\"\nversion = \"1.2.3\"\ndescription = \"A package\"\nhomepage = \"https://example.invalid\"\nkeywords = [\"b\", \"a\"]\nlicense = \"Apache-2.0\"\nlicenseFiles = [\"LICENSE\", \"COPYING\"]\nreservoir = false\nplatformIndependent = true\n\n[[lean_lib]]\nname = \"Rv\"\n",
    )?;
    self::write(&rv_full.join("Rv.lean"), "def rv := 1\n")?;
    self::write(&rv_full.join("LICENSE"), "license\n")?;
    self::write(&rv_full.join("README.md"), "readme\n")?;
    let git = |args: &[&str]| {
        std::process::Command::new("git")
            .args(args)
            .current_dir(&rv_full)
            .env("GIT_CEILING_DIRECTORIES", &rv)
            .output()
            .map(|_| ())
            .map_err(|e| e.to_string())
    };
    git(&["init", "-q"])?;
    git(&["add", "-A"])?;
    git(&[
        "-c",
        "user.name=t",
        "-c",
        "user.email=t@e",
        "commit",
        "-qm",
        "init",
    ])?;
    for tag in ["v1.0.0", "v2", "foo", "1.2", "vX", "v10-rc"] {
        git(&["tag", tag])?;
    }
    let rv_plain = rv.join("plain");
    self::write(&rv_plain.join("lakefile.toml"), "name = \"plain\"\n")?;
    // Configured `versionTags` patterns (Lake's `StrPat`: `*`, presets, `not`/`any`/`all`, lists,
    // `startsWith`/`endsWith`), each in a repository with the same tags.
    let mut rv_patterns = Vec::new();
    for (i, pat) in [
        "\"*\"",
        "{preset = \"default\"}",
        "{startsWith = \"v1\"}",
        "{endsWith = \"rc\"}",
        "[\"foo\", \"vX\"]",
        "{not = {preset = \"verLike\"}}",
        "{any = [{startsWith = \"f\"}, [\"1.2\"]]}",
        "{all = [{startsWith = \"v\"}, {not = {endsWith = \"rc\"}}]}",
    ]
    .iter()
    .enumerate()
    {
        let d = rv.join(format!("pattern{i}"));
        self::write(
            &d.join("lakefile.toml"),
            &format!("name = \"pat\"\nversionTags = {pat}\n"),
        )?;
        let git_in = |args: &[&str]| {
            std::process::Command::new("git")
                .args(args)
                .current_dir(&d)
                .output()
                .map_err(|e| e.to_string())
        };
        git_in(&["init", "-q"])?;
        git_in(&[
            "-c",
            "user.name=t",
            "-c",
            "user.email=t@e",
            "commit",
            "-q",
            "--allow-empty",
            "-m",
            "init",
        ])?;
        for tag in ["v1.0.0", "v2", "foo", "1.2", "vX", "v10-rc"] {
            git_in(&["tag", tag])?;
        }
        rv_patterns.push(d);
    }
    // A `lakefile.lean` root, loaded through Lake's loader in this process (FR35).
    let rv_lean = rv.join("lean");
    self::write(
        &rv_lean.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\n\npackage rl where\n  version := v!\"1.2.3\"\n  description := \"a lean root\"\n  keywords := #[\"a\", \"b\"]\n\nlean_lib Rl\n",
    )?;
    self::write(&rv_lean.join("Rl.lean"), "def rl := 1\n")?;
    let rv_log = rv.join("native.log");
    let rv_log_arg = format!("lake-native={}", rv_log.to_string_lossy());
    let mut rv_wrong = Vec::new();
    for (d, cmd) in [
        (&rv_full, &["version-tags"][..]),
        (&rv_full, &["reservoir-config"]),
        (&rv_full, &["reservoir-config", "1.0.0"]),
        (&rv_plain, &["version-tags"]),
        (&rv_plain, &["reservoir-config"]),
        (&rv_lean, &["reservoir-config"]),
        (&rv_lean, &["-f", "lakefile.lean", "version-tags"]),
        (&rv_full, &["reservoir-config", "1.x"]),
        (&rv_full, &["reservoir-config", "1.0.0-"]),
    ]
    .into_iter()
    .chain(rv_patterns.iter().map(|d| (d, &["version-tags"][..])))
    {
        let _ = std::fs::remove_file(&rv_log);
        let _ = std::fs::remove_dir_all(d.join(".lake"));
        let native = run_in(
            d,
            &lake,
            cmd,
            &[native_env[0], ("SLEAN_LOG", rv_log_arg.as_str())],
        )?;
        let path = std::fs::read_to_string(&rv_log).unwrap_or_default();
        let _ = std::fs::remove_dir_all(d.join(".lake"));
        let own = run_in(d, &lake, cmd, &[native_env[0], REFERENCE])?;
        let cmd = cmd.join(" ");
        if (native.code, &native.out, &native.err) != (own.code, &own.out, &own.err)
            || !path
                .lines()
                .last()
                .is_some_and(|l| l.starts_with("native:"))
        {
            rv_wrong.push(format!(
                "lake {cmd} in {}: {path}native exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
                d.display(),
                native.code,
                native.out,
                native.err,
                own.code,
                own.out,
                own.err
            ));
        }
    }
    step(
        59,
        "lake version-tags and reservoir-config natively, as Lake's own (FR43)",
        rv_wrong.is_empty(),
        rv_wrong.join("\n\n"),
    );
    // 60. Lake's CLI errors natively (spec 031 FR45): unknown options and commands, missing and
    // unexpected arguments, unknown packages and drivers, for every command the native path runs;
    // each natively, with Lake's own output and exit code (nothing goes to Lake for them).
    let er = scratch.join("errors");
    let er_dep = er.join("dep");
    self::write(
        &er_dep.join("lakefile.toml"),
        "name = \"dep\"\n\n[[lean_lib]]\nname = \"Dep\"\n",
    )?;
    self::write(&er_dep.join("Dep.lean"), "def d := 1\n")?;
    let er_root = er.join("root");
    self::write(
        &er_root.join("lakefile.toml"),
        "name = \"root\"\n\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n\n[[lean_lib]]\nname = \"R\"\n",
    )?;
    self::write(&er_root.join("R.lean"), "def r := 1\n")?;
    self::write(
        &er_root.join("lint-true.toml"),
        "name = \"root\"\nbuiltinLint = true\n\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n\n[[lean_lib]]\nname = \"R\"\n",
    )?;
    run_in(&er_root, &lake, &["update"], &native_env)?;
    let er_log = er.join("native.log");
    let er_log_arg = format!("lake-native={}", er_log.to_string_lossy());
    let mut er_wrong = Vec::new();
    for cmd in [
        &["--bogus"][..],
        &["-Z", "build"],
        &["build", "-d"],
        &["build", "--log-level=loud"],
        &["bogus"],
        &["+foo", "build"],
        &["-v"],
        &["test", "x", "y"],
        &["test"],
        &["lint"],
        &["clean", "nope"],
        &["check-build", "x"],
        &["cache"],
        &["cache", "bogus"],
        &["cache", "clean", "x"],
        &["cache", "stage"],
        &["cache", "stage", "a"],
        &["cache", "stage", "a", "b", "c"],
        &["cache", "unstage"],
        &["cache", "add"],
        &["cache", "get", "a", "b"],
        &["cache", "put"],
        &["cache", "put-staged"],
        &["cache", "help", "get"],
        &["serve", "x"],
        &["pack", "a", "b"],
        &["upload"],
        &["script"],
        &["script", "bogus"],
        &["script", "list", "x"],
        &["script", "doc", "a", "b"],
        &["run", "nope/x"],
        &["version-tags", "x"],
        &["cache", "get", "--repo=invalid"],
        &["cache", "get", "--repo=!/invalid"],
        &["cache", "get", "--max-revs=x"],
        &["cache", "add", "a.jsonl", "--scope=s"],
        &["cache", "add", "a.jsonl", "--service=bogus"],
        &["cache", "unstage", "dir", "--repo=o/r"],
        &["cache", "services", "--service=x"],
        &["cache", "add", "missing.jsonl"],
        &["-d", "nonexist", "clean"],
        &["-f", "x.toml", "clean"],
        &["-f", "x.foo", "test"],
        &["-f", "x", "serve"],
        &["-f", "lakefile.toml", "clean", "nope"],
        &["exe"],
        &["exe", "nope"],
        &["exe", "nope/x"],
        &["exe", "@root/x"],
        &["exe", "a/b/c"],
        &["clean", "--no-build", "--fail-fast"],
        &["cache", "clean", "--package", "x", "--rehash"],
        &["check-build", "--old"],
        &["-d", "nonexist", "env"],
        &["-f", "x.toml", "env"],
        &["env", "--no-cache", "printenv", "LAKE_NO_CACHE"],
        &[
            "--no-cache",
            "--try-cache",
            "env",
            "printenv",
            "LAKE_NO_CACHE",
        ],
        &["serve", "--no-cache", "x"],
        &["exe", "/nope"],
        &["-f", "lint-true.toml", "check-lint"],
        &["-f", "lint-true.toml", "check-test"],
    ] {
        let _ = std::fs::remove_file(&er_log);
        let native = run_in(
            &er_root,
            &lake,
            cmd,
            &[native_env[0], ("SLEAN_LOG", er_log_arg.as_str())],
        )?;
        let path = std::fs::read_to_string(&er_log).unwrap_or_default();
        let own = run_in(&er_root, &lake, cmd, &[native_env[0], REFERENCE])?;
        if (native.code, &native.out, &native.err) != (own.code, &own.out, &own.err)
            || !path
                .lines()
                .last()
                .is_some_and(|l| l.starts_with("native:"))
        {
            er_wrong.push(format!(
                "lake {}: {path}native exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
                cmd.join(" "),
                native.code,
                native.out,
                native.err,
                own.code,
                own.out,
                own.err
            ));
        }
    }
    // The same without a configuration (Lake's `resolveConfigFile` errors; `cache stage` uses the
    // system cache, then fails to open its mappings).
    let er_empty = er.join("empty");
    std::fs::create_dir_all(&er_empty).map_err(|e| e.to_string())?;
    for cmd in [
        &["clean"][..],
        &["test"],
        &["cache", "stage", "a", "b"],
        &["cache", "add", "a"],
        &["version-tags"],
        &["env", "printenv", "LAKE_CACHE_DIR"],
    ] {
        let _ = std::fs::remove_file(&er_log);
        let native = run_in(
            &er_empty,
            &lake,
            cmd,
            &[native_env[0], ("SLEAN_LOG", er_log_arg.as_str())],
        )?;
        let path = std::fs::read_to_string(&er_log).unwrap_or_default();
        let own = run_in(&er_empty, &lake, cmd, &[native_env[0], REFERENCE])?;
        if (native.code, &native.out, &native.err) != (own.code, &own.out, &own.err)
            || !path
                .lines()
                .last()
                .is_some_and(|l| l.starts_with("native:"))
        {
            er_wrong.push(format!(
                "(no configuration) lake {}: {path}native exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
                cmd.join(" "),
                native.code,
                native.out,
                native.err,
                own.code,
                own.out,
                own.err
            ));
        }
    }
    step(
        60,
        "Lake's CLI errors natively, as Lake's own (FR45)",
        er_wrong.is_empty(),
        er_wrong.join("\n\n"),
    );
    // 40. `lake resolve-deps` natively (spec 031 FR38: `loadWorkspace`), against Lake's own in a
    // copy of the same workspace (step 39's packages, b's toolchain back to v4.36): without a
    // manifest (an update), from the manifest with the dependencies removed (cloned at their
    // locked revisions), a no-op, an extra argument, requirements whose revision changed (the
    // manifest's out-of-date warnings), `-U` (an update, deprecated) and a requirement missing
    // from the manifest.
    self::write(&b.join("lean-toolchain"), toolchain_line)?;
    git_env(&b, &["commit", "-qam", "toolchain back"])?;
    let (rn, ro) = (upd.join("r"), upd.join("r-own"));
    let r_toml = |rev: &str, path: bool| {
        format!(
            "name = \"r\"\n\n[[require]]\nname = \"b\"\ngit = \"{upd_s}/b\"\nrev = \"{rev}\"\n\n[[require]]\nname = \"c\"\ngit = \"{upd_s}/c\"\nrev = \"{rev}\"\n{}\n[[lean_lib]]\nname = \"R\"\n",
            if path {
                "\n[[require]]\nname = \"p\"\npath = \"../p\"\n"
            } else {
                ""
            }
        )
    };
    for r in [&rn, &ro] {
        self::write(&r.join("lakefile.toml"), &r_toml("main", false))?;
        self::write(&r.join("lean-toolchain"), toolchain_line)?;
    }
    let mut rd_wrong = Vec::new();
    upd_check(&mut rd_wrong, (&rn, &ro), "no manifest", &["resolve-deps"])?;
    for r in [&rn, &ro] {
        let _ = std::fs::remove_dir_all(r.join(".lake"));
    }
    upd_check(
        &mut rd_wrong,
        (&rn, &ro),
        "from the manifest",
        &["resolve-deps"],
    )?;
    upd_check(&mut rd_wrong, (&rn, &ro), "no-op", &["resolve-deps"])?;
    upd_check(
        &mut rd_wrong,
        (&rn, &ro),
        "extra argument",
        &["resolve-deps", "x"],
    )?;
    for r in [&rn, &ro] {
        self::write(&r.join("lakefile.toml"), &r_toml("v1", false))?;
    }
    upd_check(
        &mut rd_wrong,
        (&rn, &ro),
        "revision changed",
        &["resolve-deps"],
    )?;
    upd_check(&mut rd_wrong, (&rn, &ro), "-U", &["resolve-deps", "-U"])?;
    for r in [&rn, &ro] {
        self::write(&r.join("lakefile.toml"), &r_toml("main", true))?;
    }
    upd_check(
        &mut rd_wrong,
        (&rn, &ro),
        "not in the manifest",
        &["resolve-deps"],
    )?;
    step(
        40,
        "lake resolve-deps natively, as Lake's own (FR38)",
        rd_wrong.is_empty(),
        rd_wrong.join("\n\n"),
    );
    // 41. `lake translate-config` natively (spec 031 FR39), against Lake's own in a copy of the
    // same workspace for each case: a `lakefile.lean` to TOML (the old configuration kept as
    // `.bak`), to an output file, a `lakefile.toml` (`-f`) to Lean (Lean's pretty printer), and
    // Lake's errors (no language, an unknown one, extra arguments, an existing output): the same
    // exit code, output and files.
    let tc = scratch.join("translate");
    let _ = std::fs::remove_dir_all(&tc);
    let tc_lean = "import Lake\nopen Lake DSL\n\npackage t where\n  version := v!\"0.1.0\"\n  leanOptions := #[⟨`pp.unicode.fun, true⟩]\n\nrequire a from git \"https://example.com/a\" @ \"main\"\n\n@[default_target]\nlean_lib T where\n  roots := #[`T]\n\nlean_exe hello where\n  root := `Main\n";
    let tc_toml = "name = \"u\"\nversion = \"0.1.0\"\ndefaultTargets = [\"U\"]\n\n[leanOptions]\npp.unicode.fun = true\n\n[[require]]\nname = \"a\"\ngit = \"https://example.com/a\"\nrev = \"main\"\n\n[[lean_lib]]\nname = \"U\"\n\n[[lean_exe]]\nname = \"hello\"\nroot = \"Main\"\n";
    let mut tc_wrong = Vec::new();
    let tc_cases: &[(&str, &[&str])] = &[
        ("toml", &["translate-config", "toml"]),
        ("output file", &["translate-config", "toml", "out.toml"]),
        (
            "toml to lean",
            &["translate-config", "lean", "-f", "u.toml"],
        ),
        ("no language", &["translate-config"]),
        ("unknown language", &["translate-config", "yaml"]),
        ("extra arguments", &["translate-config", "toml", "a", "b"]),
        ("existing output", &["translate-config", "lean"]),
    ];
    for (i, (label, args)) in tc_cases.iter().enumerate() {
        let (n, o) = (tc.join(format!("{i}")), tc.join(format!("{i}-own")));
        for d in [&n, &o] {
            self::write(&d.join("lakefile.lean"), tc_lean)?;
            self::write(&d.join("u.toml"), tc_toml)?;
        }
        let rn = run_in(&n, &lake, args, &[native_env[0]])?;
        let ro = run_in(&o, &lake, args, &[native_env[0], REFERENCE])?;
        let (own, native) = (
            o.to_string_lossy().to_string(),
            n.to_string_lossy().to_string(),
        );
        let same = |s: &str| s.replace(&own, &native);
        let files = |d: &Path| {
            let mut t = tree_bytes(d);
            t.retain(|k, _| !k.starts_with(".lake"));
            t
        };
        if (rn.code, &rn.out, &rn.err) != (ro.code, &same(&ro.out), &same(&ro.err))
            || files(&n) != files(&o)
        {
            tc_wrong.push(format!(
                "{label}: natively exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
                rn.code, rn.out, rn.err, ro.code, ro.out, ro.err
            ));
        }
    }
    step(
        41,
        "lake translate-config natively, as Lake's own (FR39)",
        tc_wrong.is_empty(),
        tc_wrong.join("\n\n"),
    );
    // 42. `lake shake` natively (spec 031 FR40: in this process, inside Lean's `main`), against
    // Lake's own in a copy of Lake's own test workspace (tests/lake/tests/shake: a module with
    // unneeded and missing imports), each built first: the report for a module, `--only`,
    // `--explain`, `--gh-style`, the default targets, `--add-downstream` twice (Lake's error), an
    // out-of-date source (the check's error), `--force`, and `--fix` (the same rewritten source).
    let shk_src = repo_root().join("target/lean4/tests/lake/tests/shake");
    let shk = scratch.join("shake");
    let _ = std::fs::remove_dir_all(&shk);
    let mut shk_wrong = Vec::new();
    if shk_src.join("input").is_dir() {
        let (n, o) = (shk.join("n"), shk.join("o"));
        let copy = |dir: &Path| -> Result<(), String> {
            copy_tree(&shk_src.join("input"), dir)?;
            for f in ["lakefile.toml", "lean-toolchain"] {
                if shk_src.join(f).exists() {
                    std::fs::copy(shk_src.join(f), dir.join(f)).map_err(|e| e.to_string())?;
                }
            }
            Ok(())
        };
        copy(&n)?;
        copy(&o)?;
        let own = [native_env[0], REFERENCE];
        run_in(&n, &lake, &["build"], &[native_env[0]])?;
        run_in(&o, &lake, &["build"], &own)?;
        let mut case = |label: &str, args: &[&str]| -> Result<(), String> {
            let rn = run_in(&n, &lake, args, &[native_env[0]])?;
            let ro = run_in(&o, &lake, args, &own)?;
            let (os, ns) = (
                o.to_string_lossy().to_string(),
                n.to_string_lossy().to_string(),
            );
            let same = |s: &str| s.replace(&os, &ns);
            if (rn.code, &rn.out, &rn.err) != (ro.code, &same(&ro.out), &same(&ro.err)) {
                shk_wrong.push(format!(
                    "{label}: natively exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
                    rn.code, rn.out, rn.err, ro.code, ro.out, ro.err
                ));
            }
            Ok(())
        };
        case("a module", &["shake", "Main"])?;
        case("--only", &["shake", "--only", "DepMain"])?;
        case("--explain", &["shake", "Main", "--explain"])?;
        case("--gh-style", &["shake", "Main", "--gh-style"])?;
        case("default targets", &["shake"])?;
        case(
            "--add-downstream twice",
            &[
                "shake",
                "Main",
                "--add-downstream",
                "X",
                "--add-public-downstream",
                "Y",
            ],
        )?;
        let edit = |dir: &Path, add: bool| -> Result<(), String> {
            let f = dir.join("Lib/B.lean");
            let text = std::fs::read_to_string(&f).map_err(|e| e.to_string())?;
            let text = if add {
                text + "-- edited\n"
            } else {
                text.replace("-- edited\n", "")
            };
            std::fs::write(&f, text).map_err(|e| e.to_string())
        };
        edit(&n, true)?;
        edit(&o, true)?;
        case("an out-of-date source", &["shake", "Main"])?;
        case("--force", &["shake", "Main", "--force"])?;
        edit(&n, false)?;
        edit(&o, false)?;
        run_in(&n, &lake, &["build"], &[native_env[0]])?;
        run_in(&o, &lake, &["build"], &own)?;
        case("--fix", &["shake", "--fix", "Main"])?;
        let read = |d: &Path| std::fs::read_to_string(d.join("Main.lean")).unwrap_or_default();
        if read(&n) != read(&o) {
            shk_wrong.push(format!(
                "--fix: natively\n{}\nLake's own\n{}",
                read(&n),
                read(&o)
            ));
        }
    } else {
        shk_wrong.push(format!("{}: missing", shk_src.display()));
    }
    step(
        42,
        "lake shake natively, as Lake's own (FR40)",
        shk_wrong.is_empty(),
        shk_wrong.join("\n\n"),
    );
    // 43. `lake query` natively (spec 031 FR50: in this process, inside Lean's `main`), against
    // Lake's own in copies of Lake's own test workspace (tests/lake/tests/query: a custom target,
    // module, package and library facets, an executable, dependencies), each with its library
    // built first: text and `--json` results, the default targets, several targets, an unknown
    // target (Lake's error); the same output, exit code and log (durations cut).
    let q_src = repo_root().join("target/lean4/tests/lake/tests/query");
    let q = scratch.join("query");
    let _ = std::fs::remove_dir_all(&q);
    let mut q_wrong = Vec::new();
    if q_src.join("lakefile.lean").exists() {
        let (n, o) = (q.join("n"), q.join("o"));
        copy_tree(&q_src, &n)?;
        copy_tree(&q_src, &o)?;
        let own = [native_env[0], REFERENCE];
        run_in(&n, &lake, &["build", "lib"], &[native_env[0]])?;
        run_in(&o, &lake, &["build", "lib"], &own)?;
        for args in [
            &["query", "foo"][..],
            &["query", "foo", "--json"],
            &["query", "+A:imports"],
            &["query", "+A:transImports", "--json"],
            &["query", "+A:setup", "--json"],
            &["query", "+A:depHash"],
            &["query", ":deps"],
            &["query", ":transDeps", "--json"],
            &["query"],
            &["query", "lib:modules"],
            &["query", "a"],
            &["query", "a", "b"],
            &["query", "nosuchtarget"],
        ] {
            let rn =
                without_durations(&olean_named(run_in(&n, &lake, args, &[native_env[0]])?), &n);
            let ro = without_durations(&run_in(&o, &lake, args, &own)?, &o);
            if rn != ro {
                q_wrong.push(format!(
                    "lake {}: natively {rn:?}, Lake's own {ro:?}",
                    args.join(" ")
                ));
            }
        }
    } else {
        q_wrong.push(format!("{}: missing", q_src.display()));
    }
    step(
        43,
        "lake query natively, as Lake's own (FR50)",
        q_wrong.is_empty(),
        q_wrong.join("\n\n"),
    );
    // 44. `lake self-check` natively (spec 031 FR51): the installations and the Lean commit check
    // as Lake's own prints them, with arguments (Lake's error) and options.
    let mut sc_wrong = Vec::new();
    for args in [
        &["self-check"][..],
        &["self-check", "extra"],
        &["-q", "self-check", "--json"],
    ] {
        let rn = without_link_flags(run_in(&scratch, &lake, args, &[native_env[0]])?);
        let ro = without_link_flags(run_in(&scratch, &lake, args, &[native_env[0], REFERENCE])?);
        if (rn.code, &rn.out, &rn.err) != (ro.code, &ro.out, &ro.err) {
            sc_wrong.push(format!(
                "lake {}: natively exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
                args.join(" "),
                rn.code,
                rn.out,
                rn.err,
                ro.code,
                ro.out,
                ro.err
            ));
        }
    }
    step(
        44,
        "lake self-check natively, as Lake's own (FR51)",
        sc_wrong.is_empty(),
        sc_wrong.join("\n\n"),
    );
    // 45. `lake lean`, `lake query-kind`, `lake comparator`, `lake check` and `lake samply`
    // natively (spec 031 FR52: in this process, inside Lean's `main`), against Lake's own in
    // copies of Lake's own test workspaces (tests/lake/tests/{lean,kinds,challenge-simple-match,
    // check-multi,samply}; the sandbox `fake-bwrap.sh`, as their tests use): the same output, exit
    // code and log (durations and temporary files' names cut).
    let lb_tests = repo_root().join("target/lean4/tests/lake/tests");
    let lb = scratch.join("lean-bound");
    let _ = std::fs::remove_dir_all(&lb);
    let mut lb_wrong = Vec::new();
    let bwrap = lb_tests.join("fake-bwrap.sh");
    let bwrap = bwrap.to_string_lossy().to_string();
    let cut_tmp = |s: &str| -> String {
        // `/tmp/tmp.XXXXXXXX`: `lean --setup`'s temporary file.
        let mut out = String::new();
        let mut rest = s;
        while let Some(i) = rest.find("/tmp/tmp.") {
            out.push_str(&rest[..i]);
            out.push_str("/tmp/<tmp>");
            rest = rest[i + "/tmp/tmp.".len()..]
                .trim_start_matches(|c: char| c.is_ascii_alphanumeric());
        }
        out.push_str(rest);
        out
    };
    let cases: &[(&str, &[&[&str]])] = &[
        (
            "lean",
            &[
                &["lean", "Test.lean"],
                &["lean", "Test.lean", "--", "--run", "Test.lean", "Bob"],
                &["-v", "lean", "Lib/Basic.lean"],
                &["lean"],
                &["lean", "Test.lean", "extra"],
                &["lean", "NoSuch.lean"],
            ],
        ),
        (
            "kinds",
            &[
                &["query-kind", "exe"],
                &["query-kind", "Lib:shared"],
                &[
                    "query-kind",
                    "inFile",
                    "inDir",
                    "pathTarget",
                    "dynlibTarget",
                ],
                &["query-kind", "a:b:c:d"],
            ],
        ),
        (
            "challenge-simple-match",
            &[
                &["comparator", "--config", "config.json"],
                &["resolve-deps"],
                &["comparator", "--config", "config.json"],
                &["comparator", "extra"],
            ],
        ),
        ("check-multi", &[&["resolve-deps"], &["check"]]),
        ("samply", &[&["samply"], &["samply", "nosuch"]]),
    ];
    for (test, runs) in cases {
        let src = lb_tests.join(test);
        if !src.is_dir() {
            lb_wrong.push(format!("{}: missing", src.display()));
            continue;
        }
        let (n, o) = (lb.join(test).join("n"), lb.join(test).join("o"));
        copy_tree(&src, &n)?;
        copy_tree(&src, &o)?;
        if *test == "kinds" {
            for d in [&n, &o] {
                std::fs::create_dir_all(d.join("files")).map_err(|e| e.to_string())?;
                for (f, text) in [
                    ("Lib.lean", ""),
                    ("exe.lean", "def main : IO Unit := pure ()\n"),
                    ("test.txt", ""),
                ] {
                    std::fs::write(d.join("files").join(f), text).map_err(|e| e.to_string())?;
                }
            }
        }
        let env_n = [native_env[0], ("COMPARATOR_BWRAP", bwrap.as_str())];
        let env_o = [
            native_env[0],
            ("COMPARATOR_BWRAP", bwrap.as_str()),
            REFERENCE,
        ];
        for args in *runs {
            let rn = without_durations(&run_in(&n, &lake, args, &env_n)?, &n);
            let ro = without_durations(&run_in(&o, &lake, args, &env_o)?, &o);
            // Jobs finishing in parallel take their `[k/N]` numbers and log lines in either order.
            let rn = (rn.0, cut_tmp(&rn.1), unordered_jobs(&cut_tmp(&rn.2)));
            let ro = (ro.0, cut_tmp(&ro.1), unordered_jobs(&cut_tmp(&ro.2)));
            if rn != ro {
                lb_wrong.push(format!(
                    "{test}: lake {}: natively {rn:?}, Lake's own {ro:?}",
                    args.join(" ")
                ));
            }
        }
    }
    step(
        45,
        "lake lean/query-kind/comparator/check/samply natively, as Lake's own (FR52)",
        lb_wrong.is_empty(),
        lb_wrong.join("\n\n"),
    );
    // 46. Reservoir requirements natively (spec 031 FR53), against Lake's own, with a mock
    // Reservoir on 127.0.0.1 (`RESERVOIR_API_URL`; each answer HTTP 200, as Lake reads only the
    // body), whose packages' Git sources are local repositories: a package, its versions, Reservoir's
    // 404, a server error, invalid JSON, JSON that is not a package, a versions lookup that fails,
    // and an unknown path (its "Not Found" page); and a closed port (`curl`'s failure). `lake update`
    // of a `lakefile.toml` root requiring the package at a `rev`, at its default branch, at a
    // `git#` version, at version ranges Reservoir has and has not, at an invalid range, and the
    // failing ones; of a `lakefile.lean` root requiring it `@ git` and `@` a range; and `lake new`
    // with the math templates (`updateManifest` of Mathlib, here the mock's): each the same exit
    // code, output (the copies' directory names aside) and manifest.
    let rsv = scratch.join("reservoir");
    let _ = std::fs::remove_dir_all(&rsv);
    let rsv_s = rsv.to_string_lossy().to_string();
    let mut rsv_wrong = Vec::new();
    let rsv_git = |dir: &Path, args: &[&str]| -> Result<String, String> {
        let o = Command::new("git")
            .args([
                "-c",
                "user.name=t",
                "-c",
                "user.email=t@t",
                "-c",
                "init.defaultBranch=master",
            ])
            .args(args)
            .current_dir(dir)
            .env("GIT_CEILING_DIRECTORIES", &rsv_s)
            .output()
            .map_err(|e| format!("git: {e}"))?;
        if o.status.success() {
            Ok(String::from_utf8_lossy(&o.stdout).trim().to_string())
        } else {
            Err(format!("git {}: {}", args.join(" "), o.status))
        }
    };
    // A package repository: a commit per tag, each tag's commit returned.
    let rsv_repo = |name: &str, tags: &[&str]| -> Result<(PathBuf, Vec<String>), String> {
        let d = rsv.join("repos").join(name);
        self::write(&d.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        rsv_git(&d, &["init", "-q"])?;
        let mut shas = Vec::new();
        for (i, t) in tags.iter().enumerate() {
            self::write(
                &d.join("lakefile.toml"),
                &format!("name = \"{name}\"\n\n[[lean_lib]]\nname = \"Lib{name}\"\n"),
            )?;
            self::write(
                &d.join(format!("Lib{name}.lean")),
                &format!("def x := {i}\n"),
            )?;
            rsv_git(&d, &["add", "-A"])?;
            rsv_git(&d, &["commit", "-qm", t])?;
            rsv_git(&d, &["tag", t])?;
            shas.push(rsv_git(&d, &["rev-parse", "HEAD"])?);
        }
        Ok((d, shas))
    };
    let (dep_repo, dep_shas) = rsv_repo("dep", &["v1", "v2"])?;
    let (math_repo, _) = rsv_repo("mathlib", &["v4.36.0"])?;
    let pkg_json = |name: &str, scope: &str, repo: &Path| -> String {
        format!(
            "{{\"data\": {{\"name\": \"{name}\", \"fullName\": \"{scope}/{name}\", \"sources\": [{{\"type\": \"git\", \"gitUrl\": \"{}\", \"host\": \"github\", \"repoUrl\": \"https://github.com/{scope}/{name}\", \"defaultBranch\": \"master\"}}]}}}}",
            repo.display()
        )
    };
    let vers_json = format!(
        "{{\"data\": [{{\"version\": \"2.0.0\", \"revision\": \"{}\"}}, {{\"version\": \"1.0.0\", \"revision\": \"{}\"}}]}}",
        dep_shas[1], dep_shas[0]
    );
    let routes: Vec<(String, String)> = vec![
        (
            "/v1/packages/acme/dep".into(),
            pkg_json("dep", "acme", &dep_repo),
        ),
        ("/v1/packages/acme/dep/versions".into(), vers_json),
        (
            "/v1/packages/acme/nover".into(),
            pkg_json("nover", "acme", &dep_repo),
        ),
        (
            "/v1/packages/acme/nover/versions".into(),
            "{\"error\": {\"status\": 404, \"message\": \"no versions\"}}".into(),
        ),
        (
            "/v1/packages/leanprover-community/mathlib".into(),
            pkg_json("mathlib", "leanprover-community", &math_repo),
        ),
        (
            "/v1/packages/acme/missing".into(),
            "{\"error\": {\"status\": 404, \"message\": \"not found\"}}".into(),
        ),
        (
            "/v1/packages/acme/failing".into(),
            "{\"error\": {\"status\": 500, \"message\": \"internal error\"}}".into(),
        ),
        ("/v1/packages/acme/broken".into(), "not json".into()),
        (
            "/v1/packages/acme/odd".into(),
            "{\"data\": {\"name\": \"odd\", \"fullName\": \"acme/odd\", \"sources\": [1]}}".into(),
        ),
    ];
    let api_url = mock_reservoir(routes)?;
    // A closed port: `curl` cannot connect.
    let down_url = {
        let l = std::net::TcpListener::bind("127.0.0.1:0").map_err(|e| e.to_string())?;
        let port = l.local_addr().map_err(|e| e.to_string())?.port();
        drop(l);
        format!("http://127.0.0.1:{port}/v1")
    };
    let toml_req = |name: &str, extra: &str| -> String {
        format!("name = \"w\"\n\n[[require]]\nname = \"{name}\"\nscope = \"acme\"\n{extra}")
    };
    let lean_req = |ver: &str| -> String {
        format!("import Lake\nopen Lake DSL\n\npackage w\n\nrequire \"acme\" / \"dep\" @ {ver}\n")
    };
    let rsv_cases: Vec<(&str, &str, String, Vec<&str>, &str)> = vec![
        (
            "rev",
            "lakefile.toml",
            toml_req("dep", "rev = \"v1\"\n"),
            vec!["update"],
            &api_url,
        ),
        (
            "default-branch",
            "lakefile.toml",
            toml_req("dep", ""),
            vec!["update"],
            &api_url,
        ),
        (
            "git-version",
            "lakefile.toml",
            toml_req("dep", "version = \"git#v1\"\n"),
            vec!["update"],
            &api_url,
        ),
        (
            "range",
            "lakefile.toml",
            toml_req("dep", "version = \"^1.0\"\n"),
            vec!["update"],
            &api_url,
        ),
        (
            "range-missing",
            "lakefile.toml",
            toml_req("dep", "version = \"^3\"\n"),
            vec!["update"],
            &api_url,
        ),
        (
            "range-invalid",
            "lakefile.toml",
            toml_req("dep", "version = \"v1\"\n"),
            vec!["update"],
            &api_url,
        ),
        (
            "versions-error",
            "lakefile.toml",
            toml_req("nover", "version = \"^1.0\"\n"),
            vec!["update"],
            &api_url,
        ),
        (
            "missing",
            "lakefile.toml",
            toml_req("missing", "version = \"^1.0\"\n"),
            vec!["update"],
            &api_url,
        ),
        (
            "failing",
            "lakefile.toml",
            toml_req("failing", ""),
            vec!["update"],
            &api_url,
        ),
        (
            "broken",
            "lakefile.toml",
            toml_req("broken", ""),
            vec!["update"],
            &api_url,
        ),
        (
            "odd",
            "lakefile.toml",
            toml_req("odd", ""),
            vec!["update"],
            &api_url,
        ),
        (
            "unknown",
            "lakefile.toml",
            toml_req("unknown", "rev = \"v1\"\n"),
            vec!["update"],
            &api_url,
        ),
        (
            "down",
            "lakefile.toml",
            toml_req("dep", ""),
            vec!["update"],
            &down_url,
        ),
        (
            "lean-root",
            "lakefile.lean",
            lean_req("git \"v1\""),
            vec!["update"],
            &api_url,
        ),
        (
            "lean-root-range",
            "lakefile.lean",
            lean_req("\"^2.0\""),
            vec!["update"],
            &api_url,
        ),
        (
            "new-math",
            "",
            String::new(),
            vec!["new", "m", "math"],
            &api_url,
        ),
        (
            "new-math-toml",
            "",
            String::new(),
            vec!["new", "m", "math.toml"],
            &api_url,
        ),
    ];
    for (case, cfg_file, cfg, args, url) in &rsv_cases {
        let mut seen = Vec::new();
        for side in ["n", "o"] {
            let d = rsv.join(case).join(side);
            std::fs::create_dir_all(&d).map_err(|e| e.to_string())?;
            if !cfg_file.is_empty() {
                self::write(&d.join(cfg_file), cfg)?;
                self::write(&d.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
            }
            let mut env = vec![
                native_env[0],
                ("RESERVOIR_API_URL", *url),
                ("GIT_CEILING_DIRECTORIES", rsv_s.as_str()),
                ("NO_PROXY", "127.0.0.1,localhost"),
                ("no_proxy", "127.0.0.1,localhost"),
            ];
            if side == "o" {
                env.push(REFERENCE);
            }
            let r = run_in(&d, &lake, args, &env)?;
            let ws = if case.starts_with("new") {
                d.join("m")
            } else {
                d.clone()
            };
            let manifest =
                std::fs::read_to_string(ws.join("lake-manifest.json")).unwrap_or_default();
            let dir = d.to_string_lossy().to_string();
            let same = |s: &str| s.replace(&dir, "<ws>");
            seen.push((r.code, same(&r.out), same(&r.err), same(&manifest)));
        }
        if seen[0] != seen[1] {
            rsv_wrong.push(format!(
                "{case} (lake {}): natively {:?}\nLake's own {:?}",
                args.join(" "),
                seen[0],
                seen[1]
            ));
        }
    }
    step(
        46,
        "Reservoir requirements natively, as Lake's own (FR53)",
        rsv_wrong.is_empty(),
        rsv_wrong.join("\n\n"),
    );
    // 47. `LAKE_PKG_URL_MAP` and package overrides natively (spec 031 FR53), against Lake's own,
    // on step 46's package: `lake update` of a Git requirement whose URL the map replaces (with a
    // URL nothing serves), of a Reservoir requirement the map redirects, and with a map that is not
    // JSON (Lake's error); `lake resolve-deps` from a manifest locking the package at `v1` with the
    // workspace's `.lake/package-overrides.json`, and with `--packages <file>`, each locking it at
    // `v2`. Each the same exit code, output, manifest and checked-out revision.
    let ovr = rsv.join("overrides");
    let mut ovr_wrong = Vec::new();
    let dep_url = dep_repo.to_string_lossy().to_string();
    let url_map = format!("{{\"dep\": \"{dep_url}\"}}");
    let entry = |sha: &str, input: &str| -> String {
        format!(
            "{{\"url\": \"{dep_url}\", \"type\": \"git\", \"subDir\": null, \"scope\": \"\", \"rev\": \"{sha}\", \"name\": \"dep\", \"manifestFile\": \"lake-manifest.json\", \"inputRev\": \"{input}\", \"inherited\": false, \"configFile\": \"lakefile.toml\"}}"
        )
    };
    let manifest_v1 = format!(
        "{{\"version\": \"1.3.0\", \"packagesDir\": \".lake/packages\", \"packages\": [{}], \"name\": \"w\", \"lakeDir\": \".lake\", \"fixedToolchain\": false}}\n",
        entry(&dep_shas[0], "v1")
    );
    let overrides_v2 = format!(
        "{{\"schemaVersion\": \"1.3.0\", \"packages\": [{}]}}\n",
        entry(&dep_shas[1], "v2")
    );
    let git_req =
        format!("name = \"w\"\n\n[[require]]\nname = \"dep\"\ngit = \"{dep_url}\"\nrev = \"v1\"\n");
    let ovr_cases: Vec<(&str, String, Vec<(&str, String)>, Vec<&str>, &str)> = vec![
        (
            "url-map-git",
            "name = \"w\"\n\n[[require]]\nname = \"dep\"\ngit = \"https://example.invalid/dep.git\"\nrev = \"v1\"\n".into(),
            Vec::new(),
            vec!["update"],
            url_map.as_str(),
        ),
        (
            "url-map-reservoir",
            "name = \"w\"\n\n[[require]]\nname = \"dep\"\nscope = \"acme\"\nrev = \"v2\"\n".into(),
            Vec::new(),
            vec!["update"],
            url_map.as_str(),
        ),
        ("url-map-invalid", git_req.clone(), Vec::new(), vec!["update"], "{\"dep\": 1}"),
        (
            "ws-overrides",
            git_req.clone(),
            vec![
                ("lake-manifest.json", manifest_v1.clone()),
                (".lake/package-overrides.json", overrides_v2.clone()),
            ],
            vec!["resolve-deps"],
            "",
        ),
        (
            "packages-option",
            git_req.clone(),
            vec![
                ("lake-manifest.json", manifest_v1.clone()),
                ("overrides.json", overrides_v2.clone()),
            ],
            vec!["resolve-deps", "--packages", "overrides.json"],
            "",
        ),
    ];
    for (case, cfg, files, args, map) in &ovr_cases {
        let mut seen = Vec::new();
        for side in ["n", "o"] {
            let d = ovr.join(case).join(side);
            self::write(&d.join("lakefile.toml"), cfg)?;
            self::write(&d.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
            for (f, text) in files {
                self::write(&d.join(f), text)?;
            }
            let mut env = vec![
                native_env[0],
                ("RESERVOIR_API_URL", api_url.as_str()),
                ("GIT_CEILING_DIRECTORIES", rsv_s.as_str()),
                ("NO_PROXY", "127.0.0.1,localhost"),
                ("no_proxy", "127.0.0.1,localhost"),
            ];
            if !map.is_empty() {
                env.push(("LAKE_PKG_URL_MAP", map));
            }
            if side == "o" {
                env.push(REFERENCE);
            }
            let r = run_in(&d, &lake, args, &env)?;
            let manifest =
                std::fs::read_to_string(d.join("lake-manifest.json")).unwrap_or_default();
            let head =
                std::fs::read_to_string(d.join(".lake/packages/dep/.git/HEAD")).unwrap_or_default();
            let dir = d.to_string_lossy().to_string();
            let same = |s: &str| s.replace(&dir, "<ws>");
            seen.push((r.code, same(&r.out), same(&r.err), same(&manifest), head));
        }
        if seen[0] != seen[1] {
            ovr_wrong.push(format!(
                "{case} (lake {}): natively {:?}\nLake's own {:?}",
                args.join(" "),
                seen[0],
                seen[1]
            ));
        }
    }
    step(
        47,
        "LAKE_PKG_URL_MAP and package overrides natively, as Lake's own (FR53)",
        ovr_wrong.is_empty(),
        ovr_wrong.join("\n\n"),
    );
    // 48. A `lakefile.lean` workspace no build has described, run by commands other than `build`
    // (spec 031 FR35: the loader describes any command line from its load options; FR54: scripts
    // through the loader): `lake env`, `lake exe` and `lake clean` natively (`SLEAN_LOG` says so),
    // and `lake script list`/`run`/`doc` and `lake run` through the loader; each the same output and
    // exit code as Lake's own (durations cut).
    let anyc = scratch.join("describe-any");
    let _ = std::fs::remove_dir_all(&anyc);
    let mut any_wrong = Vec::new();
    let any_log = anyc.join("native.log");
    let any_log_arg = format!("lake-native={}", any_log.to_string_lossy());
    let lakefile = "import Lake\nopen Lake DSL\n\npackage w\n\nlean_lib W\n\n@[default_target]\nlean_exe hello where\n  root := `Main\n\n/-- Greets its arguments. -/\nscript greet (args) do\n  IO.println s!\"hello {args}\"\n  return 0\n";
    for side in ["n", "o"] {
        let d = anyc.join(side);
        self::write(&d.join("lakefile.lean"), lakefile)?;
        self::write(&d.join("W.lean"), "def w := 1\n")?;
        self::write(
            &d.join("Main.lean"),
            "def main : IO Unit := IO.println \"hi\"\n",
        )?;
        self::write(&d.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
    }
    let (an, ao) = (anyc.join("n"), anyc.join("o"));
    for (args, native) in [
        (&["env", "printenv", "LEAN_PATH"][..], true),
        (&["exe", "hello"], true),
        (&["script", "list"], false),
        (&["script", "run", "greet", "a", "b"], false),
        (&["run", "greet"], false),
        (&["script", "doc", "greet"], false),
        (&["clean"], true),
    ] {
        let _ = std::fs::remove_file(&any_log);
        let rn = run_in(
            &an,
            &lake,
            args,
            &[native_env[0], ("SLEAN_LOG", any_log_arg.as_str())],
        )?;
        let how = std::fs::read_to_string(&any_log).unwrap_or_default();
        let ro = run_in(&ao, &lake, args, &[native_env[0], REFERENCE])?;
        let rn = without_durations(&rn, &an);
        let ro = without_durations(&ro, &ao);
        if rn != ro || (native && !how.lines().last().is_some_and(|l| l.starts_with("native:"))) {
            any_wrong.push(format!(
                "lake {}: natively {rn:?} ({}), Lake's own {ro:?}",
                args.join(" "),
                how.trim()
            ));
        }
    }
    step(
        48,
        "commands on an undescribed lakefile.lean workspace, as Lake's own (FR35, FR54)",
        any_wrong.is_empty(),
        any_wrong.join("\n\n"),
    );
    // 61. Script test and lint drivers and builtin linting (spec 031 FR54): a `lakefile.lean`
    // package whose test and lint drivers are scripts (the description lists its scripts), run
    // with their configured arguments and those after `--`, and `lake lint --builtin-lint`; each
    // natively (Lake's own `script run`/`lint` in this process), with Lake's own output and exit
    // code. The manifest is removed before each run.
    let sd = scratch.join("script-drivers");
    self::write(
        &sd.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\n\npackage sd where\n  testDriver := \"mytest\"\n  testDriverArgs := #[\"cfg1\"]\n  lintDriver := \"mylint\"\n\nlean_lib Sd\n\nscript mytest (args) do\n  IO.println s!\"test args: {args}\"\n  return 3\n\nscript mylint (args) do\n  IO.println s!\"lint args: {args}\"\n  return 0\n",
    )?;
    self::write(&sd.join("Sd.lean"), "def sd := 1\n")?;
    let sd_log = sd.join("native.log");
    let sd_log_arg = format!("lake-native={}", sd_log.to_string_lossy());
    let mut sd_wrong = Vec::new();
    for cmd in [
        &["test"][..],
        &["test", "--", "a", "b"],
        &["lint"],
        &["lint", "--", "x"],
        &["lint", "--builtin-lint"],
    ] {
        let reset = || {
            let _ = std::fs::remove_dir_all(sd.join(".lake"));
            let _ = std::fs::remove_file(sd.join("lake-manifest.json"));
        };
        reset();
        let _ = std::fs::remove_file(&sd_log);
        let native = run_in(
            &sd,
            &lake,
            cmd,
            &[native_env[0], ("SLEAN_LOG", sd_log_arg.as_str())],
        )?;
        let path = std::fs::read_to_string(&sd_log).unwrap_or_default();
        reset();
        let own = run_in(&sd, &lake, cmd, &[native_env[0], REFERENCE])?;
        if (native.code, &native.out, &native.err) != (own.code, &own.out, &own.err)
            || !path
                .lines()
                .last()
                .is_some_and(|l| l.starts_with("native:"))
        {
            sd_wrong.push(format!(
                "lake {}: {path}native exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
                cmd.join(" "),
                native.code,
                native.out,
                native.err,
                own.code,
                own.out,
                own.err
            ));
        }
    }
    step(
        61,
        "script test and lint drivers and builtin linting natively (FR54)",
        sd_wrong.is_empty(),
        sd_wrong.join("\n\n"),
    );
    // 62. `LAKE_PKG_URL_MAP` in `lake env` (spec 031 FR48): valid maps printed as Lake prints them
    // (`Name.toString` keys, in order, a later spelling of a name replacing an earlier one) and
    // invalid ones failing with Lake's error (Lean's JSON parser's, `NameMap`'s, `Name`'s,
    // `String expected`), in and out of a workspace; each natively, with stock Lake's output and
    // exit code.
    let um = scratch.join("url-map");
    let um_ws = um.join("ws");
    self::write(&um_ws.join("lakefile.toml"), "name = \"um\"\n")?;
    std::fs::create_dir_all(um.join("bare")).map_err(|e| e.to_string())?;
    let um_log = um.join("native.log");
    let um_log_arg = format!("lake-native={}", um_log.to_string_lossy());
    let mut um_wrong = Vec::new();
    for (dir, map) in [
        ("bare", "{\"a\":\"a\"}"),
        ("bare", "{\"b.c\":\"x\",\"a\":\"y\"}"),
        ("bare", "{\"«a»\":\"x\"}"),
        ("bare", "{\"a\":\"x\",\"«a»\":\"y\"}"),
        ("bare", "{\"a.«b.c»\":\"x\",\"_x\":\"\\u0001é\\\"\"}"),
        ("bare", "{}"),
        ("bare", "foo"),
        ("bare", "0"),
        ("bare", "[1]"),
        ("bare", "null"),
        ("bare", ""),
        ("bare", "{\"a\":1}"),
        ("bare", "{\"a\":\"a\",}"),
        ("bare", "{\"1x\":\"x\"}"),
        ("bare", "{\"x y\":\"z\"}"),
        ("bare", "{\"a\":\"a\"} trailing"),
        ("ws", "{\"a\":\"a\"}"),
        ("ws", "foo"),
    ] {
        let d = um.join(dir);
        for args in [&["env", "printenv", "LAKE_PKG_URL_MAP"][..], &["env"]] {
            let _ = std::fs::remove_file(&um_log);
            let _ = std::fs::remove_file(d.join("lake-manifest.json"));
            let native = run_in(
                &d,
                &lake,
                args,
                &[
                    native_env[0],
                    ("SLEAN_LOG", um_log_arg.as_str()),
                    ("LAKE_PKG_URL_MAP", map),
                ],
            )?;
            let path = std::fs::read_to_string(&um_log).unwrap_or_default();
            let native_manifest = d.join("lake-manifest.json").exists();
            let _ = std::fs::remove_file(d.join("lake-manifest.json"));
            let own = run_in(
                &d,
                &lake,
                args,
                &[native_env[0], REFERENCE, ("LAKE_PKG_URL_MAP", map)],
            )?;
            let own_manifest = d.join("lake-manifest.json").exists();
            // (Bare `lake env` prints every variable: compared for a failing map only.)
            let compare = args.len() > 1 || own.code != 0;
            let declined = path.lines().any(|l| l.starts_with("delegated"));
            if declined
                || native_manifest != own_manifest
                || (compare
                    && (native.code, &native.out, &native.err) != (own.code, &own.out, &own.err))
            {
                um_wrong.push(format!(
                    "LAKE_PKG_URL_MAP={map} lake {} in {dir}: {path}native exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
                    args.join(" "),
                    native.code,
                    native.out,
                    native.err,
                    own.code,
                    own.out,
                    own.err
                ));
            }
        }
    }
    step(
        62,
        "LAKE_PKG_URL_MAP in lake env natively, as stock Lake prints and rejects it (FR48)",
        um_wrong.is_empty(),
        um_wrong.join("\n\n"),
    );
    // 63. A cache service's artifacts downloaded when a module is restored (spec 031 FR47,
    // `resolveArtifact`): a package's outputs saved in a seed cache (`LAKE_ARTIFACT_CACHE`), served
    // by a mock S3 service, and its mappings alone recorded with the service and scope (as `lake
    // cache get --mappings-only` records them); a build without the build directory downloads
    // each artifact (`Fetched`, the downloads logged), and an artifact whose bytes do not match
    // its hash, or one the service does not have, leaves Lake's note on the mapping and the module
    // built (or failing under `--no-build`). Each natively (`.olean` artifacts, `SLEAN_OLEAN=1`,
    // whose names are Lake hashes) and with stock Lake's output and exit code, hashes and
    // directories aside.
    let dl = scratch.join("cache-download");
    let _ = std::fs::remove_dir_all(&dl);
    let dl_log = dl.join("native.log");
    let dl_log_arg = format!("lake-native={}", dl_log.to_string_lossy());
    let mut dl_wrong = Vec::new();
    let hex16 = |s: &str| -> String {
        // Each run of 16 hexadecimal digits (a Lake hash) as `<h>`, and the input's 7 as `<i>`.
        let mut out = String::new();
        let b = s.as_bytes();
        let mut i = 0;
        while i < b.len() {
            let run = b[i..]
                .iter()
                .take_while(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase())
                .count();
            if run == 16 {
                out.push_str("<h>");
                i += 16;
            } else if run == 7 && i > 0 && b[i - 1] == b'\'' && b.get(i + 7) == Some(&b'\'') {
                out.push_str("<i>");
                i += 7;
            } else if run > 0 {
                out.push_str(&s[i..i + run]);
                i += run;
            } else {
                let ch = s[i..].chars().next().unwrap_or(' ');
                out.push(ch);
                i += ch.len_utf8();
            }
        }
        out
    };
    for case in ["ok", "mismatch", "missing", "missing-no-build"] {
        let mut outcomes = Vec::new();
        for side in ["native", "own"] {
            let root = dl.join(case).join(side);
            let ws = root.join("ws");
            self::write(
                &ws.join("lakefile.toml"),
                "name = \"dl\"\ndefaultTargets = [\"Dl\"]\n\n[[lean_lib]]\nname = \"Dl\"\n",
            )?;
            self::write(&ws.join("Dl.lean"), "import Dl.B\ndef a := b + 1\n")?;
            self::write(&ws.join("Dl/B.lean"), "def b := 1\n")?;
            let seed = root.join("seed-cache");
            let seed_s = seed.to_string_lossy().into_owned();
            let mut env: Vec<(&str, &str)> = vec![native_env[0], ("SLEAN_OLEAN", "1")];
            if side == "own" {
                env.push(REFERENCE);
            }
            run_in(&ws, &lake, &["update"], &env)?;
            let mut seed_env = env.clone();
            seed_env.extend([
                ("LAKE_ARTIFACT_CACHE", "true"),
                ("LAKE_CACHE_DIR", seed_s.as_str()),
            ]);
            run_in(&ws, &lake, &["build"], &seed_env)?;
            // The service: every seed artifact at `/a/dl/<hash>.art`.
            let mut routes: Vec<(String, Vec<u8>)> = Vec::new();
            let mut names: Vec<String> = std::fs::read_dir(seed.join("artifacts"))
                .map_err(|e| e.to_string())?
                .flatten()
                .map(|e| e.file_name().to_string_lossy().into_owned())
                .collect();
            names.sort();
            for (k, n) in names.iter().enumerate() {
                let hash = n.split('.').next().unwrap_or("");
                let mut bytes =
                    std::fs::read(seed.join("artifacts").join(n)).map_err(|e| e.to_string())?;
                if case == "mismatch"
                    && n.ends_with(".ilean")
                    && k == names
                        .iter()
                        .position(|x| x.ends_with(".ilean"))
                        .unwrap_or(0)
                {
                    bytes.extend_from_slice(b" ");
                }
                if case.starts_with("missing") && n.ends_with(".c") {
                    continue;
                }
                routes.push((format!("/a/dl/{hash}.art"), bytes));
            }
            let url = mock_files(routes)?;
            let config = root.join("lake-config.toml");
            self::write(
                &config,
                &format!(
                    "[[cache.service]]\nname = \"mock\"\nkind = \"s3\"\nartifactEndpoint = \"{url}/a\"\nrevisionEndpoint = \"{url}/r\"\n"
                ),
            )?;
            // The mappings alone, with the service and scope.
            let cache = root.join("cache");
            for e in std::fs::read_dir(seed.join("outputs/dl"))
                .map_err(|e| e.to_string())?
                .flatten()
            {
                let text = std::fs::read_to_string(e.path()).map_err(|e| e.to_string())?;
                let mut v: serde_json::Value =
                    serde_json::from_str(&text).map_err(|e| e.to_string())?;
                if let Some(o) = v.as_object_mut() {
                    o.insert("service".into(), "mock".into());
                    o.insert("scope".into(), "dl".into());
                }
                self::write(
                    &cache.join("outputs/dl").join(e.file_name()),
                    &v.to_string(),
                )?;
            }
            let _ = std::fs::remove_dir_all(ws.join(".lake/build"));
            let cache_s = cache.to_string_lossy().into_owned();
            let config_s = config.to_string_lossy().into_owned();
            let mut run_env = env.clone();
            run_env.extend([
                ("LAKE_CACHE_DIR", cache_s.as_str()),
                ("LAKE_CONFIG", config_s.as_str()),
            ]);
            if side == "native" {
                run_env.push(("SLEAN_LOG", dl_log_arg.as_str()));
            }
            let _ = std::fs::remove_file(&dl_log);
            let args: &[&str] = if case == "missing-no-build" {
                &["build", "-v", "--no-build"]
            } else {
                &["build", "-v"]
            };
            let o = run_in(&ws, &lake, args, &run_env)?;
            let path = std::fs::read_to_string(&dl_log).unwrap_or_default();
            let mut restored: Vec<String> = Vec::new();
            for f in [
                "lib/lean/Dl.olean",
                "lib/lean/Dl/B.olean",
                "lib/lean/Dl.ilean",
                "ir/Dl.c",
            ] {
                if ws.join(".lake/build").join(f).exists() {
                    restored.push(f.to_string());
                }
            }
            let root_s = root.to_string_lossy().into_owned();
            let host = url.trim_start_matches("http://").to_string();
            // (Each side's own mock service, its port; a build's time.)
            let norm = |s: &str| {
                let s = hex16(&s.replace(&root_s, "<root>").replace(&host, "<service>"));
                s.lines()
                    .map(|l| match (l.rfind(" ("), l.ends_with(')')) {
                        (Some(at), true)
                            if l[at + 2..l.len() - 1]
                                .trim_end_matches("ms")
                                .trim_end_matches('s')
                                .chars()
                                .all(|c| c.is_ascii_digit() || c == '.') =>
                        {
                            format!("{} (<time>)", &l[..at])
                        }
                        _ => l.to_string(),
                    })
                    .collect::<Vec<_>>()
                    .join("\n")
            };
            outcomes.push((
                o.code,
                unordered_jobs(&norm(&o.out)),
                norm(&o.err),
                restored,
                path,
            ));
        }
        let (n, own) = (&outcomes[0], &outcomes[1]);
        if (n.0, &n.1, &n.2, &n.3) != (own.0, &own.1, &own.2, &own.3)
            || !n.4.lines().last().is_some_and(|l| l.starts_with("native:"))
        {
            dl_wrong.push(format!(
                "{case}: {}native exit {} (restored {:?}):\n{}\n{}\nLake's own exit {} ({:?}):\n{}\n{}",
                n.4, n.0, n.3, n.1, n.2, own.0, own.3, own.1, own.2
            ));
        }
    }
    step(
        63,
        "a cache service's artifacts downloaded when a module is restored, as stock Lake (FR47)",
        dl_wrong.is_empty(),
        dl_wrong.join("\n\n"),
    );
    // 64. `--old` natively (spec 031 FR49, `checkHashUpToDate'`): a module whose source changed but
    // whose artifacts are newer than it is up to date (its saved log replayed, its importers up to
    // date by hash), with and without `--no-build` and `-v`; a source newer than its artifacts is
    // rebuilt; without `--old` the edit is rebuilt. Each natively, with stock Lake's output, exit
    // code and modules rebuilt (times aside).
    let od = scratch.join("old-mode");
    let _ = std::fs::remove_dir_all(&od);
    let od_log = od.join("native.log");
    let od_log_arg = format!("lake-native={}", od_log.to_string_lossy());
    let mut od_wrong = Vec::new();
    // (Each step: an edit of `Od/B.lean`, whether the artifacts are then made newer, the command.)
    let od_steps: Vec<(&str, bool, Vec<&str>)> = vec![
        ("def b := 2\n", true, vec!["build", "-v", "--old"]),
        ("def b := 3\n", true, vec!["build", "--old", "--no-build"]),
        ("def b := 4\n", true, vec!["build", "--old"]),
        ("def b := 5\n", false, vec!["build", "-v", "--old"]),
        ("def b := 6\n", true, vec!["build"]),
    ];
    let mut od_outcomes: Vec<Vec<(i32, String, String)>> = Vec::new();
    let mut od_paths: Vec<String> = Vec::new();
    for side in ["native", "own"] {
        let ws = od.join(side);
        self::write(
            &ws.join("lakefile.toml"),
            "name = \"od\"\ndefaultTargets = [\"Od\"]\n\n[[lean_lib]]\nname = \"Od\"\n",
        )?;
        self::write(&ws.join("Od.lean"), "import Od.B\ndef a := b + 1\n")?;
        self::write(&ws.join("Od/B.lean"), "def b := 1\n")?;
        let mut env: Vec<(&str, &str)> = vec![native_env[0]];
        if side == "own" {
            env.push(REFERENCE);
        } else {
            env.push(("SLEAN_LOG", od_log_arg.as_str()));
        }
        run_in(&ws, &lake, &["update"], &env)?;
        run_in(&ws, &lake, &["build"], &env)?;
        let mut outs = Vec::new();
        for (edit, newer, cmd) in &od_steps {
            // A second apart, so that modification times order the edit and the artifacts.
            std::thread::sleep(std::time::Duration::from_millis(1100));
            self::write(&ws.join("Od/B.lean"), edit)?;
            if *newer {
                std::thread::sleep(std::time::Duration::from_millis(1100));
                let now = std::time::SystemTime::now();
                let mut stack = vec![ws.join(".lake/build")];
                while let Some(d) = stack.pop() {
                    for e in std::fs::read_dir(&d).into_iter().flatten().flatten() {
                        let p = e.path();
                        if p.is_dir() {
                            stack.push(p);
                        } else if let Ok(f) = std::fs::File::options().append(true).open(&p) {
                            let _ = f.set_modified(now);
                        } else if let Ok(f) = std::fs::File::open(&p) {
                            let _ = f.set_modified(now);
                        }
                    }
                }
            }
            let _ = std::fs::remove_file(&od_log);
            let o = run_in(&ws, &lake, cmd, &env)?;
            if side == "native" {
                od_paths.push(std::fs::read_to_string(&od_log).unwrap_or_default());
            }
            let ws_s = ws.to_string_lossy().into_owned();
            let strip_time = |s: &str| -> String {
                s.lines()
                    .map(|l| match (l.rfind(" ("), l.ends_with(')')) {
                        (Some(at), true)
                            if l[at + 2..l.len() - 1]
                                .trim_end_matches("ms")
                                .trim_end_matches('s')
                                .chars()
                                .all(|c| c.is_ascii_digit() || c == '.') =>
                        {
                            l[..at].to_string()
                        }
                        _ => l.to_string(),
                    })
                    .filter(|l| !l.starts_with("trace: .> "))
                    .collect::<Vec<_>>()
                    .join("\n")
            };
            outs.push((
                o.code,
                unordered_jobs(&strip_time(&o.out.replace(&ws_s, "<ws>"))),
                strip_time(&o.err.replace(&ws_s, "<ws>")),
            ));
        }
        od_outcomes.push(outs);
    }
    for (k, (_, _, cmd)) in od_steps.iter().enumerate() {
        let (n, own) = (&od_outcomes[0][k], &od_outcomes[1][k]);
        let path = od_paths.get(k).cloned().unwrap_or_default();
        if n != own
            || !path
                .lines()
                .last()
                .is_some_and(|l| l.starts_with("native:"))
        {
            od_wrong.push(format!(
                "step {k} (lake {}): {path}native exit {}:\n{}\n{}\nLake's own exit {}:\n{}\n{}",
                cmd.join(" "),
                n.0,
                n.1,
                n.2,
                own.0,
                own.1,
                own.2
            ));
        }
    }
    step(
        64,
        "--old natively: a module newer than its edited source up to date, as stock Lake (FR49)",
        od_wrong.is_empty(),
        od_wrong.join("\n\n"),
    );
    // 65. `LAKE_OVERRIDE_LEAN` and a bootstrap root (`computeLakeCache`: the system cache, no
    // `LEAN_GITHASH`) in `lake env` (spec 031 FR26, `findInstall?`): Lean's installation
    // is `findLeanInstall?`'s (`LEAN_SYSROOT`, else `LEAN`'s `lean --print-prefix`), Lake's stays
    // the running one's: `LEAN`, `LEAN_SYSROOT`, `LEAN_AR`, `LEAN_CC`, `LEAN_GITHASH` (`lean
    // --githash`), `PATH` (Lake's `bin`, then Lean's) and the shared library path from Lean's, the
    // rest from Lake's; in and out of a workspace. Each natively, with stock Lake's output and
    // exit code, its own installation's directory named as slean's. (The stand-in `lean` is a
    // copy of `echo`: its answers are its arguments.)
    let ov = scratch.join("override-lean");
    let _ = std::fs::remove_dir_all(&ov);
    let ov_sys = ov.join("sysroot");
    std::fs::create_dir_all(ov_sys.join("bin")).map_err(|e| e.to_string())?;
    let echo = ["/bin/echo", "/usr/bin/echo"]
        .into_iter()
        .find(|p| Path::new(p).is_file())
        .ok_or("no echo to stand in for lean")?;
    std::fs::copy(echo, ov_sys.join("bin/lean")).map_err(|e| e.to_string())?;
    let ov_ws = ov.join("ws");
    self::write(&ov_ws.join("lakefile.toml"), "name = \"ov\"\n")?;
    // A bootstrap root (Lean's own): the system cache, no `LEAN_GITHASH` (`computeLakeCache`).
    self::write(
        &ov.join("boot/lakefile.toml"),
        "name = \"boot\"\nbootstrap = true\n",
    )?;
    std::fs::create_dir_all(ov.join("bare")).map_err(|e| e.to_string())?;
    let ov_log = ov.join("native.log");
    let ov_log_arg = format!("lake-native={}", ov_log.to_string_lossy());
    let ov_sys_s = ov_sys.to_string_lossy().into_owned();
    let ov_lean_s = ov_sys.join("bin/lean").to_string_lossy().into_owned();
    let stock_home = reference_lake()?
        .parent()
        .and_then(Path::parent)
        .map(Path::to_path_buf)
        .ok_or("no stock Lake home")?;
    let slean_home = lake
        .parent()
        .and_then(Path::parent)
        .map(Path::to_path_buf)
        .ok_or("no slean Lake home")?;
    let mut ov_wrong = Vec::new();
    for (dir, vars) in [
        (
            "bare",
            vec![
                ("LAKE_OVERRIDE_LEAN", "true"),
                ("LEAN_SYSROOT", ov_sys_s.as_str()),
            ],
        ),
        (
            "ws",
            vec![
                ("LAKE_OVERRIDE_LEAN", "true"),
                ("LEAN_SYSROOT", ov_sys_s.as_str()),
            ],
        ),
        (
            "bare",
            vec![("LAKE_OVERRIDE_LEAN", "1"), ("LEAN", ov_lean_s.as_str())],
        ),
        (
            "ws",
            vec![
                ("LAKE_OVERRIDE_LEAN", "true"),
                ("LEAN_SYSROOT", ov_sys_s.as_str()),
                ("LEAN_GITHASH", "abc"),
            ],
        ),
        ("boot", vec![]),
        ("boot", vec![("LAKE_CACHE_DIR", "")]),
    ] {
        let d = ov.join(dir);
        let _ = std::fs::remove_file(&ov_log);
        let _ = std::fs::remove_file(d.join("lake-manifest.json"));
        // (Only the variables named here: `native_env`'s `LEAN_SYSROOT` would be the override.)
        let mut native_vars = vars.clone();
        native_vars.push(("SLEAN_LOG", ov_log_arg.as_str()));
        let mut c = Command::new(&lake);
        c.arg("env")
            .current_dir(&d)
            .env_remove("LEAN_SYSROOT")
            .env_remove("LEAN");
        c.envs(native_vars.iter().copied());
        let n = c.output().map_err(|e| e.to_string())?;
        let path = std::fs::read_to_string(&ov_log).unwrap_or_default();
        let _ = std::fs::remove_file(d.join("lake-manifest.json"));
        let mut c = Command::new(reference_lake()?);
        c.arg("env")
            .current_dir(&d)
            .env_remove("LEAN_SYSROOT")
            .env_remove("LEAN");
        c.envs(vars.iter().copied());
        let o = c.output().map_err(|e| e.to_string())?;
        let home = |s: &str, from: &Path| {
            let canon = std::fs::canonicalize(from).unwrap_or_else(|_| from.to_path_buf());
            s.replace(&canon.to_string_lossy().into_owned(), "<home>")
                .replace(&from.to_string_lossy().into_owned(), "<home>")
        };
        let (n_out, o_out) = (
            home(&String::from_utf8_lossy(&n.stdout), &slean_home),
            home(&String::from_utf8_lossy(&o.stdout), &stock_home),
        );
        // (Each home's own `ELAN_TOOLCHAIN`-free lines; `LEAN_GITHASH` is Lean's here, the stand-in's.)
        if (n.status.code(), &n_out) != (o.status.code(), &o_out)
            || !path
                .lines()
                .last()
                .is_some_and(|l| l.starts_with("native:"))
        {
            ov_wrong.push(format!(
                "{vars:?} lake env in {dir}: {path}native exit {:?}:\n{n_out}{}\nLake's own exit {:?}:\n{o_out}{}",
                n.status.code(),
                String::from_utf8_lossy(&n.stderr),
                o.status.code(),
                String::from_utf8_lossy(&o.stderr)
            ));
        }
    }
    step(
        65,
        "LAKE_OVERRIDE_LEAN in lake env natively, Lean's installation found as stock Lake finds it (FR26)",
        ov_wrong.is_empty(),
        ov_wrong.join("\n\n"),
    );
    // 49. The root's configuration in `lake update`, `resolve-deps` and `translate-config`
    // natively (spec 031 FR34, FR38, FR39, FR45): both `lakefile.lean` and `lakefile.toml` (Lake's
    // info, the Lean one used), `-f` with and without an extension, a missing one, an unsupported
    // extension, a missing `-d` directory, a decoding error, `-R` on a `lakefile.lean` root, and
    // `resolve-deps` with an argument: each the same output, exit code and manifest as Lake's own;
    // and a TOML syntax error as stock Lake v4.36.0 prints it (slean-lake's own CLI panics there).
    let rc = scratch.join("root-config");
    let _ = std::fs::remove_dir_all(&rc);
    let mut rc_wrong = Vec::new();
    let lean_cfg = "import Lake\nopen Lake DSL\npackage l\n";
    let rc_cases: Vec<(&str, Vec<(&str, &str)>, Vec<&str>)> = vec![
        (
            "both",
            vec![
                ("lakefile.toml", "name = \"t\"\n"),
                ("lakefile.lean", lean_cfg),
            ],
            vec!["update"],
        ),
        (
            "f-other",
            vec![("other.toml", "name = \"t\"\n")],
            vec!["-f", "other.toml", "update"],
        ),
        (
            "f-no-extension",
            vec![("cfg.toml", "name = \"t\"\n")],
            vec!["-f", "cfg", "update"],
        ),
        (
            "f-missing",
            vec![("lakefile.toml", "name = \"t\"\n")],
            vec!["-f", "nofile.toml", "update"],
        ),
        (
            "f-json",
            vec![("x.json", "{}\n")],
            vec!["-f", "x.json", "update"],
        ),
        ("no-dir", vec![], vec!["-d", "nodir", "update"]),
        (
            "decode-error",
            vec![("lakefile.toml", "name = 1\n")],
            vec!["update"],
        ),
        (
            "reconfigure",
            vec![("lakefile.lean", lean_cfg)],
            vec!["-R", "update"],
        ),
        (
            "resolve-extra",
            vec![("lakefile.toml", "name = \"t\"\n")],
            vec!["resolve-deps", "extra"],
        ),
        (
            "translate-no-dir",
            vec![],
            vec!["-d", "nodir", "translate-config", "toml"],
        ),
    ];
    for (case, files, args) in &rc_cases {
        let mut seen = Vec::new();
        for side in ["n", "o"] {
            let d = rc.join(case).join(side);
            self::write(&d.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
            for (f, text) in files {
                self::write(&d.join(f), text)?;
            }
            let mut env = vec![native_env[0]];
            if side == "o" {
                env.push(REFERENCE);
            }
            let r = run_in(&d, &lake, args, &env)?;
            let manifest =
                std::fs::read_to_string(d.join("lake-manifest.json")).unwrap_or_default();
            let dir = d.to_string_lossy().to_string();
            let same = |s: &str| s.replace(&dir, "<ws>");
            seen.push((r.code, same(&r.out), same(&r.err), same(&manifest)));
        }
        if seen[0] != seen[1] {
            rc_wrong.push(format!(
                "{case} (lake {}): natively {:?}\nLake's own {:?}",
                args.join(" "),
                seen[0],
                seen[1]
            ));
        }
    }
    // A TOML syntax error: stock Lake v4.36.0's output, a trailing blank line included.
    let syn = rc.join("syntax-error");
    self::write(&syn.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
    self::write(&syn.join("lakefile.toml"), "name = \"x\n")?;
    let r = run_in(&syn, &lake, &["update"], &[native_env[0]])?;
    let want = "error: lakefile.toml:1:9: error: unexpected '\n'; expected string\n\n";
    if (r.code, r.out.as_str(), r.err.as_str()) != (1, "", want) {
        rc_wrong.push(format!(
            "syntax error (lake update): exit {}, output {:?}{:?}; stock Lake: exit 1, {want:?}",
            r.code, r.out, r.err
        ));
    }
    step(
        49,
        "the root's configuration in update/translate natively, as Lake's own (FR45)",
        rc_wrong.is_empty(),
        rc_wrong.join("\n\n"),
    );
    // 70. `setup-file`'s answers before any load on a `lakefile.lean` workspace, natively (spec
    // 031 FR55): the configuration file itself (its setup: the module `lakefile`, Lake's shared
    // library its plugin), `LAKE_INVALID_CONFIG` (its log and Lake's message, exit 1), no
    // configuration (exit 2, silently); and a file set up with its header from standard input
    // (`-`) and on the command line. Each natively (`SLEAN_LOG`), with Lake's own output and exit
    // code.
    let sfa = scratch.join("setup-answers");
    let _ = std::fs::remove_dir_all(&sfa);
    let mut sfa_wrong = Vec::new();
    let sfa_log = sfa.join("native.log");
    let sfa_log_arg = format!("lake-native={}", sfa_log.to_string_lossy());
    for side in ["n", "o"] {
        let d = sfa.join(side);
        self::write(
            &d.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage w\nlean_lib A\n",
        )?;
        self::write(&d.join("A.lean"), "def a := 1\n")?;
        self::write(&d.join("B.lean"), "import A\ndef b := a\n")?;
        self::write(&d.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
    }
    self::write(&sfa.join("none").join("X.lean"), "def x := 1\n")?;
    let header = "{\"isModule\":false,\"imports\":[{\"module\":\"A\",\"importAll\":false,\"isExported\":true,\"isMeta\":false}]}";
    // (`REFERENCE` among `env`: stock Lake runs it, its toolchain named as slean's, as `run_in`.)
    let run_stdin =
        |dir: &Path, args: &[&str], env: &[(&str, &str)], input: &str| -> Result<Outcome, String> {
            use std::io::Write as _;
            let own = env.contains(&REFERENCE);
            let exe = if own { reference_lake()? } else { lake.clone() };
            let env: Vec<(&str, &str)> =
                env.iter().copied().filter(|&kv| kv != REFERENCE).collect();
            let mut child = Command::new(&exe)
                .args(args)
                .current_dir(dir)
                .env("SLEAN_CDN", "0")
                .env("SLEAN_PROOF_CACHE", "0")
                .env_remove("SLEAN_OLEAN")
                .env_remove("SLEAN_DAEMON")
                .env_remove("SLEAN_OFF")
                .env_remove("LAKE_INVALID_CONFIG")
                .envs(env.iter().copied())
                .stdin(std::process::Stdio::piped())
                .stdout(std::process::Stdio::piped())
                .stderr(std::process::Stdio::piped())
                .spawn()
                .map_err(|e| format!("{}: {e}", exe.display()))?;
            if let Some(mut s) = child.stdin.take() {
                let _ = s.write_all(input.as_bytes());
            }
            let o = child.wait_with_output().map_err(|e| e.to_string())?;
            let mut outcome = Outcome {
                code: o.status.code().unwrap_or(-1),
                out: String::from_utf8_lossy(&o.stdout).into_owned(),
                err: String::from_utf8_lossy(&o.stderr).into_owned(),
            };
            if own {
                let stock = exe.parent().and_then(Path::parent).unwrap_or(&exe);
                outcome.out = as_slean_toolchain(&outcome.out, stock, Path::new(&sysroot));
                outcome.err = as_slean_toolchain(&outcome.err, stock, Path::new(&sysroot));
            } else {
                outcome = olean_named(outcome);
            }
            Ok(outcome)
        };
    let (sn, so) = (sfa.join("n"), sfa.join("o"));
    let invalid_log = "lakefile.lean:1:0: error: bad configuration\n";
    let cases: Vec<(&str, Vec<&str>, Vec<(&str, &str)>, String)> = vec![
        (
            "the configuration file",
            vec!["setup-file", "lakefile.lean"],
            vec![],
            String::new(),
        ),
        (
            "LAKE_INVALID_CONFIG",
            vec!["setup-file", "A.lean"],
            vec![("LAKE_INVALID_CONFIG", invalid_log)],
            String::new(),
        ),
        (
            "a header from stdin",
            vec!["setup-file", "B.lean", "-"],
            vec![],
            format!("{header}\n"),
        ),
        (
            "a header argument",
            vec!["setup-file", "B.lean", header],
            vec![],
            String::new(),
        ),
    ];
    for (label, args, extra, input) in &cases {
        let _ = std::fs::remove_file(&sfa_log);
        let mut env_n = vec![native_env[0], ("SLEAN_LOG", sfa_log_arg.as_str())];
        env_n.extend(extra.iter().copied());
        let mut env_o = vec![native_env[0], REFERENCE];
        env_o.extend(extra.iter().copied());
        let rn = run_stdin(&sn, args, &env_n, input)?;
        let how = std::fs::read_to_string(&sfa_log).unwrap_or_default();
        let ro = run_stdin(&so, args, &env_o, input)?;
        let rn = without_durations(&rn, &sn);
        let ro = without_durations(&ro, &so);
        if rn != ro || !how.contains("native:") {
            sfa_wrong.push(format!(
                "{label}: natively {rn:?} ({}), Lake's own {ro:?}",
                how.trim()
            ));
        }
    }
    let none = run_stdin(
        &sfa.join("none"),
        &["setup-file", "X.lean"],
        &[native_env[0]],
        "",
    )?;
    if (none.code, none.out.as_str(), none.err.as_str()) != (2, "", "") {
        sfa_wrong.push(format!(
            "no configuration: exit {}, output {:?}{:?}; expected exit 2 silently",
            none.code, none.out, none.err
        ));
    }
    step(
        70,
        "setup-file's answers before a load, natively, as Lake's own (FR55)",
        sfa_wrong.is_empty(),
        sfa_wrong.join("\n\n"),
    );
    // 71. An import several packages provide, natively (spec 031 FR56; Lean's tests/pkg/mod_clash,
    // whose two dependencies are both named `dep`): every provider is built, and the import goes
    // through when their disambiguation hashes agree (the same module; a module system one whose
    // exported part is the same); otherwise the importer's job (or `setup-file`'s, with the file
    // named as given or by its `relLeanFile`) fails with Lake's error listing each provider's hash.
    // Each natively (`SLEAN_LOG`), with stock Lake's output and exit code (spec 031 FR46).
    let mc = scratch.join("mod-clash");
    let _ = std::fs::remove_dir_all(&mc);
    let mut mc_wrong = Vec::new();
    let mc_log = mc.join("native.log");
    let mc_log_arg = format!("lake-native={}", mc_log.to_string_lossy());
    for side in ["n", "o"] {
        let d = mc.join(side);
        self::write(
            &d.join("lakefile.toml"),
            "name = \"test\"\n\n[[lean_lib]]\nname = \"Test\"\n\n[[require]]\nname = \"depA\"\npath = \"depA\"\n\n[[require]]\nname = \"depB\"\npath = \"depB\"\n",
        )?;
        self::write(&d.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        for (dep, diff, similar) in [("depA", "foo", "A"), ("depB", "bar", "B")] {
            let p = d.join(dep);
            self::write(
                &p.join("lakefile.toml"),
                "name = \"dep\"\n\n[[lean_lib]]\nname = \"Same\"\n\n[[lean_lib]]\nname = \"Similar\"\n\n[[lean_lib]]\nname = \"Diff\"\n",
            )?;
            self::write(&p.join("Diff.lean"), &format!("def {diff} := \"{dep}\"\n"))?;
            self::write(&p.join("Same.lean"), "def same := 0\n")?;
            self::write(
                &p.join("Similar.lean"),
                &format!("module\n\npublic def similar : String := \"{similar}\"\n"),
            )?;
        }
        self::write(
            &d.join("Test").join("ImportDiff.lean"),
            "import Diff\n\ndef testDiff := foo\n",
        )?;
        self::write(
            &d.join("Test").join("ImportSame.lean"),
            "import Same\n\ndef testSame := same\n",
        )?;
        self::write(
            &d.join("Test").join("ImportSimilar.lean"),
            "module\n\nimport Similar\n\ndef testSimilar := similar\n",
        )?;
    }
    let (mn, mo) = (mc.join("n"), mc.join("o"));
    let abs_n = mn
        .join("Test")
        .join("ImportDiff.lean")
        .to_string_lossy()
        .to_string();
    let abs_o = mo
        .join("Test")
        .join("ImportDiff.lean")
        .to_string_lossy()
        .to_string();
    let mc_cases: Vec<(&str, Vec<String>, Vec<String>)> = {
        let same = |a: &[&str]| {
            let v: Vec<String> = a.iter().map(|s| s.to_string()).collect();
            (v.clone(), v)
        };
        let mut v = Vec::new();
        for (label, args) in [
            ("resolve-deps", vec!["resolve-deps"]),
            ("identical providers", vec!["build", "Test.ImportSame"]),
            ("similar providers", vec!["build", "Test.ImportSimilar"]),
            ("distinct providers", vec!["build", "Test.ImportDiff"]),
            (
                "setup-file, similar",
                vec!["setup-file", "Test/ImportSimilar.lean"],
            ),
            (
                "setup-file, distinct",
                vec!["setup-file", "Test/ImportDiff.lean"],
            ),
        ] {
            let (n, o) = same(&args);
            v.push((label, n, o));
        }
        v.push((
            "setup-file of an absolute path, distinct",
            vec!["setup-file".to_string(), abs_n.clone()],
            vec!["setup-file".to_string(), abs_o.clone()],
        ));
        v
    };
    for (label, args_n, args_o) in &mc_cases {
        let _ = std::fs::remove_file(&mc_log);
        let an: Vec<&str> = args_n.iter().map(String::as_str).collect();
        let ao: Vec<&str> = args_o.iter().map(String::as_str).collect();
        let rn = run_in(
            &mn,
            &lake,
            &an,
            &[native_env[0], ("SLEAN_LOG", mc_log_arg.as_str())],
        )?;
        let how = std::fs::read_to_string(&mc_log).unwrap_or_default();
        let ro = run_in(&mo, &lake, &ao, &[native_env[0], REFERENCE])?;
        // A module system import's parts, which slean's native build keeps in one `.slean` (spec
        // 038 FR2), named alike on both sides.
        let parts = |(code, out, err): (i32, String, String)| {
            let one = |s: String| {
                [
                    ".olean.server\"",
                    ".olean.private\"",
                    ".ir.sig\"",
                    ".ir\"",
                    ".slean\"",
                ]
                .iter()
                .fold(s, |s, p| s.replace(p, ".olean\""))
            };
            (code, one(out), one(err))
        };
        let rn = parts(without_durations(&rn, &mn));
        let ro = parts(without_durations(&ro, &mo));
        if rn != ro || !how.contains("native:") {
            mc_wrong.push(format!(
                "{label}: natively {rn:?} ({}), Lake's own {ro:?}",
                how.trim()
            ));
        }
    }
    step(
        71,
        "an import several packages provide, natively, as Lake's own (FR56)",
        mc_wrong.is_empty(),
        mc_wrong.join("\n\n"),
    );
    // 72. Module archives natively (spec 031 FR57): `+M:ltar` and a bare module's `M:ltar` build
    // the module and pack its `.ltar` (with its hash file; verbosely, the `leantar` command its job
    // logs), a rebuild reuses it (verbosely: run), an up-to-date module whose artifacts are gone is
    // restored from its archive (verbosely: its replay, then the `leantar` command), and under
    // `--no-build` a missing archive fails its job. Each natively (`SLEAN_LOG`), with Lake's own
    // output, exit code and build directory listing.
    let lt = scratch.join("ltar");
    let _ = std::fs::remove_dir_all(&lt);
    let mut lt_wrong = Vec::new();
    let lt_log = lt.join("native.log");
    let lt_log_arg = format!("lake-native={}", lt_log.to_string_lossy());
    for side in ["n", "o"] {
        let d = lt.join(side);
        self::write(
            &d.join("lakefile.toml"),
            "name = \"w\"\n[[lean_lib]]\nname = \"A\"\n",
        )?;
        self::write(&d.join("A").join("B.lean"), "def b := 2\n")?;
        self::write(&d.join("A.lean"), "import A.B\ndef a := b\n")?;
        self::write(&d.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
    }
    let listing = |d: &Path| -> String {
        let mut out = Vec::new();
        for sub in ["lib/lean", "lib/lean/A", "ir", "ir/A"] {
            let mut names: Vec<String> = std::fs::read_dir(d.join(".lake/build").join(sub))
                .map(|rd| {
                    rd.filter_map(|e| e.ok())
                        .map(|e| e.file_name().to_string_lossy().into_owned())
                        .collect()
                })
                .unwrap_or_default();
            // The module files slean's native build keeps as one `.slean` (spec 038 FR2) and stock
            // Lake as `.olean` and IR files are left out.
            names.retain(|n| {
                !(n.contains(".olean")
                    || n.contains(".slean")
                    || n.ends_with(".ir")
                    || n.contains(".ir."))
            });
            names.sort();
            out.push(format!("{sub}: {}", names.join(" ")));
        }
        out.join("\n")
    };
    let (ln, lo) = (lt.join("n"), lt.join("o"));
    let lt_steps: Vec<(&str, Vec<&str>, Vec<&str>)> = vec![
        ("+A:ltar", vec!["build", "+A:ltar"], vec![]),
        (
            "+A:ltar again, verbose",
            vec!["build", "+A:ltar", "-v"],
            vec![],
        ),
        ("A.B:ltar", vec!["build", "A.B:ltar"], vec![]),
        (
            "A restored from its archive",
            vec!["build", "A"],
            vec![
                "lib/lean/A.slean",
                "lib/lean/A.olean",
                "lib/lean/A.ilean",
                "lib/lean/A.ilean.hash",
                "ir/A.c",
                "ir/A.c.hash",
            ],
        ),
        // Verbosely, under `--no-build`: the replay, then the `leantar` command its job logs.
        (
            "A restored from its archive again, verbose, --no-build",
            vec!["build", "+A", "--no-build", "-v"],
            vec![
                "lib/lean/A.slean",
                "lib/lean/A.olean",
                "lib/lean/A.ilean",
                "lib/lean/A.ilean.hash",
                "ir/A.c",
                "ir/A.c.hash",
            ],
        ),
        // Packing again, verbosely: the `leantar` command logged.
        (
            "+A:ltar packed again, verbose",
            vec!["build", "+A:ltar", "-v"],
            vec!["ir/A.ltar", "ir/A.ltar.hash"],
        ),
        (
            "+A:ltar --no-build without the archive",
            vec!["build", "+A:ltar", "--no-build"],
            vec!["ir/A.ltar", "ir/A.ltar.hash"],
        ),
    ];
    for (label, args, removed) in &lt_steps {
        for d in [&ln, &lo] {
            for r in removed {
                let _ = std::fs::remove_file(d.join(".lake/build").join(r));
            }
        }
        let _ = std::fs::remove_file(&lt_log);
        let rn = run_in(
            &ln,
            &lake,
            args,
            &[native_env[0], ("SLEAN_LOG", lt_log_arg.as_str())],
        )?;
        let how = std::fs::read_to_string(&lt_log).unwrap_or_default();
        let ro = run_in(&lo, &lake, args, &[native_env[0], REFERENCE])?;
        // (A module's `.slean`, spec 038 FR2, named as stock Lake names its `.olean`.)
        let rn = Outcome {
            code: rn.code,
            out: rn.out.replace(".slean", ".olean"),
            err: rn.err.replace(".slean", ".olean"),
        };
        let (rn, ro) = (without_durations(&rn, &ln), without_durations(&ro, &lo));
        let (dn, d_o) = (listing(&ln), listing(&lo));
        if rn != ro || dn != d_o || !how.contains("native:") {
            lt_wrong.push(format!(
                "{label}: natively {rn:?}\n{dn}\n({}), Lake's own {ro:?}\n{d_o}",
                how.trim()
            ));
        }
    }
    step(
        72,
        "module archives (.ltar) natively, as Lake's own (FR57)",
        lt_wrong.is_empty(),
        lt_wrong.join("\n\n"),
    );
    // 73. `lake build` and `lake setup-file` with the root's configuration options natively (spec
    // 031 FR58): `-f` naming a TOML file (with and without its extension) or a `lakefile.lean`, a
    // missing one, an unsupported extension, a missing `-d` directory, `-J` (which only `query`
    // reads), `setup-file` of a file and of the configuration itself under `-f`, and `build
    // --update`/`-U` (the manifest updated as the workspace loads, then the build). Each natively
    // (`SLEAN_LOG`), with Lake's own output, exit code and manifest.
    let rf = scratch.join("root-options");
    let _ = std::fs::remove_dir_all(&rf);
    let mut rf_wrong = Vec::new();
    let rf_log = rf.join("native.log");
    let rf_log_arg = format!("lake-native={}", rf_log.to_string_lossy());
    let toml_cfg = "name = \"t\"\ndefaultTargets = [\"A\"]\n[[lean_lib]]\nname = \"A\"\n";
    let lean_cfg = "import Lake\nopen Lake DSL\npackage t\n@[default_target] lean_lib A\n";
    let dep_cfg = "name = \"t\"\ndefaultTargets = [\"A\"]\n[[require]]\nname = \"dep\"\npath = \"dep\"\n[[lean_lib]]\nname = \"A\"\n";
    let rf_cases: Vec<(&str, Vec<(&str, &str)>, Vec<&str>)> = vec![
        (
            "-f a TOML file",
            vec![("other.toml", toml_cfg)],
            vec!["-f", "other.toml", "build"],
        ),
        (
            "-f without an extension",
            vec![("cfg.toml", toml_cfg)],
            vec!["-f", "cfg", "build"],
        ),
        (
            "-f a lakefile.lean",
            vec![("other.lean", lean_cfg)],
            vec!["-f", "other.lean", "build"],
        ),
        (
            "-f a missing file",
            vec![],
            vec!["-f", "nofile.toml", "build"],
        ),
        (
            "-f an unsupported extension",
            vec![("x.json", "{}\n")],
            vec!["-f", "x.json", "build"],
        ),
        (
            "-d a missing directory",
            vec![],
            vec!["-d", "nodir", "build"],
        ),
        ("-J", vec![("lakefile.toml", toml_cfg)], vec!["-J", "build"]),
        (
            "setup-file -f TOML",
            vec![("other.toml", toml_cfg)],
            vec!["-f", "other.toml", "setup-file", "A.lean"],
        ),
        (
            "setup-file -f Lean",
            vec![("other.lean", lean_cfg)],
            vec!["-f", "other.lean", "setup-file", "A.lean"],
        ),
        (
            "setup-file of the -f configuration",
            vec![("other.toml", toml_cfg)],
            vec!["-f", "other.toml", "setup-file", "other.toml"],
        ),
        (
            "build --update",
            vec![("lakefile.toml", dep_cfg)],
            vec!["build", "--update"],
        ),
        (
            "build -U with a target",
            vec![("lakefile.toml", dep_cfg)],
            vec!["build", "-U", "A"],
        ),
        (
            "-f build --update",
            vec![("other.toml", dep_cfg)],
            vec!["-f", "other.toml", "build", "--update"],
        ),
    ];
    for (label, files, args) in &rf_cases {
        let mut seen = Vec::new();
        let mut how = String::new();
        for side in ["n", "o"] {
            let d = rf.join(label.replace(' ', "-")).join(side);
            self::write(&d.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
            self::write(&d.join("A.lean"), "import Dep\ndef a := d\n")?;
            self::write(
                &d.join("dep").join("lakefile.toml"),
                "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\n",
            )?;
            self::write(&d.join("dep").join("Dep.lean"), "def d := 1\n")?;
            if !files.iter().any(|(_, c)| c.contains("require")) {
                self::write(&d.join("A.lean"), "def a := 1\n")?;
            }
            for (f, text) in files {
                self::write(&d.join(f), text)?;
            }
            let _ = std::fs::remove_file(&rf_log);
            let env: Vec<(&str, &str)> = if side == "n" {
                vec![native_env[0], ("SLEAN_LOG", rf_log_arg.as_str())]
            } else {
                vec![native_env[0], REFERENCE]
            };
            let r = run_in(&d, &lake, args, &env)?;
            let r = if side == "n" { olean_named(r) } else { r };
            if side == "n" {
                how = std::fs::read_to_string(&rf_log).unwrap_or_default();
            }
            let manifest =
                std::fs::read_to_string(d.join("lake-manifest.json")).unwrap_or_default();
            let (code, out, err) = without_durations(&r, &d);
            seen.push((
                code,
                out,
                err,
                manifest.replace(&*d.to_string_lossy(), "<ws>"),
            ));
        }
        if seen[0] != seen[1] || !how.contains("native:") {
            rf_wrong.push(format!(
                "{label} (lake {}): natively {:?} ({}), Lake's own {:?}",
                args.join(" "),
                seen[0],
                how.trim(),
                seen[1]
            ));
        }
    }
    step(
        73,
        "build and setup-file with -f, -J and --update natively, as Lake's own (FR58)",
        rf_wrong.is_empty(),
        rf_wrong.join("\n\n"),
    );
    // 74. Workspace loading as Lake's (spec 031 FR59, from a survey of Lean's Lake test suite):
    // manifests of versions 0.4 (refused: `resolve-deps` and `update foo` fail, a bare `update`
    // warns and rebuilds it), 0.5 (its packages directory renamed) and 0.6 (read as `ofV6`
    // converts them); a root whose name needs escaping (`«hello-world»` in the manifest); an
    // import no package provides in `setup-file` (ignored); a copied path dependency, built in its
    // copy. Each natively (`SLEAN_LOG`), with stock Lake's output, exit code and manifest. And a
    // library `needs` naming an executable the build also asks for, through Lake's loader: one
    // `a:exe` job.
    let wl = scratch.join("workspace-loading");
    let _ = std::fs::remove_dir_all(&wl);
    let mut wl_wrong = Vec::new();
    let wl_log = wl.join("native.log");
    let wl_log_arg = format!("lake-native={}", wl_log.to_string_lossy());
    let foo_req =
        "name = \"w\"\n[[require]]\nname = \"foo\"\npath = \"foo\"\n[[lean_lib]]\nname = \"A\"\n";
    let v4 = "{\"version\": 4,\n \"packagesDir\": \"lake-packages\",\n \"packages\":\n [{\"path\": {\"opts\": {}, \"name\": \"foo\", \"inherited\": false, \"dir\": \"./foo\"}}]}\n";
    let v5 = "{\"version\": 5,\n \"packagesDir\": \"lake-packages\",\n \"packages\":\n [{\"path\": {\"opts\": {}, \"name\": \"foo\", \"inherited\": false, \"dir\": \"./foo\"}}]}\n";
    let v6 = "{\"version\": 6,\n \"packagesDir\": \".lake/packages\",\n \"packages\":\n [{\"path\": {\"opts\": {}, \"name\": \"foo\", \"inherited\": false, \"dir\": \"./foo\"}}],\n \"name\": \"w\"}\n";
    let copy_req = "name = \"w\"\n[[require]]\nname = \"foo\"\npath = \"foo\"\ncopy = true\n[[lean_lib]]\nname = \"A\"\n";
    let wl_cases: Vec<(&str, Vec<(&str, &str)>, Vec<Vec<&str>>)> = vec![
        (
            "a version 0.4 manifest",
            vec![("lakefile.toml", foo_req), ("lake-manifest.json", v4)],
            vec![vec!["resolve-deps"], vec!["update", "foo"], vec!["update"]],
        ),
        (
            "a version 0.5 manifest",
            vec![("lakefile.toml", foo_req), ("lake-manifest.json", v5)],
            vec![vec!["resolve-deps"], vec!["update"]],
        ),
        (
            "a version 0.6 manifest",
            vec![("lakefile.toml", foo_req), ("lake-manifest.json", v6)],
            vec![vec!["resolve-deps"], vec!["update"]],
        ),
        (
            "a name that needs escaping",
            vec![(
                "lakefile.toml",
                "name = \"hello-world\"\n[[lean_lib]]\nname = \"A\"\n",
            )],
            vec![vec!["build", "A"]],
        ),
        (
            "an import no package provides",
            vec![
                (
                    "lakefile.toml",
                    "name = \"w\"\n[[lean_lib]]\nname = \"A\"\n",
                ),
                ("ImportFoo.lean", "import Bogus\nimport A\n"),
            ],
            vec![vec!["setup-file", "ImportFoo.lean"]],
        ),
        (
            "a copied path dependency",
            vec![
                ("lakefile.toml", copy_req),
                ("A.lean", "import Foo\ndef a := 1\n"),
            ],
            vec![vec!["update"], vec!["build", "A"]],
        ),
    ];
    for (label, files, runs) in &wl_cases {
        let mut seen = Vec::new();
        let mut how = String::new();
        for side in ["n", "o"] {
            let d = wl.join(label.replace(' ', "-")).join(side);
            self::write(&d.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
            self::write(&d.join("A.lean"), "def a := 1\n")?;
            self::write(
                &d.join("foo").join("lakefile.toml"),
                "name = \"foo\"\n[[lean_lib]]\nname = \"Foo\"\n",
            )?;
            self::write(&d.join("foo").join("Foo.lean"), "def foo := 1\n")?;
            for (f, text) in files {
                self::write(&d.join(f), text)?;
            }
            let mut outs = Vec::new();
            for args in runs {
                let _ = std::fs::remove_file(&wl_log);
                let env: Vec<(&str, &str)> = if side == "n" {
                    vec![native_env[0], ("SLEAN_LOG", wl_log_arg.as_str())]
                } else {
                    vec![native_env[0], REFERENCE]
                };
                let r = run_in(&d, &lake, args, &env)?;
                let r = if side == "n" { olean_named(r) } else { r };
                if side == "n" {
                    how.push_str(&std::fs::read_to_string(&wl_log).unwrap_or_default());
                }
                outs.push(without_durations(&r, &d));
            }
            let manifest = std::fs::read_to_string(d.join("lake-manifest.json"))
                .unwrap_or_default()
                .replace(&*d.to_string_lossy(), "<ws>");
            // Where the copied dependency was built: its copy, never its source.
            let built = [".lake/packages/foo/.lake", "foo/.lake"].map(|p| d.join(p).is_dir());
            seen.push((outs, manifest, built));
        }
        let natively = how.lines().filter(|l| l.starts_with("native:")).count();
        if seen[0] != seen[1] || natively != runs.len() {
            wl_wrong.push(format!(
                "{label}: natively {:?} ({}), stock Lake {:?}",
                seen[0],
                how.trim(),
                seen[1]
            ));
        }
    }
    // Lean's tests/lake/tests/15435: `needs = ["a:exe"]` and the target `a`, through the loader.
    let nd = wl.join("needs-exe");
    self::write(&nd.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
    self::write(
        &nd.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\npackage test\nlean_exe a where\n  root := `A\nlean_lib NeedsElided where\n  needs := #[`@/a:exe]\n",
    )?;
    self::write(&nd.join("A.lean"), "def main : IO Unit := pure ()\n")?;
    self::write(&nd.join("NeedsElided.lean"), "def x := 1\n")?;
    let r = run_in(
        &nd,
        &lake,
        &["-f", "lakefile.lean", "build", "a", "NeedsElided", "-v"],
        &[native_env[0]],
    )?;
    let exe_jobs = r
        .out
        .lines()
        .filter(|l| l.contains("] ") && (l.ends_with(" a:exe") || l.contains(" a:exe (")))
        .count();
    if r.code != 0 || exe_jobs != 1 {
        wl_wrong.push(format!(
            "needs an executable the build asks for: exit {}, {exe_jobs} a:exe jobs:\n{}{}",
            r.code, r.out, r.err
        ));
    }
    step(
        74,
        "workspace loading as Lake's: old manifests, escaped names, copied dependencies (FR59)",
        wl_wrong.is_empty(),
        wl_wrong.join("\n\n"),
    );
    // 75. A module whose source is missing, natively (spec 031 FR80; Lean's
    // tests/lake/tests/badImport): its job fails with Lake's error reading it, each importer whose
    // import's transitive imports cannot be computed fails with `bad import`, an executable whose
    // root does with `bad imports (see the 'X' job for details)`, `setup-file` of an importer with
    // `bad import`, and a library target with the job computation's `some modules have bad imports
    // or could not be read`. Each natively (`SLEAN_LOG`), with stock Lake's output and exit code.
    let bi = scratch.join("bad-imports");
    let _ = std::fs::remove_dir_all(&bi);
    let mut bi_wrong = Vec::new();
    let bi_log = bi.join("native.log");
    let bi_log_arg = format!("lake-native={}", bi_log.to_string_lossy());
    for side in ["n", "o"] {
        let d = bi.join(side);
        self::write(
            &d.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\n\npackage test\n\nlean_lib Lib where\n  globs := #[`Lib.+]\n\nlean_exe X\nlean_exe X1\n",
        )?;
        self::write(&d.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        self::write(&d.join("Lib").join("B.lean"), "import Lib.Bogus\n")?;
        self::write(&d.join("Lib").join("B1.lean"), "import Lib.B\n")?;
        self::write(&d.join("X.lean"), "import Lib.Bogus\n")?;
        self::write(&d.join("X1.lean"), "import Lib.B\n")?;
        let t = d.join("toml");
        self::write(
            &t.join("lakefile.toml"),
            "name = \"w\"\n[[lean_lib]]\nname = \"Lib\"\nglobs = [\"Lib.+\"]\n[[lean_lib]]\nname = \"Challenge\"\nglobs = [\"Challenge.+\"]\n",
        )?;
        self::write(&t.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        self::write(&t.join("Lib").join("B.lean"), "import Lib.Bogus\n")?;
        // (Lean's tests/lake/tests/challenge-numeric-namespace: a name that needs escaping.)
        self::write(
            &t.join("Challenge").join("12.34").join("5.lean"),
            "theorem foo : 1 + 1 = 2 := rfl\n",
        )?;
    }
    let bi_cases: Vec<(&str, &str, Vec<&str>)> = vec![
        ("an importer", "", vec!["build", "+Lib.B"]),
        ("an importer's importer", "", vec!["build", "+Lib.B1"]),
        ("an importer, verbose", "", vec!["build", "+Lib.B", "-v"]),
        ("an executable", "", vec!["build", "X"]),
        (
            "an executable importing an importer",
            "",
            vec!["build", "X1"],
        ),
        (
            "setup-file of an importer",
            "",
            vec!["setup-file", "./Lib/B.lean"],
        ),
        ("the missing module itself", "", vec!["build", "+Lib.Bogus"]),
        ("a library target", "toml", vec!["build", "Lib"]),
        (
            "a module whose name needs escaping",
            "toml",
            vec!["build", "+Challenge.«12.34».«5»"],
        ),
    ];
    for (label, sub, args) in &bi_cases {
        let _ = std::fs::remove_file(&bi_log);
        let (dn, d_o) = (bi.join("n").join(sub), bi.join("o").join(sub));
        let mut env = vec![native_env[0], ("SLEAN_LOG", bi_log_arg.as_str())];
        // (A module whose name has a component with a dot is not held in a `.slean` yet, Lake's own
        // build included: `.olean` files, for the name's resolution alone.)
        if label.contains("escaping") {
            env.push(("SLEAN_OLEAN", "1"));
        }
        let rn = run_in(&dn, &lake, args, &env)?;
        let how = std::fs::read_to_string(&bi_log).unwrap_or_default();
        let ro = run_in(&d_o, &lake, args, &[native_env[0], REFERENCE])?;
        let (rn, ro) = (without_durations(&rn, &dn), without_durations(&ro, &d_o));
        if rn != ro || !how.contains("native:") {
            bi_wrong.push(format!(
                "{label} (lake {}): natively {rn:?} ({}), stock Lake {ro:?}",
                args.join(" "),
                how.trim()
            ));
        }
    }
    // A facet the native build does not know is not read as a module whose source is missing
    // (Lean's tests/lake/tests/targets): Lake's error, whoever runs it.
    {
        let args = ["build", "+Lib.B1:print_src"];
        let rn = run_in(&bi.join("n"), &lake, &args, &[native_env[0]])?;
        let ro = run_in(&bi.join("o"), &lake, &args, &[native_env[0], REFERENCE])?;
        let (rn, ro) = (
            without_durations(&rn, &bi.join("n")),
            without_durations(&ro, &bi.join("o")),
        );
        if rn != ro {
            bi_wrong.push(format!(
                "an unknown module facet (lake build +Lib.B1:print_src): slean {rn:?}, stock Lake {ro:?}"
            ));
        }
    }
    step(
        75,
        "a module whose source is missing, natively, as stock Lake (FR80)",
        bi_wrong.is_empty(),
        bi_wrong.join("\n\n"),
    );
    // 76. Built-in facet targets natively (spec 031 FR81): a module's object file with exports
    // (`+M:o`, verbosely, `+M:c.o.export`) and without (`+M:o.noexport`, verbosely,
    // `+M:c.o.noexport`), a library's `static` facet, an executable's `exe`, a module given by its
    // source's path (with a facet too), and an object file under `--no-build`. Each natively
    // (`SLEAN_LOG`), with stock Lake's output and exit code, and the same object files and
    // archives.
    let ft = scratch.join("facet-targets");
    let _ = std::fs::remove_dir_all(&ft);
    let mut ft_wrong = Vec::new();
    let ft_log = ft.join("native.log");
    let ft_log_arg = format!("lake-native={}", ft_log.to_string_lossy());
    for side in ["n", "o"] {
        let d = ft.join(side);
        self::write(
            &d.join("lakefile.toml"),
            "name = \"w\"\n[[lean_lib]]\nname = \"Test\"\n[[lean_exe]]\nname = \"test\"\nroot = \"Main\"\n",
        )?;
        self::write(&d.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        self::write(&d.join("Test").join("A.lean"), "def a := 1\n")?;
        self::write(&d.join("Test.lean"), "import Test.A\ndef t := a\n")?;
        self::write(
            &d.join("Main.lean"),
            "import Test\ndef main : IO Unit := IO.println s!\"{t}\"\n",
        )?;
    }
    let objects = |d: &Path| -> Vec<String> {
        let mut out = Vec::new();
        let mut stack = vec![d.join(".lake").join("build")];
        while let Some(p) = stack.pop() {
            for e in std::fs::read_dir(&p).into_iter().flatten().flatten() {
                let path = e.path();
                let name = path.to_string_lossy().to_string();
                if path.is_dir() {
                    stack.push(path);
                } else if name.ends_with(".o.export")
                    || name.ends_with(".o.noexport")
                    || name.ends_with(".a")
                {
                    out.push(name.replace(&*d.to_string_lossy(), "<ws>"));
                }
            }
        }
        out.sort();
        out
    };
    let (fnat, fref) = (ft.join("n"), ft.join("o"));
    let ft_cases: Vec<Vec<&str>> = vec![
        vec!["build", "+Test.A:o"],
        vec!["build", "+Test.A:o", "-v"],
        vec!["build", "+Test:c.o.export"],
        vec!["build", "+Test.A:o.noexport", "-v"],
        vec!["build", "+Test:c.o.noexport"],
        vec!["build", "Test:static"],
        vec!["build", "test:exe"],
        vec!["build", "Test/A.lean"],
        vec!["build", "Test/A.lean:c.o.noexport"],
        vec!["build", "+Test:o.export", "--no-build"],
    ];
    for args in &ft_cases {
        let _ = std::fs::remove_file(&ft_log);
        let rn = run_in(
            &fnat,
            &lake,
            args,
            &[native_env[0], ("SLEAN_LOG", ft_log_arg.as_str())],
        )?;
        let how = std::fs::read_to_string(&ft_log).unwrap_or_default();
        let ro = run_in(&fref, &lake, args, &[native_env[0], REFERENCE])?;
        // (A module's `.slean`, spec 038 FR2, named as stock Lake names its `.olean`.)
        let rn = Outcome {
            code: rn.code,
            out: rn.out.replace(".slean", ".olean"),
            err: rn.err.replace(".slean", ".olean"),
        };
        let (rn, ro) = (without_durations(&rn, &fnat), without_durations(&ro, &fref));
        let (on, oo) = (objects(&fnat), objects(&fref));
        if rn != ro || on != oo || !how.contains("native:") {
            ft_wrong.push(format!(
                "lake {}: natively {rn:?} {on:?} ({}), stock Lake {ro:?} {oo:?}",
                args.join(" "),
                how.trim()
            ));
        }
    }
    step(
        76,
        "built-in facet targets natively, as stock Lake (FR81)",
        ft_wrong.is_empty(),
        ft_wrong.join("\n\n"),
    );
    // 77. `setup-file` verbosely, natively (spec 031 FR82): every job, and the setup job with its
    // `file identified as module` for a workspace module (none for a file outside it), building and
    // then replaying the imports, the option before or after the command. Each natively
    // (`SLEAN_LOG`), with stock Lake's output and exit code.
    let sv = scratch.join("setup-verbose");
    let _ = std::fs::remove_dir_all(&sv);
    let mut sv_wrong = Vec::new();
    let sv_log = sv.join("native.log");
    let sv_log_arg = format!("lake-native={}", sv_log.to_string_lossy());
    for side in ["n", "o"] {
        let d = sv.join(side);
        self::write(
            &d.join("lakefile.toml"),
            "name = \"w\"\n[[lean_lib]]\nname = \"Lib\"\n",
        )?;
        self::write(&d.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        self::write(&d.join("Lib").join("A.lean"), "def a := 1\n")?;
        self::write(&d.join("Lib.lean"), "import Lib.A\ndef b := a\n")?;
        self::write(&d.join("Ext.lean"), "import Lib\n")?;
    }
    let (svn, svo) = (sv.join("n"), sv.join("o"));
    for args in [
        vec!["-v", "setup-file", "Lib.lean"],
        vec!["-v", "setup-file", "Ext.lean"],
        vec!["setup-file", "Ext.lean", "-v"],
    ] {
        let _ = std::fs::remove_file(&sv_log);
        let rn = run_in(
            &svn,
            &lake,
            &args,
            &[native_env[0], ("SLEAN_LOG", sv_log_arg.as_str())],
        )?;
        let how = std::fs::read_to_string(&sv_log).unwrap_or_default();
        let ro = run_in(&svo, &lake, &args, &[native_env[0], REFERENCE])?;
        // (A module's `.slean`, spec 038 FR2, named as stock Lake names its `.olean`.)
        let rn = Outcome {
            code: rn.code,
            out: rn.out.replace(".slean", ".olean"),
            err: rn.err.replace(".slean", ".olean"),
        };
        let (rn, ro) = (without_durations(&rn, &svn), without_durations(&ro, &svo));
        if rn != ro || !how.contains("native:") {
            sv_wrong.push(format!(
                "lake {}: natively {rn:?} ({}), stock Lake {ro:?}",
                args.join(" "),
                how.trim()
            ));
        }
    }
    // A module whose library loads its imports' shared libraries (`precompileImports`) while
    // `SLEAN_TUNE=precompile=clang` keeps Lake's precompilation: its setup's `plugins` are Lake's,
    // so the command goes to Lake (Lean's tests/lake/tests/precompileLink).
    {
        let d = sv.join("precompile-imports");
        self::write(
            &d.join("lakefile.toml"),
            "name = \"w\"\n[[lean_lib]]\nname = \"LibImports\"\nprecompileImports = true\n[[lean_lib]]\nname = \"LibImportsDep\"\n",
        )?;
        self::write(&d.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        self::write(&d.join("LibImportsDep.lean"), "def greeting := \"hi\"\n")?;
        self::write(&d.join("LibImports.lean"), "import LibImportsDep\n")?;
        let _ = std::fs::remove_file(&sv_log);
        let r = run_in(
            &d,
            &lake,
            &["-v", "setup-file", "LibImports.lean"],
            &[
                native_env[0],
                ("SLEAN_LOG", sv_log_arg.as_str()),
                ("SLEAN_TUNE", "precompile=clang"),
            ],
        )?;
        let how = std::fs::read_to_string(&sv_log).unwrap_or_default();
        if how.contains("native:") || !how.contains("delegated") {
            sv_wrong.push(format!(
                "setup-file of a precompileImports module under precompile=clang ran natively: {} ({}{})",
                how.trim(),
                r.out,
                r.err
            ));
        }
    }
    step(
        77,
        "setup-file verbosely, natively, as stock Lake (FR82)",
        sv_wrong.is_empty(),
        sv_wrong.join("\n\n"),
    );
    // 78. Postponed code generation natively (spec 031 FR83; Lean's tests/lake/tests/moduleCodegen):
    // under `compiler.postponeCompile`, `lean` runs without `-c` and each module's `irArts` job runs
    // `leanir` on its `.irsetup.json`, replayed from its `.ir.trace` while up to date and rebuilt
    // when its `.ir` is gone; a module's `c` facet; an executable linking the IR's C; setup-file;
    // `--no-build`. With `.olean` files (`SLEAN_OLEAN=1`, as the oracle runs Lean's test): stock
    // Lake's output, exit code, `.ir.trace` and files; in native mode, the IR is `leanir`'s files
    // beside the `.slean`. Each natively (`SLEAN_LOG`).
    let pp = scratch.join("postponed-native");
    let _ = std::fs::remove_dir_all(&pp);
    let mut pp_wrong = Vec::new();
    let pp_log = pp.join("native.log");
    let pp_log_arg = format!("lake-native={}", pp_log.to_string_lossy());
    for side in ["n", "o", "native"] {
        let d = pp.join(side);
        self::write(
            &d.join("lakefile.toml"),
            "name = \"w\"\n[leanOptions]\nexperimental.module = true\ncompiler.postponeCompile = true\n[[lean_lib]]\nname = \"A\"\n[[lean_exe]]\nname = \"e\"\nroot = \"Main\"\n",
        )?;
        self::write(&d.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        self::write(
            &d.join("A").join("B.lean"),
            "module\npublic def b : Nat := 2\n",
        )?;
        self::write(
            &d.join("A.lean"),
            "module\npublic import A.B\npublic def a : Nat := b + 1\n",
        )?;
        self::write(
            &d.join("Main.lean"),
            "module\nimport A\npublic def main : IO Unit := IO.println (toString a)\n",
        )?;
        self::write(&d.join("Ext.lean"), "module\npublic import A\n")?;
    }
    let (ppn, ppo, ppd) = (pp.join("n"), pp.join("o"), pp.join("native"));
    let ir_files = |d: &Path| -> Vec<String> {
        let mut out = Vec::new();
        let mut stack = vec![d.join(".lake").join("build")];
        while let Some(p) = stack.pop() {
            for e in std::fs::read_dir(&p).into_iter().flatten().flatten() {
                let path = e.path();
                let name = path.to_string_lossy().to_string();
                if path.is_dir() {
                    stack.push(path);
                } else if [".ir", ".ir.sig", ".c", ".irsetup.json", ".ir.trace"]
                    .iter()
                    .any(|x| name.ends_with(x))
                {
                    out.push(name.replace(&*d.to_string_lossy(), "<ws>"));
                }
            }
        }
        out.sort();
        out
    };
    let pp_steps: Vec<Vec<&str>> = vec![
        vec!["build", "A"],
        vec!["build", "A", "-v"],
        vec!["rm", ".lake/build/lib/lean/A.ir"],
        vec!["build", "A", "-v"],
        vec!["build", "A.B:c", "-v"],
        vec!["build", "e"],
        vec!["setup-file", "Ext.lean"],
        vec!["build", "A", "--no-build"],
    ];
    for args in &pp_steps {
        if args[0] == "rm" {
            for d in [&ppn, &ppo, &ppd] {
                let _ = std::fs::remove_file(d.join(args[1]));
            }
            continue;
        }
        let _ = std::fs::remove_file(&pp_log);
        let rn = run_in(
            &ppn,
            &lake,
            args,
            &[
                native_env[0],
                ("SLEAN_LOG", pp_log_arg.as_str()),
                ("SLEAN_OLEAN", "1"),
            ],
        )?;
        let how = std::fs::read_to_string(&pp_log).unwrap_or_default();
        let ro = run_in(&ppo, &lake, args, &[native_env[0], REFERENCE])?;
        let (rn, ro) = (without_durations(&rn, &ppn), without_durations(&ro, &ppo));
        let trace = |d: &Path| {
            std::fs::read_to_string(d.join(".lake/build/lib/lean/A.ir.trace"))
                .unwrap_or_default()
                .replace(&*d.to_string_lossy(), "<ws>")
        };
        // (Stock Lake's trace logs its own `leanir`.)
        let stock_root = reference_lake()?
            .parent()
            .and_then(Path::parent)
            .map(Path::to_path_buf)
            .unwrap_or_default();
        let (tn, to) = (
            trace(&ppn),
            as_slean_toolchain(&trace(&ppo), &stock_root, Path::new(native_env[0].1)),
        );
        let (fnat, fref) = (ir_files(&ppn), ir_files(&ppo));
        if rn != ro || tn != to || fnat != fref || !how.contains("native:") {
            pp_wrong.push(format!(
                "lake {}: natively {rn:?} {fnat:?} ({}), stock Lake {ro:?} {fref:?}{}",
                args.join(" "),
                how.trim(),
                if tn != to {
                    format!("\nA.ir.trace natively:\n{tn}\nstock:\n{to}")
                } else {
                    String::new()
                }
            ));
        }
        // Native mode: the same output with `.slean` files (the setup's import paths name the
        // `.slean` in place of its `.olean` parts, spec 038 FR2, and `leanir`'s IR files).
        if args[0] != "setup-file" {
            let rd = run_in(&ppd, &lake, args, &[native_env[0]])?;
            let rd = Outcome {
                code: rd.code,
                out: rd.out.replace(".slean", ".olean"),
                err: rd.err.replace(".slean", ".olean"),
            };
            // (Both name their workspace `<ws>`.)
            let rd = without_durations(&rd, &ppd);
            if rd != ro {
                pp_wrong.push(format!(
                    "lake {} in native mode: {rd:?}, stock Lake {ro:?}",
                    args.join(" ")
                ));
            }
        }
    }
    let lib = ppd.join(".lake/build/lib/lean");
    if !(lib.join("A.slean").is_file()
        && !lib.join("A.olean").exists()
        && lib.join("A.ir.sig").is_file()
        && lib.join("A.ir").is_file())
    {
        pp_wrong.push(format!(
            "native mode: no A.slean with leanir's A.ir.sig and A.ir beside it: {:?}",
            ir_files(&ppd)
        ));
    }
    step(
        78,
        "postponed code generation natively, as stock Lake (FR83)",
        pp_wrong.is_empty(),
        pp_wrong.join("\n\n"),
    );
    if failures.is_empty() {
        Ok(())
    } else {
        Err(format!("lake-slean-check:\n{}", failures.join("\n\n")))
    }
}

/// `git <args>` in `dir`.
fn git(dir: &Path, args: &[&str]) -> Result<(), String> {
    let s = Command::new("git")
        .args(args)
        .current_dir(dir)
        .status()
        .map_err(|e| format!("git: {e}"))?;
    if s.success() {
        Ok(())
    } else {
        Err(format!("git {}: {s}", args.join(" ")))
    }
}

/// `System.Platform.target` of this machine's Lean, as a release archive's name has it.
fn lean_target() -> &'static str {
    match (std::env::consts::ARCH, std::env::consts::OS) {
        ("aarch64", "macos") => "arm64-apple-darwin",
        ("x86_64", "macos") => "x86_64-apple-darwin",
        ("aarch64", "linux") => "aarch64-unknown-linux-gnu",
        ("x86_64", "windows") => "x86_64-w64-windows-gnu",
        _ => "x86_64-unknown-linux-gnu",
    }
}

/// Every file under `dir` and its bytes, by path relative to `dir` (empty when `dir` is missing).
fn tree_bytes(dir: &Path) -> std::collections::BTreeMap<String, Vec<u8>> {
    let mut out = std::collections::BTreeMap::new();
    let mut todo = vec![dir.to_path_buf()];
    while let Some(d) = todo.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else {
            continue;
        };
        for e in rd.flatten() {
            let p = e.path();
            if p.is_dir() {
                todo.push(p);
            } else if let Ok(bytes) = std::fs::read(&p) {
                let rel = p.strip_prefix(dir).unwrap_or(&p).display().to_string();
                out.insert(rel, bytes);
            }
        }
    }
    out
}

/// `lake build` in `ws` and the most threads its process had while it ran (from `/proc`).
fn max_threads(ws: &Path, lake: &Path, env: &[(&str, &str)]) -> Result<(i32, usize), String> {
    let mut child = Command::new(lake)
        .arg("build")
        .current_dir(ws)
        .env("SLEAN_CDN", "0")
        .env("SLEAN_PROOF_CACHE", "0")
        .env_remove("SLEAN_DAEMON")
        .envs(env.iter().copied())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .spawn()
        .map_err(|e| format!("{}: {e}", lake.display()))?;
    let status = format!("/proc/{}/status", child.id());
    let mut most = 0;
    let code = loop {
        if let Ok(s) = std::fs::read_to_string(&status) {
            let n = s
                .lines()
                .find_map(|l| l.strip_prefix("Threads:"))
                .and_then(|v| v.trim().parse::<usize>().ok())
                .unwrap_or(0);
            most = most.max(n);
        }
        if let Some(s) = child.try_wait().map_err(|e| e.to_string())? {
            break s.code().unwrap_or(-1);
        }
        std::thread::sleep(std::time::Duration::from_millis(2));
    };
    Ok((code, most))
}

/// The processes whose parent is `pid` and whose command is `lean`, from `/proc`.
#[cfg(not(unix))]
fn stop_check(_ws: &Path, _lake: &Path, _env: &[(&str, &str)]) -> Result<(bool, String), String> {
    Ok((true, "skipped on non-Unix".into()))
}

#[cfg(unix)]
fn lean_children(pid: u32) -> Vec<u32> {
    let Ok(entries) = std::fs::read_dir("/proc") else {
        return Vec::new();
    };
    entries
        .filter_map(|e| e.ok()?.file_name().to_str()?.parse::<u32>().ok())
        .filter(|p| {
            let Ok(stat) = std::fs::read_to_string(format!("/proc/{p}/stat")) else {
                return false;
            };
            // `pid (comm) state ppid ...`: the command can hold spaces and parentheses.
            let Some((head, rest)) = stat.rsplit_once(')') else {
                return false;
            };
            let comm = head.split_once('(').map(|(_, c)| c).unwrap_or("");
            let ppid = rest
                .split_whitespace()
                .nth(1)
                .and_then(|s| s.parse::<u32>().ok());
            comm == "lean" && ppid == Some(pid)
        })
        .collect()
}

/// Whether process `pid` still runs (a zombie does not).
#[cfg(unix)]
fn running(pid: u32) -> bool {
    std::fs::read_to_string(format!("/proc/{pid}/stat"))
        .ok()
        .and_then(|s| s.rsplit_once(')').map(|(_, r)| r.trim_start().to_string()))
        .is_some_and(|r| !r.starts_with('Z') && !r.starts_with('X'))
}

/// Step 14: `lake build` of a module whose elaboration sleeps, SIGTERM to `lake` once its `lean`
/// runs; whether lake exited with 143 within seconds, its `lean` stopped and no temporary file
/// stayed in the build directory, with what was seen.
#[cfg(unix)]
fn stop_check(ws: &Path, lake: &Path, env: &[(&str, &str)]) -> Result<(bool, String), String> {
    use nix::sys::signal::{Signal, kill};
    use nix::unistd::Pid;
    use std::time::{Duration, Instant};
    let mut child = Command::new(lake)
        .arg("build")
        .current_dir(ws)
        .env("SLEAN_CDN", "0")
        .env("SLEAN_PROOF_CACHE", "0")
        .env_remove("SLEAN_OLEAN")
        .env_remove("SLEAN_DAEMON")
        .env_remove("SLEAN_OFF")
        .envs(env.iter().copied())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .spawn()
        .map_err(|e| format!("{}: {e}", lake.display()))?;
    let lake_pid = child.id();
    let start = Instant::now();
    let lean = loop {
        if let Some(&p) = lean_children(lake_pid).first() {
            break Some(p);
        }
        if start.elapsed() > Duration::from_secs(180) || child.try_wait().ok().flatten().is_some() {
            break None;
        }
        std::thread::sleep(Duration::from_millis(50));
    };
    let Some(lean) = lean else {
        let _ = child.kill();
        let _ = child.wait();
        return Ok((false, "lake never ran a lean child".into()));
    };
    // Give the child a moment inside the module's elaboration.
    std::thread::sleep(Duration::from_millis(500));
    let _ = kill(Pid::from_raw(lake_pid as i32), Signal::SIGTERM);
    let stopped = Instant::now();
    let status = loop {
        if let Some(s) = child.try_wait().map_err(|e| e.to_string())? {
            break Some(s);
        }
        if stopped.elapsed() > Duration::from_secs(20) {
            break None;
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    let lake_secs = stopped.elapsed().as_secs_f64();
    let deadline = Instant::now() + Duration::from_secs(5);
    while running(lean) && Instant::now() < deadline {
        std::thread::sleep(Duration::from_millis(20));
    }
    let lean_left = running(lean);
    // Never leave either running (by process id: the positive control's orphan included).
    if lean_left {
        let _ = kill(Pid::from_raw(lean as i32), Signal::SIGKILL);
    }
    if status.is_none() {
        let _ = child.kill();
        let _ = child.wait();
    }
    let mut temps = Vec::new();
    let mut stack = vec![ws.join(".lake/build")];
    while let Some(d) = stack.pop() {
        for e in std::fs::read_dir(&d).into_iter().flatten().flatten() {
            let p = e.path();
            if p.is_dir() {
                stack.push(p);
            } else if p.to_string_lossy().contains(".tmp") {
                temps.push(p.display().to_string());
            }
        }
    }
    let code = status.and_then(|s| s.code());
    let ok = code == Some(143) && !lean_left && temps.is_empty();
    Ok((
        ok,
        format!(
            "lake exit {code:?} after {lake_secs:.1} s (expected 143); its lean ({lean}) still running: {lean_left}; temporary files left: {temps:?}"
        ),
    ))
}

/// `src`'s files copied under `dst`, directories recursively.
fn copy_tree(src: &Path, dst: &Path) -> Result<(), String> {
    std::fs::create_dir_all(dst).map_err(|e| format!("{}: {e}", dst.display()))?;
    for e in std::fs::read_dir(src).map_err(|e| format!("{}: {e}", src.display()))? {
        let e = e.map_err(|e| e.to_string())?;
        let (s, d) = (e.path(), dst.join(e.file_name()));
        if s.is_dir() {
            copy_tree(&s, &d)?;
        } else {
            std::fs::copy(&s, &d).map_err(|e| format!("{}: {e}", s.display()))?;
        }
    }
    Ok(())
}

/// A mock Reservoir API on 127.0.0.1 (spec 031 FR53's check): each request's path answered with
/// its body (HTTP 200), any other with a 404 "Not Found" page, until the check ends; its URL.
fn mock_reservoir(routes: Vec<(String, String)>) -> Result<String, String> {
    use std::io::{Read, Write};
    let l = std::net::TcpListener::bind("127.0.0.1:0").map_err(|e| e.to_string())?;
    let port = l.local_addr().map_err(|e| e.to_string())?.port();
    std::thread::spawn(move || {
        for stream in l.incoming() {
            let Ok(mut s) = stream else { continue };
            let mut req = Vec::new();
            let mut buf = [0u8; 4096];
            while !req.windows(4).any(|w| w == b"\r\n\r\n") {
                match s.read(&mut buf) {
                    Ok(0) | Err(_) => break,
                    Ok(n) => req.extend_from_slice(&buf[..n]),
                }
            }
            let text = String::from_utf8_lossy(&req);
            let path = text.split_whitespace().nth(1).unwrap_or("");
            let (status, body) = match routes.iter().find(|(p, _)| p == path) {
                Some((_, b)) => ("200 OK", b.as_str()),
                None => ("404 Not Found", "Not Found"),
            };
            let resp = format!(
                "HTTP/1.1 {status}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                body.len()
            );
            let _ = s.write_all(resp.as_bytes());
        }
    });
    Ok(format!("http://127.0.0.1:{port}/v1"))
}

/// A mock file server on 127.0.0.1 (spec 031 FR47's check): each request's path answered with its
/// bytes (HTTP 200), any other with a 404, until the check ends; its URL.
fn mock_files(routes: Vec<(String, Vec<u8>)>) -> Result<String, String> {
    use std::io::{Read, Write};
    let l = std::net::TcpListener::bind("127.0.0.1:0").map_err(|e| e.to_string())?;
    let port = l.local_addr().map_err(|e| e.to_string())?.port();
    std::thread::spawn(move || {
        for stream in l.incoming() {
            let Ok(mut s) = stream else { continue };
            let mut req = Vec::new();
            let mut buf = [0u8; 4096];
            while !req.windows(4).any(|w| w == b"\r\n\r\n") {
                match s.read(&mut buf) {
                    Ok(0) | Err(_) => break,
                    Ok(n) => req.extend_from_slice(&buf[..n]),
                }
            }
            let text = String::from_utf8_lossy(&req);
            let path = text.split_whitespace().nth(1).unwrap_or("").to_string();
            let (status, body): (&str, &[u8]) = match routes.iter().find(|(p, _)| *p == path) {
                Some((_, b)) => ("200 OK", b),
                None => ("404 Not Found", b"Not Found"),
            };
            let head = format!(
                "HTTP/1.1 {status}\r\nContent-Type: application/octet-stream\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                body.len()
            );
            let _ = s.write_all(head.as_bytes());
            let _ = s.write_all(body);
        }
    });
    Ok(format!("http://127.0.0.1:{port}"))
}

/// A build log compared without the order parallel jobs finish in: each monitor line's job number
/// (`[k/N]`) cut to `[*/N]`, the lines sorted.
fn unordered_jobs(log: &str) -> String {
    let mut lines: Vec<String> = log
        .lines()
        .map(|l| match (l.find('['), l.find('/'), l.find(']')) {
            (Some(a), Some(s), Some(b))
                if a < s && s < b && l[a + 1..s].bytes().all(|c| c.is_ascii_digit()) =>
            {
                format!("{}[*{}", &l[..a], &l[s..])
            }
            _ => l.to_string(),
        })
        .collect();
    lines.sort();
    lines.join("\n")
}
