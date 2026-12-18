//! `cargo xtask slean-format-check` (spec 017 FR44, FR46): the gated toolchain's `lean` writes a
//! module as one `.slean` file holding exactly what it writes as `.olean` files, `SLEAN_OLEAN=1`
//! keeps the `.olean` files, and `leanchecker` finds and replays a module held in its own `.slean`
//! or in a directory's store.

use std::path::{Path, PathBuf};
use std::process::Command;

pub const USAGE: &str = "  slean-format-check [--lean PATH]
      spec 017 FR44: compiles a `module` file and a plain one with `lean -o M.olean` and with
      `lean -o M.slean`, and checks that each `.slean` (a one-module value store, or a module pack
      under `SLEAN_TUNE=slean-writer=pack`: spec 017 DEC-9) gives back the `.olean` files byte
      for byte, and that `SLEAN_OLEAN=1` writes `.olean`
      files for `-o M.slean`; spec 017 FR46: `leanchecker` replays each module from its own
      `.slean` alone and from a directory's `.store.slean`. PATH defaults to
      target/slean-toolchain/bin/lean.
";

/// What `lean -o` writes for a module, besides the `.ilean`.
const PARTS: [&str; 5] = ["olean", "olean.server", "olean.private", "ir.sig", "ir"];

const SOURCES: [(&str, &str); 2] = [
    (
        "M",
        "module\n\n@[expose] public def answer : Nat := 42\n\npublic theorem answer_eq : answer = 42 := rfl\n\ndef helper (n : Nat) : Nat := n + answer\n\n#eval helper 1\n",
    ),
    (
        "P",
        "/-- Twice n. -/\ndef double (n : Nat) : Nat := 2 * n\n\ntheorem double_two : double 2 = 4 := rfl\n\ninstance : Inhabited Bool := ⟨true⟩\n",
    ),
];

pub fn run(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut lean = crate::util::repo_root().join("target/slean-toolchain/bin/lean");
    while let Some(a) = args.next() {
        match a.as_str() {
            "--lean" => lean = PathBuf::from(args.next().ok_or("--lean PATH")?),
            _ => return Err(format!("slean-format-check: unknown argument {a}\n{USAGE}")),
        }
    }
    if !lean.is_file() {
        return Err(format!(
            "{}: no lean: run `cargo xtask slean` first",
            lean.display()
        ));
    }
    let dir = std::env::temp_dir().join(format!("slean-format-check-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    // Both writers of a module's own `.slean`: the value store, and the module pack (spec 017
    // DEC-9) until the benchmark of every use case picks one.
    let packs = dir.join("pack");
    let result = check(&lean, &dir, None)
        .and_then(|()| {
            std::fs::create_dir_all(&packs).map_err(|e| format!("{}: {e}", packs.display()))?;
            check(&lean, &packs, Some("slean-writer=pack"))
        })
        .and_then(|()| fork_server_cap(&lean, &dir));
    let _ = std::fs::remove_dir_all(&dir);
    result
}

/// spec 042 FR4: runs of ten environments in one runtime directory keep at most two fork servers
/// live (`fork_server::MAX_SERVERS`): the first two start one each, the others (every server used
/// within the last minute) run by themselves; each run answers. The servers are asked to end
/// afterwards.
#[cfg(unix)]
fn fork_server_cap(lean: &Path, dir: &Path) -> Result<(), String> {
    use std::io::{BufRead, Write};
    let runtime = std::env::temp_dir().join(format!("slean-fsc-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&runtime);
    std::fs::create_dir_all(&runtime).map_err(|e| format!("{}: {e}", runtime.display()))?;
    let work = dir.join("fork-server-cap");
    std::fs::create_dir_all(&work).map_err(|e| e.to_string())?;
    std::fs::write(work.join("C.lean"), "#eval 20 + 22\n").map_err(|e| e.to_string())?;
    let servers = runtime.join("slean");
    let live = || -> Vec<PathBuf> {
        std::fs::read_dir(&servers)
            .map(|rd| {
                rd.flatten()
                    .map(|e| e.path())
                    .filter(|p| {
                        p.file_name()
                            .and_then(|n| n.to_str())
                            .and_then(|n| n.strip_prefix("fork-"))
                            .and_then(|n| n.strip_suffix(".sock"))
                            .is_some_and(|h| h.len() == 16)
                            && std::os::unix::net::UnixStream::connect(p).is_ok()
                    })
                    .collect()
            })
            .unwrap_or_default()
    };
    let mut result = Ok(());
    for i in 0..10 {
        let o = Command::new(lean)
            .arg("C.lean")
            .current_dir(&work)
            .env("XDG_RUNTIME_DIR", &runtime)
            .env("FORK_SERVER_CAP_CHECK", i.to_string())
            .env_remove("SLEAN_INTERNAL_NO_FORK_SERVER")
            .env_remove("SLEAN_TUNE")
            .output()
            .map_err(|e| format!("{}: {e}", lean.display()))?;
        let out = String::from_utf8_lossy(&o.stdout);
        let n = live().len();
        if !o.status.success() || !out.contains("42") {
            result = Err(format!(
                "fork server cap: run {i}: {}\n{out}{}",
                o.status,
                String::from_utf8_lossy(&o.stderr)
            ));
            break;
        }
        if n != (i + 1).min(2) {
            result = Err(format!(
                "fork server cap: {n} servers live after the runs of {} environments",
                i + 1
            ));
            break;
        }
    }
    for s in live() {
        if let Ok(mut c) = std::os::unix::net::UnixStream::connect(&s) {
            let _ = writeln!(c, "{{\"shutdown\": true}}");
            let mut line = String::new();
            let _ = std::io::BufReader::new(c).read_line(&mut line);
        }
    }
    let _ = std::fs::remove_dir_all(&runtime);
    result?;
    println!("ok: runs of 10 environments kept 2 fork servers live, every run answered");
    Ok(())
}

#[cfg(not(unix))]
fn fork_server_cap(_lean: &Path, _dir: &Path) -> Result<(), String> {
    Ok(())
}

fn compile(
    lean: &Path,
    dir: &Path,
    src: &str,
    out: &str,
    olean: bool,
    tune: Option<&str>,
) -> Result<(), String> {
    let mut cmd = Command::new(lean);
    cmd.arg(format!("{src}.lean"))
        .arg("-o")
        .arg(out)
        .current_dir(dir)
        .env_remove("SLEAN_OLEAN")
        .env_remove("SLEAN_TUNE");
    if let Some(t) = tune {
        cmd.env("SLEAN_TUNE", t);
    }
    if olean {
        cmd.env("SLEAN_OLEAN", "1");
    }
    let o = cmd
        .output()
        .map_err(|e| format!("{}: {e}", lean.display()))?;
    if !o.status.success() {
        return Err(format!(
            "lean {src}.lean -o {out}: {}\n{}",
            o.status,
            String::from_utf8_lossy(&o.stderr)
        ));
    }
    Ok(())
}

/// `lean FILE` in `dir`, which is on its search path: its standard output.
fn run_lean(lean: &Path, dir: &Path, file: &str, tune: Option<&str>) -> Result<String, String> {
    let mut cmd = Command::new(lean);
    cmd.arg(file)
        .current_dir(dir)
        .env("LEAN_PATH", dir)
        .env_remove("SLEAN_OLEAN")
        .env_remove("SLEAN_TUNE");
    if let Some(t) = tune {
        cmd.env("SLEAN_TUNE", t);
    }
    let o = cmd
        .output()
        .map_err(|e| format!("{}: {e}", lean.display()))?;
    let out = String::from_utf8_lossy(&o.stdout).into_owned();
    if !o.status.success() {
        return Err(format!(
            "lean {file}: {}\n{out}{}",
            o.status,
            String::from_utf8_lossy(&o.stderr)
        ));
    }
    Ok(out)
}

/// The files present among `stem`'s parts in `dir`, with their bytes.
fn parts_of(dir: &Path, stem: &str) -> Vec<(String, Vec<u8>)> {
    PARTS
        .iter()
        .filter_map(|ext| {
            std::fs::read(dir.join(format!("{stem}.{ext}")))
                .ok()
                .map(|b| (ext.to_string(), b))
        })
        .collect()
}

fn check(lean: &Path, dir: &Path, tune: Option<&str>) -> Result<(), String> {
    for (stem, text) in SOURCES {
        std::fs::write(dir.join(format!("{stem}.lean")), text).map_err(|e| e.to_string())?;
        compile(lean, dir, stem, &format!("{stem}.olean"), false, tune)?;
        let oleans = parts_of(dir, stem);
        if oleans.is_empty() {
            return Err(format!("lean -o {stem}.olean wrote nothing"));
        }
        let native = format!("{stem}N");
        compile(lean, dir, stem, &format!("{native}.slean"), false, tune)?;
        if !parts_of(dir, &native).is_empty() {
            return Err(format!(
                "lean -o {native}.slean left .olean files beside it"
            ));
        }
        let file = dir.join(format!("{native}.slean"));
        let at = |e: &dyn std::fmt::Display| format!("{}: {e}", file.display());
        let bytes = std::fs::read(&file).map_err(|e| at(&e))?;
        let mut got = if slean_pack::raw::is_pack(&bytes) {
            // spec 017 DEC-9 (`SLEAN_TUNE=slean-writer=pack`): a module pack, its files written
            // back as Lean writes them.
            let pack =
                slean_pack::raw::Pack::open(std::sync::Arc::new(bytes)).map_err(|e| at(&e))?;
            slean_pack::adapter::module_files(&pack)
                .map_err(|e| at(&e))?
                .into_iter()
                .filter_map(|(info, b)| {
                    let s = slean_pack::adapter::part_suffix(info.level)?;
                    Some((s.trim_start_matches('.').to_owned(), b))
                })
                .collect()
        } else {
            store_files(&file, &dir.join(format!("{native}-rebuilt")))?
        };
        got.sort();
        let mut want = oleans.clone();
        want.sort();
        if got != want {
            let names = |v: &[(String, Vec<u8>)]| {
                v.iter()
                    .map(|(e, b)| format!("{e} ({} B)", b.len()))
                    .collect::<Vec<_>>()
                    .join(", ")
            };
            return Err(format!(
                "{}: rebuilt {}, `lean -o {stem}.olean` wrote {}",
                file.display(),
                names(&got),
                names(&want)
            ));
        }
        let size = std::fs::metadata(&file).map(|m| m.len()).unwrap_or(0);
        println!(
            "ok: {stem}.lean: {native}.slean ({size} B) rebuilds its {} .olean files byte for byte",
            want.len()
        );
        // spec 017 FR44, FR54: another file imports the module from its `.slean` alone (a module
        // pack's objects built from its rows, a value store's regions read).
        let (decl, eval) = if stem == "M" {
            ("answer", "answer + 1")
        } else {
            ("double", "double 2")
        };
        std::fs::write(
            dir.join(format!("Use{native}.lean")),
            format!("import {native}\n#check {decl}\n#eval {eval}\n"),
        )
        .map_err(|e| e.to_string())?;
        let out = run_lean(lean, dir, &format!("Use{native}.lean"), tune)?;
        if !out.contains(&format!("{decl} ")) {
            return Err(format!("import {native}: `#check {decl}` printed {out:?}"));
        }
        println!("ok: {stem}.lean: a file importing {native} reads it from {native}.slean");
        // `SLEAN_OLEAN=1` keeps the `.olean` files, for stock Lean.
        let forced = format!("{stem}F");
        compile(lean, dir, stem, &format!("{forced}.slean"), true, tune)?;
        let mut kept = parts_of(dir, &forced);
        kept.sort();
        if kept != want || dir.join(format!("{forced}.slean")).exists() {
            return Err(format!(
                "SLEAN_OLEAN=1 lean -o {forced}.slean: not the .olean files"
            ));
        }
        println!("ok: {stem}.lean: SLEAN_OLEAN=1 writes the .olean files");
        // spec 017 FR46: `leanchecker` finds and replays the module from its own `.slean`, with no
        // `.olean` beside it, and from a directory's store.
        let own = dir.join(format!("{stem}-own"));
        std::fs::create_dir_all(&own).map_err(|e| e.to_string())?;
        std::fs::copy(&file, own.join(format!("{stem}.slean"))).map_err(|e| e.to_string())?;
        leanchecker(lean, dir, &own, stem)?;
        println!("ok: {stem}.lean: leanchecker {stem} replays it from {stem}.slean alone");
        let held = dir.join(format!("{stem}-store"));
        std::fs::create_dir_all(&held).map_err(|e| e.to_string())?;
        // The module's own files, with the toolchain's library for its imports (left out of the store).
        let toolchain_lib = lean
            .parent()
            .and_then(Path::parent)
            .map(|t| t.join("lib/lean"))
            .unwrap_or_default();
        let search = slean_olean::closure::SearchPath::new(vec![dir.to_path_buf(), toolchain_lib]);
        let closure = slean_olean::closure::open_closure(&search, &[vec![stem.to_string()]])
            .map_err(|e| format!("{stem}.olean: {e}"))?;
        let module: Vec<_> = closure
            .into_iter()
            .filter(|m| m.name == [stem.to_string()])
            .collect();
        let store = slean_db::values::encode(&module)
            .and_then(slean_db::values::to_file)
            .map_err(|e| format!("{stem}: {e}"))?;
        std::fs::write(held.join(slean_db::native::STORE_FILE), store)
            .map_err(|e| e.to_string())?;
        leanchecker(lean, dir, &held, stem)?;
        println!(
            "ok: {stem}.lean: leanchecker {stem} replays it from a directory's {}",
            slean_db::native::STORE_FILE
        );
    }
    // spec 017 FR54: under the pack writer, the modules' packs merged into one package pack, the
    // only file of a search-path directory: a file importing a module reads it from there.
    if tune.is_some() {
        package_import(lean, dir)?;
    }
    compiled_read(lean, dir, tune.is_some())?;
    Ok(())
}

/// spec 017 FR57: a program compiled against slean's runtime (`lean -c`, then `leanc`; it imports
/// Lean, as a program reading module data does) reads module data with `CompactedRegion.read`, as
/// Lean's `readModuleDataParts` does: `M.olean`, which no file holds but `M.slean` (its value store,
/// or under the pack writer its module pack) does; `M.slean` itself, as Lake's setup files name it;
/// and under the pack writer `P.olean` of a directory whose package pack holds `P`. Each read
/// answers.
fn compiled_read(lean: &Path, dir: &Path, packs: bool) -> Result<(), String> {
    let own = dir.join("compiled-read");
    std::fs::create_dir_all(&own).map_err(|e| e.to_string())?;
    std::fs::copy(dir.join("MN.slean"), own.join("M.slean")).map_err(|e| e.to_string())?;
    std::fs::write(
        own.join("Main.lean"),
        "import Lean\n\
         @[extern \"lean_compacted_region_read\"]\n\
         opaque regionRead (fname : @& System.FilePath) (deps : @& Array USize) : IO (NonScalar × USize)\n\
         def main (args : List String) : IO Unit := do\n  \
           for a in args do\n    \
             let _ ← regionRead a #[]\n    \
             IO.println s!\"read {(System.FilePath.mk a).fileName.getD a}\"\n",
    )
    .map_err(|e| e.to_string())?;
    let run = |program: &Path, args: &[&Path]| -> Result<String, String> {
        let o = Command::new(program)
            .args(args)
            .current_dir(&own)
            .env_remove("SLEAN_OLEAN")
            .env_remove("SLEAN_TUNE")
            .output()
            .map_err(|e| format!("{}: {e}", program.display()))?;
        // Nothing on standard error either: a package pack where a module is held is no store
        // (spec 035 FR22).
        if !o.status.success() || !o.stderr.is_empty() {
            return Err(format!(
                "{}: {}\n{}{}",
                program.display(),
                o.status,
                String::from_utf8_lossy(&o.stdout),
                String::from_utf8_lossy(&o.stderr)
            ));
        }
        Ok(String::from_utf8_lossy(&o.stdout).into_owned())
    };
    run(
        lean,
        &[Path::new("-c"), Path::new("Main.c"), Path::new("Main.lean")],
    )?;
    run(
        &lean.with_file_name("leanc"),
        &[Path::new("-o"), Path::new("main"), Path::new("Main.c")],
    )?;
    let mut reads = vec![own.join("M.olean"), own.join("M.slean")];
    let mut want = "read M.olean\nread M.slean\n".to_string();
    if packs {
        reads.push(dir.join("pkg").join("P.olean"));
        want.push_str("read P.olean\n");
    }
    let reads: Vec<&Path> = reads.iter().map(|p| p.as_path()).collect();
    let out = run(&own.join("main"), &reads)?;
    if out != want {
        return Err(format!("a compiled program's reads: {out:?}"));
    }
    if packs {
        println!(
            "ok: a compiled program reads M.olean and M.slean from M's module pack, P.olean from a package pack"
        );
    } else {
        println!("ok: a compiled program reads M.olean and M.slean from M's own .slean");
    }
    Ok(())
}

/// spec 017 FR54: the module packs `MN.slean` and `PN.slean` (modules `M` and `P`, the files
/// they were compiled from) merged into a package pack `pkg/Pkg.slean`, imported from it alone.
fn package_import(lean: &Path, dir: &Path) -> Result<(), String> {
    let read = |n: &str| -> Result<slean_pack::raw::Pack, String> {
        let p = dir.join(format!("{n}.slean"));
        let b = std::fs::read(&p).map_err(|e| format!("{}: {e}", p.display()))?;
        slean_pack::raw::Pack::open(std::sync::Arc::new(b))
            .map_err(|e| format!("{}: {e}", p.display()))
    };
    let (m, p) = (read("MN")?, read("PN")?);
    let pkg = slean_pack::merge::package(&[&m, &p]).map_err(|e| format!("merge: {e}"))?;
    let lib = dir.join("pkg");
    std::fs::create_dir_all(&lib).map_err(|e| e.to_string())?;
    std::fs::write(lib.join("Pkg.slean"), pkg).map_err(|e| e.to_string())?;
    let user = dir.join("pkg-user");
    std::fs::create_dir_all(&user).map_err(|e| e.to_string())?;
    // spec 017 FR59: P's docstring and declaration ranges, entries the package pack's import
    // defers, read when asked for.
    std::fs::write(
        user.join("Use.lean"),
        "import Lean\nimport M\nimport P\n#check answer\n#eval answer + double 2\nopen Lean in\n#eval show MetaM Unit from do\n  IO.println s!\"doc: {(← findDocString? (← getEnv) ``double)}\"\n  IO.println s!\"range: {(← findDeclarationRanges? ``double).isSome}\"\n",
    )
    .map_err(|e| e.to_string())?;
    let o = Command::new(lean)
        .arg("Use.lean")
        .current_dir(&user)
        .env("LEAN_PATH", &lib)
        .env_remove("SLEAN_OLEAN")
        .env_remove("SLEAN_TUNE")
        .output()
        .map_err(|e| format!("{}: {e}", lean.display()))?;
    let out = String::from_utf8_lossy(&o.stdout);
    // spec 035 FR22: a package pack where a module is held is read by the pack readers alone (a
    // store reader opening it printed "corrupt database" on every such import).
    if !o.status.success()
        || !out.contains("answer ")
        || !out.contains("46")
        || !out.contains("doc: (some (Twice n.")
        || !out.contains("range: true")
        || !o.stderr.is_empty()
    {
        return Err(format!(
            "import from a package pack: {}\n{out}{}",
            o.status,
            String::from_utf8_lossy(&o.stderr)
        ));
    }
    println!(
        "ok: a file importing M and P reads them from the package pack pkg/Pkg.slean alone, P's docstring and ranges when asked for"
    );
    // spec 017 FR59: an `--incr-save` snapshot of a file importing P holds P's deferred entries
    // (its compiler declarations), which `--incr-load` then compiles a changed command with.
    let incr = |src: &str, flag: &str| -> Result<String, String> {
        std::fs::write(user.join("Incr.lean"), src).map_err(|e| e.to_string())?;
        let o = Command::new(lean)
            .args([
                "-Dlinter.all=false",
                "-DElab.inServer=true",
                "-DstderrAsMessages=false",
                flag,
                "Incr.lean",
            ])
            .current_dir(&user)
            .env("LEAN_PATH", &lib)
            .env_remove("SLEAN_OLEAN")
            .env_remove("SLEAN_TUNE")
            .output()
            .map_err(|e| format!("{}: {e}", lean.display()))?;
        let err = String::from_utf8_lossy(&o.stderr).into_owned();
        if !o.status.success() {
            return Err(format!(
                "lean {flag} Incr.lean: {}\n{}{err}",
                o.status,
                String::from_utf8_lossy(&o.stdout)
            ));
        }
        Ok(err)
    };
    let saved = incr(
        "import P\n#eval IO.eprintln s!\"first {double 1}\"\n#eval IO.eprintln s!\"second {double 2}\"\n",
        "--incr-save=incr.snap",
    )?;
    let loaded = incr(
        "import P\n#eval IO.eprintln s!\"first {double 1}\"\n#eval IO.eprintln s!\"changed {double 3}\"\n",
        "--incr-load=incr.snap",
    )?;
    if !saved.contains("second 4") || !loaded.contains("changed 6") || loaded.contains("first 2") {
        return Err(format!(
            "--incr-save then --incr-load over a package pack:\nsaved:\n{saved}\nloaded:\n{loaded}"
        ));
    }
    println!(
        "ok: an --incr-save snapshot over the package pack holds its deferred entries: --incr-load compiles a changed command"
    );
    // spec 017 FR56: the interpreter environment of P (and of the core it imports, from the
    // toolchain's files) reads P's IR and attributes from the package pack's rows.
    let core = lean
        .parent()
        .and_then(|b| b.parent())
        .map(|t| t.join("lib/lean"))
        .ok_or("the toolchain's lib/lean")?;
    let env = slean_ir::fileenv::FileEnv::open_modules(
        &[slean_ir::name::Name::from_dotted("P")],
        &[lib.clone(), core],
    )
    .map_err(|e| format!("FileEnv over the package pack: {e}"))?;
    let decl = env
        .decl(&slean_ir::name::Name::from_dotted("double"))
        .ok_or("FileEnv over the package pack: no IR for `double`")?
        .map_err(|e| format!("FileEnv over the package pack: {e}"))?;
    let infos = env.module_infos()?;
    if !infos
        .iter()
        .any(|m| m.name.to_string() == "P" && !m.is_module)
    {
        return Err("FileEnv over the package pack: no module P".into());
    }
    println!(
        "ok: P's IR read from the package pack's rows ({} declarations, `double` decoded: {} parameter)",
        env.num_decls(),
        decl.params().len()
    );
    Ok(())
}

/// `leanchecker module` with `lib` on `LEAN_PATH` and a cache home (so region cache) under `dir`.
fn leanchecker(lean: &Path, dir: &Path, lib: &Path, module: &str) -> Result<(), String> {
    let checker = lean.with_file_name("leanchecker");
    // leanchecker runs `lean` itself: the toolchain's, first on PATH.
    let bin = lean.parent().unwrap_or(Path::new("."));
    let o = Command::new(&checker)
        .arg(module)
        .current_dir(dir)
        .env("PATH", format!("{}:/usr/bin:/bin", bin.display()))
        .env("LEAN_PATH", lib)
        .env("XDG_CACHE_HOME", dir.join("cache-home"))
        .env_remove("SLEAN_OLEAN")
        .output()
        .map_err(|e| format!("{}: {e}", checker.display()))?;
    if !o.status.success() {
        return Err(format!(
            "leanchecker {module} (LEAN_PATH={}): {}\n{}{}",
            lib.display(),
            o.status,
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        ));
    }
    Ok(())
}

/// spec 017 FR40, FR44: the files of the one-module value store at `file`, rebuilt into `rebuilt`.
fn store_files(file: &Path, rebuilt: &Path) -> Result<Vec<(String, Vec<u8>)>, String> {
    let enc = slean_db::values::of_path(file)
        .map_err(|e| format!("{}: {e}", file.display()))?
        .ok_or_else(|| format!("{}: not a value store", file.display()))?;
    let modules = slean_db::values::modules(&enc).map_err(|e| e.to_string())?;
    if modules.len() != 1 {
        return Err(format!(
            "{}: {} modules, not one",
            file.display(),
            modules.len()
        ));
    }
    slean_db::values::decode(&enc)
        .and_then(|d| d.hydrate(rebuilt))
        .map_err(|e| format!("{}: {e}", file.display()))?;
    let mut files = Vec::new();
    crate::util::walk(rebuilt, &mut files);
    Ok(files
        .iter()
        .filter_map(|f| {
            let name = f.file_name()?.to_str()?;
            // `.olean` also ends `.olean.server`'s name: the longest suffix names the part.
            let ext = PARTS
                .iter()
                .filter(|x| name.ends_with(&format!(".{x}")))
                .max_by_key(|x| x.len())?;
            Some((ext.to_string(), std::fs::read(f).ok()?))
        })
        .collect())
}
