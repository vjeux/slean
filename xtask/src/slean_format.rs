//! `cargo xtask slean-format-check` (spec 017 FR44, FR46): the gated toolchain's `lean` writes a
//! module as one `.slean` file holding exactly what it writes as `.olean` files, `SLEAN_OLEAN=1`
//! keeps the `.olean` files, and `leanchecker` finds and replays a module held in its own `.slean`
//! or in a directory's store; `kcheck --olean --pack` checks a self-contained package pack and
//! refuses one that is not (spec 017 FR55); the fork server's zygote builds a package pack's
//! modules ahead (spec 042 FR3).

use std::path::{Path, PathBuf};
use std::process::Command;

pub const USAGE: &str = "  slean-format-check [--lean PATH]
      spec 017 FR44: compiles a `module` file and a plain one with `lean -o M.olean` and with
      `lean -o M.slean`, and checks that each `.slean` (a module pack: spec 017 DEC-9) gives back
      the `.olean` files byte for byte, and that `SLEAN_OLEAN=1` writes `.olean`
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

/// spec 017 FR55: a module that imports nothing (`prelude`), whose package pack is self-contained.
const PRELUDE_SOURCE: &str = "prelude\nuniverse u\ninductive E {α : Sort u} (a : α) : α → Prop where\n  | refl : E a a\ninductive N where\n  | z : N\n  | s : N → N\nnoncomputable def N.add (n m : N) : N := N.rec (motive := fun _ => N) n (fun _ ih => N.s ih) m\ntheorem N.add_z (n : N) : E (N.add n N.z) n := E.refl\ntheorem N.add_s (n m : N) : E (N.add n (N.s m)) (N.s (N.add n m)) := E.refl\n";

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
    let result = check(&lean, &dir).and_then(|()| fork_server_cap(&lean, &dir));
    let _ = std::fs::remove_dir_all(&dir);
    result
}

/// spec 042 FR4: runs of ten environments in one runtime directory keep at most two fork servers
/// live (`fork_server::MAX_SERVERS`): the first two start one each, the others (every server used
/// within the last minute) run by themselves; each run answers. The servers are asked to end
/// afterwards.
#[cfg(target_os = "linux")]
fn fork_server_cap(lean: &Path, dir: &Path) -> Result<(), String> {
    let runtime = std::env::temp_dir().join(format!("slean-fsc-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&runtime);
    std::fs::create_dir_all(&runtime).map_err(|e| format!("{}: {e}", runtime.display()))?;
    let work = dir.join("fork-server-cap");
    std::fs::create_dir_all(&work).map_err(|e| e.to_string())?;
    std::fs::write(work.join("C.lean"), "#eval 20 + 22\n").map_err(|e| e.to_string())?;
    let servers = runtime.join("slean");
    let live = || live_servers(&servers);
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
    // spec 042 FR4: at most 4 import parents a server: two runs each of six headers, in the second
    // environment (whose server is live: the later ones' runs ran by themselves at the cap), each
    // header's second run forking its import parent.
    let headers = [
        "Init.Data.List.Basic",
        "Init.Data.Array.Basic",
        "Init.Data.String.Basic",
        "Init.Data.Nat.Basic",
        "Init.Data.Option.Basic",
        "Init.Data.Fin.Basic",
    ];
    for (k, h) in headers.iter().enumerate() {
        if result.is_err() {
            break;
        }
        std::fs::write(
            work.join(format!("P{k}.lean")),
            format!("import {h}\n#eval 20 + 22\n"),
        )
        .map_err(|e| e.to_string())?;
        for _ in 0..2 {
            let o = Command::new(lean)
                .arg(format!("P{k}.lean"))
                .current_dir(&work)
                .env("XDG_RUNTIME_DIR", &runtime)
                .env("FORK_SERVER_CAP_CHECK", "1")
                .env_remove("SLEAN_INTERNAL_NO_FORK_SERVER")
                .env_remove("SLEAN_TUNE")
                .output()
                .map_err(|e| format!("{}: {e}", lean.display()))?;
            if !o.status.success() || !String::from_utf8_lossy(&o.stdout).contains("42") {
                result = Err(format!(
                    "import parent cap: P{k}.lean: {}\n{}",
                    o.status,
                    String::from_utf8_lossy(&o.stderr)
                ));
                break;
            }
        }
    }
    let parents = std::fs::read_dir(&servers)
        .map(|rd| {
            rd.flatten()
                .filter(|e| {
                    let n = e.file_name().to_string_lossy().into_owned();
                    n.strip_prefix("fork-")
                        .and_then(|n| n.strip_suffix(".sock"))
                        .and_then(|n| n.split_once('-'))
                        .is_some_and(|(h, i)| h.len() == 16 && i.parse::<u32>().is_ok())
                        && std::os::unix::net::UnixStream::connect(e.path()).is_ok()
                })
                .count()
        })
        .unwrap_or(0);
    if result.is_ok() && parents != 4 {
        result = Err(format!(
            "import parent cap: {parents} import parents live after two runs each of six headers"
        ));
    }
    // A header's first run was forked by a replica of the pristine zygote, which forks none.
    let replicas = std::fs::read_dir(&servers)
        .map(|rd| {
            rd.flatten()
                .filter(|e| {
                    let n = e.file_name().to_string_lossy().into_owned();
                    n.strip_prefix("fork-")
                        .and_then(|n| n.strip_suffix(".sock"))
                        .and_then(|n| n.split_once("-r"))
                        .is_some_and(|(h, _)| h.len() == 16)
                        && std::os::unix::net::UnixStream::connect(e.path()).is_ok()
                })
                .count()
        })
        .unwrap_or(0);
    if result.is_ok() && replicas == 0 {
        result =
            Err("replicas: no replica of the pristine zygote forked a header's first run".into());
    }
    shut_down(&servers);
    let _ = std::fs::remove_dir_all(&runtime);
    result?;
    println!(
        "ok: runs of 10 environments kept 2 fork servers live, every run answered; 6 headers kept 4 import parents, their first runs forked by replicas"
    );
    Ok(())
}

#[cfg(not(target_os = "linux"))]
fn fork_server_cap(_lean: &Path, _dir: &Path) -> Result<(), String> {
    Ok(())
}

/// The fork servers of a runtime directory's `slean/` that answer (`fork-<16 hex digits>.sock`).
#[cfg(target_os = "linux")]
fn live_servers(servers: &Path) -> Vec<PathBuf> {
    std::fs::read_dir(servers)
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
}

/// Asks each live fork server of `servers` to end, and waits for its answer.
#[cfg(target_os = "linux")]
fn shut_down(servers: &Path) {
    use std::io::{BufRead, Write};
    for s in live_servers(servers) {
        if let Ok(mut c) = std::os::unix::net::UnixStream::connect(&s) {
            let _ = writeln!(c, "{{\"shutdown\": true}}");
            let mut line = String::new();
            let _ = std::io::BufReader::new(c).read_line(&mut line);
        }
    }
}

/// spec 017 FR55: `kcheck --olean --pack=PATH` checks every declaration of a self-contained pack
/// with slean's kernel (here the package pack of one `prelude` module, which imports nothing), and
/// refuses a pack one of whose modules imports a module it does not hold, naming both
/// (`pkg/Pkg.slean`, whose `M` and `P` import `Init`).
fn pack_kernel_check(lean: &Path, dir: &Path) -> Result<(), String> {
    std::fs::write(dir.join("K.lean"), PRELUDE_SOURCE).map_err(|e| e.to_string())?;
    compile(lean, dir, "K", "KN.slean", false)?;
    let file = dir.join("KN.slean");
    let at = |e: &dyn std::fmt::Display| format!("{}: {e}", file.display());
    let bytes = std::fs::read(&file).map_err(|e| at(&e))?;
    let module = slean_pack::raw::Pack::open(std::sync::Arc::new(bytes)).map_err(|e| at(&e))?;
    let pkg = slean_pack::merge::package(&[&module]).map_err(|e| format!("merge: {e}"))?;
    let own = dir.join("kpkg");
    std::fs::create_dir_all(&own).map_err(|e| e.to_string())?;
    let pack = own.join("K.slean");
    std::fs::write(&pack, pkg).map_err(|e| e.to_string())?;
    let kcheck = lean.with_file_name("kcheck");
    let run = |pack: &Path| -> Result<(bool, String), String> {
        let o = Command::new(&kcheck)
            .arg("--olean")
            .arg(format!("--pack={}", pack.display()))
            .current_dir(dir)
            .env_remove("SLEAN_TUNE")
            .output()
            .map_err(|e| format!("{}: {e}", kcheck.display()))?;
        Ok((
            o.status.success(),
            format!(
                "{}{}",
                String::from_utf8_lossy(&o.stdout),
                String::from_utf8_lossy(&o.stderr)
            ),
        ))
    };
    let (ok, out) = run(&pack)?;
    let accepted = out
        .lines()
        .find_map(|l| l.strip_prefix("accepted ")?.strip_suffix(" declarations"))
        .and_then(|n| n.parse::<usize>().ok());
    // the inductives E and N (each with its constructors and recursor), N.add, N.add_z and N.add_s
    // at least
    if !ok || accepted.is_none_or(|n| n < 5) {
        return Err(format!("kcheck --olean --pack={}:\n{out}", pack.display()));
    }
    let foreign = dir.join("pkg/Pkg.slean");
    let (ok, out) = run(&foreign)?;
    if ok || !out.contains("not self-contained") || !out.contains("imports Init") {
        return Err(format!(
            "kcheck --olean --pack={} (its modules import Init, which it does not hold):\n{out}",
            foreign.display()
        ));
    }
    println!(
        "ok: kcheck --olean --pack accepted the {} declarations of a self-contained package pack, refused pkg/Pkg.slean ({})",
        accepted.unwrap_or(0),
        out.lines()
            .find(|l| l.contains("not self-contained"))
            .unwrap_or("")
            .trim()
    );
    Ok(())
}

/// spec 042 FR3: before it forks the worker of a file whose imports a package pack holds, the
/// fork server's zygote builds those modules ahead (`SLEAN_LOG=zygote`: "preloaded N modules of
/// FILE"), so that the worker reads them instead of building them; the run answers. In a runtime
/// directory of its own, whose servers are asked to end afterwards.
#[cfg(target_os = "linux")]
fn zygote_builds_ahead(lean: &Path, dir: &Path) -> Result<(), String> {
    let runtime = std::env::temp_dir().join(format!("slean-fsz-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&runtime);
    std::fs::create_dir_all(&runtime).map_err(|e| format!("{}: {e}", runtime.display()))?;
    let user = dir.join("pkg-zygote");
    std::fs::create_dir_all(&user).map_err(|e| e.to_string())?;
    std::fs::write(
        user.join("Ahead.lean"),
        "import M\nimport P\n#eval answer + double 2\n",
    )
    .map_err(|e| e.to_string())?;
    let log = dir.join("zygote.log");
    let o = Command::new(lean)
        .arg("Ahead.lean")
        .current_dir(&user)
        .env("LEAN_PATH", dir.join("pkg"))
        .env("XDG_RUNTIME_DIR", &runtime)
        .env("SLEAN_LOG", format!("zygote={}", log.display()))
        .env_remove("SLEAN_INTERNAL_NO_FORK_SERVER")
        .env_remove("SLEAN_OLEAN")
        .env_remove("SLEAN_TUNE")
        .output()
        .map_err(|e| format!("{}: {e}", lean.display()));
    shut_down(&runtime.join("slean"));
    let _ = std::fs::remove_dir_all(&runtime);
    let o = o?;
    let logged = std::fs::read_to_string(&log).unwrap_or_default();
    let preloaded = logged.lines().find_map(|l| {
        let rest = l.split("preloaded ").nth(1)?;
        let (n, file) = rest.split_once(" modules of ")?;
        file.contains("Ahead.lean")
            .then(|| n.parse::<usize>().ok())
            .flatten()
    });
    if !o.status.success()
        || !String::from_utf8_lossy(&o.stdout).contains("46")
        || preloaded.is_none_or(|n| n < 2)
    {
        return Err(format!(
            "the zygote's build-ahead of a package pack's modules: {}\n{}{}\nlog:\n{logged}",
            o.status,
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        ));
    }
    println!(
        "ok: the fork server's zygote built {} modules of pkg/Pkg.slean ahead before forking the worker of a file importing M and P",
        preloaded.unwrap_or(0)
    );
    Ok(())
}

#[cfg(not(target_os = "linux"))]
fn zygote_builds_ahead(_lean: &Path, _dir: &Path) -> Result<(), String> {
    Ok(())
}

/// spec 042 FR4: a run forked from the fork server has what `lean` sets up before its shell: each
/// declaration it adds is submitted to the kernel's speculative checks (spec 014 FR41;
/// `SLEAN_LOG=par-kernel` logs how each real check used its speculation, never "not submitted"),
/// where the zygote's runs once checked every declaration one after another. In a runtime
/// directory of its own, whose servers are asked to end afterwards.
#[cfg(target_os = "linux")]
fn fork_server_runs_speculate(lean: &Path, dir: &Path) -> Result<(), String> {
    let runtime = std::env::temp_dir().join(format!("slean-fss-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&runtime);
    std::fs::create_dir_all(&runtime).map_err(|e| format!("{}: {e}", runtime.display()))?;
    let work = dir.join("fork-server-spec");
    std::fs::create_dir_all(&work).map_err(|e| e.to_string())?;
    let theorems: String = (0..8)
        .map(|i| format!("theorem t{i} : {i} + {i} = {} := rfl\n", 2 * i))
        .collect();
    std::fs::write(work.join("S.lean"), format!("{theorems}#eval 20 + 22\n"))
        .map_err(|e| e.to_string())?;
    let log = dir.join("par-kernel.log");
    let o = Command::new(lean)
        .arg("S.lean")
        .current_dir(&work)
        .env("XDG_RUNTIME_DIR", &runtime)
        .env("SLEAN_LOG", format!("zygote,par-kernel={}", log.display()))
        .env_remove("SLEAN_INTERNAL_NO_FORK_SERVER")
        .env_remove("SLEAN_TUNE")
        .output()
        .map_err(|e| format!("{}: {e}", lean.display()));
    shut_down(&runtime.join("slean"));
    let _ = std::fs::remove_dir_all(&runtime);
    let o = o?;
    let err = String::from_utf8_lossy(&o.stderr);
    let logged = std::fs::read_to_string(&log).unwrap_or_default();
    let checks = logged.lines().count();
    if !o.status.success()
        || !String::from_utf8_lossy(&o.stdout).contains("42")
        || !err.contains("worker used")
        || checks < 8
        || logged.contains("not submitted")
    {
        return Err(format!(
            "speculative checks in a fork server's run: {}\n{}{err}\npar-kernel log:\n{logged}",
            o.status,
            String::from_utf8_lossy(&o.stdout)
        ));
    }
    // Its worker's instructions:u, where the machine counts them (no counter: none reported).
    let instructions = err
        .lines()
        .find(|l| l.contains("worker used"))
        .and_then(|l| l.strip_suffix(" instructions:u"))
        .map(|l| l.rsplit(", ").next().and_then(|n| n.parse::<u64>().ok()));
    if instructions.is_some_and(|n| n.is_none_or(|n| n == 0)) {
        return Err(format!("a fork server run's instructions:u: {err}"));
    }
    println!(
        "ok: a run forked from the fork server submitted each of its declarations to the speculative checks ({checks} checks; {})",
        match instructions.flatten() {
            Some(n) => format!("its worker ran {n} instructions:u"),
            None => "this machine counts no instructions".to_string(),
        }
    );
    Ok(())
}

#[cfg(not(target_os = "linux"))]
fn fork_server_runs_speculate(_lean: &Path, _dir: &Path) -> Result<(), String> {
    Ok(())
}

fn compile(lean: &Path, dir: &Path, src: &str, out: &str, olean: bool) -> Result<(), String> {
    let mut cmd = Command::new(lean);
    cmd.arg(format!("{src}.lean"))
        .arg("-o")
        .arg(out)
        .current_dir(dir)
        .env_remove("SLEAN_OLEAN")
        .env_remove("SLEAN_TUNE");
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
fn run_lean(lean: &Path, dir: &Path, file: &str) -> Result<String, String> {
    let mut cmd = Command::new(lean);
    cmd.arg(file)
        .current_dir(dir)
        .env("LEAN_PATH", dir)
        .env_remove("SLEAN_OLEAN")
        .env_remove("SLEAN_TUNE");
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

fn check(lean: &Path, dir: &Path) -> Result<(), String> {
    for (stem, text) in SOURCES {
        std::fs::write(dir.join(format!("{stem}.lean")), text).map_err(|e| e.to_string())?;
        compile(lean, dir, stem, &format!("{stem}.olean"), false)?;
        let oleans = parts_of(dir, stem);
        if oleans.is_empty() {
            return Err(format!("lean -o {stem}.olean wrote nothing"));
        }
        let native = format!("{stem}N");
        compile(lean, dir, stem, &format!("{native}.slean"), false)?;
        if !parts_of(dir, &native).is_empty() {
            return Err(format!(
                "lean -o {native}.slean left .olean files beside it"
            ));
        }
        let file = dir.join(format!("{native}.slean"));
        let at = |e: &dyn std::fmt::Display| format!("{}: {e}", file.display());
        let bytes = std::fs::read(&file).map_err(|e| at(&e))?;
        // spec 017 DEC-9: a module pack, its files written back as Lean writes them.
        if !slean_pack::raw::is_pack(&bytes) {
            return Err(at(&"not a module pack"));
        }
        let pack = slean_pack::raw::Pack::open(std::sync::Arc::new(bytes)).map_err(|e| at(&e))?;
        let mut got: Vec<(String, Vec<u8>)> = slean_pack::adapter::module_files(&pack)
            .map_err(|e| at(&e))?
            .into_iter()
            .filter_map(|(info, b)| {
                let s = slean_pack::adapter::part_suffix(info.level)?;
                Some((s.trim_start_matches('.').to_owned(), b))
            })
            .collect();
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
        // pack's objects built from its rows).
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
        let out = run_lean(lean, dir, &format!("Use{native}.lean"))?;
        if !out.contains(&format!("{decl} ")) {
            return Err(format!("import {native}: `#check {decl}` printed {out:?}"));
        }
        println!("ok: {stem}.lean: a file importing {native} reads it from {native}.slean");
        // `SLEAN_OLEAN=1` keeps the `.olean` files, for stock Lean.
        let forced = format!("{stem}F");
        compile(lean, dir, stem, &format!("{forced}.slean"), true)?;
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
    // spec 017 FR54: the modules' packs merged into one package pack, the only file of a
    // search-path directory: a file importing a module reads it from there.
    package_import(lean, dir)?;
    pack_kernel_check(lean, dir)?;
    zygote_builds_ahead(lean, dir)?;
    fork_server_runs_speculate(lean, dir)?;
    compiled_read(lean, dir)?;
    Ok(())
}

/// spec 017 FR57: a program compiled against slean's runtime (`lean -c`, then `leanc`; it imports
/// Lean, as a program reading module data does) reads module data with `CompactedRegion.read`, as
/// Lean's `readModuleDataParts` does: `M.olean`, which no file holds but `M.slean`, its module pack,
/// does; `M.slean` itself, as Lake's setup files name it; and `P.olean` of a directory whose package
/// pack holds `P`. Each read answers.
fn compiled_read(lean: &Path, dir: &Path) -> Result<(), String> {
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
    // The toolchain's own runtime library: `leanc` links against `LEAN_SYSROOT`'s when it is set
    // (a shell that built with the stock toolchain's left the program on stock Lean's runtime,
    // which reads no pack: the check failed in such shells only).
    let sysroot = lean
        .parent()
        .and_then(Path::parent)
        .ok_or("the toolchain of lean")?
        .to_path_buf();
    let run = |program: &Path, args: &[&Path]| -> Result<String, String> {
        let o = Command::new(program)
            .args(args)
            .current_dir(&own)
            .env("LEAN_SYSROOT", &sysroot)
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
    let reads = [
        own.join("M.olean"),
        own.join("M.slean"),
        dir.join("pkg").join("P.olean"),
    ];
    let reads: Vec<&Path> = reads.iter().map(|p| p.as_path()).collect();
    // A failed read is run again with the held parts' log (`SLEAN_LOG=held-parts`), which says
    // which pack gave each file or why none did.
    let logged = |e: String| -> String {
        let log = own.join("held-parts.log");
        let _ = Command::new(own.join("main"))
            .args(&reads)
            .current_dir(&own)
            .env("LEAN_SYSROOT", &sysroot)
            .env("SLEAN_LOG", format!("held-parts={}", log.display()))
            .output();
        format!(
            "{e}\nheld parts:\n{}",
            std::fs::read_to_string(&log).unwrap_or_default()
        )
    };
    let out = run(&own.join("main"), &reads).map_err(logged)?;
    if out != "read M.olean\nread M.slean\nread P.olean\n" {
        return Err(logged(format!("a compiled program's reads: {out:?}")));
    }
    println!(
        "ok: a compiled program reads M.olean and M.slean from M's module pack, P.olean from a package pack"
    );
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
