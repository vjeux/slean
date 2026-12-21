//! `cargo xtask slean-format-check` (spec 017 FR44, FR46): the gated toolchain's `lean` writes a
//! module as one `.slean` file holding exactly what it writes as `.olean` files, `SLEAN_PACK=0`
//! keeps the `.olean` files, and `leanchecker` finds and replays a module held in its own `.slean`
//! or in a directory's package pack; `slean-kcheck --olean --pack` checks a self-contained package
//! pack and refuses one that is not (spec 017 FR55); runs served by the session server (spec 044
//! FR23).

use std::path::{Path, PathBuf};
use std::process::Command;

pub const USAGE: &str = "  slean-format-check [--lean PATH]
      spec 017 FR44: compiles a `module` file and a plain one with `lean -o M.olean` and with
      `lean -o M.slean`, and checks that each `.slean` (a module pack: spec 017 DEC-9) gives back
      the `.olean` files byte for byte, and that `SLEAN_PACK=0` writes `.olean`
      files for `-o M.slean`; spec 017 FR46: `leanchecker` replays each module from its own
      `.slean` alone. PATH defaults to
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
    let result = check(&lean, &dir).and_then(|()| session_server_cap(&lean, &dir));
    let _ = std::fs::remove_dir_all(&dir);
    result
}

/// spec 044 FR23: a first run of each of ten environments in one runtime directory runs by itself,
/// its server starting beside it while there is room: at most two servers live
/// (`session_server::MAX_SERVERS`), the first two environments' (every server used within the
/// last minute, the others start none: a checker running each module in its own directory, 64 at
/// once, had every run start a server and end another's, one at a time, its runs queued behind
/// them killed at 260 s); a second run of each of the first two is served by the server its first
/// run started (lean-bench's two rounds of `import Lean` were never served when a first run
/// started none), the others run by themselves; each run answers. The servers are asked to end
/// afterwards.
#[cfg(target_os = "linux")]
fn session_server_cap(lean: &Path, dir: &Path) -> Result<(), String> {
    let runtime = std::env::temp_dir().join(format!("slean-ssc-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&runtime);
    std::fs::create_dir_all(&runtime).map_err(|e| format!("{}: {e}", runtime.display()))?;
    let work = dir.join("session-server-cap");
    std::fs::create_dir_all(&work).map_err(|e| e.to_string())?;
    std::fs::write(work.join("C.lean"), "#eval 20 + 22\n").map_err(|e| e.to_string())?;
    let servers = runtime.join("slean");
    let live = || live_servers(&servers);
    let mut result = Ok(());
    // the servers live after each environment's run: at most two
    let expect = |pass: usize, i: usize| if pass == 1 { (i + 1).min(2) } else { 2 };
    'runs: for pass in [1, 2] {
        for i in 0..10 {
            let o = Command::new(lean)
                .arg("C.lean")
                .current_dir(&work)
                .env("XDG_RUNTIME_DIR", &runtime)
                .env("SESSION_SERVER_CAP_CHECK", i.to_string())
                .env("SLEAN_LOG", "session-server")
                .env_remove("SLEAN_INTERNAL_NO_SESSION_SERVER")
                .env_remove("SLEAN_TUNE")
                .output()
                .map_err(|e| format!("{}: {e}", lean.display()))?;
            let out = String::from_utf8_lossy(&o.stdout);
            let n = live().len();
            let served = String::from_utf8_lossy(&o.stderr).contains("the server used");
            if served != (pass == 2 && i < 2) {
                result = Err(format!(
                    "session server cap: run {pass} of environment {i} {} served",
                    if served { "was" } else { "was not" }
                ));
                break 'runs;
            }
            if !o.status.success() || !out.contains("42") {
                result = Err(format!(
                    "session server cap: run {pass} of environment {i}: {}\n{out}{}",
                    o.status,
                    String::from_utf8_lossy(&o.stderr)
                ));
                break 'runs;
            }
            if n != expect(pass, i) {
                result = Err(format!(
                    "session server cap: {n} servers live after run {pass} of {} environments",
                    i + 1
                ));
                break 'runs;
            }
        }
    }
    shut_down(&servers);
    let _ = std::fs::remove_dir_all(&runtime);
    result?;
    println!(
        "ok: first runs of 10 environments ran by themselves and started 2 session servers, the first two's second runs were served, every run answered"
    );
    Ok(())
}

#[cfg(not(target_os = "linux"))]
fn session_server_cap(_lean: &Path, _dir: &Path) -> Result<(), String> {
    Ok(())
}

/// The session servers of a runtime directory's `slean/` that answer
/// (`session-<16 hex digits>.sock`).
#[cfg(target_os = "linux")]
fn live_servers(servers: &Path) -> Vec<PathBuf> {
    std::fs::read_dir(servers)
        .map(|rd| {
            rd.flatten()
                .map(|e| e.path())
                .filter(|p| {
                    p.file_name()
                        .and_then(|n| n.to_str())
                        .and_then(|n| n.strip_prefix("session-"))
                        .and_then(|n| n.strip_suffix(".sock"))
                        .is_some_and(|h| h.len() == 16)
                        && std::os::unix::net::UnixStream::connect(p).is_ok()
                })
                .collect()
        })
        .unwrap_or_default()
}

/// Asks each live session server of `servers` to end, and waits for its answer.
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

/// slean-kcheck built (`cargo build --release -p slean-kernel --bin slean-kcheck`, slean-kernel
/// alone) and its path.
fn slean_kcheck() -> Result<PathBuf, String> {
    let root = crate::util::repo_root();
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let st = Command::new(cargo)
        .current_dir(&root)
        .args([
            "build",
            "-q",
            "--release",
            "-p",
            "slean-kernel",
            "--bin",
            "slean-kcheck",
        ])
        .status()
        .map_err(|e| format!("cargo build -p slean-kernel --bin slean-kcheck: {e}"))?;
    if !st.success() {
        return Err(format!(
            "cargo build -p slean-kernel --bin slean-kcheck: {st}"
        ));
    }
    let target = std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("target"));
    Ok(target
        .join("release")
        .join(format!("slean-kcheck{}", std::env::consts::EXE_SUFFIX)))
}

/// spec 017 FR55: `slean-kcheck --olean --pack=PATH` (the cargo target: no toolchain ships it)
/// checks every declaration of a self-contained pack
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
    let kcheck = slean_kcheck()?;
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
        return Err(format!(
            "slean-kcheck --olean --pack={}:\n{out}",
            pack.display()
        ));
    }
    let foreign = dir.join("pkg/Pkg.slean");
    let (ok, out) = run(&foreign)?;
    if ok || !out.contains("not self-contained") || !out.contains("imports Init") {
        return Err(format!(
            "slean-kcheck --olean --pack={} (its modules import Init, which it does not hold):\n{out}",
            foreign.display()
        ));
    }
    println!(
        "ok: slean-kcheck --olean --pack accepted the {} declarations of a self-contained package pack, refused pkg/Pkg.slean ({})",
        accepted.unwrap_or(0),
        out.lines()
            .find(|l| l.contains("not self-contained"))
            .unwrap_or("")
            .trim()
    );
    Ok(())
}

/// spec 044 FR23, spec 017 FR54: a file whose imports a package pack holds runs as a session of
/// the session server, twice (after a first run, which runs by itself and starts it): the third
/// run reads the
/// parts the server built for the second one (kept for the process's later imports) and answers
/// the same. In a runtime directory of its own, whose servers are asked to end afterwards.
#[cfg(target_os = "linux")]
fn served_package_imports(lean: &Path, dir: &Path) -> Result<(), String> {
    let runtime = std::env::temp_dir().join(format!("slean-ssp-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&runtime);
    std::fs::create_dir_all(&runtime).map_err(|e| format!("{}: {e}", runtime.display()))?;
    let user = dir.join("pkg-served");
    std::fs::create_dir_all(&user).map_err(|e| e.to_string())?;
    std::fs::write(
        user.join("Ahead.lean"),
        "import M\nimport P\n#eval answer + double 2\n",
    )
    .map_err(|e| e.to_string())?;
    let log = dir.join("session-server.log");
    let mut result = Ok(());
    for run in 0..3 {
        let o = Command::new(lean)
            .arg("Ahead.lean")
            .current_dir(&user)
            .env("LEAN_PATH", dir.join("pkg"))
            .env("XDG_RUNTIME_DIR", &runtime)
            .env("SLEAN_LOG", format!("session-server={}", log.display()))
            .env_remove("SLEAN_INTERNAL_NO_SESSION_SERVER")
            .env_remove("SLEAN_PACK")
            .env_remove("SLEAN_TUNE")
            .output()
            .map_err(|e| format!("{}: {e}", lean.display()))?;
        if !o.status.success() || !String::from_utf8_lossy(&o.stdout).contains("46") {
            result = Err(format!(
                "a served run importing a package pack's modules (run {}): {}\n{}{}",
                run + 1,
                o.status,
                String::from_utf8_lossy(&o.stdout),
                String::from_utf8_lossy(&o.stderr)
            ));
            break;
        }
    }
    let logged = std::fs::read_to_string(&log).unwrap_or_default();
    shut_down(&runtime.join("slean"));
    let _ = std::fs::remove_dir_all(&runtime);
    result?;
    if logged.matches("the server used").count() < 2 {
        return Err(format!(
            "a served run importing a package pack's modules: the session server served {} of 2 runs\nlog:\n{logged}",
            logged.matches("the server used").count()
        ));
    }
    println!(
        "ok: two runs importing M and P from pkg/Pkg.slean were sessions of one session server"
    );
    Ok(())
}

#[cfg(not(target_os = "linux"))]
fn served_package_imports(_lean: &Path, _dir: &Path) -> Result<(), String> {
    Ok(())
}

/// spec 044 FR23: a run served by the session server has what `lean` sets up before its shell:
/// each declaration it adds is submitted to the kernel's speculative checks (spec 014 FR41;
/// `SLEAN_LOG=par-kernel` logs how each real check used its speculation, never "not submitted"),
/// where a server process once checked every declaration one after another. In a runtime
/// directory of its own, whose servers are asked to end afterwards.
#[cfg(target_os = "linux")]
fn session_server_runs_speculate(lean: &Path, dir: &Path) -> Result<(), String> {
    let runtime = std::env::temp_dir().join(format!("slean-sss-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&runtime);
    std::fs::create_dir_all(&runtime).map_err(|e| format!("{}: {e}", runtime.display()))?;
    let work = dir.join("session-server-spec");
    std::fs::create_dir_all(&work).map_err(|e| e.to_string())?;
    let theorems: String = (0..8)
        .map(|i| format!("theorem t{i} : {i} + {i} = {} := rfl\n", 2 * i))
        .collect();
    std::fs::write(work.join("S.lean"), format!("{theorems}#eval 20 + 22\n"))
        .map_err(|e| e.to_string())?;
    let log = dir.join("par-kernel.log");
    let run = || {
        Command::new(lean)
            .arg("S.lean")
            .current_dir(&work)
            .env("XDG_RUNTIME_DIR", &runtime)
            .env(
                "SLEAN_LOG",
                format!("session-server,par-kernel={}", log.display()),
            )
            .env_remove("SLEAN_INTERNAL_NO_SESSION_SERVER")
            .env_remove("SLEAN_TUNE")
            .output()
            .map_err(|e| format!("{}: {e}", lean.display()))
    };
    // the environment's first run runs by itself (starting its server); the second is served
    let o = run().and_then(|_| {
        let _ = std::fs::remove_file(&log);
        run()
    });
    shut_down(&runtime.join("slean"));
    let _ = std::fs::remove_dir_all(&runtime);
    let o = o?;
    let err = String::from_utf8_lossy(&o.stderr);
    let logged = std::fs::read_to_string(&log).unwrap_or_default();
    let checks = logged.lines().count();
    if !o.status.success()
        || !String::from_utf8_lossy(&o.stdout).contains("42")
        || !err.contains("the server used")
        || checks < 8
        || logged.contains("not submitted")
    {
        return Err(format!(
            "speculative checks in a session server's run: {}\n{}{err}\npar-kernel log:\n{logged}",
            o.status,
            String::from_utf8_lossy(&o.stdout)
        ));
    }
    println!(
        "ok: a run served by the session server submitted each of its declarations to the speculative checks ({checks} checks)"
    );
    Ok(())
}

#[cfg(not(target_os = "linux"))]
fn session_server_runs_speculate(_lean: &Path, _dir: &Path) -> Result<(), String> {
    Ok(())
}

/// spec 044 FR7: what the runtime writes straight to standard error goes to a served run's own: a
/// file that does not exist, run twice in one environment (the first run by itself, the second a
/// session of the server the first started), prints Lean's error both times. Red first: the served run
/// exited 1 and printed nothing (its error, like its profile under `-Dprofiler=true`, went to the
/// server's standard error). In a runtime directory of its own, whose servers are asked to end
/// afterwards.
#[cfg(target_os = "linux")]
fn served_runs_write_their_errors(lean: &Path, dir: &Path) -> Result<(), String> {
    let runtime = std::env::temp_dir().join(format!("slean-sse-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&runtime);
    std::fs::create_dir_all(&runtime).map_err(|e| format!("{}: {e}", runtime.display()))?;
    let work = dir.join("session-server-errors");
    std::fs::create_dir_all(&work).map_err(|e| e.to_string())?;
    let run = || {
        Command::new(lean)
            .arg("Missing.lean")
            .current_dir(&work)
            .env("XDG_RUNTIME_DIR", &runtime)
            .env("SLEAN_LOG", "session-server")
            .env_remove("SLEAN_INTERNAL_NO_SESSION_SERVER")
            .env_remove("SLEAN_TUNE")
            .output()
            .map_err(|e| format!("{}: {e}", lean.display()))
    };
    let runs = run().and_then(|a| Ok((a, run()?)));
    shut_down(&runtime.join("slean"));
    let _ = std::fs::remove_dir_all(&runtime);
    let (alone, served) = runs?;
    let err = |o: &std::process::Output| String::from_utf8_lossy(&o.stderr).into_owned();
    let missing = |o: &std::process::Output| {
        o.status.code() == Some(1) && err(o).contains("no such file or directory")
    };
    if !missing(&alone) || !missing(&served) || !err(&served).contains("the server used") {
        return Err(format!(
            "a served run's error: by itself {}\n{}\nserved {}\n{}",
            alone.status,
            err(&alone),
            served.status,
            err(&served)
        ));
    }
    println!("ok: a served run of a missing file printed Lean's error, as a run by itself did");
    Ok(())
}

#[cfg(not(target_os = "linux"))]
fn served_runs_write_their_errors(_lean: &Path, _dir: &Path) -> Result<(), String> {
    Ok(())
}

/// spec 044 FR17, FR23: a server started by a run keeps import bases: of three runs of an
/// `import Lean` file in one environment (the first by itself, its server importing what it
/// imports beside it), the third takes a kept base (`SLEAN_LOG=session-server`: "its import a kept
/// base"). Red first: no process kept a base unless asked, and no server asked, so every served
/// run imported cold. In a runtime directory of its own, whose servers are asked to end
/// afterwards.
#[cfg(target_os = "linux")]
fn served_runs_take_a_kept_base(lean: &Path, dir: &Path) -> Result<(), String> {
    let runtime = std::env::temp_dir().join(format!("slean-ssb-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&runtime);
    std::fs::create_dir_all(&runtime).map_err(|e| format!("{}: {e}", runtime.display()))?;
    let work = dir.join("session-server-bases");
    std::fs::create_dir_all(&work).map_err(|e| e.to_string())?;
    std::fs::write(work.join("ImportLean.lean"), "import Lean\n#eval 6 * 7\n")
        .map_err(|e| e.to_string())?;
    let run = || {
        Command::new(lean)
            .arg("ImportLean.lean")
            .current_dir(&work)
            .env("XDG_RUNTIME_DIR", &runtime)
            .env("SLEAN_LOG", "session-server")
            .env_remove("SLEAN_INTERNAL_NO_SESSION_SERVER")
            .env_remove("SLEAN_TUNE")
            .output()
            .map_err(|e| format!("{}: {e}", lean.display()))
    };
    let runs: Result<Vec<_>, String> = (0..3).map(|_| run()).collect();
    shut_down(&runtime.join("slean"));
    let _ = std::fs::remove_dir_all(&runtime);
    let runs = runs?;
    let err = |o: &std::process::Output| String::from_utf8_lossy(&o.stderr).into_owned();
    if runs
        .iter()
        .any(|o| !o.status.success() || !String::from_utf8_lossy(&o.stdout).contains("42"))
        || !err(&runs[2]).contains("its import a kept base")
    {
        return Err(format!(
            "a served run's import: the third run {}\n{}",
            runs[2].status,
            err(&runs[2])
        ));
    }
    println!("ok: the third run of an `import Lean` file in one environment took a kept base");
    Ok(())
}

#[cfg(not(target_os = "linux"))]
fn served_runs_take_a_kept_base(_lean: &Path, _dir: &Path) -> Result<(), String> {
    Ok(())
}

/// spec 017 FR58: an import builds ahead the parts of its own closure only: a `prelude` file that
/// imports nothing builds no module ahead (it built Init's, 668 modules, 0.9 s of CPU and 650 MB),
/// while a file importing Init builds Init's.
fn a_prelude_file_builds_no_module_ahead(lean: &Path, dir: &Path) -> Result<(), String> {
    let work = dir.join("prelude-preload");
    std::fs::create_dir_all(&work).map_err(|e| e.to_string())?;
    std::fs::write(
        work.join("Prelude.lean"),
        "prelude
",
    )
    .map_err(|e| e.to_string())?;
    std::fs::write(work.join("Empty.lean"), "").map_err(|e| e.to_string())?;
    let preloaded = |file: &str| -> Result<String, String> {
        let o = Command::new(lean)
            .arg(file)
            .current_dir(&work)
            .env("SLEAN_INTERNAL_NO_SESSION_SERVER", "1")
            .env("SLEAN_LOG", "env-loader")
            .output()
            .map_err(|e| format!("{}: {e}", lean.display()))?;
        let err = String::from_utf8_lossy(&o.stderr).into_owned();
        if !o.status.success() {
            return Err(format!("lean {file}: {}\n{err}", o.status));
        }
        err.lines()
            .find_map(|l| l.strip_prefix("read: preload "))
            .and_then(|l| l.split(" modules").next())
            .map(str::to_string)
            .ok_or_else(|| format!("lean {file}: no `read: preload` line\n{err}"))
    };
    let (prelude, empty) = (preloaded("Prelude.lean")?, preloaded("Empty.lean")?);
    if prelude != "0" || empty == "0" {
        return Err(format!(
            "modules built ahead: {prelude} for a `prelude` file (0 expected), {empty} for an empty one (Init's expected)"
        ));
    }
    println!("ok: a `prelude` file builds no module ahead, an empty file {empty} (Init's)");
    Ok(())
}

/// The processes whose command line holds `needle` (`/proc`).
#[cfg(target_os = "linux")]
fn pids_with(needle: &str) -> Vec<u32> {
    let Ok(rd) = std::fs::read_dir("/proc") else {
        return Vec::new();
    };
    rd.flatten()
        .filter_map(|e| e.file_name().to_str()?.parse::<u32>().ok())
        .filter(|pid| {
            std::fs::read(format!("/proc/{pid}/cmdline"))
                .is_ok_and(|c| String::from_utf8_lossy(&c).contains(needle))
        })
        .collect()
}

/// spec 044 FR9: a served run whose client is killed while its session runs compiled code (an
/// `#eval` loop, which checks no interrupt) is stopped with its server, which takes no more runs
/// and ends once its other sessions did; a later run of the environment starts a new one. Red
/// first: the session went on using a core, and its server stayed, for as long as the loop ran
/// (a checker's timed-out runs piled up in servers that never ended). In a runtime directory of
/// its own.
#[cfg(target_os = "linux")]
fn a_killed_runs_session_ends_with_its_server(lean: &Path, dir: &Path) -> Result<(), String> {
    let runtime = std::env::temp_dir().join(format!("slean-orphan-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&runtime);
    std::fs::create_dir_all(&runtime).map_err(|e| format!("{}: {e}", runtime.display()))?;
    let work = dir.join("session-server-orphan");
    std::fs::create_dir_all(&work).map_err(|e| e.to_string())?;
    let write = |name: &str, text: &str| {
        std::fs::write(work.join(name), text).map_err(|e| format!("{name}: {e}"))
    };
    write("Quick.lean", "#eval 6 * 7\n")?;
    write(
        "Loop.lean",
        "def loop : Nat → Nat → Nat\n  | 0, a => a\n  | n+1, a => loop n (a + n % 7)\n#eval loop 300000000000 0\n",
    )?;
    let lean_in = |file: &str| {
        let mut c = Command::new(lean);
        c.arg(file)
            .current_dir(&work)
            .env("XDG_RUNTIME_DIR", &runtime)
            .env("SLEAN_LOG", "session-server")
            .env_remove("SLEAN_INTERNAL_NO_SESSION_SERVER")
            .env_remove("SLEAN_TUNE");
        c
    };
    let servers = format!("{}/slean/session-", runtime.display());
    let result = (|| {
        // the environment's first run, by itself
        lean_in("Quick.lean").output().map_err(|e| e.to_string())?;
        let mut client = lean_in("Loop.lean")
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .spawn()
            .map_err(|e| e.to_string())?;
        let started = std::time::Instant::now();
        let server = loop {
            if let Some(&pid) = pids_with(&servers).first()
                && started.elapsed() > std::time::Duration::from_secs(3)
            {
                break pid;
            }
            if started.elapsed() > std::time::Duration::from_secs(60) {
                let _ = client.kill();
                return Err("the loop's run started no session server".to_string());
            }
            std::thread::sleep(std::time::Duration::from_millis(100));
        };
        client.kill().map_err(|e| e.to_string())?;
        let _ = client.wait();
        let killed = std::time::Instant::now();
        while std::path::Path::new(&format!("/proc/{server}")).exists() {
            if killed.elapsed() > std::time::Duration::from_secs(30) {
                return Err(format!(
                    "the session server {server} still runs 30 s after its run's client was killed"
                ));
            }
            std::thread::sleep(std::time::Duration::from_millis(100));
        }
        let ended_in = killed.elapsed();
        let after = lean_in("Quick.lean").output().map_err(|e| e.to_string())?;
        let (out, err) = (
            String::from_utf8_lossy(&after.stdout).into_owned(),
            String::from_utf8_lossy(&after.stderr).into_owned(),
        );
        if out.trim() != "42" || !err.contains("the server used") {
            return Err(format!(
                "the run after: {}, stdout {out:?}, stderr {err:?}",
                after.status
            ));
        }
        println!(
            "ok: a killed run's looping session ended with its server {:.1} s after the kill; the next run started another",
            ended_in.as_secs_f64()
        );
        Ok(())
    })();
    shut_down(&runtime.join("slean"));
    for pid in pids_with(&servers) {
        let _ = Command::new("kill").arg("-9").arg(pid.to_string()).status();
    }
    let _ = std::fs::remove_dir_all(&runtime);
    result
}

#[cfg(not(target_os = "linux"))]
fn a_killed_runs_session_ends_with_its_server(_lean: &Path, _dir: &Path) -> Result<(), String> {
    Ok(())
}

/// spec 044 FR9: a served run whose client is killed while it elaborates stops at its next
/// interruption check: 3,000 `omega` proofs (about 18 s by itself, `Core.checkInterrupted`), and a
/// `decide` that the native engines' `whnf` reduces for about 35 s (their check every 4,096
/// steps). Its server, still taking runs, serves the next run of the environment. Red first: the
/// session went on (a core for the rest of the file; the `decide` after the `omega` fix, the
/// native engines checking no interrupt), and its server then stopped taking runs as for a loop
/// that checks no interrupt. In a runtime and cache directory of its own.
#[cfg(target_os = "linux")]
fn a_killed_runs_elaboration_stops_and_its_server_stays(
    lean: &Path,
    dir: &Path,
) -> Result<(), String> {
    let runtime = std::env::temp_dir().join(format!("slean-interrupt-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&runtime);
    std::fs::create_dir_all(&runtime).map_err(|e| format!("{}: {e}", runtime.display()))?;
    let work = dir.join("session-server-interrupt");
    std::fs::create_dir_all(&work).map_err(|e| e.to_string())?;
    let proofs: String = (0..3000u64)
        .map(|i| {
            let (a, b) = (i * 7919 % 1_000_003, i * 104_729 % 999_983);
            format!("example (n m : Nat) (h : n < m) : n + {a} < m + {a} + {b} := by omega\n")
        })
        .collect();
    std::fs::write(work.join("Omega.lean"), proofs).map_err(|e| e.to_string())?;
    std::fs::write(
        work.join("Decide.lean"),
        "set_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n\
         example : (List.replicate 1000003 1).foldl (· + ·) 0 = 1000003 := by decide\n",
    )
    .map_err(|e| e.to_string())?;
    std::fs::write(work.join("Quick.lean"), "#eval 6 * 7\n").map_err(|e| e.to_string())?;
    let lean_in = |file: &str| {
        let mut c = Command::new(lean);
        c.arg(file)
            .current_dir(&work)
            .env("XDG_RUNTIME_DIR", &runtime)
            .env("XDG_CACHE_HOME", runtime.join("cache"))
            .env("SLEAN_LOG", "session-server")
            .env_remove("SLEAN_INTERNAL_NO_SESSION_SERVER")
            .env_remove("SLEAN_TUNE");
        c
    };
    let servers = format!("{}/slean/session-", runtime.display());
    let result = (|| {
        // the environment's first run by itself (starting the server), its second served
        for _ in 0..2 {
            lean_in("Quick.lean").output().map_err(|e| e.to_string())?;
        }
        let server = *pids_with(&servers)
            .first()
            .ok_or("no session server after two runs")?;
        for file in ["Omega.lean", "Decide.lean"] {
            let mut client = lean_in(file)
                .stdout(std::process::Stdio::null())
                .stderr(std::process::Stdio::null())
                .spawn()
                .map_err(|e| e.to_string())?;
            std::thread::sleep(std::time::Duration::from_secs(3));
            if client.try_wait().map_err(|e| e.to_string())?.is_some() {
                return Err(format!("{file} ended within 3 s: nothing to interrupt"));
            }
            client.kill().map_err(|e| e.to_string())?;
            let _ = client.wait();
            // past the time a session that went on would have closed its server (5 s)
            std::thread::sleep(std::time::Duration::from_secs(8));
            if !Path::new(&format!("/proc/{server}")).exists() {
                return Err(format!(
                    "the session server {server} ended: the killed run of {file} went on"
                ));
            }
            let after = lean_in("Quick.lean").output().map_err(|e| e.to_string())?;
            let err = String::from_utf8_lossy(&after.stderr).into_owned();
            if String::from_utf8_lossy(&after.stdout).trim() != "42"
                || !err.contains("the server used")
                || pids_with(&servers) != [server]
            {
                return Err(format!(
                    "the run after {file}'s: {}, stderr {err:?}, servers {:?} (was {server})",
                    after.status,
                    pids_with(&servers)
                ));
            }
        }
        println!(
            "ok: killed runs' elaboration (`omega`, a native `decide`) stopped at its next check; their server served the next runs"
        );
        Ok(())
    })();
    shut_down(&runtime.join("slean"));
    for pid in pids_with(&servers) {
        let _ = Command::new("kill").arg("-9").arg(pid.to_string()).status();
    }
    let _ = std::fs::remove_dir_all(&runtime);
    result
}

/// spec 044 FR23: a session server started for a socket that a live server holds (bound, setting
/// up) ends at once, the live one serving (a run's start raced by another's once the first run was
/// killed). Red first: the second took the socket's name, and both ran on (a checker's runs left
/// about 95 servers of one environment).
#[cfg(target_os = "linux")]
fn two_servers_of_one_socket_leave_one(lean: &Path, dir: &Path) -> Result<(), String> {
    use std::io::BufRead;
    let runtime = std::env::temp_dir().join(format!("slean-twoservers-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&runtime);
    std::fs::create_dir_all(&runtime).map_err(|e| format!("{}: {e}", runtime.display()))?;
    let work = dir.join("session-server-two");
    std::fs::create_dir_all(&work).map_err(|e| e.to_string())?;
    let sock = runtime.join("session-0123456789abcdef.sock");
    let start = || {
        Command::new(lean)
            .arg("--slean-session-server")
            .arg(&sock)
            .arg("--idle")
            .arg("60")
            .current_dir(&work)
            .env_remove("SLEAN_INTERNAL_NO_SESSION_SERVER")
            .stdin(std::process::Stdio::null())
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::null())
            .spawn()
            .map_err(|e| e.to_string())
    };
    let mut servers = Vec::new();
    let result = (|| {
        let read_line = |out: &mut std::io::BufReader<std::process::ChildStdout>| {
            let mut line = String::new();
            out.read_line(&mut line)
                .map(|_| line)
                .map_err(|e| e.to_string())
        };
        servers.push(start()?);
        let mut first = std::io::BufReader::new(servers[0].stdout.take().ok_or("no stdout")?);
        if read_line(&mut first)? != "bound\n" {
            return Err("the first server did not bind its socket".to_string());
        }
        servers.push(start()?);
        let mut second = std::io::BufReader::new(servers[1].stdout.take().ok_or("no stdout")?);
        let said = read_line(&mut second)?;
        let ready = read_line(&mut first)?;
        std::thread::sleep(std::time::Duration::from_millis(500));
        let live: Vec<bool> = servers
            .iter_mut()
            .map(|s| s.try_wait().is_ok_and(|e| e.is_none()))
            .collect();
        if !said.is_empty() || ready != "ready\n" || live != [true, false] {
            return Err(format!(
                "a second server for a socket a live server holds said {said:?}; the first said \
                 {ready:?}; live: {live:?}"
            ));
        }
        println!(
            "ok: a server started for a socket a live server holds ended at once, the live one serving"
        );
        Ok(())
    })();
    for s in &mut servers {
        let _ = s.kill();
        let _ = s.wait();
    }
    let _ = std::fs::remove_dir_all(&runtime);
    result
}

#[cfg(not(target_os = "linux"))]
fn two_servers_of_one_socket_leave_one(_lean: &Path, _dir: &Path) -> Result<(), String> {
    Ok(())
}

#[cfg(not(target_os = "linux"))]
fn a_killed_runs_elaboration_stops_and_its_server_stays(
    _lean: &Path,
    _dir: &Path,
) -> Result<(), String> {
    Ok(())
}

fn compile(lean: &Path, dir: &Path, src: &str, out: &str, olean: bool) -> Result<(), String> {
    let mut cmd = Command::new(lean);
    cmd.arg(format!("{src}.lean"))
        .arg("-o")
        .arg(out)
        .current_dir(dir)
        .env_remove("SLEAN_PACK")
        .env_remove("SLEAN_TUNE");
    if olean {
        cmd.env("SLEAN_PACK", "0");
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
        .env_remove("SLEAN_PACK")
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
        // `SLEAN_PACK=0` keeps the `.olean` files, for stock Lean.
        let forced = format!("{stem}F");
        compile(lean, dir, stem, &format!("{forced}.slean"), true)?;
        let mut kept = parts_of(dir, &forced);
        kept.sort();
        if kept != want || dir.join(format!("{forced}.slean")).exists() {
            return Err(format!(
                "SLEAN_PACK=0 lean -o {forced}.slean: not the .olean files"
            ));
        }
        println!("ok: {stem}.lean: SLEAN_PACK=0 writes the .olean files");
        // spec 017 FR46: `leanchecker` finds and replays the module from its own `.slean`, with no
        // `.olean` beside it.
        let own = dir.join(format!("{stem}-own"));
        std::fs::create_dir_all(&own).map_err(|e| e.to_string())?;
        std::fs::copy(&file, own.join(format!("{stem}.slean"))).map_err(|e| e.to_string())?;
        leanchecker(lean, dir, &own, stem)?;
        println!("ok: {stem}.lean: leanchecker {stem} replays it from {stem}.slean alone");
    }
    // spec 017 FR54: the modules' packs merged into one package pack, the only file of a
    // search-path directory: a file importing a module reads it from there.
    package_import(lean, dir)?;
    pack_kernel_check(lean, dir)?;
    served_package_imports(lean, dir)?;
    session_server_runs_speculate(lean, dir)?;
    served_runs_write_their_errors(lean, dir)?;
    served_runs_take_a_kept_base(lean, dir)?;
    a_prelude_file_builds_no_module_ahead(lean, dir)?;
    a_killed_runs_session_ends_with_its_server(lean, dir)?;
    a_killed_runs_elaboration_stops_and_its_server_stays(lean, dir)?;
    two_servers_of_one_socket_leave_one(lean, dir)?;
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
            .env_remove("SLEAN_PACK")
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
    // defers, read when asked for, and a definition compiled against P's and Lean's: each lookup of
    // one name builds its entry alone, no module's entries whole (the compiler built every
    // declaration of `Init.Prelude` to compile a file's first `def`).
    let log = user.join("deferred-entries.log");
    let _ = std::fs::remove_file(&log);
    std::fs::write(
        user.join("Use.lean"),
        "import Lean\nimport M\nimport P\n#check answer\ndef two (n : Nat) : Nat := double n + 0\n#eval answer + two 2\nopen Lean in\n#eval show MetaM Unit from do\n  IO.println s!\"doc: {(← findDocString? (← getEnv) ``double)}\"\n  IO.println s!\"range: {(← findDeclarationRanges? ``double).isSome}\"\n",
    )
    .map_err(|e| e.to_string())?;
    let o = Command::new(lean)
        .arg("Use.lean")
        .current_dir(&user)
        .env("LEAN_PATH", &lib)
        .env("SLEAN_LOG", format!("deferred-entries={}", log.display()))
        .env_remove("SLEAN_PACK")
        .env_remove("SLEAN_TUNE")
        .output()
        .map_err(|e| format!("{}: {e}", lean.display()))?;
    let out = String::from_utf8_lossy(&o.stdout);
    let whole = std::fs::read_to_string(&log).unwrap_or_default();
    if !whole.is_empty() {
        return Err(format!(
            "a lookup of one name built a module's entries whole:\n{whole}"
        ));
    }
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
            .env_remove("SLEAN_PACK")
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

/// `leanchecker module` with `lib` on `LEAN_PATH` and a cache home under `dir`.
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
        .env_remove("SLEAN_PACK")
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
