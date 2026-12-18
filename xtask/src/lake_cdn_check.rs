//! `cargo xtask lake-cdn-check`: slean's `lake build` takes a dependency the CDN publishes instead
//! of building it (spec 035 FR16), and is Lean's own when the CDN is absent or broken (FR5).

use crate::util::{Args, repo_root};
use std::path::{Path, PathBuf};
use std::process::Command;

/// `cargo xtask lake-cdn-check [--slean BIN] [--reference LAKE]`.
pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["slean", "reference"])?;
    run(&args)
}

pub const USAGE: &str = "  lake-cdn-check [--slean BIN] [--reference LAKE]
      Checks spec 035 FR16 and FR17 in generated workspaces: a git dependency of two modules,
      published to a local mirror (`cdn build`'s object and Lake files, `cdn publish --mirror`),
      and a workspace requiring it, and a second git dependency no object holds, at those
      revisions, cloned unbuilt (`lake update`). With SLEAN_CDN naming the mirror and SLEAN_OLEAN=1, slean's
      `lake build` must install the published dependency's modules (SLEAN_LOG=cdn) and build only
      the other dependency's and the workspace's own, and Lean's `lake build -v` must then replay
      the published one; a second build must fetch nothing (FR4: no network once built). With
      SLEAN_CDN=0 (fetching is on by default), with SLEAN_CDN naming a missing mirror, and with
      `lake build --no-cdn` and the mirror named (nothing fetched), slean's
      build must be Lean's, exit code, stdout and stderr (the workspace's directory as `<ws>`,
      durations and job numbers aside, lines in any order) (FR5). In native mode, the default
      (spec 017 FR45), the object must be installed as the dependency's `.store.slean`, nothing
      hydrated, only the other dependency and the workspace built, and a second build must fetch
      and build nothing; its first build prefetches the object while the workspace is described
      (FR9), and after `lake clean` a build installs it again rather than building it (FR4).
      With a toolchain whose Lean core is a package pack (FR22), the channel is one of packs: the
      object is the dependency's package pack, `cdn.package.slean`, and the hydrated install and
      Lean's replay of it (1 to 3) do not apply.
      BIN is a slean toolchain's lake (default target/slean-toolchain/bin/lake), LAKE Lean's
      (default $LEAN_SYSROOT/bin/lake).
";

struct Outcome {
    code: i32,
    out: String,
    err: String,
}

fn run_in(dir: &Path, exe: &Path, args: &[&str], env: &[(&str, &str)]) -> Result<Outcome, String> {
    let o = Command::new(exe)
        .args(args)
        .current_dir(dir)
        .env_remove("SLEAN_CDN")
        // No proof-term cache (spec 017 DEC-8), whose hits and misses would make the builds compared
        // here differ (spec 040 FR54's parity defaults).
        .env("SLEAN_PROOF_CACHE", "0")
        .env_remove("SLEAN_LOG")
        .env_remove("SLEAN_OFF")
        .env_remove("SLEAN_OLEAN")
        .envs(env.iter().copied())
        .output()
        .map_err(|e| format!("{}: {e}", exe.display()))?;
    Ok(Outcome {
        code: o.status.code().unwrap_or(-1),
        out: String::from_utf8_lossy(&o.stdout).into_owned(),
        err: String::from_utf8_lossy(&o.stderr).into_owned(),
    })
}

fn git(dir: &Path, args: &[&str]) -> Result<String, String> {
    let o = Command::new("git")
        .args([
            "-c",
            "user.name=t",
            "-c",
            "user.email=t@t",
            "-c",
            "commit.gpgsign=false",
        ])
        .args(args)
        .current_dir(dir)
        .output()
        .map_err(|e| format!("git: {e}"))?;
    if !o.status.success() {
        return Err(format!(
            "git {}: {}",
            args.join(" "),
            String::from_utf8_lossy(&o.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&o.stdout).trim().to_string())
}

fn write(path: &Path, text: &str) -> Result<(), String> {
    if let Some(p) = path.parent() {
        std::fs::create_dir_all(p).map_err(|e| format!("{}: {e}", p.display()))?;
    }
    std::fs::write(path, text).map_err(|e| format!("{}: {e}", path.display()))
}

/// A copy of the directory tree `from` at `to` (files and directories; a link copied as the file
/// it names).
fn copy_tree(from: &Path, to: &Path) -> Result<(), String> {
    std::fs::create_dir_all(to).map_err(|e| format!("{}: {e}", to.display()))?;
    for e in std::fs::read_dir(from).map_err(|e| format!("{}: {e}", from.display()))? {
        let e = e.map_err(|e| e.to_string())?;
        let (src, dst) = (e.path(), to.join(e.file_name()));
        if src.is_dir() {
            copy_tree(&src, &dst)?;
        } else {
            std::fs::copy(&src, &dst).map_err(|e| format!("{}: {e}", dst.display()))?;
        }
    }
    Ok(())
}

/// The lines of an output that must match, in any order (independent jobs finish in any order, and
/// Lake numbers them as they finish): the workspace's directory as `<ws>`, a job's `[k/N]` as
/// `[_/N]`, ` (<duration>)` cut from the end of each line.
fn comparable(text: &str, ws: &Path) -> Vec<String> {
    let ws = ws.to_string_lossy();
    let mut lines: Vec<String> = text
        .replace(ws.as_ref(), "<ws>")
        .lines()
        .map(|l| {
            let l = match l.rfind(" (") {
                Some(i) if l.ends_with(')') && l[i + 2..l.len() - 1].ends_with('s') => &l[..i],
                _ => l,
            };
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
    lines
}

fn same(a: &Outcome, a_ws: &Path, b: &Outcome, b_ws: &Path) -> bool {
    a.code == b.code
        && comparable(&a.out, a_ws) == comparable(&b.out, b_ws)
        && comparable(&a.err, a_ws) == comparable(&b.err, b_ws)
}

fn lines(path: &Path) -> usize {
    std::fs::read_to_string(path).map_or(0, |t| t.lines().count())
}

pub fn run(args: &Args) -> Result<(), String> {
    let lake = args
        .value("slean")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo_root().join("target/slean-toolchain/bin/lake"));
    let lake = std::path::absolute(&lake).map_err(|e| format!("{}: {e}", lake.display()))?;
    let toolchain = lake
        .parent()
        .and_then(Path::parent)
        .ok_or("--slean: a toolchain's bin/lake")?
        .to_path_buf();
    // spec 035 FR22: a toolchain whose Lean core is a package pack publishes and reads a channel
    // of packs.
    let packs = toolchain
        .join("lib/lean")
        .join(slean_db::cdn::CORE_PACK)
        .is_file();
    let reference = match args.value("reference") {
        Some(r) => PathBuf::from(r),
        None => PathBuf::from(
            std::env::var_os("LEAN_SYSROOT").ok_or("set LEAN_SYSROOT or pass --reference")?,
        )
        .join("bin/lake"),
    };
    let scratch = repo_root().join("target/lake-cdn-check");
    let _ = std::fs::remove_dir_all(&scratch);
    let lean_toolchain = &format!("{}\n", slean_base::lean_release::TOOLCHAIN);
    // The dependency: a git repository of two modules.
    let dep = scratch.join("dep");
    write(&dep.join("lean-toolchain"), lean_toolchain)?;
    write(
        &dep.join("lakefile.toml"),
        "name = \"dep\"\nversion = \"0.1.0\"\ndefaultTargets = [\"Dep\"]\n\n[[lean_lib]]\nname = \"Dep\"\n",
    )?;
    write(
        &dep.join("Dep/Basic.lean"),
        "def Dep.greeting : String := \"hello from dep\"\n\ntheorem Dep.two : 1 + 1 = 2 := rfl\n",
    )?;
    write(&dep.join("Dep.lean"), "import Dep.Basic\n")?;
    git(&dep, &["init", "-q", "."])?;
    git(&dep, &["add", "-A"])?;
    git(&dep, &["commit", "-q", "-m", "dep"])?;
    let rev = git(&dep, &["rev-parse", "HEAD"])?;
    // Another dependency, which no object holds: Lake's to build, every time it has to.
    let extra = scratch.join("extra");
    write(&extra.join("lean-toolchain"), lean_toolchain)?;
    write(
        &extra.join("lakefile.toml"),
        "name = \"extra\"\ndefaultTargets = [\"Extra\"]\n\n[[lean_lib]]\nname = \"Extra\"\n",
    )?;
    write(&extra.join("Extra.lean"), "def Extra.n : Nat := 42\n")?;
    git(&extra, &["init", "-q", "."])?;
    git(&extra, &["add", "-A"])?;
    git(&extra, &["commit", "-q", "-m", "extra"])?;
    let extra_rev = git(&extra, &["rev-parse", "HEAD"])?;
    // Its object and Lake files, published to a local mirror.
    let project = format!("dep@{rev}");
    let (object, lake_files) =
        crate::cdn::build_project(&dep, &toolchain, &project, &scratch.join("out"), None)?;
    let mirror = scratch.join("mirror");
    crate::cdn::run(
        [
            "publish".to_string(),
            "--mirror".into(),
            mirror.display().to_string(),
            "--object".into(),
            format!("{project}={}", object.display()),
            "--lake-files".into(),
            format!("{project}={}", lake_files.display()),
        ]
        .into_iter(),
    )?;
    let tag = std::fs::read_dir(&mirror)
        .map_err(|e| format!("{}: {e}", mirror.display()))?
        .flatten()
        .map(|e| e.file_name().to_string_lossy().to_string())
        .next()
        .ok_or("the mirror has no channel")?;
    let channel = format!("file://{}/{tag}", mirror.display());
    // The workspace requiring it at that revision, the dependency cloned unbuilt.
    let template = scratch.join("template");
    write(&template.join("lean-toolchain"), lean_toolchain)?;
    write(
        &template.join("lakefile.toml"),
        &format!(
            "name = \"consumer\"\ndefaultTargets = [\"Consumer\"]\n\n[[require]]\nname = \"dep\"\ngit = \"{}\"\nrev = \"{rev}\"\n\n[[require]]\nname = \"extra\"\ngit = \"{}\"\nrev = \"{extra_rev}\"\n\n[[lean_lib]]\nname = \"Consumer\"\n",
            dep.display(),
            extra.display()
        ),
    )?;
    write(
        &template.join("Consumer.lean"),
        "import Dep\nimport Extra\n\ndef Consumer.msg : String := Dep.greeting ++ toString Extra.n\n",
    )?;
    let up = run_in(&template, &reference, &["update"], &[])?;
    if up.code != 0 {
        return Err(format!("lake update: {}{}", up.out, up.err));
    }
    let copy = |name: &str| -> Result<PathBuf, String> {
        let d = scratch.join(name);
        copy_tree(&template, &d)?;
        Ok(d)
    };
    let cache = scratch.join("cache");
    let cache_s = cache.display().to_string();
    let mut failures = Vec::new();
    // spec 035 FR22: a channel of packs installs package packs, never `.olean` files: Lean's Lake
    // cannot replay its modules (steps 1 to 3 are a channel of value stores').
    if packs {
        println!(
            " 1-3. hydrated install, Lean's replay   skipped: a channel of packs installs no .olean files"
        );
    } else {
        // FR4: installed from the mirror, only the workspace's own module built.
        let ws = copy("cdn")?;
        let log = scratch.join("cdn.log");
        let log_s = format!("cdn={}", log.display());
        // `.olean` files (SLEAN_OLEAN=1): the install hydrates them, which Lean's Lake then replays.
        let env = [
            ("SLEAN_CDN", channel.as_str()),
            ("SLEAN_LOG", log_s.as_str()),
            ("XDG_CACHE_HOME", cache_s.as_str()),
            ("SLEAN_OLEAN", "1"),
        ];
        let first = run_in(&ws, &lake, &["build"], &env)?;
        let installed = std::fs::read_to_string(&log).unwrap_or_default();
        let ok = first.code == 0
            && first.out.contains("Built Consumer")
            && first.out.contains("Built Extra")
            && !first.out.contains("Built Dep")
            && installed.contains("installed 2 modules");
        println!(
            " 1. SLEAN_CDN, first build      exit {}  {}",
            first.code,
            if ok {
                "dep installed, only Extra and Consumer built"
            } else {
                "WRONG"
            }
        );
        if !ok {
            failures.push(format!(
                "first build with SLEAN_CDN:\n{}{}\nSLEAN_LOG=cdn:\n{installed}",
                first.out, first.err
            ));
        }
        let before = lines(&log);
        let again = run_in(&ws, &lake, &["build"], &env)?;
        let quiet = again.code == 0 && lines(&log) == before;
        println!(
            " 2. SLEAN_CDN, no-op            exit {}  {}",
            again.code,
            if quiet { "nothing fetched" } else { "WRONG" }
        );
        if !quiet {
            failures.push("a no-op build with SLEAN_CDN fetched or logged (FR4)".into());
        }
        let replay = run_in(&ws, &reference, &["build", "-v"], &[])?;
        let replayed = replay.code == 0
            && replay.out.contains("Replayed Dep.Basic")
            && replay.out.contains("Replayed Dep\n")
            && !replay.out.contains("Built Dep");
        println!(
            " 3. Lean's lake build -v        exit {}  {}",
            replay.code,
            if replayed {
                "replays the dependency"
            } else {
                "WRONG"
            }
        );
        if !replayed {
            failures.push(format!(
                "Lean's lake build -v after the install:\n{}{}",
                replay.out, replay.err
            ));
        }
    }
    // FR5: without SLEAN_CDN, and with a missing mirror, Lean's build.
    let lean_ws = copy("lean")?;
    let theirs = run_in(&lean_ws, &reference, &["build"], &[])?;
    let plain_ws = copy("plain")?;
    // Fetching is on by default (FR4): `SLEAN_CDN=0` turns it off.
    let plain = run_in(&plain_ws, &lake, &["build"], &[("SLEAN_CDN", "0")])?;
    let plain_same = same(&plain, &plain_ws, &theirs, &lean_ws);
    println!(
        " 4. SLEAN_CDN=0                 exit {}  {}",
        plain.code,
        if plain_same {
            "same as Lean's"
        } else {
            "DIFFERENT"
        }
    );
    if !plain_same {
        failures.push(format!(
            "with SLEAN_CDN=0:\n{}{}\nLean's:\n{}{}",
            plain.out, plain.err, theirs.out, theirs.err
        ));
    }
    let missing_ws = copy("missing")?;
    let missing_log = scratch.join("missing.log");
    let missing_log_s = format!("cdn={}", missing_log.display());
    let nowhere = format!("file://{}/nowhere", scratch.display());
    let missing = run_in(
        &missing_ws,
        &lake,
        &["build"],
        &[
            ("SLEAN_CDN", nowhere.as_str()),
            ("SLEAN_LOG", missing_log_s.as_str()),
            ("XDG_CACHE_HOME", cache_s.as_str()),
        ],
    )?;
    let noted = std::fs::read_to_string(&missing_log).unwrap_or_default();
    let missing_same =
        same(&missing, &missing_ws, &theirs, &lean_ws) && noted.contains("not using");
    println!(
        " 5. SLEAN_CDN, missing mirror   exit {}  {}",
        missing.code,
        if missing_same {
            "same as Lean's, noted in SLEAN_LOG=cdn"
        } else {
            "DIFFERENT"
        }
    );
    if !missing_same {
        failures.push(format!(
            "with a missing mirror:\n{}{}\nSLEAN_LOG=cdn:\n{noted}",
            missing.out, missing.err
        ));
    }
    // `lake build --no-cdn` (FR4): nothing fetched though a mirror is named; Lean's Lake, which
    // does not know the option, never sees it.
    let nocdn_ws = copy("nocdn")?;
    let nocdn_log = scratch.join("nocdn.log");
    let nocdn_log_s = format!("cdn={}", nocdn_log.display());
    let nocdn = run_in(
        &nocdn_ws,
        &lake,
        &["build", "--no-cdn"],
        &[
            ("SLEAN_CDN", channel.as_str()),
            ("SLEAN_LOG", nocdn_log_s.as_str()),
            ("XDG_CACHE_HOME", cache_s.as_str()),
        ],
    )?;
    let nocdn_same = same(&nocdn, &nocdn_ws, &theirs, &lean_ws) && lines(&nocdn_log) == 0;
    println!(
        " 6. lake build --no-cdn         exit {}  {}",
        nocdn.code,
        if nocdn_same {
            "same as Lean's, nothing fetched"
        } else {
            "DIFFERENT"
        }
    );
    if !nocdn_same {
        failures.push(format!(
            "lake build --no-cdn with a mirror named:\n{}{}\nSLEAN_LOG=cdn lines: {}",
            nocdn.out,
            nocdn.err,
            lines(&nocdn_log)
        ));
    }
    // spec 017 FR45: a native build gets the object as the dependency's store, nothing hydrated.
    let native_ws = copy("native")?;
    let native_log = scratch.join("native.log");
    let native_log_s = format!("cdn={}", native_log.display());
    let sysroot_s = toolchain.display().to_string();
    let native_env = [
        ("SLEAN_CDN", channel.as_str()),
        ("SLEAN_LOG", native_log_s.as_str()),
        ("XDG_CACHE_HOME", cache_s.as_str()),
        ("LEAN_SYSROOT", sysroot_s.as_str()),
    ];
    let n1 = run_in(&native_ws, &lake, &["build"], &native_env)?;
    let dep_lib = native_ws.join(".lake/packages/dep/.lake/build/lib/lean");
    // spec 035 FR22: a channel of packs' object is the dependency's package pack.
    let store = dep_lib.join(if packs {
        slean_db::cdn::install::PACK_FILE
    } else {
        ".store.slean"
    });
    let hydrated = dep_lib.join("Dep/Basic.olean").exists() || dep_lib.join("Dep.olean").exists();
    let nlog = std::fs::read_to_string(&native_log).unwrap_or_default();
    let stored = n1.code == 0
        && n1.out.contains("Built Consumer")
        && n1.out.contains("Built Extra")
        && !n1.out.contains("Built Dep")
        && store.is_file()
        && !hydrated
        && nlog.contains("installed")
        // spec 035 FR21: its assets fetched while the workspace was described.
        && nlog.contains("prefetched");
    println!(
        " 7. native, SLEAN_CDN           exit {}  {}",
        n1.code,
        if stored {
            "the dependency's store prefetched and installed, nothing hydrated, only Extra and Consumer built"
        } else {
            "WRONG"
        }
    );
    if !stored {
        failures.push(format!(
            "native build with SLEAN_CDN (store {}, hydrated {hydrated}):\n{}{}\nSLEAN_LOG=cdn:\n{nlog}",
            store.is_file(),
            n1.out,
            n1.err
        ));
    }
    let before = lines(&native_log);
    let n2 = run_in(&native_ws, &lake, &["build"], &native_env)?;
    let quiet = n2.code == 0 && !n2.out.contains("Built") && lines(&native_log) == before;
    println!(
        " 8. native, no-op               exit {}  {}",
        n2.code,
        if quiet {
            "nothing fetched or built"
        } else {
            "WRONG"
        }
    );
    if !quiet {
        failures.push(format!(
            "a native no-op with SLEAN_CDN:\n{}{}",
            n2.out, n2.err
        ));
    }
    // 9. A workspace the channel holds no object for, whose dependency no module imports (so it
    // is never built: Mathlib's `Cli`): its first build reads the channel's index, later ones do
    // not, the check recorded for the revisions it pins (FR4).
    let lone = scratch.join("lone");
    write(&lone.join("lean-toolchain"), lean_toolchain)?;
    write(
        &lone.join("lakefile.toml"),
        &format!(
            "name = \"lone\"\ndefaultTargets = [\"Lone\"]\n\n[[require]]\nname = \"extra\"\ngit = \"{}\"\nrev = \"{extra_rev}\"\n\n[[lean_lib]]\nname = \"Lone\"\n",
            extra.display()
        ),
    )?;
    write(&lone.join("Lone.lean"), "def Lone.x : Nat := 1\n")?;
    let up = run_in(&lone, &reference, &["update"], &[])?;
    if up.code != 0 {
        return Err(format!("lake update: {}{}", up.out, up.err));
    }
    let lone_log = scratch.join("lone.log");
    let lone_log_s = format!("cdn={}", lone_log.display());
    let lone_env = [
        ("SLEAN_CDN", channel.as_str()),
        ("SLEAN_LOG", lone_log_s.as_str()),
        ("XDG_CACHE_HOME", cache_s.as_str()),
    ];
    let l1 = run_in(&lone, &lake, &["build"], &lone_env)?;
    let after_first = lines(&lone_log);
    let l2 = run_in(&lone, &lake, &["build"], &lone_env)?;
    let after_second = lines(&lone_log);
    let once = l1.code == 0 && l2.code == 0 && after_first > 0 && after_second == after_first;
    println!(
        " 9. no object, never-built dep  exit {}  {}",
        l2.code,
        if once {
            "the channel read once"
        } else {
            "WRONG"
        }
    );
    if !once {
        failures.push(format!(
            "a workspace with no object and a never-built dependency: SLEAN_LOG=cdn lines after the first build {after_first}, after the second {after_second}:\n{}",
            std::fs::read_to_string(&lone_log).unwrap_or_default()
        ));
    }
    // 10. `lake clean`, then a build: the dependency's build directory is gone while the workspace's
    // CDN marker stays, and the CDN installs it again, prefetched first, instead of the build
    // compiling it (FR4, FR9).
    let before_clean = lines(&native_log);
    let clean = run_in(&native_ws, &lake, &["clean"], &native_env)?;
    let c1 = run_in(&native_ws, &lake, &["build"], &native_env)?;
    let clog: String = std::fs::read_to_string(&native_log)
        .unwrap_or_default()
        .lines()
        .skip(before_clean)
        .map(|l| format!("{l}\n"))
        .collect();
    let refilled = clean.code == 0
        && c1.code == 0
        && c1.out.contains("Built Consumer")
        && c1.out.contains("Built Extra")
        && !c1.out.contains("Built Dep")
        && store.is_file()
        && clog.contains("prefetched")
        && clog.contains("installed");
    println!(
        "10. native, lake clean, build   exit {}  {}",
        c1.code,
        if refilled {
            "the dependency's store prefetched and installed again, not built"
        } else {
            "WRONG"
        }
    );
    if !refilled {
        failures.push(format!(
            "a native build after lake clean (store {}):\n{}{}\n{}{}\nSLEAN_LOG=cdn since the clean:\n{clog}",
            store.is_file(),
            clean.out,
            clean.err,
            c1.out,
            c1.err
        ));
    }
    if failures.is_empty() {
        Ok(())
    } else {
        Err(format!("lake-cdn-check:\n  {}", failures.join("\n  ")))
    }
}
