//! `cargo xtask lake-cdn-check`: slean's `lake build` takes a dependency the CDN publishes instead
//! of building it (spec 035 FR16), and is Lean's own when the CDN is absent or broken (FR5).

use crate::util::{Args, repo_root};
use slean_oracle::toolchain::users_command;
use std::path::{Path, PathBuf};
use std::process::Command;

mod downloads;
mod read_while_installed;
mod several_packages;

/// `cargo xtask lake-cdn-check [--slean BIN] [--reference LAKE]`.
pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["slean", "reference"])?;
    run(&args)
}

pub const USAGE: &str = "  lake-cdn-check [--slean BIN] [--reference LAKE]
      Checks spec 035 FR16 and FR17 in generated workspaces: a git dependency of three modules,
      published to a local mirror (`cdn build`'s object and Lake files, `cdn publish --mirror`),
      and a workspace requiring it, and a second git dependency no object holds, at those
      revisions, cloned unbuilt (`lake update`). With SLEAN_CDN naming the mirror and SLEAN_PACK=0, slean's
      `lake build` must install the published dependency's modules (SLEAN_LOG=cdn) and build only
      the other dependency's and the workspace's own, and Lean's `lake build -v` must then replay
      the published one; a second build must fetch nothing (FR4: no network once built). With
      SLEAN_CDN=0 (fetching is on by default), with SLEAN_CDN naming a missing mirror, and with
      `lake build --no-cdn` and the mirror named (nothing fetched), slean's
      build must be Lean's, exit code, stdout and stderr (the workspace's directory as `<ws>`,
      durations and job numbers aside, lines in any order) (FR5). In native mode, the default
      (spec 017 FR45), the object must be installed as the dependency's package pack,
      `cdn.package.slean` (FR22), its Lake files not fetched (FR23: the pack holds them), no
      `.olean` file written, only the other dependency and the workspace built (the raw pack it made kept in the
      cache: FR24), and a second build must fetch and build nothing; its first build prefetches the
      object while the workspace is described (FR9), and after `lake clean` a build installs it
      again rather than building it (FR4), linking the raw pack the first install kept (FR24).
      An object of two packages lies in the directory of each: with `lake env`, `lean`, a program and
      `leanchecker` find the modules where stock Lean does, after one is edited, forged, deleted, updated
      or cleaned (FR22, spec 017 FR80).
      The dependency edited in its clone, a module of it failing, repaired, built by stock Lake and by
      slean again, is read and run after each build as with stock Lake alone (spec 017 DEC-12).
      An object of two packages lies in the directory of each: with `lake env`, `lean`, a program and
      `leanchecker` find the modules where stock Lean does, after one is edited, forged, deleted, updated
      or cleaned (FR22, spec 017 FR79).
      A `lean` that has imported the dependency reads its proofs while builds install it again, the same object and another
      (spec 017 FR83).
      A server that gives a file of the channel wrong, old, cut off, late or not at all, builds that
      download at once and builds killed meanwhile leave every build right (FR39). Nor does it matter where
      the workspace or the dependency says it keeps its files (spec 031 FR135).
      `lake update` brings a package called `mathlib` from the channel and tells its post-update hook alone not to download it, where the channel
      has what the manifest pins; else the hook hears of nothing (FR53). So does `lake exe cache get`, in the place of that package's own
      program, which runs in every other case (FR55).
      Where a project's `lean-toolchain` names one of slean's releases, or Lake was started as one, that's its Lean for `lake new`, `lake init`,
      `lake update` and whoever is asked for what others built; and `lake update` goes on with slean (spec 031 FR145).
      BIN is a slean toolchain's lake (default target/slean-toolchain/bin/lake), LAKE Lean's
      (default $LEAN_SYSROOT/bin/lake).
";

struct Outcome {
    code: i32,
    out: String,
    err: String,
}

/// `exe` with `args` in `dir`, whose environment says nothing of slean but `env`.
fn command_in(dir: &Path, exe: &Path, args: &[&str], env: &[(&str, &str)]) -> Command {
    let mut c = users_command(exe);
    c.args(args)
        .current_dir(dir)
        // No proof-term cache (spec 017 DEC-8), whose hits and misses would make the builds compared
        // here differ (spec 040 FR54's parity defaults).
        .env("SLEAN_PROOF_CACHE", "0")
        // No artifact cache (spec 031 FR60): a module another workspace of the check built would
        // be reused rather than built, and the builds compared here would differ.
        .env("LAKE_ARTIFACT_CACHE", "false")
        .envs(env.iter().copied());
    c
}

fn run_in(dir: &Path, exe: &Path, args: &[&str], env: &[(&str, &str)]) -> Result<Outcome, String> {
    let o = command_in(dir, exe, args, env)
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

/// The dependency's `Dep.Basic` and `Dep.Uses`, each stating what `Dep.limit` is: a build of the
/// second fails when they differ.
fn dep_basic(limit: u32) -> String {
    format!(
        "def Dep.greeting : String := \"hello from dep\"\n\ntheorem Dep.two : 1 + 1 = 2 := rfl\n\n\
         def Dep.limit : Nat := {limit}\n\ntheorem Dep.limit_eq : Dep.limit = {limit} := rfl\n"
    )
}

/// See [`dep_basic`].
fn dep_uses(limit: u32) -> String {
    format!(
        "import Dep.Basic\n\ntheorem Dep.uses : Dep.limit = {limit} := Dep.limit_eq\n\n\
         def Dep.next : Nat := Dep.limit + 1\n"
    )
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
    let reference = crate::util::stock_program(args.value("reference"), "lake")?;
    let scratch = repo_root().join("target/lake-cdn-check");
    let _ = std::fs::remove_dir_all(&scratch);
    let lean_toolchain = crate::util::TOOLCHAIN_FILE;
    // The dependency: a git repository of three modules.
    let dep = scratch.join("dep");
    write(&dep.join("lean-toolchain"), lean_toolchain)?;
    write(
        &dep.join("lakefile.toml"),
        "name = \"dep\"\nversion = \"0.1.0\"\ndefaultTargets = [\"Dep\"]\n\n[[lean_lib]]\nname = \"Dep\"\n",
    )?;
    write(&dep.join("Dep/Basic.lean"), &dep_basic(3))?;
    write(&dep.join("Dep/Uses.lean"), &dep_uses(3))?;
    write(&dep.join("Dep.lean"), "import Dep.Basic\nimport Dep.Uses\n")?;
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
        crate::cdn::build_project(&dep, &toolchain, &project, &scratch.join("out"))?;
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
    // FR4: installed from the mirror, only the workspace's own module built: with `.olean` files
    // (SLEAN_PACK=0), the install writes them back from the pack (FR22), which Lean's Lake then
    // replays.
    let ws = copy("cdn")?;
    let log = scratch.join("cdn.log");
    let log_s = format!("cdn={}", log.display());
    let env = [
        ("SLEAN_CDN", channel.as_str()),
        ("SLEAN_LOG", log_s.as_str()),
        ("XDG_CACHE_HOME", cache_s.as_str()),
        ("SLEAN_PACK", "0"),
    ];
    let first = run_in(&ws, &lake, &["build"], &env)?;
    let installed = std::fs::read_to_string(&log).unwrap_or_default();
    let ok = first.code == 0
        && first.out.contains("Built Consumer")
        && first.out.contains("Built Extra")
        && !first.out.contains("Built Dep")
        && installed.contains("installed 3 modules");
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
    // spec 017 FR45, spec 035 FR22: a native build gets the object as the dependency's package pack,
    // and no `.olean` file.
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
    // spec 035 FR23: the object holds its Lake files, so a native install never fetches them (the
    // builds above with SLEAN_PACK=0 did: their copy is dropped from the cache first).
    let lake_assets = || -> Vec<PathBuf> {
        let dir = cache.join("slean/cdn");
        std::fs::read_dir(&dir)
            .map(|rd| {
                rd.filter_map(|e| e.ok().map(|e| e.path()))
                    .filter(|p| p.to_string_lossy().ends_with(".lake.tar.zst"))
                    .collect()
            })
            .unwrap_or_default()
    };
    for a in lake_assets() {
        let _ = std::fs::remove_file(a);
    }
    let n1 = run_in(&native_ws, &lake, &["build"], &native_env)?;
    let in_pack = lake_assets().is_empty();
    let dep_lib = native_ws.join(".lake/packages/dep/.lake/build/lib/lean");
    let store = dep_lib.join(slean_pack::cdn::install::PACK_FILE);
    let loose = dep_lib.join("Dep/Basic.olean").exists() || dep_lib.join("Dep.olean").exists();
    let nlog = std::fs::read_to_string(&native_log).unwrap_or_default();
    let stored = n1.code == 0
        && n1.out.contains("Built Consumer")
        && n1.out.contains("Built Extra")
        && !n1.out.contains("Built Dep")
        && store.is_file()
        && !loose
        && in_pack
        && nlog.contains("installed")
        // spec 035 FR21: its assets fetched while the workspace was described.
        && nlog.contains("prefetched");
    println!(
        " 7. native, SLEAN_CDN           exit {}  {}",
        n1.code,
        if stored {
            "the dependency's package pack prefetched and installed without its Lake files, no `.olean` file written, only Extra and Consumer built"
        } else {
            "WRONG"
        }
    );
    if !stored {
        failures.push(format!(
            "native build with SLEAN_CDN (store {}, `.olean` files {loose}, Lake files not fetched {in_pack}):\n{}{}\nSLEAN_LOG=cdn:\n{nlog}",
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
    // spec 035 FR24: installed as a link to the raw pack the first native install kept in the
    // cache (one copy), not decoded again.
    let kept: Vec<PathBuf> = std::fs::read_dir(cache.join("slean/cdn"))
        .map(|rd| {
            rd.filter_map(|e| e.ok().map(|e| e.path()))
                .filter(|p| p.to_string_lossy().ends_with(".raw.slean"))
                .collect()
        })
        .unwrap_or_default();
    #[cfg(unix)]
    let linked = {
        use std::os::unix::fs::MetadataExt as _;
        let ino = |p: &Path| std::fs::metadata(p).map(|m| (m.dev(), m.ino())).ok();
        kept.len() == 1 && ino(&kept[0]).is_some() && ino(&kept[0]) == ino(&store)
    };
    #[cfg(not(unix))]
    let linked = kept.len() == 1;
    let refilled = clean.code == 0
        && c1.code == 0
        && c1.out.contains("Built Consumer")
        && c1.out.contains("Built Extra")
        && !c1.out.contains("Built Dep")
        && store.is_file()
        && linked
        && clog.contains("prefetched")
        && clog.contains("installed");
    println!(
        "10. native, lake clean, build   exit {}  {}",
        c1.code,
        if refilled {
            "the dependency's package pack prefetched and linked from the one the first install kept, not built"
        } else {
            "WRONG"
        }
    );
    if !refilled {
        failures.push(format!(
            "a native build after lake clean (store {}, linked from the kept pack {linked}, kept {kept:?}):\n{}{}\n{}{}\nSLEAN_LOG=cdn since the clean:\n{clog}",
            store.is_file(),
            clean.out,
            clean.err,
            c1.out,
            c1.err
        ));
    }
    // spec 017 FR76: what the installs left holds no addresses, in the workspace and in the caches.
    let found = crate::own_files::look_at(&[&native_ws, &cache], |_| false)?;
    println!(
        "    native: {} files looked at, {} with addresses",
        found.looked_at,
        found.wrong.len()
    );
    failures.extend(found.wrong);
    // 11. spec 031 FR123: the code of a dependency's `lakefile.lean` runs in each workspace that
    // requires it, though the CDN holds its modules: a target of the dependency prints an
    // environment variable's value, whether a file is there and a file's content, in two fresh
    // workspaces between which all three change. Each prints what stock Lake's build prints.
    // Red first: the second workspace took the first one's jobs from slean's cache.
    let asks = scratch.join("asks");
    let (flag, content) = (
        scratch.join("asks-flag.txt"),
        scratch.join("asks-content.txt"),
    );
    write(&asks.join("lean-toolchain"), lean_toolchain)?;
    write(&asks.join(".gitignore"), "/.lake\n")?;
    write(
        &asks.join("lakefile.lean"),
        &format!(
            "import Lake\nopen System Lake DSL\n\npackage asks\n\n@[default_target]\nlean_lib Asks where\n  extraDepTargets := #[`answers]\n\ntarget answers : Unit := Job.async do\n  logInfo s!\"answers: {{(← IO.getEnv \"LAKE_CHECK_VAR\").getD \"unset\"}} {{← FilePath.pathExists {flag:?}}} {{← IO.FS.readFile {content:?}}}\"\n"
        ),
    )?;
    write(&asks.join("Asks.lean"), "def Asks.n : Nat := 1\n")?;
    write(&content, "first")?;
    git(&asks, &["init", "-q", "."])?;
    git(&asks, &["add", "-A"])?;
    git(&asks, &["commit", "-q", "-m", "asks"])?;
    let asks_rev = git(&asks, &["rev-parse", "HEAD"])?;
    let project = format!("asks@{asks_rev}");
    let (object, lake_files) =
        crate::cdn::build_project(&asks, &toolchain, &project, &scratch.join("asks-out"))?;
    let asks_mirror = scratch.join("asks-mirror");
    crate::cdn::run(
        [
            "publish".to_string(),
            "--mirror".into(),
            asks_mirror.display().to_string(),
            "--object".into(),
            format!("{project}={}", object.display()),
            "--lake-files".into(),
            format!("{project}={}", lake_files.display()),
        ]
        .into_iter(),
    )?;
    let asks_channel = format!("file://{}/{tag}", asks_mirror.display());
    let solo = scratch.join("solo-template");
    write(&solo.join("lean-toolchain"), lean_toolchain)?;
    write(
        &solo.join("lakefile.toml"),
        &format!(
            "name = \"solo\"\ndefaultTargets = [\"Solo\"]\n\n[[require]]\nname = \"asks\"\ngit = \"{}\"\nrev = \"{asks_rev}\"\n\n[[lean_lib]]\nname = \"Solo\"\n",
            asks.display()
        ),
    )?;
    write(
        &solo.join("Solo.lean"),
        "import Asks\n\ndef Solo.n : Nat := Asks.n\n",
    )?;
    let up = run_in(&solo, &reference, &["update"], &[])?;
    if up.code != 0 {
        return Err(format!("lake update: {}{}", up.out, up.err));
    }
    let mut answered = Vec::new();
    for (name, exe) in [("slean", &lake), ("stock", &reference)] {
        let _ = std::fs::remove_file(&flag);
        for value in ["first", "second"] {
            write(&content, value)?;
            if value == "second" {
                write(&flag, "")?;
            }
            let d = scratch.join(format!("solo-{name}-{value}"));
            copy_tree(&solo, &d)?;
            let log = scratch.join(format!("solo-{name}-{value}.log"));
            let log_s = format!("cdn={}", log.display());
            let env = [
                ("SLEAN_CDN", asks_channel.as_str()),
                ("SLEAN_LOG", log_s.as_str()),
                ("XDG_CACHE_HOME", cache_s.as_str()),
                ("LAKE_CHECK_VAR", value),
            ];
            let o = run_in(&d, exe, &["build"], &env)?;
            let said = format!("answers: {value} {} {value}", value == "second");
            let ok = o.code == 0
                && o.out.contains(&said)
                && (name == "stock"
                    || (!o.out.contains("Built Asks")
                        && std::fs::read_to_string(&log)
                            .unwrap_or_default()
                            .contains("installed")));
            answered.push((name, value, ok, o));
        }
    }
    let each = answered.iter().all(|(_, _, ok, _)| *ok);
    println!(
        "11. a dependency's own code     {}",
        if each {
            "runs in each fresh workspace, as stock Lake's"
        } else {
            "WRONG"
        }
    );
    for (name, value, ok, o) in &answered {
        if !ok {
            failures.push(format!(
                "a dependency's code in a fresh workspace (spec 031 FR123), {name}'s build, everything it asks being {value}: exit {}\n{}{}",
                o.code, o.out, o.err
            ));
        }
    }
    // spec 017 DEC-12: the installed dependency edited in the workspace's clone. A module of it no
    // longer builds, is repaired, is built by stock Lake, then by slean again: after each build, what
    // `lean` reads of it and what the program runs, as with stock Lake alone. Red first: the module
    // that failed was read from the install's pack, and proved `False` beside the edited one it
    // imports, with no axiom; and what stock Lake had built was never read.
    let edited = ["edited", "edited-lean"].map(|name| -> Result<PathBuf, String> {
        let d = copy(name)?;
        let lakefile = d.join("lakefile.toml");
        let mut text = std::fs::read_to_string(&lakefile).map_err(|e| e.to_string())?;
        text.push_str("\n[[lean_exe]]\nname = \"show\"\nroot = \"Show\"\n");
        write(&lakefile, &text)?;
        write(
            &d.join("Show.lean"),
            "import Dep.Uses\ndef main : IO Unit := IO.println s!\"{Dep.next}\"\n",
        )?;
        write(
            &d.join("Probe.lean"),
            "import Dep.Uses\n#eval (Dep.limit, Dep.next)\n\
             theorem boom : False := absurd (Dep.uses.symm.trans Dep.limit_eq) (by decide)\n\
             #print axioms boom\nexample : Dep.next = 4 := by native_decide\n",
        )?;
        Ok(d)
    });
    let [edited, edited_lean] = edited;
    let (edited, edited_lean) = (edited?, edited_lean?);
    let edited_log = scratch.join("edited.log");
    let edited_log_s = format!("cdn={}", edited_log.display());
    let edited_env = [
        ("SLEAN_CDN", channel.as_str()),
        ("SLEAN_LOG", edited_log_s.as_str()),
        ("XDG_CACHE_HOME", cache_s.as_str()),
        ("LEAN_SYSROOT", sysroot_s.as_str()),
    ];
    let mut edited_wrong = Vec::new();
    // What the two modules state, and whether stock Lake builds the workspace installed from the CDN.
    for (basic, uses, stock) in [
        (3, 3, false),
        (4, 3, false),
        (4, 4, false),
        (5, 5, true),
        (5, 5, false),
        (6, 5, false),
        (6, 6, false),
    ] {
        let mut seen = Vec::new();
        for (ws, own, env) in [
            (&edited, stock, &edited_env[..]),
            (&edited_lean, true, &[][..]),
        ] {
            let dep = ws.join(".lake/packages/dep/Dep");
            write(&dep.join("Basic.lean"), &dep_basic(basic))?;
            write(&dep.join("Uses.lean"), &dep_uses(uses))?;
            let env = if own { &[][..] } else { env };
            let builder = if own { &reference } else { &lake };
            let built = run_in(ws, builder, &["build", "Consumer", "show"], env)?;
            // (always slean's `lean` on the one, whoever built it)
            let reader = if ws == &edited { &lake } else { &reference };
            let env = if ws == &edited { &edited_env[..] } else { env };
            let read = run_in(ws, reader, &["env", "lean", "Probe.lean"], env)?;
            let ran = run_in(ws, &ws.join(".lake/build/bin/show"), &[], &[])?;
            seen.push((built, read, ran));
        }
        let (ours, theirs) = (&seen[0], &seen[1]);
        if ours.0.code != theirs.0.code
            || !same(&ours.1, &edited, &theirs.1, &edited_lean)
            || (ours.0.code == 0 && ours.2.out != theirs.2.out)
        {
            edited_wrong.push(format!(
                "`Basic` at {basic}, `Uses` at {uses}, built by {}: exit {}, `lean`:\n{}{}the program: \
                 {}stock Lake alone: exit {}, `lean`:\n{}{}the program: {}",
                if stock { "stock Lake" } else { "slean" },
                ours.0.code,
                ours.1.out,
                ours.1.err,
                ours.2.out,
                theirs.0.code,
                theirs.1.out,
                theirs.1.err,
                theirs.2.out
            ));
        }
    }
    let installed = std::fs::read_to_string(&edited_log).unwrap_or_default();
    if !installed.contains("installed") {
        edited_wrong.push(format!("nothing installed:\n{installed}"));
    }
    println!(
        "12. an installed package edited         {}",
        if edited_wrong.is_empty() {
            "read and run as built by stock Lake, after each of seven builds"
        } else {
            "WRONG"
        }
    );
    failures.extend(edited_wrong);
    // 13. Downloads that come wrong, cut off, late or not at all (spec 035 FR39): see [`downloads`].
    let old = downloads::old_channel(&scratch, &toolchain, &dep, &rev)?;
    let now = mirror.join(&tag);
    let swapped = downloads::swapped_channel(&scratch, &toolchain, &now, &extra)?;
    let setting = downloads::Setting {
        lake: &lake,
        reference: &reference,
        scratch: &scratch,
        template: &template,
        channel: downloads::Channel { now, old, swapped },
    };
    let wrong = downloads::wrong(&setting)?;
    println!(
        "13. downloads wrong, cut, late or none {}",
        if wrong.is_empty() {
            "each build right, and the next one from the channel"
        } else {
            "WRONG"
        }
    );
    failures.extend(wrong);
    // 17. A `lean` that has imported a package while it's installed again: see [`read_while_installed`].
    let wrong = read_while_installed::wrong(&setting)?;
    println!(
        "17. installed while a lean reads it    {}",
        if wrong.is_empty() {
            "another file each time, and the proofs read as before"
        } else {
            "WRONG"
        }
    );
    failures.extend(wrong);
    // 14. A dependency another slean compiled or installed (spec 017 FR73): see [`downloads::another_slean`].
    let wrong = downloads::another_slean::wrong(&setting)?;
    println!(
        "14. a dependency of another slean's    {}",
        if wrong.is_empty() {
            "from the channel again, or compiled again, and read as stock Lake's"
        } else {
            "WRONG"
        }
    );
    failures.extend(wrong);
    // 15. Packages that say where they keep what they build (spec 031 FR135): see [`downloads::own_directories`].
    let wrong = downloads::own_directories::wrong(&setting)?;
    println!(
        "15. directories of a package's own     {}",
        if wrong.is_empty() {
            "from the channel where the package sets none, else compiled, as stock Lake's"
        } else {
            "WRONG"
        }
    );
    failures.extend(wrong);
    // 18. `lake update` where a package's own hook would download it (spec 035 FR53): see [`downloads::update_hook`].
    let wrong = downloads::update_hook::wrong(&setting)?;
    println!(
        "18. lake update, and Mathlib's hook    {}",
        if wrong.is_empty() {
            "it comes from the channel and the hook is told, else as stock Lake's"
        } else {
            "WRONG"
        }
    );
    failures.extend(wrong);
    // 19. `lake exe cache get` in a project whose `lean-toolchain` names slean (spec 035 FR55): see [`downloads::cache_get`].
    let wrong = downloads::cache_get::wrong(&setting)?;
    println!(
        "19. lake exe cache get                 {}",
        if wrong.is_empty() {
            "it comes from the channel where the file names slean, else as stock Lake's"
        } else {
            "WRONG"
        }
    );
    failures.extend(wrong);
    // 20. The names of slean's releases (spec 031 FR145): see [`downloads::own_names`].
    let wrong = downloads::own_names::wrong(&setting)?;
    println!(
        "20. slean's name for a toolchain       {}",
        if wrong.is_empty() {
            "as its Lean's, and a project goes on with slean"
        } else {
            "WRONG"
        }
    );
    failures.extend(wrong);
    // 16. An object of several packages, in the directory of each: see [`several_packages`].
    let wrong = several_packages::wrong(&lake, &reference, &toolchain, &scratch)?;
    println!(
        "16. one of several packages changed    {}",
        if wrong.is_empty() {
            "found and checked as built by stock Lake, after each of nine changes"
        } else {
            "WRONG"
        }
    );
    failures.extend(wrong);
    if failures.is_empty() {
        Ok(())
    } else {
        Err(format!("lake-cdn-check:\n  {}", failures.join("\n  ")))
    }
}
