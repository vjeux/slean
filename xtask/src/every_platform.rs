//! `cargo xtask release every-platform` (spec 035 FR42): the archive of every platform for a release, made by one x86-64 Linux
//! machine: Linux's ordinary toolchain, whose library all of them take, and the platforms beside it, each by a list of xtask's own
//! commands ([`commands`]), one process after the other, whose output goes into logs. The platforms' programs are compiled while the
//! ordinary one builds the library, which goes into their toolchains once they're linked. (A machine that hasn't room for all of them
//! makes one after another.)

use crate::platform::Platform;
use crate::release::Tag;
use crate::util::{self, Args};
use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;
use std::time::Instant;

pub const USAGE: &str = "  release every-platform [--tag TAG] [--only P,P,...] [--rehearse] [--apart]
      Makes every platform's archive of TAG from the commit checked out, on an x86-64 Linux machine with the release image
      (spec 035 FR42), into target/out/<platform>; the logs and how long each step took lie in target/out/logs. Linux's
      ordinary toolchain, whose library all of them take, is made as well, unless it's there. Apple Silicon's archive has to wait for a Mac:
      its part ends with what `release elsewhere train --from target/out/darwin_aarch64` sends there, and makes the archive when
      it's started again once the counts are back (`--only darwin_aarch64`). --only: these platforms. --rehearse: a look at
      whether all of that works for the commit: Apple Silicon's archive is made without a profile, Windows' is checked in wine.
      (The tag is one that no release has, where none is given.) --apart: in a checkout of this commit's own, which goes at the end,
      and nothing in target/ changes. The cycle does both for `main`, for Windows and Apple Silicon.
";

/// Linux's ordinary toolchain, whose library every platform takes, with the objects that programs link of it for each.
pub(crate) const ORDINARY: &str = "target/slean-ordinary";

/// What makes it, in `target/slean-toolchain`.
const MAKES_ORDINARY: &str = "slean --library-from-source --every-platform";

/// Where the archives go, a directory for each platform.
const OUT: &str = "target/out";

/// What the commands depend on beside the platform.
struct How<'a> {
    tag: &'a str,
    /// The run is no release's.
    rehearses: bool,
    /// A Mac's counts are there for Apple Silicon's profile.
    has_counts: bool,
    processors: usize,
    /// What runs ARM Linux's programs here.
    emulator: String,
}

/// The arguments in `line`, a word each.
fn words(line: String) -> Vec<String> {
    line.split_whitespace().map(String::from).collect()
}

/// The commands of xtask's that make the archive of `platform`, each with a name.
fn commands(platform: Platform, how: &How) -> Vec<(&'static str, Vec<String>)> {
    let (p, tag) = (platform.informal(), how.tag);
    let from = format!("--library-from {ORDINARY}");
    let out = format!("--out {OUT}/{p}");
    if platform == Platform::Linux {
        let jobs = how.processors.min(64);
        return vec![
            ("build", words(format!("slean --pgo {from} --jobs {jobs}"))),
            (
                "pack",
                words(format!(
                    "release build --tag {tag} --toolchain target/slean-pgo-toolchain {out}"
                )),
            ),
        ];
    }
    let pack = |profile: &str, of: &str| {
        let line = format!(
            "release build --platform {p} --tag {tag} --profile {profile} --toolchain target/slean{of}-{p}-toolchain {out}"
        );
        ("pack", words(line))
    };
    let untrained = || {
        let build = words(format!("slean --platform {p} --lto {from}"));
        vec![("build", build), pack("release", "")]
    };
    let instrumented = || {
        let line = format!("slean --platform {p} --pgo-generate {from}");
        ("build-to-train", words(line))
    };
    let by_profile = |counts: String| {
        let profile = format!("target/{p}.profdata");
        let use_it = format!("slean --platform {p} --pgo-use {profile} {from}");
        [
            (
                "profile",
                words(format!("release profile {counts} --out {profile}")),
            ),
            ("build", words(use_it)),
            pack("pgo", "-pgo"),
        ]
    };
    let to_train = format!("target/slean-pgo-gen-{p}-toolchain");
    let tests = "--elab-tests target/lean4/tests/elab";
    match platform {
        Platform::Windows if how.rehearses => {
            let archive = Tag::parse(tag).map(|t| t.archive(platform));
            let archive = format!("{OUT}/{p}/{}", archive.unwrap_or_default());
            let check = words(format!("release verify --emulated {archive}"));
            let mut all = untrained();
            all.push(("check-in-wine", check));
            all
        }
        Platform::LinuxAarch64 => {
            let counts = format!("target/counts-{p}");
            let jobs = (how.processors * 7 / 8).max(1);
            let mut train = words(format!(
                "release train {to_train} {tests} --out {counts} --jobs {jobs} --run-with"
            ));
            train.push(how.emulator.clone());
            let mut all = vec![instrumented(), ("train", train)];
            all.extend(by_profile(counts));
            all
        }
        Platform::DarwinAarch64 if how.has_counts => by_profile(format!("{OUT}/{p}/counts")).into(),
        Platform::DarwinAarch64 if !how.rehearses => {
            let line = format!("release pack-training {to_train} --platform {p} {tests} {out}");
            vec![instrumented(), ("pack-training", words(line))]
        }
        _ => untrained(),
    }
}

/// What ran, how long, and how it ended, for all of a run.
struct Ran<'a> {
    root: &'a Path,
    started: Instant,
    /// Of each command: whose it is and what it's called, when it began, how long it took (seconds), whether it ended well.
    all: Mutex<Vec<(String, u64, u64, bool)>>,
}

impl Ran<'_> {
    /// Runs xtask with `args` as `name`, its output into a log of that name; the log's end where it goes wrong. It may hold as many GiB of what
    /// this command has taken as `gives` says, or takes its own.
    fn command(&self, name: &str, args: &[String], gives: Option<u64>) -> Result<(), String> {
        let logs = self.root.join(OUT).join("logs");
        let log = logs.join(format!("{name}.log"));
        let why = |e: std::io::Error| format!("{}: {e}", log.display());
        std::fs::create_dir_all(&logs).map_err(why)?;
        let file = std::fs::File::create(&log).map_err(why)?;
        let began = self.started.elapsed().as_secs();
        let this = std::env::current_exe().map_err(|e| format!("current executable: {e}"))?;
        let mut xtask = Command::new(this);
        xtask.args(args).current_dir(self.root);
        if let Some(gib) = gives {
            slean_oracle::room::give(&mut xtask, gib);
        }
        crate::release::names_no_path_here(&mut xtask, self.root)?;
        let status = xtask
            .stderr(file.try_clone().map_err(why)?)
            .stdout(file)
            .status()
            .map_err(|e| format!("xtask {}: {e}", args.join(" ")))?;
        let took = self.started.elapsed().as_secs() - began;
        let ended = (name.to_string(), began, took, status.success());
        eprintln!("release every-platform: {}", line(&ended));
        let mut all = self.all.lock().unwrap_or_else(|e| e.into_inner());
        all.push(ended);
        drop(all);
        if status.success() {
            return Ok(());
        }
        let said = std::fs::read(&log).map_err(why)?;
        Err(format!(
            "`xtask {}`: {status}; {}:\n{}",
            args.join(" "),
            log.display(),
            what_went_wrong(&String::from_utf8_lossy(&said))
        ))
    }
}

/// The end of `log`, what a command said that went wrong, and before it every name that its linker didn't find: each of these takes several lines there, so the last ones have only some.
fn what_went_wrong(log: &str) -> String {
    let lacks = log
        .lines()
        .filter_map(|l| l.split_once("undefined symbol: "));
    let lacks: BTreeSet<&str> = lacks.map(|(_, name)| name.trim()).collect();
    let lacks = match lacks.is_empty() {
        true => String::new(),
        false => {
            let names = Vec::from_iter(lacks).join(", ");
            format!(
                "nobody has {names} (for macOS: {})\n",
                crate::kit::MACOS_NAMES
            )
        }
    };
    let lines: Vec<&str> = log.lines().collect();
    lacks + &lines[lines.len().saturating_sub(15)..].join("\n")
}

/// The line of a command in the table of times.
fn line((name, began, took, well): &(String, u64, u64, bool)) -> String {
    let mark = if *well { "" } else { ", went wrong" };
    format!("{name}: {took} s, there after {} s{mark}", began + took)
}

/// Whether this machine has all that the cycle's rehearsal takes, for the tree at `root`: the compiler and linker, Windows' and Apple Silicon's headers and libraries, and wine, each pinned. (A machine that is asked to rehearse and
/// hasn't these, or can't get them, would call `main` wrong.)
pub(crate) fn can_rehearse(root: &Path) -> bool {
    let kits = [Platform::Windows, Platform::DarwinAarch64];
    let all = |platform: &Platform| crate::kit::is_there(root, *platform).is_ok();
    Platform::host() == Some(Platform::Linux)
        && kits.iter().all(all)
        && crate::kit::wine(root).is_ok()
}

/// Does what `given` asks for in a checkout of HEAD of its own, and that goes again: everything is made in `target/`, where the checks beside this one have the toolchain that they run.
fn apart(root: &Path, given: &[String]) -> Result<(), String> {
    let tree = root.join("target/every-platform");
    let gone = || {
        crate::corpus::prepare::remove(&tree)?;
        crate::git::out(root, &["worktree", "prune"]).map(drop)
    };
    gone()?;
    util::worktree_of_head(root, &tree)?;
    let given: Vec<&str> = given.iter().map(String::as_str).collect();
    let cargo = ["build", "--profile", "xtask", "-p", "xtask"];
    let done = util::done(Path::new("cargo"), &cargo, &tree)
        .and_then(|()| util::done(&tree.join("target/xtask/xtask"), &given, &tree));
    done.and(gone())
}

/// Whether `dir` is a toolchain of `sources` with the library's objects for every platform in it.
pub(crate) fn is_ordinary(dir: &Path, sources: &str) -> bool {
    util::check_build_stamp(dir, sources).is_ok() && crate::library_src::has_archives(dir)
}

pub fn run(args: &Args, given: &[String]) -> Result<(), String> {
    let root = util::repo_root();
    if Platform::host() != Some(Platform::Linux) {
        return Err("release every-platform: on x86-64 Linux alone (spec 035 FR42)".into());
    }
    let of_nobody = format!("v{}-slean.0.0.0", slean_base::lean_release::VERSION);
    let tag = match args.value("tag") {
        Some(tag) => tag,
        None if args.has("rehearse") => &of_nobody,
        None => return Err("release every-platform: --tag TAG".into()),
    };
    Tag::parse(tag)?;
    if args.has("apart") {
        let given = given.iter().filter(|word| *word != "--apart");
        return apart(&root, &given.cloned().collect::<Vec<_>>());
    }
    let platforms: Vec<Platform> = match args.value("only") {
        None => Platform::ALL.to_vec(),
        Some(names) => {
            let one = |name: &str| Platform::parse(name).ok_or(format!("--only: {name}?"));
            names
                .split(',')
                .map(|n| one(n.trim()))
                .collect::<Result<_, _>>()?
        }
    };
    crate::tcb::lean_sources(&root)?;
    // (what's missing on this machine is said now, and not when hours have been spent)
    let mut emulator = String::new();
    for platform in platforms.iter().filter(|p| **p != Platform::Linux) {
        crate::kit::is_there(&root, *platform)?;
        if *platform == Platform::LinuxAarch64 {
            emulator = crate::kit::emulator(&root)?;
        }
        if *platform == Platform::Windows && args.has("rehearse") {
            crate::kit::wine(&root)?;
        }
    }
    let processors = slean_oracle::machine::cpus();
    let counts = Path::new(OUT).join("darwin_aarch64/counts");
    let how = How {
        tag,
        rehearses: args.has("rehearse"),
        has_counts: root.join(counts).is_dir(),
        processors,
        emulator,
    };
    let ran = Ran {
        root: &root,
        started: Instant::now(),
        all: Mutex::new(Vec::new()),
    };
    let ordinary = root.join(ORDINARY);
    let making = match is_ordinary(&ordinary, &util::source_key(&root)?) {
        true => None,
        // (the others' `slean --library-from` waits for that, once it has linked)
        false => Some(crate::library_src::being_made(&ordinary)?),
    };
    let is_new = making.is_some();
    let make_ordinary = || match making {
        None => Ok(()),
        Some(making) => {
            ran.command("ordinary", &words(MAKES_ORDINARY.into()), None)?;
            crate::library_src::put(&root.join("target/slean-toolchain"), &ordinary)?;
            drop(making);
            Ok(())
        }
    };
    // (measured: five side by side take up to 95 GB; the ordinary one is linked without LTO and takes little beside them)
    let room = slean_oracle::room::take(19 * slean_oracle::room::GIB, platforms.len());
    let beside = processors >= 96 && room.at_once == platforms.len();
    // (one after the other, each takes its own. Beside the others each may have its two links at once: the five don't come to theirs together)
    let _room = beside.then_some(room);
    let gives = beside.then_some(48);
    let make = |platform: Platform| {
        for (what, its) in commands(platform, &how) {
            ran.command(&format!("{}-{what}", platform.informal()), &its, gives)?;
        }
        Ok(())
    };
    let made: Vec<Result<(), String>> = if beside {
        slean_base::sync::scope(|s| {
            let ours = |p: Platform| {
                let line = format!(
                    "release xtask --platform {p} --out {OUT}/{p}",
                    p = p.informal()
                );
                ran.command(&format!("{}-xtask", p.informal()), &words(line), None)
            };
            let others = platforms.iter().filter(|p| **p != Platform::Linux);
            let ours: Vec<_> = others.map(|p| s.spawn(move || ours(*p))).collect();
            // (the library's own `lean` first and by itself: beside five other builds it's there two minutes later, and everything
            // waits for that library in the end)
            let programs = words(format!("{MAKES_ORDINARY} --programs-only"));
            if is_new && let Err(e) = ran.command("ordinary-programs", &programs, None) {
                return vec![Err(e)];
            }
            let library = s.spawn(make_ordinary);
            let all: Vec<_> = platforms.iter().map(|p| s.spawn(|| make(*p))).collect();
            let ended = |t: slean_base::thread::ScopedJoinHandle<_>| {
                t.join().unwrap_or(Err("a thread of it panicked".into()))
            };
            let library = ended(library);
            let all: Vec<_> = ours.into_iter().chain(all).map(ended).collect();
            // (without its library every other one is wrong, too, and says less)
            match library {
                Err(e) => vec![Err(e)],
                Ok(()) => all,
            }
        })
    } else {
        make_ordinary()?;
        platforms.iter().map(|p| make(*p)).collect()
    };
    let mut table = String::new();
    for ended in ran.all.lock().unwrap_or_else(|e| e.into_inner()).iter() {
        let _ = writeln!(table, "{}", line(ended));
    }
    let times: PathBuf = root.join(OUT).join("logs/times.txt");
    std::fs::write(&times, &table).map_err(|e| format!("{}: {e}", times.display()))?;
    print!("{table}");
    let wrong: Vec<String> = made.into_iter().filter_map(Result::err).collect();
    if !wrong.is_empty() {
        return Err(wrong.join("\n\n"));
    }
    let waits = platforms.contains(&Platform::DarwinAarch64) && !how.has_counts && !how.rehearses;
    println!(
        "release every-platform: {} in {} s{}",
        root.join(OUT).display(),
        ran.started.elapsed().as_secs(),
        if waits {
            "; Apple Silicon's waits for its training: `release elsewhere train --from target/out/darwin_aarch64`"
        } else {
            ""
        }
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR57: a command that went wrong says every name that its linker didn't find, and how it ended. (Of five names of macOS's the last
    /// lines had two.)
    #[test]
    fn what_a_linker_lacks_is_said_whole() {
        let lacks = |name: &str| {
            format!(
                "  ld64.lld: error: undefined symbol: {name}\n  >>> referenced by a.o\n  >>> referenced by b.o\n  >>> referenced by c.o\n\n"
            )
        };
        let names = ["_b", "_a", "_c", "_a", "_d"];
        let log = names.map(lacks).concat() + "error: could not compile `slean-os`\n";
        let said = what_went_wrong(&log);
        assert!(
            said.starts_with("nobody has _a, _b, _c, _d (for macOS: "),
            "{said}"
        );
        assert!(
            said.ends_with("\nerror: could not compile `slean-os`"),
            "{said}"
        );
        assert_eq!(said.lines().count(), 16);
        assert_eq!(what_went_wrong("one\ntwo\n"), "one\ntwo");
    }

    /// spec 035 FR42: which commands make each platform's archive: Linux and ARM's Linux are trained here, Apple Silicon's waits for a
    /// Mac's counts, the Intel Mac and Windows have no profile; a rehearsal waits for nothing, and looks at Windows' archive.
    #[test]
    fn a_platform_s_archive_is_made_by_its_commands() {
        let said = |platform: Platform, rehearses: bool, has_counts: bool| {
            let how = How {
                tag: "v4.36.0-slean.9.9.9",
                rehearses,
                has_counts,
                processors: 128,
                emulator: "/e/qemu -L /e/root".into(),
            };
            let all = commands(platform, &how);
            let line = |(name, args): &(&str, Vec<String>)| format!("{name}: {}", args.join(" "));
            all.iter().map(line).collect::<Vec<_>>()
        };
        let from = "--library-from target/slean-ordinary";
        let tag = "--tag v4.36.0-slean.9.9.9";
        assert_eq!(
            said(Platform::Linux, false, false),
            [
                format!("build: slean --pgo {from} --jobs 64"),
                format!(
                    "pack: release build {tag} --toolchain target/slean-pgo-toolchain --out target/out/linux"
                ),
            ]
        );
        let tests = "--elab-tests target/lean4/tests/elab";
        let trained = |p: &str, counts: &str| {
            [
                format!("profile: release profile {counts} --out target/{p}.profdata"),
                format!("build: slean --platform {p} --pgo-use target/{p}.profdata {from}"),
                format!(
                    "pack: release build --platform {p} {tag} --profile pgo --toolchain target/slean-pgo-{p}-toolchain --out target/out/{p}"
                ),
            ]
        };
        let arm = said(Platform::LinuxAarch64, false, false);
        assert_eq!(
            arm[..2],
            [
                format!("build-to-train: slean --platform linux_aarch64 --pgo-generate {from}"),
                format!(
                    "train: release train target/slean-pgo-gen-linux_aarch64-toolchain {tests} --out target/counts-linux_aarch64 --jobs 112 --run-with /e/qemu -L /e/root"
                ),
            ]
        );
        assert_eq!(
            arm[2..],
            trained("linux_aarch64", "target/counts-linux_aarch64")
        );
        let silicon = Platform::DarwinAarch64;
        assert_eq!(
            said(silicon, false, false),
            [
                format!("build-to-train: slean --platform darwin_aarch64 --pgo-generate {from}"),
                format!(
                    "pack-training: release pack-training target/slean-pgo-gen-darwin_aarch64-toolchain --platform darwin_aarch64 {tests} --out target/out/darwin_aarch64"
                ),
            ]
        );
        assert_eq!(
            said(silicon, false, true),
            trained("darwin_aarch64", "target/out/darwin_aarch64/counts")
        );
        let untrained = |p: &str| {
            [
                format!("build: slean --platform {p} --lto {from}"),
                format!(
                    "pack: release build --platform {p} {tag} --profile release --toolchain target/slean-{p}-toolchain --out target/out/{p}"
                ),
            ]
        };
        assert_eq!(said(Platform::Darwin, false, false), untrained("darwin"));
        assert_eq!(said(silicon, true, false), untrained("darwin_aarch64"));
        assert_eq!(said(Platform::Windows, false, false), untrained("windows"));
        let rehearsed = said(Platform::Windows, true, false);
        assert_eq!(rehearsed[..2], untrained("windows"));
        assert_eq!(
            rehearsed[2..],
            [
                "check-in-wine: release verify --emulated target/out/windows/slean-4.36.0-slean.9.9.9-windows.tar.zst"
            ]
        );
    }
}
