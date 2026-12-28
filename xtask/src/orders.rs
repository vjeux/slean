//! spec 035 FR52: the tests of what slean's threads read of one another without a lock, run on an ARM processor before a release for it: `release build` compiles them
//! for the platform and lays them beside its archive (`orders-<platform>.tar.zst`, no part of it), and `release verify` runs them there for some minutes.
//!
//! An x86 processor shows each thread's writes to the others in their order. An ARM one doesn't have to, so that a fence that lacks can't be seen on any machine that
//! slean is made on, whatever runs there. What says that none lacks is reading, a search through all orders and `loom` (spec 010 FR116); this is the run besides.
//! (By alloc-proof's program for an ARM machine: its two controls, and its rounds.)

use crate::platform::Platform;
use slean_oracle::process::{Exit, Spec};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Arc;
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering, Ordering::*, fence};
use std::time::{Duration, Instant};

pub const USAGE: &str = "  release orders FILE [--minutes N] [--toolchain DIR]
      Runs the test programs in FILE, orders-<platform>.tar.zst, which `release build --platform P` lays beside ARM's archives, on a machine
      of that platform, as `release verify` does with the one beside its archive (spec 035 FR52): two controls that have to show something on
      such a processor, and the tests of slean's threads again and again, for N minutes (10) and one round at least.
      --toolchain: then its `lean` and its `leanchecker` some times, too, as there.
";

/// A program of tests.
struct Tests {
    /// Its name in the pack.
    name: &'static str,
    package: &'static str,
    /// Cargo's words for it.
    target: &'static [&'static str],
    /// Which of its tests are run.
    filter: &'static str,
    /// Its words for a first look at whether it runs at all ([`looked_at`]).
    look: &'static [&'static str],
    /// How often in a round.
    times: usize,
}

/// All of them. (On four processors the first takes 52 s, the second 3, and that one has the test that's made for just these fences.)
const PROGRAMS: [Tests; 3] = [
    Tests {
        name: "desks_apart",
        package: "slean-rt-core",
        target: &["--test", "desks_apart"],
        filter: "each_case_says_what_it_has_to",
        look: &["--exact", "case", "--nocapture"],
        times: 1,
    },
    Tests {
        name: "slean_base",
        package: "slean-base",
        target: &["--lib"],
        filter: "desks::tests::",
        look: &["desks::tests::"],
        times: 12,
    },
    Tests {
        name: "slean_os",
        package: "slean-os",
        target: &["--lib"],
        filter: "lend::",
        look: &["lend::"],
        times: 1,
    },
];

/// How many threads the tests get, whatever the processor count: with one for each processor nobody waits for one, and an old value is gone before it's read.
const THREADS: usize = 16;

/// How long the rounds take, unless told otherwise.
pub const MINUTES: u64 = 10;

/// Whether an archive for `platform` has these tests beside it.
pub fn is_for(platform: Platform) -> bool {
    !platform.is_x86_64()
}

/// Their pack for `platform`, beside its archive. (No name that an archive's could be taken for: the check on GitHub names that one by `slean-*`.)
pub fn name(platform: Platform) -> String {
    format!("orders-{}.tar.zst", platform.informal())
}

/// Compiles the tests for `platform` with `cargo`, which is told how, and packs them in `out`.
pub fn build(
    out: &Path,
    platform: Platform,
    cargo: impl Fn() -> Result<Command, String>,
) -> Result<(), String> {
    let mut files: Vec<(&str, Vec<u8>)> = vec![];
    for its in &PROGRAMS {
        let mut cargo = cargo()?;
        cargo.args(["test", "--release", "-p", its.package]);
        cargo.args(its.target);
        cargo.args(["--no-run", "--target", platform.triple()]);
        let what = format!("cargo test -p {} --no-run", its.package);
        let made = cargo
            .arg("--message-format=json-render-diagnostics")
            .output();
        let made = made.map_err(|e| format!("{what}: {e}"))?;
        let program = tests_program(&String::from_utf8_lossy(&made.stdout));
        let program = program.filter(|_| made.status.success()).ok_or_else(|| {
            let said = String::from_utf8_lossy(&made.stderr);
            format!("{what}: {}: {said}", made.status)
        })?;
        // (with the names of its functions: a stack says little without them)
        let bytes = std::fs::read(&program).map_err(|e| format!("{}: {e}", program.display()))?;
        files.push((its.name, bytes));
    }
    pack(&files, &out.join(name(platform)))
}

/// The program that cargo made of a crate's tests, by what it said in JSON.
fn tests_program(said: &str) -> Option<PathBuf> {
    let lines = said.lines();
    let mut all = lines.filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok());
    all.find_map(|said| {
        let is = said["profile"]["test"] == true;
        let program = said["executable"].as_str().filter(|_| is);
        program.map(PathBuf::from)
    })
}

/// Writes the programs `files` into the pack `to`.
fn pack(files: &[(&str, Vec<u8>)], to: &Path) -> Result<(), String> {
    let write = || -> std::io::Result<()> {
        let into = zstd::stream::write::Encoder::new(std::fs::File::create(to)?, 12)?;
        let mut tar = tar::Builder::new(into);
        for (name, bytes) in files {
            let mut head = tar::Header::new_gnu();
            head.set_size(bytes.len() as u64);
            head.set_mode(0o755);
            tar.append_data(&mut head, name, &bytes[..])?;
        }
        tar.into_inner()?.finish()?.sync_all()
    };
    write().map_err(|e| format!("{}: {e}", to.display()))
}

/// Unpacks `file` into `dir`: an error unless it has all programs.
fn unpack(file: &Path, dir: &Path) -> Result<(), String> {
    let why = |e: std::io::Error| format!("{}: {e} (spec 035 FR52)", file.display());
    let from = std::fs::File::open(file).map_err(why)?;
    let from = zstd::stream::read::Decoder::new(from).map_err(why)?;
    tar::Archive::new(from).unpack(dir).map_err(why)?;
    let mut all = PROGRAMS.iter();
    match all.find(|t| !dir.join(t.name).is_file()) {
        Some(t) => Err(format!("{}: no {} in it", file.display(), t.name)),
        None => Ok(()),
    }
}

/// `release orders`.
pub fn run(args: &crate::util::Args) -> Result<(), String> {
    let file = args.positional.first();
    let file = Path::new(file.ok_or("release orders: name the file")?);
    let minutes = args.value("minutes").map(str::parse).transpose();
    let minutes: Option<u64> = minutes.map_err(|e| format!("--minutes: {e}"))?;
    let dir = std::env::temp_dir().join(format!("slean-orders-{}", std::process::id()));
    let minutes = minutes.unwrap_or(MINUTES);
    let ran = match args.value("toolchain").map(Path::new) {
        Some(toolchain) => verified(file, &dir, toolchain, &dir.join("home"), minutes),
        None => check(file, &dir, minutes),
    };
    let _ = std::fs::remove_dir_all(&dir);
    ran?.iter().for_each(|line| println!("{line}"));
    Ok(())
}

/// The step of `release verify`: runs the tests in the pack `file` for so many minutes in the new directory `dir`, and then programs of `toolchain`, whose cache is in `home`: what it says of them. An
/// error where one is wrong.
pub fn verified(
    file: &Path,
    dir: &Path,
    toolchain: &Path,
    home: &Path,
    minutes: u64,
) -> Result<Vec<String>, String> {
    let mut said = check(file, dir, minutes)?;
    said.push(again_and_again(toolchain, home, &dir.join("at/lean"))?);
    Ok(said)
}

/// The step of `release verify --emulated`. An emulator's threads see one another's writes as this machine's do, so nothing is learned of the orders there; but that each program
/// starts, and that some of its tests are right, is seen before a machine of the platform's own is asked. (An emulator keeps no limit of addresses, which two of the cases need.)
pub fn looked_at(file: &Path, dir: &Path) -> Result<Vec<String>, String> {
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    unpack(file, dir)?;
    let mut names = vec![];
    for its in &PROGRAMS {
        let spec = spec(
            &dir.join(its.name),
            its.look,
            &dir.join("at").join(its.name),
        )?;
        // (a case ends its process by itself, and says so)
        let is_right = |said: &str| ran_some(said) || said.contains("END of queue");
        if let Some(why) = wrong(&spec.env("DESKS_CASE", "queue"), is_right)? {
            return Err(format!(
                "orders: {} `{}` is wrong: {why}",
                its.name,
                its.look.join(" ")
            ));
        }
        names.push(its.name);
    }
    Ok(vec![format!(
        "ok: the tests of what threads read of one another without a lock start ({}); a processor's orders are asked where it is one (spec 035 FR52)",
        names.join(", ")
    )])
}

/// Runs the tests in the pack `file` for so many minutes in the new directory `dir`: what there is to say of it.
fn check(file: &Path, dir: &Path, minutes: u64) -> Result<Vec<String>, String> {
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    unpack(file, dir)?;
    let mut said = controls(3_000_000, 3_000)?;
    let all = slean_oracle::machine::cpus();
    let from = Instant::now();
    let (rounds, runs) = rounds(dir, Duration::from_secs(60 * minutes))?;
    let names = PROGRAMS.map(|t| t.name);
    said.push(format!(
        "ok: the tests of what threads read of one another without a lock ({}): {runs} runs in {rounds} round(s) with {THREADS} threads on {all} processors, {:.0} s \
         (spec 035 FR52)",
        names.join(", "),
        from.elapsed().as_secs_f64()
    ));
    Ok(said)
}

/// What the tests are held against: two things that a processor may show, and that it has to show here, or else the rounds say little of a fence that lacks; and the same two with
/// what forbids them, which none may show. They're tried `sees` and `finds` times.
fn controls(sees: u32, finds: u32) -> Result<Vec<String>, String> {
    let words = u64::from(finds) * 2 * WORDS as u64;
    let all = [
        (
            "two threads write a word each and read the other's, and neither sees it",
            neither_sees(sees, false),
            neither_sees(sees, true),
            sees.into(),
        ),
        (
            "a thread is told that a value is there, and finds the old one",
            finds_an_old_one(finds, Relaxed, Relaxed),
            finds_an_old_one(finds, Release, Acquire),
            words,
        ),
    ];
    let is = std::env::consts::ARCH;
    let mut said = vec![];
    for (what, shown, forbidden, of) in all {
        if forbidden > 0 {
            return Err(format!(
                "orders: {what}, {forbidden} times of {of}, although a fence forbids it: this control isn't right, or this processor (spec 035 FR52)"
            ));
        }
        said.push(match shown {
            0 => format!("note: orders: NOT SHOWN on this processor ({is}) in {of} tries: {what}. So the tests say little of a fence that lacks"),
            n => format!("ok: orders: this processor ({is}) shows it, {n} times of {of}, and with a fence never: {what}"),
        });
    }
    Ok(said)
}

/// A value on a cache line of its own, whatever the processor.
#[repr(align(256))]
struct Apart<T>(T);

/// Two threads write a word each and read the other's: in how many rounds neither saw what the other one had written.
fn neither_sees(rounds: u32, is_fenced: bool) -> u64 {
    let zero = || Apart(AtomicU32::new(0));
    let [word, at, said] = [(); 3].map(|()| [zero(), zero()]);
    let one = Arc::new(move |me: usize, round: u32| {
        // (both there, then a few steps apart, another number each time)
        at[me].0.store(round, Release);
        while at[1 - me].0.load(Acquire) < round {
            std::hint::spin_loop();
        }
        for _ in 0..(round.wrapping_mul(2_654_435_761) >> (27 + me as u32)) {
            std::hint::spin_loop();
        }
        word[me].0.store(round, Relaxed);
        if is_fenced {
            fence(SeqCst);
        }
        let sees = word[1 - me].0.load(Relaxed) == round;
        said[me].0.store(2 * round + u32::from(!sees), Release);
        // (the next round begins once both have said what they saw)
        loop {
            let its = said[1 - me].0.load(Acquire);
            if its >= 2 * round {
                return !sees && its == 2 * round + 1;
            }
            std::hint::spin_loop();
        }
    });
    let its = one.clone();
    let other = move || (1..=rounds).for_each(|round| _ = its(1, round));
    let other = slean_base::thread::spawn(other);
    let both = (1..=rounds).filter(|round| one(0, *round)).count();
    other.join().expect("the other thread");
    both as u64
}

/// How many values a thread writes in each round of [`finds_an_old_one`].
const WORDS: usize = 1 << 10;

/// A thread writes many values, and says of each that it's there; two others go by that: how often they found an old one.
fn finds_an_old_one(rounds: u32, says: Ordering, asks: Ordering) -> u64 {
    let value = |_| (Apart(AtomicU64::new(0)), Apart(AtomicU32::new(0)));
    let all: Arc<Vec<_>> = Arc::new((0..WORDS).map(value).collect());
    let reads = |all: Arc<Vec<(Apart<AtomicU64>, Apart<AtomicU32>)>>| {
        slean_base::thread::spawn(move || {
            let mut old = 0;
            for round in 1..=rounds {
                for (value, there) in all.iter() {
                    let is = loop {
                        let is = there.0.load(asks);
                        if is >= round {
                            break is;
                        }
                        std::hint::spin_loop();
                    };
                    old += u64::from(value.0.load(Relaxed) < is.into());
                }
            }
            old
        })
    };
    let others = [reads(all.clone()), reads(all.clone())];
    for round in 1..=rounds {
        for (value, there) in all.iter() {
            value.0.store(round.into(), Relaxed);
            there.0.store(round, says);
        }
    }
    let old = others.map(|other| other.join().expect("a thread that reads"));
    old.iter().sum()
}

/// `program` with `args` in the directory `at`, with [`THREADS`] threads, whatever it's asked for.
fn spec(program: &Path, args: &[&str], at: &Path) -> Result<Spec, String> {
    std::fs::create_dir_all(at).map_err(|e| format!("{}: {e}", at.display()))?;
    let threads = THREADS.to_string();
    let mut spec = Spec::new(program, at)
        .args(args)
        .env("LEAN_NUM_THREADS", &threads)
        .env("DESKS_THREADS", &threads)
        .timeout(Duration::from_secs(900));
    // (a case that stands still is ended by the test itself, after two minutes, which then says which one it is)
    spec.stall_after = Duration::from_secs(300);
    Ok(spec)
}

/// Runs `spec`: how it ended and the last of what it said, unless it ended well and `is_right` by what it said.
fn wrong(spec: &Spec, is_right: impl Fn(&str) -> bool) -> Result<Option<String>, String> {
    let log = spec.cwd.join("said.txt");
    let ran = slean_oracle::process::run(spec, &log)?;
    let said = std::fs::read(&log).map_err(|e| format!("{}: {e}", log.display()))?;
    let said = String::from_utf8_lossy(&said);
    if ran.exit == Exit::Code(0) && is_right(&said) {
        return Ok(None);
    }
    let stacks = spec.cwd.join(slean_oracle::process::TIMEOUT_STACKS_FILE);
    let stacks = std::fs::read_to_string(stacks).unwrap_or_default();
    let lines: Vec<&str> = said.lines().filter(|l| !l.trim().is_empty()).collect();
    let last = lines[lines.len().saturating_sub(400)..].join("\n    ");
    Ok(Some(format!(
        "{}. It said:\n    {last}\n{stacks}",
        ran.exit
    )))
}

/// Whether a program of tests says that they were right, and that there was one: a filter that finds none ends well, too.
fn ran_some(said: &str) -> bool {
    let ok = said.lines().find(|l| l.starts_with("test result: ok. "));
    ok.is_some_and(|l| !l.contains(" ok. 0 passed"))
}

/// How many threads this process's user and its group may have, by what the system says: a case that was refused one is told from a fault by that.
fn threads_allowed() -> String {
    let limits = std::fs::read_to_string("/proc/self/limits").unwrap_or_default();
    let of_user = limits.lines().find_map(|l| l.strip_prefix("Max processes"));
    let of_user = of_user.and_then(|l| l.split_whitespace().next());
    let group = std::fs::read_to_string("/proc/self/cgroup").unwrap_or_default();
    let group = group.lines().find_map(|l| l.strip_prefix("0::"));
    let of_group = format!("/sys/fs/cgroup{}/pids.max", group.unwrap_or("/"));
    let of_group = std::fs::read_to_string(of_group).unwrap_or_default();
    let of_group = Some(of_group.trim()).filter(|n| !n.is_empty());
    if cfg!(target_os = "macos") {
        let all = ["kern.num_taskthreads", "kern.num_threads"];
        let said = Command::new("/usr/sbin/sysctl").args(all).output();
        let said = said.map_or(vec![], |o| o.stdout);
        let said = String::from_utf8_lossy(&said).trim().replace('\n', ", ");
        return format!("threads that a process and all may have: {said}");
    }
    let [user, group] = [of_user, of_group].map(|n| n.unwrap_or("(it isn't said how many)"));
    format!("this user may have {user} threads, and this group {group}")
}

/// Rounds of the tests in `dir` for `time`, one of all at least: how many there were, and how many runs. The first that's wrong ends them.
fn rounds(dir: &Path, time: Duration) -> Result<(usize, usize), String> {
    let from = Instant::now();
    let allowed = threads_allowed();
    eprintln!("release orders: {allowed}");
    let (mut round, mut runs) = (0, 0);
    while round == 0 || from.elapsed() < time {
        for its in &PROGRAMS {
            let program = dir.join(its.name);
            let spec = spec(&program, &[its.filter], &dir.join("at").join(its.name))?;
            for again in 0..its.times {
                if round + again > 0 && from.elapsed() >= time {
                    break;
                }
                runs += 1;
                if let Some(why) = wrong(&spec, ran_some)? {
                    return Err(format!(
                        "orders: {} `{}` is wrong on this processor, in run {runs} after {} s, with {THREADS} threads ({allowed}; spec 035 FR52): {why}",
                        its.name,
                        its.filter,
                        from.elapsed().as_secs()
                    ));
                }
            }
        }
        round += 1;
        let secs = from.elapsed().as_secs();
        eprintln!("release orders: round {round}: {runs} runs, none wrong, {secs} s");
    }
    Ok((round, runs))
}

/// Programs of `toolchain` that start, stop and wake threads all the time, again and again in the directory `at`: the step that it was.
fn again_and_again(toolchain: &Path, home: &Path, at: &Path) -> Result<String, String> {
    let from = Instant::now();
    std::fs::create_dir_all(at).map_err(|e| format!("{}: {e}", at.display()))?;
    let file = at.join("ImportLean.lean");
    std::fs::write(&file, "import Lean\n").map_err(|e| format!("{}: {e}", file.display()))?;
    let bin = toolchain.join("bin");
    let path = format!("{}:/usr/bin:/bin", bin.display());
    let all = [
        ("lean", &["ImportLean.lean"][..], 20),
        ("leanchecker", &["--fresh", "Init.Core"][..], 5),
    ];
    for (program, args, times) in all {
        let spec = spec(&bin.join(program), args, at)?;
        let spec = spec.env("PATH", &path).env("HOME", home);
        for i in 1..=times {
            if let Some(why) = wrong(&spec, |said| said.trim().is_empty())? {
                return Err(format!(
                    "orders: `{program} {}` is wrong on this processor, the {i}th time of {times}, with {THREADS} threads (spec 035 FR52): {why}",
                    args.join(" ")
                ));
            }
        }
    }
    let said =
        all.map(|(program, args, times)| format!("`{program} {}` {times} times", args.join(" ")));
    Ok(format!(
        "ok: {} with {THREADS} threads, each time right, {:.0} s (spec 035 FR52)",
        said.join(", "),
        from.elapsed().as_secs_f64()
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 035 FR52: ARM's archives have these tests beside them, and no other. And each test that's named is one that there is.
    #[test]
    fn arm_s_archives_have_the_tests_of_orders_beside_them() {
        let has: Vec<_> = Platform::ALL.into_iter().filter(|p| is_for(*p)).collect();
        assert_eq!(has, [Platform::LinuxAarch64, Platform::DarwinAarch64]);
        assert_eq!(name(has[0]), "orders-linux_aarch64.tar.zst");
        let apart = include_str!("../../engines/slean-rt-core/tests/desks_apart.rs");
        assert!(apart.contains(&format!("fn {}()", PROGRAMS[0].filter)));
        // (and it goes by the number that it's told, and has the case of the first look)
        assert!(apart.contains("\"DESKS_THREADS\"") && apart.contains("\"queue\" => {"));
        let desks = include_str!("../../engines/slean-base/src/desks.rs");
        assert!(desks.contains("\nmod tests {\n"));
        let lend = include_str!("../../engines/slean-os/src/lend.rs");
        assert!(lend.contains("\nmod tests {\n"));
        let said = "{\"executable\":null,\"profile\":{\"test\":false}}\nwords\n\
                    {\"executable\":\"/a\",\"profile\":{\"test\":false}}\n{\"executable\":\"/b\",\"profile\":{\"test\":true}}";
        assert_eq!(tests_program(said), Some("/b".into()));
    }

    /// spec 035 FR52: with a fence, or by Release and Acquire, no processor shows either control; one that isn't shown without is said, and is no error.
    #[test]
    fn what_a_fence_forbids_is_never_seen() {
        assert_eq!(neither_sees(20_000, true), 0);
        assert_eq!(finds_an_old_one(50, Release, Acquire), 0);
        let said = controls(20_000, 50).unwrap();
        assert_eq!(said.len(), 2);
        assert!(
            said.iter()
                .all(|s| s.starts_with("ok: ") || s.contains("NOT SHOWN"))
        );
    }

    /// spec 035 FR52: a round is right if each program ends well and ran a test; the first that doesn't is named, with what it said. A pack without one of them is refused.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_program_that_is_wrong_or_runs_nothing_ends_the_rounds() {
        let dir = std::env::temp_dir().join(format!("slean-orders-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let platform = Platform::LinuxAarch64;
        let (file, at) = (dir.join(name(platform)), dir.join("unpacked"));
        let of = |base: &str, names: &[&'static str]| {
            // (the shell's programs in the place of the tests')
            let right = "#!/bin/sh\necho 'test result: ok. 1 passed; 0 failed'\n";
            let does = |name: &str| match name {
                "slean_base" => format!("#!/bin/sh\n{base}\n"),
                _ => right.to_string(),
            };
            let files: Vec<_> = names.iter().map(|n| (*n, does(n).into_bytes())).collect();
            let _ = std::fs::remove_dir_all(&at);
            pack(&files, &file).unwrap();
            unpack(&file, &at)?;
            rounds(&at, Duration::ZERO)
        };
        let names = PROGRAMS.map(|t| t.name);
        // (each program once: the time was over from the start)
        let well = "echo \"test result: ok. $LEAN_NUM_THREADS passed; $DESKS_THREADS\"";
        assert_eq!(of(well, &names), Ok((1, 3)));
        for (does, why) in [
            (
                "echo 'a case, 16 threads: stands still'; exit 101",
                "stands still",
            ),
            ("echo 'test result: ok. 0 passed; 0 failed'", "0 passed"),
            ("true", "exit code 0"),
            ("kill -9 $$", "signal 9"),
        ] {
            let e = of(does, &names).unwrap_err();
            assert!(
                e.contains("slean_base `desks::tests::`") && e.contains(why),
                "{e}"
            );
        }
        let e = of(well, &names[..2]).unwrap_err();
        assert!(e.contains("no slean_os in it"), "{e}");
        let _ = std::fs::remove_dir_all(&dir);
    }
}
