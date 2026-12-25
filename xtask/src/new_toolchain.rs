//! `cargo xtask new-toolchain-check`: the first `import Lean` of a toolchain that was unpacked a moment ago takes no more
//! memory than the next one (spec 017 FR74), where nobody can say whether a file is still written: macOS, Docker's
//! overlay, tmpfs. It's asked in a tmpfs of the check's own, since the disks that slean is built and checked on can say
//! it, and nothing of this is seen there.
//!
//! (1.15.0 was nearly released with a first import that mapped Lean's library, 907 MB, anew at each of the many times that it
//! opened it, and read all of it each time: 11.6 GB at the peak with 3 threads, 16.9 GB with 16, where the next one takes 2.1.
//! GitHub's check of the Mac's archive saw it, and none on Linux did. `release verify` asks a release's archive under a bar of
//! its own, spec 035 FR5; this one asks before a landing.)

use crate::util::{Args, repo_root};
use slean_oracle::process::{Exit, Spec};
use slean_pack::install::CORE;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

pub const USAGE: &str = "  new-toolchain-check [--toolchain DIR]
      spec 017 FR74: `import Lean` in a toolchain that was unpacked a moment ago, its Lean core compact as a release
      ships it, with 3 threads and with 16, and once more some seconds later. The first may take half as much
      memory again as the second at its peak, and no more. All of it lies in a tmpfs of its own (3 GB), by `unshare`: on
      Linux. DIR is a slean toolchain (default target/slean-toolchain).
";

/// How much memory the first import may take, in hundredths of the second's. (99 to 101 where the library is mapped once, 565 and 799
/// where it was mapped and read each time that it was opened.)
const MOST: u64 = 150;

/// The threads of the two pairs of runs: a small laptop's, and as many as make a difference.
const THREADS: [&str; 2] = ["3", "16"];

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["toolchain", "at", "core"])?;
    let toolchain = args.value("toolchain").map(PathBuf::from);
    let toolchain = toolchain.unwrap_or_else(|| repo_root().join("target/slean-toolchain"));
    let toolchain = std::fs::canonicalize(&toolchain).map_err(|e| at(&toolchain, e))?;
    if let (Some(dir), Some(core)) = (args.value("at"), args.value("core")) {
        return measure(&toolchain, Path::new(dir), Path::new(core));
    }
    let dir = repo_root().join("target/new-toolchain-check");
    let _ = std::fs::remove_dir_all(&dir);
    let place = dir.join("place");
    std::fs::create_dir_all(&place).map_err(|e| at(&place, e))?;
    let core = dir.join(CORE);
    let packed = compact_core(&toolchain.join("lib/lean").join(CORE))?;
    std::fs::write(&core, packed).map_err(|e| at(&core, e))?;
    // The runs are another process's: what a process is said to have taken at its peak is never less than what the one took that started
    // it, and packing the core takes more than an import (3.5 GB).
    let own = std::env::current_exe().map_err(|e| e.to_string())?;
    let mut inside = Command::new("unshare");
    inside.args(["--user", "--map-root-user", "--mount", "--"]);
    inside.arg(own).args(["new-toolchain-check", "--toolchain"]);
    inside.arg(&toolchain).arg("--at").arg(&place);
    inside.arg("--core").arg(&core);
    let ended = inside.status().map_err(|e| format!("{inside:?}: {e}"))?;
    let _ = std::fs::remove_dir_all(&dir);
    match ended.success() {
        true => Ok(()),
        false => Err(format!("new-toolchain-check: its runs: {ended}")),
    }
}

fn at(path: &Path, e: std::io::Error) -> String {
    format!("{}: {e}", path.display())
}

/// The runs in `dir`, where a tmpfs is mounted, whose files nobody can say of whether they're still written. `packed` is the compact Lean core.
fn measure(toolchain: &Path, dir: &Path, packed: &Path) -> Result<(), String> {
    crate::release::mount_memory(dir, "4g")?;
    let (tc, work) = (dir.join("toolchain"), dir.join("work"));
    slean_oracle::fetch::link_tree(toolchain, &tc)?;
    std::fs::create_dir_all(work.join("home")).map_err(|e| at(&work, e))?;
    let file = work.join("ImportLean.lean");
    std::fs::write(&file, "import Lean\n").map_err(|e| at(&file, e))?;
    let core = tc.join("lib/lean").join(CORE);
    let mut wrong = Vec::new();
    for threads in THREADS {
        // (a new file in its place, as an archive's is: the one before stays another process's)
        std::fs::remove_file(&core).map_err(|e| at(&core, e))?;
        std::fs::copy(packed, &core).map_err(|e| at(&core, e))?;
        let told = slean_olean::file::open(&core).map_err(|e| at(&core, e))?;
        if told.told() != slean_olean::file::Told::None {
            let told = told.told();
            return Err(format!(
                "{}: {told:?}: this file system says of a new file whether it's written, so that nothing is asked here",
                dir.display()
            ));
        }
        let first = import(&tc, &work, threads)?;
        std::thread::sleep(slean_base::file::SETTLED + Duration::from_secs(1));
        let next = import(&tc, &work, threads)?;
        let says = format!(
            "{threads} threads: {} MiB at the peak right after unpacking, {} MiB some seconds later",
            first >> 10,
            next >> 10
        );
        println!("new-toolchain-check: {says}");
        if first * 100 > next * MOST {
            wrong.push(says);
        }
    }
    match wrong.is_empty() {
        true => Ok(()),
        false => Err(format!(
            "new-toolchain-check: the first import takes more than {MOST}% of the next one's memory (spec 017 FR74):\n{}",
            wrong.join("\n")
        )),
    }
}

/// The Lean core at `core` in its compact encoding, as a release's archive has it: itself, or made of the raw pack that a first read left.
fn compact_core(core: &Path) -> Result<Vec<u8>, String> {
    if slean_pack::install::is_compact_file(core).map_err(|e| e.to_string())? {
        return std::fs::read(core).map_err(|e| at(core, e));
    }
    let raw = slean_pack::install::open(core).map_err(|e| e.to_string())?;
    slean_pack::compact::encode(&raw, 3).map_err(|e| format!("{}: {e}", core.display()))
}

/// The most memory (KiB) that `import Lean` by the toolchain `tc` takes at once.
fn import(tc: &Path, work: &Path, threads: &str) -> Result<u64, String> {
    let mut spec = Spec::new(tc.join("bin/lean"), work).arg("ImportLean.lean");
    spec = slean_oracle::toolchain::clean_env(spec)
        .env("HOME", work.join("home"))
        .env("LEAN_NUM_THREADS", threads)
        .env("SLEAN_CDN", "0")
        .timeout(Duration::from_secs(300));
    let log = work.join("log.txt");
    let ran = slean_oracle::process::run(&spec, &log)?;
    let said = std::fs::read_to_string(&log).map_err(|e| at(&log, e))?;
    if ran.usage.max_rss_kb == 0 {
        return Err(
            "this system doesn't say how much memory a program took: nothing is asked here".into(),
        );
    }
    match (&ran.exit, said.trim().is_empty()) {
        // (stopped at what any program of a check may take: more than enough to say it)
        (Exit::Code(0), true) | (Exit::Memory, _) => Ok(ran.usage.max_rss_kb),
        (exit, _) => Err(format!("{}: {exit:?}\n{said}", spec.display())),
    }
}
