//! spec 031 FR66: `lean --lake-worker`, the `lean` slean's `lake build` runs its modules in: Lean's
//! runtime set up once, as `lean` sets it up (slean-rt's fork server setup, spec 010 FR33), then one
//! request after another from standard input, each run in this process as a new `lean` with its
//! command line would run (`run_shell`), its standard output and error captured for the answer.
//! The process keeps what its runs import (spec 011 FR32's environment loader, Tier 1): a module
//! whose imports another module's run already made gets that environment back, and one importing
//! more modules after them extends it in memory (FR31), instead of every module importing alone.
//!
//! `lean --lake-worker <MiB>`: past that much anonymous memory (every run's imported environment
//! stays, `leakEnv`) the worker says so in its answer (`"retire": true`) and ends after it.
//!
//! The protocol, on the worker's standard input and output: once set up, the worker writes the line
//! `ready`; then a request is one JSON line
//! `{"id": N, "argv": [ARG, ...], "cwd": DIR, "env": [[NAME, VALUE], ...]}` (`argv` without the
//! program's name); its answer one JSON line
//! `{"id": N, "exit": CODE, "stdout": LEN, "stderr": LEN, "retire": BOOL}`
//! followed by the standard output's `LEN` bytes and the standard error's, or
//! `{"id": N, "declined": WHY}`, and the build runs `lean` itself. Declined: a request whose `env`
//! names a variable the worker's environment (the build's, from when the build started it) holds
//! otherwise (the runtime read `LEAN_PATH` once, at its setup), and a command line with an option
//! that changes the process rather than the run ([`PROCESS_WIDE`]: plugins and dynamic libraries
//! stay loaded, the thread stack is the process's). A run that ends the process (`IO.Process.exit`)
//! ends the worker: the build runs the module again in a `lean` of its own. The worker ends at the
//! end of its input.

use serde_json::{Value as Json, json};
use std::io::{BufRead, Read, Seek, Write};
use std::os::fd::{AsFd, OwnedFd};

/// `lean --lake-worker`.
pub const FLAG: &str = "--lake-worker";

/// `lean --lake-worker`; returns the exit code.
pub fn main() -> i32 {
    // spec 011 FR32: each request's import in this process
    slean_olean_abi::reader::share_regions();
    // Native code of the packages, as the frontend loads it (spec 015 FR4), before the setup: the
    // children inherit it.
    crate::aot::load_from_env();
    slean_olean_abi::externs::set_olean_read_hook(crate::aot::note_import);
    // Each run returns its exit code here instead of ending the process (`lean` ends at the end of
    // its shell without collecting its garbage).
    slean_lean::meta_match::shell::return_at_the_end();
    if let Err(e) = slean_rt::startup::init_fork_server() {
        eprintln!("lean {FLAG}: {e}");
        return 1;
    }
    // The requests read and the answers written through descriptors of their own, not Rust's
    // standard streams, whose locks a child would inherit held.
    let (Ok(input), Ok(output)) = (
        nix::unistd::dup(std::io::stdin().as_fd()),
        nix::unistd::dup(std::io::stdout().as_fd()),
    ) else {
        return 1;
    };
    let input = std::io::BufReader::new(std::fs::File::from(input));
    let mut out = std::fs::File::from(output);
    if writeln!(out, "ready").is_err() {
        return 1;
    }
    for line in input.lines() {
        let Ok(line) = line else {
            return 1;
        };
        let (id, answer) = match serde_json::from_str::<Json>(&line) {
            Ok(req) => (req.get("id").cloned().unwrap_or(Json::Null), serve(&req)),
            Err(e) => (Json::Null, Err(format!("not a request: {e}"))),
        };
        // Every run's imported environment stays (`leakEnv`): past its memory budget the worker
        // says so in its answer and ends after it, and the build starts another.
        let retire = answer.is_ok() && anon_rss_mib().is_some_and(|m| m > rss_budget_mib());
        let written = match answer {
            Ok(ran) => writeln!(
                out,
                "{}",
                json!({"id": id, "exit": ran.exit, "stdout": ran.stdout.len(), "stderr": ran.stderr.len(), "retire": retire})
            )
            .and_then(|()| out.write_all(&ran.stdout))
            .and_then(|()| out.write_all(&ran.stderr)),
            Err(why) => writeln!(out, "{}", json!({"id": id, "declined": why})),
        };
        if written.is_err() {
            return 1;
        }
        if retire {
            return 0;
        }
    }
    0
}

/// The anonymous memory the worker holds, in MiB (`RssAnon` of /proc/self/status).
fn anon_rss_mib() -> Option<u64> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    let kib: u64 = status
        .lines()
        .find_map(|l| l.strip_prefix("RssAnon:"))?
        .trim()
        .trim_end_matches("kB")
        .trim()
        .parse()
        .ok()?;
    Some(kib / 1024)
}

/// The anonymous memory (MiB) past which the worker retires: the build's share, from its command line.
fn rss_budget_mib() -> u64 {
    // `lean --lake-worker <MiB>`: the build's share for this worker.
    std::env::args()
        .nth(2)
        .and_then(|a| a.parse().ok())
        .unwrap_or(1024)
}

/// What a request's `lean` did.
struct Ran {
    exit: i32,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}

/// Options that change the process rather than one run: such a request is declined.
const PROCESS_WIDE: &[&str] = &[
    "--plugin",
    "--load-dynlib",
    "--tstack",
    "-s",
    "--server",
    "--worker",
    "-W",
    "-S",
    "--run",
    "--stdin",
];

/// Runs the request `req` here; `Err` declines it.
fn serve(req: &Json) -> Result<Ran, String> {
    let strings = |v: Option<&Json>| -> Option<Vec<String>> {
        v?.as_array()?
            .iter()
            .map(|a| a.as_str().map(String::from))
            .collect()
    };
    let argv = strings(req.get("argv")).ok_or("no argv")?;
    let cwd = req.get("cwd").and_then(Json::as_str).ok_or("no cwd")?;
    for pair in req.get("env").and_then(Json::as_array).ok_or("no env")? {
        let pair = strings(Some(pair)).ok_or("a malformed variable")?;
        let [name, value] = &pair[..] else {
            return Err("a malformed variable".into());
        };
        if std::env::var_os(name).as_deref() != Some(std::ffi::OsStr::new(value)) {
            return Err(format!("{name} differs from the worker's"));
        }
    }
    if let Some(a) = argv.iter().find(|a| {
        PROCESS_WIDE
            .iter()
            .any(|o| a == o || a.strip_prefix(o).is_some_and(|r| r.starts_with('=')))
    }) {
        return Err(format!("{a} changes the process"));
    }
    let capture = |name: &str| {
        nix::sys::memfd::memfd_create(name, nix::sys::memfd::MFdFlags::MFD_CLOEXEC)
            .map(std::fs::File::from)
            .map_err(|e| format!("memfd_create: {e}"))
    };
    let (mut out, mut err) = (capture("stdout")?, capture("stderr")?);
    let null = std::fs::File::open("/dev/null").map_err(|e| format!("/dev/null: {e}"))?;
    let here = std::env::current_dir().map_err(|e| format!("cwd: {e}"))?;
    let saved = Saved::take().map_err(|e| format!("dup: {e}"))?;
    if nix::unistd::dup2_stdin(&null).is_err()
        || nix::unistd::dup2_stdout(&out).is_err()
        || nix::unistd::dup2_stderr(&err).is_err()
        || std::env::set_current_dir(cwd).is_err()
    {
        saved.restore();
        let _ = std::env::set_current_dir(&here);
        return Err("the run's streams or directory could not be set".into());
    }
    // spec 017 DEC-8: `--no-proof-cache`, as `lean` takes it before Lean's option parsing.
    let argv: Vec<String> = argv
        .into_iter()
        .filter(|a| {
            let off = a == "--no-proof-cache";
            if off {
                slean_lean::elab::proof_cache::disable();
            }
            !off
        })
        .collect();
    // As `lean` starts: initializers run when importing (the previous run's import, through
    // `withImporting`, turned them off at its end), and v4.34's process-global library-suggestion
    // caches start empty so one module's `localSymbolFrequencyMapRef` never leaks into the next
    // module's `.olean` (spec 031 FR66).
    slean_lean::data::util::importing_flag::enable_initializers_execution();
    slean_lean::server::library_suggestions::symbol_frequency::reset_caches();
    let exit = slean_rt::startup::run_shell(&argv);
    // The background saves of the library-search index, as `lean` writes them after its main.
    slean_lean::meta::exact_index::finish_saves();
    // What the run wrote is in the C library's buffers of its streams (the process's end flushes
    // them after a `lean`): into the run's files before the worker's streams come back.
    slean_rt::io::flush_std_streams();
    let _ = std::io::stdout().flush();
    let _ = std::io::stderr().flush();
    saved.restore();
    let _ = std::env::set_current_dir(&here);
    let read = |f: &mut std::fs::File| -> Result<Vec<u8>, String> {
        let mut v = Vec::new();
        f.rewind()
            .and_then(|_| f.read_to_end(&mut v))
            .map_err(|e| format!("reading the run's output: {e}"))?;
        Ok(v)
    };
    Ok(Ran {
        exit,
        stdout: read(&mut out)?,
        stderr: read(&mut err)?,
    })
}

/// The worker's standard streams, kept while a run has its own.
struct Saved {
    stdin: OwnedFd,
    stdout: OwnedFd,
    stderr: OwnedFd,
}

impl Saved {
    fn take() -> nix::Result<Saved> {
        Ok(Saved {
            stdin: nix::unistd::dup(std::io::stdin().as_fd())?,
            stdout: nix::unistd::dup(std::io::stdout().as_fd())?,
            stderr: nix::unistd::dup(std::io::stderr().as_fd())?,
        })
    }

    fn restore(self) {
        let _ = nix::unistd::dup2_stdin(&self.stdin);
        let _ = nix::unistd::dup2_stdout(&self.stdout);
        let _ = nix::unistd::dup2_stderr(&self.stderr);
    }
}
