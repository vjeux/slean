//! `slean --build-worker SOCKET` (spec 030 FR20): the `lean` a build runs for each module, kept
//! warm. The process starts as the `lean` executable does (Lean's runtime and modules initialized,
//! the search path from `LEAN_PATH`, initializers enabled, the task manager), once; then it runs
//! jobs from a Unix socket, one at a time. A job is the command line a build would start `lean`
//! with, run as `lean_main` runs it after its own start (the shell's option processing, then
//! `shellMain`, whose exit code is returned instead of ending the process), with the process's
//! standard output and error taken for the job, so that the build reads the same output, exit
//! code and files as from a `lean` it spawns, without the process start.
//!
//! A job the worker would not run as a new `lean` does is declined, and the build spawns `lean`:
//! an environment other than the worker's (the worker is started with the build's), and options
//! that change the process for the jobs after it (threads, stack, memory, timeout, the
//! profiler's process-wide times, plugins and dynamic libraries, a server, `--run`) or that the
//! worker does not read (`--stdin`, dependency listings, LLVM, incremental snapshots).
//!
//! The protocol, one job after another on a connection: the job, one JSON line
//! `{"args": [...], "env": [[name, value], ...], "cwd": "..."}`; the answer, one JSON line
//! `{"code": N, "stdout": LEN, "stderr": LEN}` followed by the standard output's and the standard
//! error's bytes, or `{"declined": "why"}`. `{"stop": true}` ends the worker.

use lean_obj::closure::Closure;
use lean_obj::{LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::prelude::*;
use serde_json::{Value as Json, json};
use std::io::{BufRead, BufReader, Read, Seek, Write};
use std::os::unix::net::UnixListener;
use std::path::PathBuf;
use std::sync::OnceLock;

static SOCKET: OnceLock<PathBuf> = OnceLock::new();

/// `slean --build-worker SOCKET`; returns the exit code.
pub fn main(args: &[String]) -> i32 {
    let [socket] = args else {
        eprintln!("usage: slean --build-worker SOCKET");
        return 2;
    };
    let _ = SOCKET.set(PathBuf::from(socket));
    crate::verify_batch::link_ports();
    // Native code of the packages, as the frontend loads it (spec 015 FR4).
    slean_build::aot::load_from_env();
    slean_olean_abi::externs::set_olean_read_hook(slean_build::aot::note_import);
    let cargs = vec![std::ffi::CString::new("slean").expect("no NUL")];
    lean_obj::lean_main::run_lean_main_with_args(cargs, crate::verify_batch::init, serve_main)
}

fn serve_main(_args: Obj) -> Result<Obj, Obj> {
    // The module files the jobs read, read once (`SLEAN_BUILD_WORKER_KEEP_PARTS=0` reads them
    // for every job, as new processes do).
    if std::env::var_os("SLEAN_BUILD_WORKER_KEEP_PARTS").is_none_or(|v| v != "0") {
        slean_env::module_data::kept_parts::keep_read_parts();
    }
    let path = SOCKET.get().expect("set before Lean starts");
    let _ = std::fs::remove_file(path);
    let listener = match UnixListener::bind(path) {
        Ok(l) => l,
        Err(e) => {
            eprintln!("slean --build-worker: {}: {e}", path.display());
            return Ok(Obj::boxed(1));
        }
    };
    // Ready: the pool that started the worker reads this line, then connects.
    println!("ready");
    let _ = std::io::stdout().flush();
    for conn in listener.incoming() {
        let Ok(conn) = conn else { continue };
        let Ok(read) = conn.try_clone() else { continue };
        let mut reader = BufReader::new(read);
        let mut writer = conn;
        loop {
            let mut line = String::new();
            match reader.read_line(&mut line) {
                Ok(0) | Err(_) => break,
                Ok(_) => {}
            }
            let reply = match serde_json::from_str::<Json>(&line) {
                Ok(v) if v.get("stop").is_some() => {
                    let _ = std::fs::remove_file(path);
                    return Ok(Obj::boxed(0));
                }
                Ok(v) => run_job(&v),
                Err(e) => Reply::Declined(format!("not a job: {e}")),
            };
            if write_reply(&mut writer, &reply).is_err() {
                break;
            }
        }
    }
    Ok(Obj::boxed(0))
}

enum Reply {
    Ran {
        code: u32,
        stdout: Vec<u8>,
        stderr: Vec<u8>,
    },
    Declined(String),
}

fn write_reply(w: &mut impl Write, r: &Reply) -> std::io::Result<()> {
    match r {
        Reply::Ran {
            code,
            stdout,
            stderr,
        } => {
            writeln!(
                w,
                "{}",
                json!({"code": code, "stdout": stdout.len(), "stderr": stderr.len()})
            )?;
            w.write_all(stdout)?;
            w.write_all(stderr)?;
        }
        Reply::Declined(why) => writeln!(w, "{}", json!({ "declined": why }))?,
    }
    w.flush()
}

fn run_job(job: &Json) -> Reply {
    let strings = |v: Option<&Json>| -> Vec<String> {
        v.and_then(Json::as_array)
            .map(|a| {
                a.iter()
                    .filter_map(|s| s.as_str().map(str::to_string))
                    .collect()
            })
            .unwrap_or_default()
    };
    let args = strings(job.get("args"));
    // The environment `lean` would get is the worker's own: a job that sets a variable to
    // another value goes to a new `lean`.
    for pair in job
        .get("env")
        .and_then(Json::as_array)
        .into_iter()
        .flatten()
    {
        let (Some(name), Some(value)) = (
            pair.get(0).and_then(Json::as_str),
            pair.get(1).and_then(Json::as_str),
        ) else {
            return Reply::Declined("a malformed environment variable".into());
        };
        if std::env::var_os(name).as_deref() != Some(std::ffi::OsStr::new(value)) {
            return Reply::Declined(format!("{name} differs from the worker's"));
        }
    }
    let parsed = match parse(&args) {
        Ok(p) => p,
        Err(why) => return Reply::Declined(why),
    };
    if let Some(cwd) = job.get("cwd").and_then(Json::as_str)
        && std::env::set_current_dir(cwd).is_err()
    {
        return Reply::Declined(format!("cannot enter {cwd}"));
    }
    let capture = match Capture::start() {
        Ok(c) => c,
        Err(e) => return Reply::Declined(format!("cannot take the output: {e}")),
    };
    let code = run_lean(&parsed);
    match capture.finish() {
        Ok((stdout, stderr)) => Reply::Ran {
            code,
            stdout,
            stderr,
        },
        Err(e) => Reply::Declined(format!("lost the output: {e}")),
    }
}

/// A command line as `lean_main` reads it: its options in order, then the other arguments.
struct Parsed {
    opts: Vec<(char, Option<String>)>,
    rest: Vec<String>,
}

/// `getopt_long`'s reading of `lean`'s command line (src/util/shell.cpp's `g_opt_str` and
/// `g_long_options`), for the options a build passes; `Err` names an option the worker does not
/// take (see the module's documentation).
fn parse(args: &[String]) -> Result<Parsed, String> {
    let mut opts = Vec::new();
    let mut rest = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let a = &args[i];
        if a == "--" {
            rest.extend(args[i + 1..].iter().cloned());
            break;
        }
        if let Some(long) = a.strip_prefix("--") {
            let (name, value) = match long.split_once('=') {
                Some((n, v)) => (n, Some(v.to_string())),
                None => (long, None),
            };
            // `required_argument`: `--name=value` or `--name value`.
            let mut required = |c: char, value: Option<String>| -> Result<(), String> {
                let v = match value {
                    Some(v) => v,
                    None => {
                        i += 1;
                        args.get(i)
                            .cloned()
                            .ok_or(format!("--{name} needs a value"))?
                    }
                };
                opts.push((c, Some(v)));
                Ok(())
            };
            match name {
                "setup" => required('u', value)?,
                "root" => required('R', value)?,
                "trust" => required('t', value)?,
                "error" => required('E', value)?,
                "json" if value.is_none() => opts.push(('J', None)),
                "quiet" if value.is_none() => opts.push(('q', None)),
                // `optional_argument`: only `--name=value` gives a value.
                "o" => opts.push(('o', value)),
                "i" => opts.push(('i', value)),
                "c" => opts.push(('c', value)),
                other => return Err(format!("option --{other}")),
            }
        } else if a.len() > 1 && a.starts_with('-') {
            let c = a[1..].chars().next().expect("a character");
            let attached = &a[1 + c.len_utf8()..];
            match c {
                'D' | 'o' | 'i' | 'c' | 'R' | 't' | 'E' => {
                    let v = if attached.is_empty() {
                        i += 1;
                        args.get(i).cloned().ok_or(format!("-{c} needs a value"))?
                    } else {
                        attached.to_string()
                    };
                    if c == 'D' {
                        let name = v.split('=').next().unwrap_or("");
                        // Process-wide: the profiler's times add up over jobs, and `maxMemory`
                        // and `timeout` set limits for the whole process (`shellMain`).
                        if name.starts_with("profiler") || name == "maxMemory" || name == "timeout"
                        {
                            return Err(format!("option -D{name}"));
                        }
                    }
                    opts.push((c, Some(v)));
                }
                'q' if attached.is_empty() => opts.push(('q', None)),
                _ => return Err(format!("option -{c}")),
            }
        } else {
            rest.push(a.clone());
        }
        i += 1;
    }
    Ok(Parsed { opts, rest })
}

/// The job as `lean_main` runs a command line after its start: the options through the shell's
/// own `process` (an option it rejects ends with its code), then `shellMain`; an uncaught `IO`
/// error is printed with a newline and ends with code 1, as `lean_main` reports it.
fn run_lean(p: &Parsed) -> u32 {
    // Each import (`withImporting`) clears the flag, which a new process sets once at its start.
    slean_data::util::importing_flag::enable_initializers_execution();
    let mut sopts = slean_meta_match::shell::mk_shell_options(Obj::boxed(0));
    for (c, arg) in &p.opts {
        let arg = match arg {
            Some(a) => LOption::some(LString::new(a)),
            None => LOption::none(),
        };
        sopts = match slean_meta_match::shell::process(sopts, *c, arg) {
            Ok(s) => s,
            Err(code) => return code.get(),
        };
    }
    let args = lean_types::List::from_vec(p.rest.iter().map(|a| LString::new(a)).collect());
    let code = match slean_meta_match::shell::shell_main_code(args, sopts) {
        Ok(code) => code,
        Err(e) => {
            let msg = lean_calls::init::system::io_error::to_string(e);
            eprintln!("{}", msg.as_str());
            1
        }
    };
    // spec 027 FR7: the library-search indexes the run saves in the background are written
    // before the job is answered, as before a `lean` process exits.
    slean_meta::exact_index::finish_saves();
    code
}

/// The process's standard output and error, taken into files for a job.
struct Capture {
    saved_out: std::os::fd::OwnedFd,
    saved_err: std::os::fd::OwnedFd,
    out: std::fs::File,
    err: std::fs::File,
}

impl Capture {
    fn start() -> std::io::Result<Capture> {
        flush_all();
        let dir = std::env::temp_dir().join(format!("slean-build-worker-{}", std::process::id()));
        std::fs::create_dir_all(&dir)?;
        let file = |name: &str| {
            std::fs::OpenOptions::new()
                .read(true)
                .write(true)
                .create(true)
                .truncate(true)
                .open(dir.join(name))
        };
        let (out, err) = (file("stdout")?, file("stderr")?);
        let saved_out = nix::unistd::dup(std::io::stdout())?;
        let saved_err = nix::unistd::dup(std::io::stderr())?;
        nix::unistd::dup2_stdout(&out)?;
        nix::unistd::dup2_stderr(&err)?;
        Ok(Capture {
            saved_out,
            saved_err,
            out,
            err,
        })
    }

    fn finish(mut self) -> std::io::Result<(Vec<u8>, Vec<u8>)> {
        flush_all();
        nix::unistd::dup2_stdout(&self.saved_out)?;
        nix::unistd::dup2_stderr(&self.saved_err)?;
        let read = |f: &mut std::fs::File| -> std::io::Result<Vec<u8>> {
            f.seek(std::io::SeekFrom::Start(0))?;
            let mut v = Vec::new();
            f.read_to_end(&mut v)?;
            Ok(v)
        };
        Ok((read(&mut self.out)?, read(&mut self.err)?))
    }
}

/// Everything written so far to the standard output and error, by Lean's streams and Rust's.
fn flush_all() {
    let _ = std::io::stdout().flush();
    let _ = std::io::stderr().flush();
    for stream in [
        lean_calls::init::system::io::get_stdout(),
        lean_calls::init::system::io::get_stderr(),
    ] {
        use lean_types::init::system::io::StreamApi;
        let act = stream.flush().clone();
        let _ = lean_obj::closure::decode_est_out(Closure::cast_ref(&act).apply1(Obj::boxed(0)));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(s: &str) -> Vec<String> {
        s.split_whitespace().map(str::to_string).collect()
    }

    /// spec 030 FR20: a build's command line, read as `getopt_long` reads it.
    #[test]
    fn reads_a_builds_command_line() {
        let p = parse(&args(
            "-DautoImplicit=false -D linter.all=true M.lean -o M.olean -i M.ilean -c M.c --setup M.setup.json --json",
        ))
        .unwrap();
        assert_eq!(p.rest, vec!["M.lean"]);
        let opts: Vec<(char, Option<&str>)> =
            p.opts.iter().map(|(c, v)| (*c, v.as_deref())).collect();
        assert_eq!(
            opts,
            vec![
                ('D', Some("autoImplicit=false")),
                ('D', Some("linter.all=true")),
                ('o', Some("M.olean")),
                ('i', Some("M.ilean")),
                ('c', Some("M.c")),
                ('u', Some("M.setup.json")),
                ('J', None),
            ]
        );
    }

    /// spec 030 FR20: what changes the process for later jobs is declined.
    #[test]
    fn declines_what_changes_the_process() {
        for line in [
            "-j4 M.lean",
            "--threads=4 M.lean",
            "-Dprofiler=true M.lean",
            "-DmaxMemory=100 M.lean",
            "--load-dynlib=x.so M.lean",
            "--plugin x.so M.lean",
            "--run M.lean",
            "--stdin",
            "--server",
        ] {
            assert!(parse(&args(line)).is_err(), "{line}");
        }
    }
}
