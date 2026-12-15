//! A daemon with a fake engine, for slean-build's daemon tests (tests/daemon.rs): the server,
//! the client and the protocol without Lean. `slean-fake-daemon daemon --socket <path> [--detach]`
//! serves checks that print the checked file's lines: `out <text>` on stdout, `err <text>` on
//! stderr, `exit <n>` sets the exit code, `read <file>` makes the result depend on a file,
//! `exit-after` makes the engine ask for a new process after the check, `unsupported` declines
//! the request, `crash` exits the daemon before printing, `crash-late` after printing. Its stats
//! name the daemon's pid and its number of checks. Started as `slean-fake-daemon --slean-daemon`,
//! it stands for `lake`'s daemon (spec 030 FR19): see [`Fake::raw`].

#![forbid(unsafe_code)]

use serde_json::json;
use slean_build::daemon::server::{self, CheckRequest, CheckResult, Engine, ServeConfig};
use std::io::Write;

struct Fake {
    checks: u64,
    exit_after: bool,
    /// Started with `--slean-daemon`, as `lake`'s daemon is (spec 030 FR19): command lines are taken
    /// unparsed, and a check prints `lake <arguments>` (`unsupported` declines it, `exit=<n>` sets
    /// the exit code).
    raw: bool,
}

impl Engine for Fake {
    fn parses_args(&self) -> bool {
        !self.raw
    }

    fn check(&mut self, req: &CheckRequest) -> CheckResult {
        self.checks += 1;
        if self.raw {
            if req.raw.iter().any(|a| a == "unsupported") {
                return CheckResult::Unsupported("asked to".into());
            }
            println!("lake {}", req.raw.join(" "));
            let code = req
                .raw
                .iter()
                .find_map(|a| a.strip_prefix("exit=")?.parse().ok())
                .unwrap_or(0);
            return CheckResult::Exit {
                code,
                stats: json!({"pid": std::process::id(), "checks": self.checks}),
                read: Vec::new(),
            };
        }
        let Ok(text) = std::fs::read_to_string(&req.args.file) else {
            return CheckResult::Unsupported(format!("reading {}", req.args.file));
        };
        let mut code = 0;
        let mut read = Vec::new();
        for line in text.lines() {
            if line == "unsupported" {
                return CheckResult::Unsupported("asked to".into());
            } else if line == "crash" {
                std::process::exit(3);
            } else if line == "crash-late" {
                let _ = std::io::stdout().flush();
                // Let the relay forward what was printed.
                std::thread::sleep(std::time::Duration::from_millis(200));
                std::process::exit(4);
            } else if let Some(t) = line.strip_prefix("out ") {
                println!("{t}");
            } else if let Some(t) = line.strip_prefix("err ") {
                eprintln!("{t}");
            } else if let Some(n) = line.strip_prefix("exit ") {
                code = n.parse().unwrap_or(1);
            } else if line == "exit-after" {
                self.exit_after = true;
            } else if let Some(p) = line.strip_prefix("read ") {
                read.push(req.cwd.join(p));
            } else if let Some(ms) = line.strip_prefix("sleep ") {
                std::thread::sleep(std::time::Duration::from_millis(ms.parse().unwrap_or(0)));
            }
        }
        let opts: Vec<String> = req
            .args
            .opts
            .iter()
            .map(|o| format!("{}{}", o.opt, o.arg.as_deref().unwrap_or("")))
            .collect();
        CheckResult::Exit {
            code,
            stats: json!({"pid": std::process::id(), "checks": self.checks, "opts": opts,
                "cwd": req.cwd.display().to_string(),
                "images": std::env::var("SLEAN_IMAGES").ok()}),
            read,
        }
    }

    fn status(&self) -> serde_json::Value {
        json!({"checks": self.checks})
    }

    fn should_exit(&self) -> Option<String> {
        self.exit_after.then(|| "asked to".to_string())
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let raw = args.first().map(String::as_str) == Some("--slean-daemon");
    if args.first().map(String::as_str) != Some("daemon") && !raw {
        eprintln!("usage: slean-fake-daemon daemon|--slean-daemon --socket <path> [--detach]");
        std::process::exit(2);
    }
    let mut socket = None;
    let mut detach = false;
    let mut it = args[1..].iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--socket" => socket = it.next().map(std::path::PathBuf::from),
            "--detach" => detach = true,
            _ => {}
        }
    }
    let cfg = ServeConfig {
        socket: socket.expect("--socket"),
        idle: ServeConfig::idle_from_env(),
        detach,
    };
    std::process::exit(server::serve(
        &cfg,
        &mut Fake {
            checks: 0,
            exit_after: false,
            raw,
        },
    ));
}
