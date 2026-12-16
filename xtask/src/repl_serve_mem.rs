//! `cargo xtask repl serve-mem` (spec 034 FR13): K clients of one `slean repl --serve`, each
//! importing the same header and checking commands on its environment, with the server's sessions
//! in forked children (the default) and then on tasks of the server's process
//! (`SLEAN_OFF=repl-fork`). The responses of the two modes are compared, and each mode's memory is
//! read while every session is open: the server's process tree (the server and its children),
//! summed over /proc/PID/smaps_rollup's `Rss`, `Pss` and private (`Private_Clean` +
//! `Private_Dirty`) memory, with the share of the resident memory that the processes share.

use std::io::{BufRead as _, BufReader, Write as _};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::time::{Duration, Instant};

/// The commands each client checks on its header's environment after the header.
const COMMANDS: [&str; 3] = [
    "theorem t1 (a b : Nat) : a + b = b + a := Nat.add_comm a b",
    "example : (List.range 10).length = 10 := by simp",
    "#eval (List.range 5).map (· * 2)",
];

/// One mode's run: every client's responses, and the server tree's memory with every session
/// open.
struct ModeRun {
    responses: Vec<Vec<String>>,
    mem: TreeMem,
    processes: usize,
    ready_s: f64,
}

/// A process tree's memory, in KiB.
#[derive(Default, Clone, Copy)]
pub(crate) struct TreeMem {
    pub(crate) rss: u64,
    pub(crate) pss: u64,
    pub(crate) private: u64,
}

pub fn run(a: &crate::util::Args) -> Result<(), String> {
    let argv: Vec<String> = a
        .value("candidate")
        .unwrap_or("target/slean-toolchain/bin/lean repl")
        .split_whitespace()
        .map(String::from)
        .collect();
    let k: usize = a
        .value("clients")
        .map(|r| r.parse().map_err(|_| "--clients K".to_string()))
        .transpose()?
        .unwrap_or(16);
    let header = a.value("header").unwrap_or("import Lean").to_string();
    let mut runs = vec![];
    for (mode, off) in [("forked", None), ("tasks", Some("repl-fork"))] {
        let r = run_mode(&argv, k, &header, off)?;
        println!(
            "{mode:<7} {k} clients: ready in {:.2} s; server tree of {} processes: RSS {:.2} GB, \
             PSS {:.2} GB, private {:.2} GB; {:.1}% of its RSS shared",
            r.ready_s,
            r.processes,
            gb(r.mem.rss),
            gb(r.mem.pss),
            gb(r.mem.private),
            100.0 * (1.0 - r.mem.private as f64 / r.mem.rss.max(1) as f64),
        );
        runs.push(r);
    }
    let (forked, tasks) = (&runs[0], &runs[1]);
    let differing = forked
        .responses
        .iter()
        .zip(&tasks.responses)
        .filter(|(f, t)| f != t)
        .count();
    println!(
        "responses: {} of {k} sessions identical between the modes; PSS forked/tasks {:.2}",
        k - differing,
        forked.mem.pss as f64 / tasks.mem.pss.max(1) as f64
    );
    if differing > 0 {
        return Err(format!(
            "repl serve-mem: {differing} session(s) answered differently when forked"
        ));
    }
    Ok(())
}

fn gb(kb: u64) -> f64 {
    kb as f64 / (1024.0 * 1024.0)
}

/// Starts a server on a new socket (`SLEAN_OFF=off` when given), its `k` clients' sessions, and
/// reads the memory once every session has answered.
fn run_mode(argv: &[String], k: usize, header: &str, off: Option<&str>) -> Result<ModeRun, String> {
    let sock = std::env::temp_dir().join(format!(
        "slean-serve-mem-{}-{}.sock",
        std::process::id(),
        off.unwrap_or("forked")
    ));
    let _ = std::fs::remove_file(&sock);
    let mut server = Command::new(&argv[0]);
    server
        .args(&argv[1..])
        .arg("--serve")
        .arg(&sock)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::inherit());
    match off {
        Some(f) => server.env("SLEAN_OFF", f),
        None => server.env_remove("SLEAN_OFF"),
    };
    let mut server = server.spawn().map_err(|e| format!("{}: {e}", argv[0]))?;
    let started = Instant::now();
    // The server binds the socket (or, on Windows, writes its address file) once it listens.
    while !sock.exists() {
        if started.elapsed() > Duration::from_secs(60) {
            let _ = server.kill();
            return Err(format!("repl serve-mem: no server at {}", sock.display()));
        }
        std::thread::sleep(Duration::from_millis(20));
    }
    let requests: Vec<String> = std::iter::once(format!("{{\"cmd\": {}}}", json_str(header)))
        .chain(
            COMMANDS
                .iter()
                .map(|c| format!("{{\"cmd\": {}, \"env\": 0}}", json_str(c))),
        )
        .collect();
    let started = Instant::now();
    let mut clients: Vec<(Child, ChildStdin, BufReader<ChildStdout>)> = vec![];
    for _ in 0..k {
        let mut c = Command::new(&argv[0])
            .args(&argv[1..])
            .env("SLEAN_REPL_SERVER", &sock)
            .env_remove("SLEAN_OFF")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .map_err(|e| format!("{}: {e}", argv[0]))?;
        let mut stdin = c.stdin.take().ok_or("no stdin")?;
        for r in &requests {
            stdin
                .write_all(format!("{r}\n\n").as_bytes())
                .map_err(|e| e.to_string())?;
        }
        let out = BufReader::new(c.stdout.take().ok_or("no stdout")?);
        clients.push((c, stdin, out));
    }
    // Every response of every session, the sessions left open.
    let mut responses = vec![];
    for (_, _, out) in clients.iter_mut() {
        let mut session = vec![];
        while session.len() < requests.len() {
            let mut response = String::new();
            loop {
                let mut line = String::new();
                if out.read_line(&mut line).map_err(|e| e.to_string())? == 0 {
                    let _ = server.kill();
                    return Err("repl serve-mem: a session ended early".into());
                }
                if line == "\n" {
                    break;
                }
                response.push_str(&line);
            }
            session.push(response);
        }
        responses.push(session);
    }
    let ready_s = started.elapsed().as_secs_f64();
    let tree = process_tree(server.id());
    let mem = tree.iter().fold(TreeMem::default(), |m, &pid| {
        let p = process_mem(pid);
        TreeMem {
            rss: m.rss + p.rss,
            pss: m.pss + p.pss,
            private: m.private + p.private,
        }
    });
    for (mut c, stdin, _) in clients {
        drop(stdin);
        let _ = c.wait();
    }
    let _ = server.kill();
    let _ = server.wait();
    let _ = std::fs::remove_file(&sock);
    let _ = std::fs::remove_file(sock.with_extension("lock"));
    Ok(ModeRun {
        responses,
        mem,
        processes: tree.len(),
        ready_s,
    })
}

/// A process and its descendants (by the parent field of /proc/*/stat).
pub(crate) fn process_tree(root: u32) -> Vec<u32> {
    let mut parents: Vec<(u32, u32)> = vec![];
    if let Ok(d) = std::fs::read_dir("/proc") {
        for e in d.flatten() {
            let Ok(pid) = e.file_name().to_string_lossy().parse::<u32>() else {
                continue;
            };
            let Ok(stat) = std::fs::read_to_string(format!("/proc/{pid}/stat")) else {
                continue;
            };
            let Some((_, rest)) = stat.rsplit_once(')') else {
                continue;
            };
            if let Some(ppid) = rest.split_whitespace().nth(1).and_then(|p| p.parse().ok()) {
                parents.push((pid, ppid));
            }
        }
    }
    let mut tree = vec![root];
    let mut i = 0;
    while i < tree.len() {
        let p = tree[i];
        tree.extend(parents.iter().filter(|(_, pp)| *pp == p).map(|(c, _)| *c));
        i += 1;
    }
    tree
}

/// A process's memory (/proc/PID/smaps_rollup), in KiB.
pub(crate) fn process_mem(pid: u32) -> TreeMem {
    let Ok(s) = std::fs::read_to_string(format!("/proc/{pid}/smaps_rollup")) else {
        return TreeMem::default();
    };
    let field = |name: &str| {
        s.lines()
            .find_map(|l| l.strip_prefix(name))
            .and_then(|v| v.trim().trim_end_matches("kB").trim().parse::<u64>().ok())
            .unwrap_or(0)
    };
    TreeMem {
        rss: field("Rss:"),
        pss: field("Pss:"),
        private: field("Private_Clean:") + field("Private_Dirty:"),
    }
}

fn json_str(s: &str) -> String {
    serde_json::Value::String(s.to_string()).to_string()
}
