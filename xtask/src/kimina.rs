//! `cargo xtask kimina`: Kimina Lean Server (github.com/project-numina/kimina-lean-server), the
//! verification server AI-prover training runs, as a benchmark of the REPL behind it (spec 034
//! FR6, FR12; spec 033 DEC-1's workload). The server runs a pool of leanprover-community/repl
//! processes (`lake env <repl path>` in its Mathlib project); pointed at slean's `bin/repl`, the
//! same server checks the same proofs with slean. `fetch` writes a Hugging Face dataset's proofs
//! as JSON lines; `bench` sends them to a running server as its client does (`/api/check` requests of
//! a batch of snippets each, several at once) and reports Kimina's own verdicts per proof (valid,
//! sorry, Lean error, REPL error, timeout, server error), the time and the throughput; with
//! `--compare` the verdicts must equal another run's.

use crate::util::Args;
use serde_json::{Value, json};
use std::collections::{BTreeMap, VecDeque};
use std::io::{Read, Write};
use std::sync::{Arc, Mutex};
use std::time::Instant;

pub const USAGE: &str =
    "  kimina files --dir DIR --out FILE
      The `.lean` files under DIR (a prover's published solutions, one theorem a file), sorted by
      path, as JSON lines {id, code} (id: the path under DIR without `.lean`).
  kimina cold --lean BIN --project DIR --problems FILE [--lean-path PATH] [--jobs N]
               [--timeout SECS] [--out FILE] [--compare FILE] [--env K=V]...
      Each proof of FILE checked in a fresh process, as the simplest evaluation pipelines check
      them: `BIN <file>` in DIR (a Mathlib checkout; LEAN_PATH from --lean-path, else `lake env`'s),
      N at once (default 8),
      each stopped after SECS (default 300), SLEAN_PROOF_CACHE=0 (slean's import images stay
      on unless --env SLEAN_IMAGES=0: their header is shared by every file). Verdicts: valid (exit 0, no `sorry`), sorry,
      lean_error, timeout; prints the wall time and proofs a second; --out writes {id, status,
      time} a line, --compare fails unless every verdict equals FILE's.
  kimina fetch [--dataset NAME] [--split S] [--id-col C] [--code-col C] --n N --out FILE
      A Hugging Face dataset's first N rows (default Goedel-LM/Lean-workbook-proofs, columns
      problem_id and full_proof, as Kimina's own benchmark reads it) as JSON lines {id, code},
      through the datasets server's rows API (curl, $https_proxy).
  kimina bench (--url URL | --server DIR --python PY --repl PATH --project DIR [--max-repls N]
               [--repl-mem SIZE] [--env K=V]... [--repl-server SOCK]) --problems FILE [--n N] [--batch-size B]
               [--workers W] [--timeout SECS] [--out FILE] [--compare FILE] [--server-pid PID]
      Kimina Lean Server's benchmark against the server at URL (spec 034 FR6, FR12): the first N
      proofs of FILE (all by default) in `/api/check` requests of B snippets (default 8), W requests
      at once (default 10), each snippet's time limit SECS (default 60), `reuse` on, as
      kimina-client's `run_benchmark` sends them. Prints Kimina's verdicts (valid, sorry, Lean
      error, REPL error, timeout, server error), the wall time and the proofs a second; --out
      writes one line {id, status, time} a proof; --compare fails unless every proof's verdict
      equals FILE's (another run's --out). --server-pid adds the resident memory of the server's
      processes (the REPLs it started) at the end: proportional set size.
      --server starts the server instead: DIR a kimina-lean-server checkout, run as `PY -m server`
      on a free port with its REPL at PATH (`lake env PATH` in DIR2 = --project, a Mathlib
      checkout), at most N REPLs (default 16), each limited to SIZE of address space (its
      LEAN_SERVER_MAX_REPL_MEM, default 64G: Lean on many cores reserves more than Kimina's 12G
      default, and its REPLs then fail to start), the --env variables added; the server and
      every process under it are stopped at the end, and its memory reported.
      --repl-server first starts `PATH --serve SOCK`, slean's shared REPL server (spec 034 FR6),
      outside Kimina, and gives Kimina's REPLs `SLEAN_REPL_SERVER=SOCK`: a server one of them
      started would inherit the address-space limit Kimina puts on each REPL, too small for the
      threads of many sessions (1 GiB of stack each, as Lean reserves).
";

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut args = args.peekable();
    match args.next().as_deref() {
        Some("fetch") => fetch(args),
        Some("files") => files(args),
        Some("cold") => cold(args),
        Some("bench") => bench(args),
        _ => Err(format!("usage:\n{USAGE}")),
    }
}

fn fetch(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(
        args,
        &["dataset", "split", "id-col", "code-col", "n", "out"],
    )?;
    args.check(&["dataset", "split", "id-col", "code-col", "n", "out"])?;
    let dataset = args
        .value("dataset")
        .unwrap_or("Goedel-LM/Lean-workbook-proofs");
    let split = args.value("split").unwrap_or("train");
    let id_col = args.value("id-col").unwrap_or("problem_id");
    let code_col = args.value("code-col").unwrap_or("full_proof");
    let n: usize = args
        .value("n")
        .ok_or("--n is required")?
        .parse()
        .map_err(|_| "--n: a number")?;
    let out = args.value("out").ok_or("--out is required")?;
    let mut lines = String::new();
    let mut got = 0;
    while got < n {
        let len = (n - got).min(100);
        let url = format!(
            "https://datasets-server.huggingface.co/rows?dataset={dataset}&config=default&split={split}&offset={got}&length={len}"
        );
        let body = slean_db::cdn::curl_get(std::path::Path::new("curl"), &url, None)?;
        let page: Value = serde_json::from_slice(&body).map_err(|e| format!("{url}: {e}"))?;
        let rows = page["rows"].as_array().ok_or(format!("{url}: no rows"))?;
        if rows.is_empty() {
            break;
        }
        for r in rows {
            let row = &r["row"];
            let id = match &row[id_col] {
                Value::String(s) => s.clone(),
                v => v.to_string(),
            };
            let code = row[code_col]
                .as_str()
                .ok_or(format!("row {}: no string column {code_col}", r["row_idx"]))?;
            lines.push_str(&json!({"id": id, "code": code}).to_string());
            lines.push('\n');
            got += 1;
        }
    }
    std::fs::write(out, lines).map_err(|e| format!("{out}: {e}"))?;
    eprintln!("kimina fetch: {got} proofs of {dataset} in {out}");
    Ok(())
}

/// `kimina files` (spec 034 FR14): the `.lean` files under `--dir` as JSON lines {id, code}.
fn files(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["dir", "out"])?;
    args.check(&["dir", "out"])?;
    let dir = std::path::PathBuf::from(args.value("dir").ok_or("--dir is required")?);
    let out = args.value("out").ok_or("--out is required")?;
    fn walk(d: &std::path::Path, acc: &mut Vec<std::path::PathBuf>) -> Result<(), String> {
        for e in std::fs::read_dir(d).map_err(|e| format!("{}: {e}", d.display()))? {
            let p = e.map_err(|e| e.to_string())?.path();
            if p.is_dir() {
                walk(&p, acc)?;
            } else if p.extension().is_some_and(|x| x == "lean") {
                acc.push(p);
            }
        }
        Ok(())
    }
    let mut paths = Vec::new();
    walk(&dir, &mut paths)?;
    paths.sort();
    let mut lines = String::new();
    for p in &paths {
        let code = std::fs::read_to_string(p).map_err(|e| format!("{}: {e}", p.display()))?;
        let id = p
            .strip_prefix(&dir)
            .unwrap_or(p)
            .with_extension("")
            .to_string_lossy()
            .into_owned();
        lines.push_str(&json!({"id": id, "code": code}).to_string());
        lines.push('\n');
    }
    std::fs::write(out, lines).map_err(|e| format!("{out}: {e}"))?;
    eprintln!(
        "kimina files: {} files of {} in {out}",
        paths.len(),
        dir.display()
    );
    Ok(())
}

/// A cold check's verdict from `lean`'s exit status and output: `lean_error` on a nonzero exit,
/// `sorry` when a declaration uses `sorry`, else `valid`.
fn cold_status(exit_ok: bool, output: &str) -> &'static str {
    if !exit_ok {
        "lean_error"
    } else if output.contains("declaration uses `sorry`")
        || output.contains("declaration uses 'sorry'")
    {
        "sorry"
    } else {
        "valid"
    }
}

/// `kimina cold` (spec 034 FR14): each proof in a fresh `lean` process.
fn cold(args: impl Iterator<Item = String>) -> Result<(), String> {
    let keys = [
        "lean",
        "project",
        "problems",
        "lean-path",
        "jobs",
        "timeout",
        "out",
        "compare",
        "env",
    ];
    let args = Args::parse(args, &keys)?;
    args.check(&keys)?;
    let lean = std::path::PathBuf::from(args.value("lean").ok_or("--lean is required")?);
    let project = std::path::PathBuf::from(args.value("project").ok_or("--project is required")?);
    let problems = args.value("problems").ok_or("--problems is required")?;
    let jobs: usize = args
        .value("jobs")
        .map_or(Ok(8), |v| v.parse().map_err(|_| "--jobs"))?;
    let timeout: u64 = args
        .value("timeout")
        .map_or(Ok(300), |v| v.parse().map_err(|_| "--timeout"))?;
    let env: Vec<(String, String)> = args
        .flags
        .iter()
        .filter(|(k, _)| k == "env")
        .filter_map(|(_, v)| v.as_deref())
        .filter_map(|v| {
            v.split_once('=')
                .map(|(a, b)| (a.to_string(), b.to_string()))
        })
        .collect();
    let lean_path = match args.value("lean-path") {
        Some(p) => p.to_string(),
        None => {
            let o = std::process::Command::new("lake")
                .args(["env", "printenv", "LEAN_PATH"])
                .current_dir(&project)
                .output()
                .map_err(|e| format!("lake env: {e}"))?;
            String::from_utf8_lossy(&o.stdout).trim().to_string()
        }
    };
    let text = std::fs::read_to_string(problems).map_err(|e| format!("{problems}: {e}"))?;
    let items: Vec<(String, String)> = text
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| {
            let v: Value = serde_json::from_str(l).map_err(|e| format!("{problems}: {e}"))?;
            Ok((
                v["id"]
                    .as_str()
                    .map(str::to_string)
                    .unwrap_or_else(|| v["id"].to_string()),
                v["code"].as_str().unwrap_or("").to_string(),
            ))
        })
        .collect::<Result<_, String>>()?;
    let scratch = std::env::temp_dir().join(format!("kimina-cold-{}", std::process::id()));
    std::fs::create_dir_all(&scratch).map_err(|e| e.to_string())?;
    let started = Instant::now();
    let results: Vec<(String, &'static str, f64)> =
        crate::util::par_map(&items, jobs, |(id, code)| {
            let file = scratch.join(format!("{}.lean", id.replace(['/', '\\'], "__")));
            if let Err(e) = std::fs::write(&file, code) {
                eprintln!("kimina cold: {}: {e}", file.display());
                return (id.clone(), "server_error", 0.0);
            }
            let t = Instant::now();
            let mut cmd = std::process::Command::new("timeout");
            cmd.arg(timeout.to_string())
                .arg(&lean)
                .arg(&file)
                .current_dir(&project)
                .env("LEAN_PATH", &lean_path)
                .env("SLEAN_PROOF_CACHE", "0")
                .env_remove("LEAN_SYSROOT");
            for (k, v) in &env {
                cmd.env(k, v);
            }
            let out = cmd.output();
            let took = t.elapsed().as_secs_f64();
            let _ = std::fs::remove_file(&file);
            let st = match out {
                Ok(o) if o.status.code() == Some(124) => "timeout",
                Ok(o) => {
                    let text = format!(
                        "{}{}",
                        String::from_utf8_lossy(&o.stdout),
                        String::from_utf8_lossy(&o.stderr)
                    );
                    cold_status(o.status.success(), &text)
                }
                Err(_) => "server_error",
            };
            (id.clone(), st, took)
        });
    let wall = started.elapsed().as_secs_f64();
    let _ = std::fs::remove_dir_all(&scratch);
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    for (_, st, _) in &results {
        *counts.entry(st).or_default() += 1;
    }
    println!(
        "kimina cold: {} proofs in {wall:.1} s ({:.2} proofs/s, {jobs} at once): {counts:?}",
        results.len(),
        results.len() as f64 / wall
    );
    if let Some(out) = args.value("out") {
        let mut s = String::new();
        for (id, st, t) in &results {
            s.push_str(&json!({"id": id, "status": st, "time": t}).to_string());
            s.push('\n');
        }
        std::fs::write(out, s).map_err(|e| format!("{out}: {e}"))?;
    }
    if let Some(other) = args.value("compare") {
        let text = std::fs::read_to_string(other).map_err(|e| format!("{other}: {e}"))?;
        let theirs: BTreeMap<String, String> = text
            .lines()
            .filter_map(|l| serde_json::from_str::<Value>(l).ok())
            .map(|v| {
                (
                    v["id"].as_str().unwrap_or("").to_string(),
                    v["status"].as_str().unwrap_or("").to_string(),
                )
            })
            .collect();
        let differ: Vec<_> = results
            .iter()
            .filter(|(id, st, _)| theirs.get(id).map(String::as_str) != Some(*st))
            .collect();
        for (id, st, _) in differ.iter().take(20) {
            println!(
                "DIFFERENT VERDICT: {id}: {st}, {other} has {:?}",
                theirs.get(id)
            );
        }
        println!(
            "kimina cold: {} of {} verdicts differ from {other}",
            differ.len(),
            results.len()
        );
        if !differ.is_empty() {
            return Err("kimina cold: different verdicts".into());
        }
    }
    Ok(())
}

/// One proof's outcome, as kimina-client's `ReplResponse.analyze` classifies it.
fn status(result: &Value) -> &'static str {
    if let Some(e) = result["error"].as_str() {
        return if e.contains("timed out") {
            "timeout"
        } else {
            "server_error"
        };
    }
    let r = &result["response"];
    if r.get("message").is_some() {
        return "repl_error";
    }
    let error = r["messages"]
        .as_array()
        .is_some_and(|m| m.iter().any(|m| m["severity"] == "error"));
    if error {
        return "lean_error";
    }
    let sorry = r["sorries"].as_array().is_some_and(|s| !s.is_empty());
    if sorry { "sorry" } else { "valid" }
}

/// `POST path` with a JSON body over HTTP/1.1 to `host:port`, the connection closed after the
/// response: its status code and body.
fn post(host: &str, port: u16, path: &str, body: &str) -> Result<(u16, Vec<u8>), String> {
    request(host, port, &format!("POST {path}"), Some(body))
}

/// `GET path` over HTTP/1.1 to `host:port`: its status code and body.
fn get(host: &str, port: u16, path: &str) -> Result<(u16, Vec<u8>), String> {
    request(host, port, &format!("GET {path}"), None)
}

/// One HTTP/1.1 request (`line` its method and path), the connection closed after the response.
fn request(
    host: &str,
    port: u16,
    line: &str,
    body: Option<&str>,
) -> Result<(u16, Vec<u8>), String> {
    let mut s =
        std::net::TcpStream::connect((host, port)).map_err(|e| format!("{host}:{port}: {e}"))?;
    let req = match body {
        Some(body) => format!(
            "{line} HTTP/1.1\r\nHost: {host}:{port}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
            body.len()
        ),
        None => format!("{line} HTTP/1.1\r\nHost: {host}:{port}\r\nConnection: close\r\n\r\n"),
    };
    s.write_all(req.as_bytes()).map_err(|e| e.to_string())?;
    let mut resp = Vec::new();
    s.read_to_end(&mut resp).map_err(|e| e.to_string())?;
    let split = resp
        .windows(4)
        .position(|w| w == b"\r\n\r\n")
        .ok_or("a response without headers")?;
    let head = String::from_utf8_lossy(&resp[..split]).to_string();
    let mut body = resp[split + 4..].to_vec();
    let code: u16 = head
        .split_whitespace()
        .nth(1)
        .and_then(|c| c.parse().ok())
        .ok_or(format!("a response without a status: {head}"))?;
    if head.lines().any(|l| {
        l.to_ascii_lowercase()
            .starts_with("transfer-encoding: chunked")
    }) {
        body = dechunk(&body)?;
    }
    Ok((code, body))
}

/// A chunked transfer coding's content.
fn dechunk(mut b: &[u8]) -> Result<Vec<u8>, String> {
    let mut out = Vec::new();
    loop {
        let eol = b
            .windows(2)
            .position(|w| w == b"\r\n")
            .ok_or("a chunk without its size")?;
        let size_text = String::from_utf8_lossy(&b[..eol]);
        let size = usize::from_str_radix(size_text.split(';').next().unwrap_or("").trim(), 16)
            .map_err(|_| format!("a chunk size: {size_text}"))?;
        b = &b[eol + 2..];
        if size == 0 {
            return Ok(out);
        }
        if b.len() < size + 2 {
            return Err("a truncated chunk".into());
        }
        out.extend_from_slice(&b[..size]);
        b = &b[size + 2..];
    }
}

/// The proportional set size (shared pages split between the processes that map them) and the summed
/// peak resident memory (KiB) of `pid` and every process under it.
fn tree_memory(pid: u32) -> (u64, u64) {
    let mut parent: BTreeMap<u32, u32> = BTreeMap::new();
    let mut mem: BTreeMap<u32, (u64, u64)> = BTreeMap::new();
    for e in std::fs::read_dir("/proc").into_iter().flatten().flatten() {
        let Some(p) = e.file_name().to_str().and_then(|s| s.parse::<u32>().ok()) else {
            continue;
        };
        let status = std::fs::read_to_string(e.path().join("status")).unwrap_or_default();
        let field = |name: &str| -> u64 {
            status
                .lines()
                .find_map(|l| l.strip_prefix(name))
                .and_then(|v| v.split_whitespace().next())
                .and_then(|v| v.parse().ok())
                .unwrap_or(0)
        };
        let pss = std::fs::read_to_string(e.path().join("smaps_rollup"))
            .unwrap_or_default()
            .lines()
            .find_map(|l| l.strip_prefix("Pss:"))
            .and_then(|v| v.split_whitespace().next())
            .and_then(|v| v.parse().ok())
            .unwrap_or(0);
        parent.insert(p, field("PPid:") as u32);
        mem.insert(p, (pss, field("VmHWM:")));
    }
    let under = |mut p: u32| -> bool {
        for _ in 0..64 {
            if p == pid {
                return true;
            }
            match parent.get(&p) {
                Some(&q) if q != 0 && q != p => p = q,
                _ => return false,
            }
        }
        false
    };
    mem.iter()
        .filter(|(p, _)| under(**p))
        .fold((0, 0), |(r, h), (_, (a, b))| (r + a, h + b))
}

fn bench(args: impl Iterator<Item = String>) -> Result<(), String> {
    let known = [
        "url",
        "problems",
        "n",
        "batch-size",
        "workers",
        "timeout",
        "out",
        "compare",
        "server-pid",
        "server",
        "python",
        "repl",
        "project",
        "max-repls",
        "repl-mem",
        "env",
        "repl-server",
    ];
    let args = Args::parse(args, &known)?;
    args.check(&known)?;
    // A shared `slean repl` server started here, before Kimina, so that it does not inherit the
    // address-space limit Kimina puts on each REPL process (spec 034 FR6).
    let repl_server = match args.value("repl-server") {
        Some(sock) => Some(start_repl_server(&args, sock)?),
        None => None,
    };
    let server = match args.value("server") {
        Some(dir) => match start_server(&args, dir) {
            Ok(s) => Some(s),
            Err(e) => {
                if let Some((child, pid)) = repl_server {
                    stop_tree(child, pid);
                }
                return Err(e);
            }
        },
        None => None,
    };
    let (host, port) = match &server {
        Some(s) => ("127.0.0.1".to_string(), s.port),
        None => {
            let url = args.value("url").ok_or("--url or --server is required")?;
            let hostport = url
                .strip_prefix("http://")
                .ok_or("--url: http://HOST:PORT")?
                .trim_end_matches('/');
            hostport
                .rsplit_once(':')
                .and_then(|(h, p)| p.parse::<u16>().ok().map(|p| (h.to_string(), p)))
                .ok_or("--url: http://HOST:PORT")?
        }
    };
    let pids: Vec<u32> = server
        .as_ref()
        .map(|s| s.pid)
        .into_iter()
        .chain(repl_server.as_ref().map(|r| r.1))
        .collect();
    let result = run_bench(&args, &host, port, pids);
    if let Some(s) = server {
        s.stop();
    }
    if let Some((child, pid)) = repl_server {
        stop_tree(child, pid);
    }
    result
}

/// Starts `REPL --serve SOCK` (`--repl-server`: slean's shared server, spec 034 FR6) and waits until
/// it accepts connections; Kimina's REPLs, given `SLEAN_REPL_SERVER=SOCK`, are its clients.
fn start_repl_server(args: &Args, sock: &str) -> Result<(std::process::Child, u32), String> {
    let repl = args.value("repl").ok_or("--repl-server needs --repl")?;
    let _ = std::fs::remove_file(sock);
    let log_path = format!("{sock}.serve.log");
    let log = std::fs::File::create(&log_path).map_err(|e| format!("{log_path}: {e}"))?;
    let mut cmd = std::process::Command::new(repl);
    cmd.args(["--serve", sock])
        .current_dir(args.value("project").unwrap_or("."))
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::null())
        .stderr(log);
    // Its search path is every session's: the Mathlib project's, as `lake env` gives the REPLs.
    if let Some(project) = args.value("project") {
        let out = std::process::Command::new("lake")
            .args(["env", "printenv", "LEAN_PATH"])
            .current_dir(project)
            .output()
            .map_err(|e| format!("lake env in {project}: {e}"))?;
        cmd.env("LEAN_PATH", String::from_utf8_lossy(&out.stdout).trim());
    }
    let child = cmd
        .spawn()
        .map_err(|e| format!("{repl} --serve {sock}: {e}"))?;
    let pid = child.id();
    let started = Instant::now();
    while !crate::util::socket_ready(std::path::Path::new(sock)) {
        if started.elapsed() > std::time::Duration::from_secs(60) {
            stop_tree(child, pid);
            return Err(format!(
                "{repl} --serve {sock} accepted nothing in 60 s (log {log_path})"
            ));
        }
        std::thread::sleep(std::time::Duration::from_millis(100));
    }
    Ok((child, pid))
}

fn run_bench(args: &Args, host: &str, port: u16, server_pids: Vec<u32>) -> Result<(), String> {
    let num = |name: &str, default: usize| -> Result<usize, String> {
        args.value(name)
            .map(|v| v.parse().map_err(|_| format!("--{name}: {v}")))
            .unwrap_or(Ok(default))
    };
    let file = args.value("problems").ok_or("--problems is required")?;
    let text = std::fs::read_to_string(file).map_err(|e| format!("{file}: {e}"))?;
    let mut snippets: Vec<Value> = text
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).map_err(|e| format!("{file}: {e}")))
        .collect::<Result<_, _>>()?;
    if let Some(n) = args.value("n") {
        snippets.truncate(n.parse().map_err(|_| format!("--n: {n}"))?);
    }
    let batch = num("batch-size", 8)?.max(1);
    let workers = num("workers", 10)?.max(1);
    let timeout = num("timeout", 60)?;
    let queue: Arc<Mutex<VecDeque<Vec<Value>>>> = Arc::new(Mutex::new(
        snippets.chunks(batch).map(|c| c.to_vec()).collect(),
    ));
    let results: Arc<Mutex<Vec<(String, &'static str, f64)>>> = Arc::new(Mutex::new(Vec::new()));
    let failures: Arc<Mutex<Vec<String>>> = Arc::new(Mutex::new(Vec::new()));
    let started = Instant::now();
    let handles: Vec<_> = (0..workers)
        .map(|_| {
            let (queue, results, failures, host) = (
                queue.clone(),
                results.clone(),
                failures.clone(),
                host.to_string(),
            );
            std::thread::spawn(move || {
                loop {
                    let Some(b) = queue.lock().unwrap().pop_front() else {
                        return;
                    };
                    let ids: Vec<String> = b
                        .iter()
                        .map(|s| s["id"].as_str().unwrap_or("").to_string())
                        .collect();
                    let body = json!({
                        "snippets": b,
                        "timeout": timeout,
                        "reuse": true,
                        "debug": false,
                    })
                    .to_string();
                    match post(&host, port, "/api/check", &body) {
                        Ok((200, resp)) => {
                            let v: Value = serde_json::from_slice(&resp).unwrap_or(Value::Null);
                            let mut seen = 0;
                            for r in v["results"].as_array().into_iter().flatten() {
                                let id = r["id"].as_str().unwrap_or("").to_string();
                                let time = r["time"].as_f64().unwrap_or(0.0);
                                results.lock().unwrap().push((id, status(r), time));
                                seen += 1;
                            }
                            if seen != ids.len() {
                                failures.lock().unwrap().push(format!(
                                    "a batch of {} answered {seen} results",
                                    ids.len()
                                ));
                            }
                        }
                        Ok((code, resp)) => failures.lock().unwrap().push(format!(
                            "HTTP {code}: {}",
                            String::from_utf8_lossy(&resp)
                                .chars()
                                .take(300)
                                .collect::<String>()
                        )),
                        Err(e) => failures.lock().unwrap().push(e),
                    }
                }
            })
        })
        .collect();
    for h in handles {
        let _ = h.join();
    }
    let wall = started.elapsed();
    let results = std::mem::take(&mut *results.lock().unwrap());
    let failures = std::mem::take(&mut *failures.lock().unwrap());
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    for (_, s, _) in &results {
        *counts.entry(s).or_default() += 1;
    }
    let mut times: Vec<f64> = results.iter().map(|r| r.2).collect();
    times.sort_by(|a, b| a.total_cmp(b));
    let median = times.get(times.len() / 2).copied().unwrap_or(0.0);
    println!(
        "kimina bench: {} proofs in {:.1} s ({:.2} a second), batches of {batch}, {workers} at once; median check {median:.2} s",
        results.len(),
        wall.as_secs_f64(),
        results.len() as f64 / wall.as_secs_f64().max(1e-9)
    );
    println!(
        "kimina bench: {}",
        counts
            .iter()
            .map(|(k, v)| format!("{k} {v}"))
            .collect::<Vec<_>>()
            .join(", ")
    );
    let pids = match args.value("server-pid") {
        Some(p) => vec![p.parse::<u32>().map_err(|_| format!("--server-pid: {p}"))?],
        None => server_pids,
    };
    if !pids.is_empty() {
        let (rss, peak) = pids.iter().fold((0, 0), |(r, h), &p| {
            let (a, b) = tree_memory(p);
            (r + a, h + b)
        });
        println!(
            "kimina bench: the server's processes: {} MiB proportional set size at the end, peak resident {} MiB summed",
            rss / 1024,
            peak / 1024
        );
    }
    for f in &failures {
        println!("FAILED REQUEST: {f}");
    }
    if let Some(out) = args.value("out") {
        let mut s = String::new();
        let mut sorted = results.clone();
        sorted.sort_by(|a, b| a.0.cmp(&b.0));
        for (id, st, t) in &sorted {
            s.push_str(&json!({"id": id, "status": st, "time": t}).to_string());
            s.push('\n');
        }
        std::fs::write(out, s).map_err(|e| format!("{out}: {e}"))?;
    }
    let mut differ = 0;
    if let Some(other) = args.value("compare") {
        let text = std::fs::read_to_string(other).map_err(|e| format!("{other}: {e}"))?;
        let theirs: BTreeMap<String, String> = text
            .lines()
            .filter_map(|l| serde_json::from_str::<Value>(l).ok())
            .map(|v| {
                (
                    v["id"].as_str().unwrap_or("").to_string(),
                    v["status"].as_str().unwrap_or("").to_string(),
                )
            })
            .collect();
        for (id, st, _) in &results {
            match theirs.get(id) {
                Some(t) if t == st => {}
                t => {
                    differ += 1;
                    if differ <= 20 {
                        println!("DIFFERENT VERDICT: {id}: {st}, {other} has {t:?}");
                    }
                }
            }
        }
        println!(
            "kimina bench: {differ} of {} verdicts differ from {other}",
            results.len()
        );
    }
    if !failures.is_empty() || differ > 0 {
        return Err("kimina bench: failed requests or different verdicts".into());
    }
    Ok(())
}

/// A Kimina Lean Server this run started (`--server`).
struct Server {
    child: std::process::Child,
    pid: u32,
    port: u16,
}

impl Server {
    /// Stops the server and every process under it (its REPLs, `lake env`, a shared `slean repl`
    /// server one of them started): TERM, then KILL for what is left a few seconds later.
    fn stop(self) {
        stop_tree(self.child, self.pid);
    }
}

/// Stops `child` (process `pid`) and every process under it: TERM, then KILL for what is left a
/// few seconds later.
fn stop_tree(mut child: std::process::Child, pid: u32) {
    {
        let mut pids = descendants(pid);
        pids.push(pid);
        let signal = |sig: &str, pids: &[u32]| {
            if !pids.is_empty() {
                let _ = std::process::Command::new("kill")
                    .arg(sig)
                    .args(pids.iter().map(|p| p.to_string()))
                    .stderr(std::process::Stdio::null())
                    .status();
            }
        };
        signal("-TERM", &pids);
        let deadline = Instant::now() + std::time::Duration::from_secs(5);
        while Instant::now() < deadline
            && pids
                .iter()
                .any(|p| std::path::Path::new(&format!("/proc/{p}")).exists())
        {
            std::thread::sleep(std::time::Duration::from_millis(100));
        }
        let left: Vec<u32> = pids
            .into_iter()
            .filter(|p| std::path::Path::new(&format!("/proc/{p}")).exists())
            .collect();
        signal("-KILL", &left);
        let _ = child.wait();
    }
}

/// Every process's parent, from /proc.
fn parents() -> BTreeMap<u32, u32> {
    let mut parent = BTreeMap::new();
    for e in std::fs::read_dir("/proc").into_iter().flatten().flatten() {
        let Some(p) = e.file_name().to_str().and_then(|s| s.parse::<u32>().ok()) else {
            continue;
        };
        let status = std::fs::read_to_string(e.path().join("status")).unwrap_or_default();
        if let Some(pp) = status
            .lines()
            .find_map(|l| l.strip_prefix("PPid:"))
            .and_then(|v| v.trim().parse().ok())
        {
            parent.insert(p, pp);
        }
    }
    parent
}

/// The processes under `pid`, at any depth.
fn descendants(pid: u32) -> Vec<u32> {
    let parent = parents();
    parent
        .keys()
        .copied()
        .filter(|&p| {
            let mut q = p;
            for _ in 0..64 {
                match parent.get(&q) {
                    Some(&pp) if pp == pid => return true,
                    Some(&pp) if pp != 0 && pp != q => q = pp,
                    _ => return false,
                }
            }
            false
        })
        .collect()
}

/// Starts Kimina Lean Server from its checkout `dir` (`--server`) on a free port and waits until
/// it answers `/health`.
fn start_server(args: &Args, dir: &str) -> Result<Server, String> {
    let python = args.value("python").ok_or("--server needs --python")?;
    let repl = args.value("repl").ok_or("--server needs --repl")?;
    let project = args.value("project").ok_or("--server needs --project")?;
    let port = std::net::TcpListener::bind("127.0.0.1:0")
        .and_then(|l| l.local_addr())
        .map_err(|e| format!("a free port: {e}"))?
        .port();
    let log_path = std::env::temp_dir().join(format!("kimina-server-{port}.log"));
    let log =
        std::fs::File::create(&log_path).map_err(|e| format!("{}: {e}", log_path.display()))?;
    let mut cmd = std::process::Command::new(python);
    cmd.args(["-m", "server"])
        .current_dir(dir)
        .env("LEAN_SERVER_HOST", "127.0.0.1")
        .env("LEAN_SERVER_PORT", port.to_string())
        .env("LEAN_SERVER_LEAN_VERSION", slean_base::lean_release::TAG)
        .env(
            "LEAN_SERVER_MAX_REPLS",
            args.value("max-repls").unwrap_or("16"),
        )
        .env(
            "LEAN_SERVER_MAX_REPL_MEM",
            args.value("repl-mem").unwrap_or("64G"),
        )
        .env("LEAN_SERVER_REPL_PATH", repl)
        .env("LEAN_SERVER_PROJECT_DIR", project)
        .env("LEAN_SERVER_LOG_LEVEL", "WARNING")
        .env_remove("LEAN_SYSROOT")
        .env_remove("LEAN_PATH")
        .stdin(std::process::Stdio::null())
        .stdout(log.try_clone().map_err(|e| e.to_string())?)
        .stderr(log);
    if let Some(sock) = args.value("repl-server") {
        cmd.env("SLEAN_REPL_SERVER", sock);
    }
    for (name, value) in &args.flags {
        if name == "env" {
            let kv = value.as_deref().unwrap_or("");
            let (k, v) = kv.split_once('=').ok_or(format!("--env {kv}: K=V"))?;
            cmd.env(k, v);
        }
    }
    let child = cmd
        .spawn()
        .map_err(|e| format!("{python} -m server: {e}"))?;
    let pid = child.id();
    let mut server = Server { child, pid, port };
    let started = Instant::now();
    loop {
        if get("127.0.0.1", port, "/health").is_ok_and(|(code, _)| code == 200) {
            eprintln!(
                "kimina bench: the server answers on port {port} after {:.1} s (log {})",
                started.elapsed().as_secs_f64(),
                log_path.display()
            );
            return Ok(server);
        }
        let exited = server.child.try_wait().ok().flatten();
        if exited.is_some() || started.elapsed() > std::time::Duration::from_secs(120) {
            server.stop();
            let log = std::fs::read_to_string(&log_path).unwrap_or_default();
            let tail: Vec<&str> = log.lines().rev().take(15).collect();
            return Err(format!(
                "the server did not answer /health ({}); its log ends:\n{}",
                exited.map_or("120 s".to_string(), |s| s.to_string()),
                tail.into_iter().rev().collect::<Vec<_>>().join("\n")
            ));
        }
        std::thread::sleep(std::time::Duration::from_millis(250));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 034 FR12: Kimina's verdicts, as kimina-client classifies a result.
    #[test]
    fn kimina_verdicts_follow_its_client() {
        let r = |v: Value| status(&v);
        assert_eq!(
            r(json!({"error": "Lean REPL command timed out"})),
            "timeout"
        );
        assert_eq!(r(json!({"error": "boom"})), "server_error");
        assert_eq!(
            r(json!({"response": {"message": "Unknown environment."}})),
            "repl_error"
        );
        assert_eq!(
            r(json!({"response": {"messages": [{"severity": "error", "data": "x"}]}})),
            "lean_error"
        );
        assert_eq!(
            r(
                json!({"response": {"messages": [{"severity": "warning"}], "sorries": [{"goal": "g"}]}})
            ),
            "sorry"
        );
        assert_eq!(r(json!({"response": {"env": 3}})), "valid");
        assert_eq!(cold_status(true, ""), "valid");
        assert_eq!(
            cold_status(true, "f.lean:3:8: warning: declaration uses `sorry`"),
            "sorry"
        );
        assert_eq!(
            cold_status(false, "f.lean:3:8: error: unsolved goals"),
            "lean_error"
        );
        assert_eq!(
            dechunk(b"3\r\nabc\r\n2\r\nde\r\n0\r\n\r\n").unwrap(),
            b"abcde"
        );
    }
}
