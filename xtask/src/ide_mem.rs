//! `cargo xtask ide-mem [--files K] [--header TEXT] [--lean BIN]`: the language server's memory
//! with K files open that import the same header (spec 042), summed over /proc/PID/smaps_rollup's
//! `Pss` and `Rss` of the server and every process under it (its worker zygote, the shims and the
//! workers), once every file's diagnostics came. `--lean <stock lean>` measures stock Lean's
//! workers, each importing alone.

use crate::lsp_replay::Lsp;
use crate::repl_serve_mem::{process_mem, process_tree};
use serde_json::json;
use std::collections::BTreeSet;
use std::path::PathBuf;
use std::time::{Duration, Instant};

pub fn run_cmd(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut files = 8usize;
    let mut header = "import Lean".to_string();
    let mut lean: Option<PathBuf> = None;
    let mut stagger: Option<u64> = None;
    let mut verbose = false;
    while let Some(a) = args.next() {
        match a.as_str() {
            "--files" => {
                files = args
                    .next()
                    .and_then(|v| v.parse().ok())
                    .ok_or("--files takes a number")?
            }
            "--header" => header = args.next().ok_or("--header takes a text")?,
            "--lean" => lean = Some(PathBuf::from(args.next().ok_or("--lean takes a path")?)),
            "--verbose" => verbose = true,
            "--stagger" => {
                stagger = Some(
                    args.next()
                        .and_then(|v| v.parse().ok())
                        .ok_or("--stagger takes seconds")?,
                )
            }
            _ => return Err(format!("ide-mem: unknown argument {a}")),
        }
    }
    let root = crate::util::repo_root();
    let bin = lean.unwrap_or_else(|| root.join("target/slean-toolchain/bin/lean"));
    measure(&bin, &[], files, &header, stagger, verbose).map(|_| ())
}

/// What [`measure`] found: the time until every file's `#check` answered, the processes then,
/// and their memory (KiB).
pub struct IdeMem {
    pub ready_s: f64,
    pub processes: usize,
    pub pss_kib: u64,
    pub rss_kib: u64,
}

/// The language server `bin` (its environment `env`: `LEAN_PATH`, ...) with `files` files open
/// that each import `header`, measured once every file's `#check` answered.
pub fn measure(
    bin: &std::path::Path,
    env: &[(String, String)],
    files: usize,
    header: &str,
    stagger: Option<u64>,
    verbose: bool,
) -> Result<IdeMem, String> {
    let dir = std::env::temp_dir().join(format!("slean-ide-mem-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let log = dir.join("server.log");
    let mut lsp = Lsp::start(bin, &[], &dir, env, Some(&log))?;
    let timeout = Duration::from_secs(600);
    lsp.initialize(&dir, timeout)?;
    let start = Instant::now();
    let mut uris = BTreeSet::new();
    let mut done = BTreeSet::new();
    for i in 0..files {
        // `--stagger S`: the first file alone, then the others S seconds after its #check answered
        // (the zygote imports a header after the first worker did; spec 042 FR2).
        if i == 1
            && let Some(s) = stagger
        {
            wait_checked(
                &mut lsp,
                &uris,
                &mut done,
                Instant::now() + timeout,
                verbose,
            )?;
            std::thread::sleep(Duration::from_secs(s));
        }
        let path = dir.join(format!("F{i}.lean"));
        let text = format!("{header}\n#check ({i} : Nat)\n");
        std::fs::write(&path, &text).map_err(|e| format!("{}: {e}", path.display()))?;
        let uri = format!("file://{}", path.display());
        lsp.notify(
            "textDocument/didOpen",
            json!({"textDocument": {"uri": uri, "languageId": "lean4", "version": 1, "text": text}}),
        )?;
        uris.insert(uri);
    }
    // Every file's `#check` answered: its header imported and its command elaborated.
    wait_checked(
        &mut lsp,
        &uris,
        &mut done,
        Instant::now() + timeout,
        verbose,
    )?;
    let ready = start.elapsed();
    // Let the workers' background tasks settle before measuring.
    std::thread::sleep(Duration::from_secs(3));
    let server = lsp.pid();
    let tree = process_tree(server);
    let (mut pss, mut rss) = (0u64, 0u64);
    let mut kinds: std::collections::BTreeMap<&str, (usize, u64, u64)> = Default::default();
    for &p in &tree {
        let m = process_mem(p);
        pss += m.pss;
        rss += m.rss;
        let cmdline = std::fs::read(format!("/proc/{p}/cmdline")).unwrap_or_default();
        let has = |a: &[u8]| cmdline.split(|&b| b == 0).any(|x| x == a);
        let kind = if p == lsp.pid() {
            "server"
        } else if has(b"--slean-worker-zygote") {
            "zygote"
        } else if has(b"--worker") {
            "worker or shim"
        } else {
            "forked worker"
        };
        if verbose {
            println!(
                "  pid {p} {kind}: Pss {} MiB, private {} MiB",
                m.pss / 1024,
                m.private / 1024
            );
        }
        let e = kinds.entry(kind).or_default();
        e.0 += 1;
        e.1 += m.pss;
        e.2 += m.private;
    }
    for (k, (n, p, private)) in &kinds {
        println!(
            "  {k}: {n} process(es), Pss {} MiB, private {} MiB",
            p / 1024,
            private / 1024
        );
    }
    println!(
        "ide-mem: {files} files ({header:?}), {} processes, ready in {:.1} s: Pss {} MiB, Rss {} MiB",
        tree.len(),
        ready.as_secs_f64(),
        pss / 1024,
        rss / 1024,
    );
    let _ = lsp.shutdown(Duration::from_secs(30));
    let _ = std::fs::remove_dir_all(&dir);
    Ok(IdeMem {
        ready_s: ready.as_secs_f64(),
        processes: tree.len(),
        pss_kib: pss,
        rss_kib: rss,
    })
}

/// Reads the server's messages until every file of `uris` not in `done` had its `#check`
/// answered (an information diagnostic), adding them to `done`; an error diagnostic is an error.
fn wait_checked(
    lsp: &mut Lsp,
    uris: &BTreeSet<String>,
    done: &mut BTreeSet<String>,
    deadline: Instant,
    verbose: bool,
) -> Result<(), String> {
    while done.len() < uris.len() {
        let v = lsp.next(deadline)?;
        if verbose {
            eprintln!(
                "ide-mem: {}",
                v.to_string().chars().take(300).collect::<String>()
            );
        }
        if v["method"] == "textDocument/publishDiagnostics" {
            let uri = v["params"]["uri"].as_str().unwrap_or_default().to_string();
            let diags = v["params"]["diagnostics"]
                .as_array()
                .cloned()
                .unwrap_or_default();
            if let Some(e) = diags.iter().find(|d| d["severity"] == 1) {
                return Err(format!("{uri}: {}", e["message"]));
            }
            if diags.iter().any(|d| d["severity"] == 3) && uris.contains(&uri) {
                done.insert(uri);
            }
        }
    }
    Ok(())
}
