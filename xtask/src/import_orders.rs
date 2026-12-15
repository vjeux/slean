//! `cargo xtask import-orders` (spec 030 FR28): how much of a project's import work fork-server
//! bases could serve, measured from `lean`'s own import order. For each `.lean` file given (or
//! found under a directory given), a file holding only its header is checked with `lean`
//! (`SLEAN_LOG=import-order`: the closure walk's module order, the toolchain's modules included);
//! then the bases are chosen greedily over those orders (a base serves a file whose order starts
//! with it), each serving the most imports not served yet, and reported with what they cover.

use crate::util::{Args, repo_root};
use std::path::{Path, PathBuf};

const USAGE: &str = "usage: cargo xtask import-orders --lean BIN [--lean-path PATH] [--jobs N] [--bases K] FILE|DIR...

Checks each file's header alone with BIN (SLEAN_LOG=import-order) and reports the fork-server bases
(spec 030 FR28) that would serve the most of their imports: K of them (default 8). LEAN_PATH is
--lean-path, else the environment's.";

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["lean", "lean-path", "jobs", "bases", "orders"])?;
    if args.has("help") {
        println!("{USAGE}");
        return Ok(());
    }
    args.check(&["lean", "lean-path", "jobs", "bases", "orders", "help"])?;
    run(&args)
}

fn lean_files(p: &Path, out: &mut Vec<PathBuf>) {
    if p.is_dir() {
        let mut entries: Vec<PathBuf> = std::fs::read_dir(p)
            .into_iter()
            .flatten()
            .flatten()
            .map(|e| e.path())
            .collect();
        entries.sort();
        for e in entries {
            lean_files(&e, out);
        }
    } else if p.extension().is_some_and(|e| e == "lean") {
        out.push(p.to_path_buf());
    }
}

/// The header of a Lean file, verbatim: its leading `module`, `prelude` and import lines, with
/// the comments and blank lines among them; `None` when it has none.
fn header_text(text: &str) -> Option<String> {
    let mut out = String::new();
    let mut in_comment = 0usize;
    let mut any = false;
    for line in text.lines() {
        let t = line.trim();
        if in_comment > 0 || t.starts_with("/-") {
            in_comment += t.matches("/-").count();
            in_comment = in_comment.saturating_sub(t.matches("-/").count());
            continue;
        }
        if t.is_empty() || t.starts_with("--") {
            continue;
        }
        let words: Vec<&str> = t.split_whitespace().collect();
        let keyword = words
            .iter()
            .find(|w| !matches!(**w, "public" | "meta" | "private"))
            .copied();
        if t == "module" || t == "prelude" || keyword == Some("import") {
            out.push_str(line);
            out.push('\n');
            any |= keyword == Some("import") || t == "prelude";
        } else {
            break;
        }
    }
    any.then_some(out)
}

fn run(args: &Args) -> Result<(), String> {
    let k: usize = args
        .value("bases")
        .and_then(|j| j.parse().ok())
        .unwrap_or(8);
    let orders = match args.value("orders") {
        // A log written before (`SLEAN_LOG=import-order=FILE`): its lines as they are.
        Some(f) => {
            let text = std::fs::read_to_string(f).map_err(|e| format!("{f}: {e}"))?;
            parse_orders(&text).into_iter().collect()
        }
        None => collect_orders(args)?,
    };
    report(&orders, k);
    Ok(())
}

/// The log's lines (`import-order: FILE N M1 ... MN`): each file and its modules.
fn parse_orders(text: &str) -> Vec<(String, Vec<String>)> {
    text.lines()
        .filter_map(|l| {
            let mut it = l.strip_prefix("import-order: ")?.split(' ');
            let file = it.next()?.to_string();
            let _n = it.next()?;
            Some((file, it.map(String::from).collect()))
        })
        .collect()
}

/// Each given file's import order, from `lean` run on its header alone.
fn collect_orders(args: &Args) -> Result<Vec<(String, Vec<String>)>, String> {
    let lean = PathBuf::from(args.value("lean").ok_or(USAGE)?);
    let lean_path = args.value("lean-path").map(String::from);
    let jobs: usize = args.value("jobs").and_then(|j| j.parse().ok()).unwrap_or(8);
    let mut files = Vec::new();
    for p in &args.positional {
        lean_files(Path::new(p), &mut files);
    }
    if files.is_empty() {
        return Err(USAGE.into());
    }
    let scratch = repo_root().join("target/import-orders");
    let _ = std::fs::remove_dir_all(&scratch);
    std::fs::create_dir_all(&scratch).map_err(|e| e.to_string())?;
    let log = scratch.join("orders.log");
    let log_arg = format!("import-order={}", log.display());
    let mut headers = Vec::new();
    for (n, f) in files.iter().enumerate() {
        let text = std::fs::read_to_string(f).map_err(|e| format!("{}: {e}", f.display()))?;
        match header_text(&text) {
            Some(h) => {
                let tmp = scratch.join(format!("h{n}.lean"));
                std::fs::write(&tmp, h).map_err(|e| e.to_string())?;
                headers.push((f.clone(), tmp));
            }
            None => eprintln!("import-orders: {}: no header", f.display()),
        }
    }
    let failed = std::sync::Mutex::new(Vec::new());
    let next = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|s| {
        for _ in 0..jobs.max(1) {
            s.spawn(|| {
                loop {
                    let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some((f, tmp)) = headers.get(i) else {
                        break;
                    };
                    let mut c = std::process::Command::new(&lean);
                    c.arg(tmp).env("SLEAN_LOG", &log_arg);
                    if let Some(p) = &lean_path {
                        c.env("LEAN_PATH", p);
                    }
                    if !c.output().is_ok_and(|o| o.status.success()) {
                        failed.lock().unwrap().push(f.display().to_string());
                    }
                }
            });
        }
    });
    for f in failed.into_inner().unwrap().iter() {
        eprintln!("import-orders: {f}: its header did not import");
    }
    let text = std::fs::read_to_string(&log).unwrap_or_default();
    let by_tmp: std::collections::HashMap<String, Vec<String>> =
        parse_orders(&text).into_iter().collect();
    Ok(headers
        .iter()
        .filter_map(|(f, tmp)| {
            let o = by_tmp.get(&tmp.display().to_string())?;
            Some((f.display().to_string(), o.clone()))
        })
        .collect())
}

/// What `k` greedy bases serve of `orders`' imports, and how evenly.
fn report(orders: &[(String, Vec<String>)], k: usize) {
    let total: usize = orders.iter().map(|(_, o)| o.len()).sum();
    let mut distinct: Vec<&Vec<String>> = orders.iter().map(|(_, o)| o).collect();
    distinct.sort();
    distinct.dedup();
    println!(
        "{} files, {} imported modules in all (mean {:.0}), {} distinct import orders",
        orders.len(),
        total,
        total as f64 / orders.len().max(1) as f64,
        distinct.len()
    );
    let prefixes: Vec<Vec<String>> = orders.iter().map(|(_, o)| o.clone()).collect();
    let bases = choose_bases(&prefixes, k);
    let mut cumulative = 0;
    for (i, b) in bases.iter().enumerate() {
        cumulative += b.gain;
        println!(
            "base {}: {} modules (ends at {}), serves {} files, +{} imports, {:.1}% cumulated",
            i + 1,
            b.modules.len(),
            b.modules.last().cloned().unwrap_or_default(),
            b.serves,
            b.gain,
            100.0 * cumulative as f64 / total.max(1) as f64
        );
    }
    // Per file: the share of its order its deepest base serves.
    let mut shares: Vec<f64> = prefixes
        .iter()
        .map(|p| {
            let served = bases
                .iter()
                .filter(|b| p.starts_with(&b.modules))
                .map(|b| b.modules.len())
                .max()
                .unwrap_or(0);
            served as f64 / p.len().max(1) as f64
        })
        .collect();
    shares.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    let at = |q: f64| shares[((shares.len() as f64 - 1.0) * q) as usize];
    if !shares.is_empty() {
        println!(
            "share of a file's order its base serves: min {:.2}, p10 {:.2}, median {:.2}, p90 {:.2}, max {:.2}",
            at(0.0),
            at(0.1),
            at(0.5),
            at(0.9),
            at(1.0)
        );
    }
}

/// A base: its modules (a prefix of import orders), how many orders start with it, and the
/// imports it serves that the bases chosen before it did not.
struct Base {
    modules: Vec<String>,
    serves: usize,
    gain: usize,
}

/// Up to `k` bases chosen greedily over `orders` (slean-build's `lake::bases::choose_bases`, the
/// same choice; xtask does not depend on slean-build, whose serde_json `preserve_order` feature
/// would change the key order of xtask's own JSON): each serves the most imports not served yet, an
/// order served by the deepest chosen base it starts with. One pass over the orders' trie a base.
fn choose_bases(orders: &[Vec<String>], k: usize) -> Vec<Base> {
    let mut parent: Vec<usize> = vec![0];
    let mut depth: Vec<usize> = vec![0];
    let mut symbol: Vec<String> = vec![String::new()];
    let mut ends: Vec<usize> = vec![0];
    let mut child: std::collections::HashMap<(usize, String), usize> =
        std::collections::HashMap::new();
    for o in orders {
        let mut v = 0;
        for x in o {
            v = match child.get(&(v, x.clone())) {
                Some(&c) => c,
                None => {
                    let c = parent.len();
                    parent.push(v);
                    depth.push(depth[v] + 1);
                    symbol.push(x.clone());
                    ends.push(0);
                    child.insert((v, x.clone()), c);
                    c
                }
            };
        }
        ends[v] += 1;
    }
    let n = parent.len();
    let mut total = ends.clone();
    for v in (1..n).rev() {
        total[parent[v]] += total[v];
    }
    let mut chosen_node = vec![false; n];
    let mut chosen = Vec::new();
    for _ in 0..k {
        let mut free = ends.clone();
        for v in (1..n).rev() {
            if !chosen_node[v] {
                free[parent[v]] += free[v];
            }
        }
        let mut above = vec![0usize; n];
        let mut best: Option<(usize, usize)> = None;
        for v in 1..n {
            let p = parent[v];
            above[v] = if chosen_node[p] { depth[p] } else { above[p] };
            if chosen_node[v] {
                continue;
            }
            let gain = (depth[v] - above[v]) * free[v];
            if gain > 0 && best.is_none_or(|(_, g)| gain > g) {
                best = Some((v, gain));
            }
        }
        let Some((v, gain)) = best else {
            break;
        };
        chosen_node[v] = true;
        let mut modules = Vec::new();
        let mut u = v;
        while u != 0 {
            modules.push(symbol[u].clone());
            u = parent[u];
        }
        modules.reverse();
        chosen.push(Base {
            modules,
            serves: total[v],
            gain,
        });
    }
    chosen
}
