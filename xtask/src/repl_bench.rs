//! `cargo xtask repl bench` (spec 034 FR6): the reference REPL against `slean repl` on a Mathlib
//! session, the way prover harnesses drive it: `import Mathlib`, short theorems each checked on
//! that environment, and a tactic-mode search from one proof state. Each workload runs with the
//! client waiting for each response and with the client writing its requests at once
//! (pipelined), in rounds that alternate the order of the two sides (spec 005 FR9); a pool of
//! processes per side measures the memory the processes share.

use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::mpsc;
use std::time::{Duration, Instant};

pub const USAGE: &str = "\
  repl bench --repl DIR --mathlib DIR [--reference-toolchain TC] [--candidate 'PROGRAM ARGS…']
             [--rounds N] [--pool K] [--workloads W,…] [--prover N] [--verify-batch]
             [--problems FILE|DIR [--problems-n N] [--clients K]] [--candidate-only] [--json FILE]
             [--keep DIR]
      spec 034 FR6: the reference REPL (DIR's .lake/build/bin/repl, built with TC, default elan's
      v4.36.0) against the candidate (default `<repo>/target/slean-toolchain/bin/lean repl`) on
      sessions over the Mathlib project DIR (its LEAN_PATH from TC's `lake env`): `import
      Mathlib` alone, then 60 theorems on its environment, then 30 tactics on one proof state,
      each sequential (the client waits for each response) and pipelined (the requests after
      the import written at once). N rounds (default 3) alternate the sides' order; the best
      round is reported with each round's pairs, the responses compared, and K processes per
      side (default 4, 0 for none) hold the imported Mathlib at once to sum their proportional
      memory (PSS). --workloads: only those (import, theorems, theorems-pipelined, tactics,
      tactics-pipelined, tactics-twice, prover, prover-pipelined, prover-checked, search-batch):
      the prover workloads send N (default 6) of the theorems as AI-prover harnesses do, the
      whole file with `import Mathlib` in every request: the reference imports each time and
      keeps every import (about 2 GB more a request), slean imports once.
      --verify-batch: the prover files through the candidate's `verify-batch` too (spec 033),
      plain and --strict. --problems: the first N (default 50) problems of a DeepSeek-Prover-style
      JSONL file (its miniF2F file: `header`, `formal_statement`) or of a directory of Lean files
      ending in their proof's `sorry` (PutnamBench's lean4/src) give the problems-commands
      workloads (8 portfolio tactics on each, as commands on the header's environment;
      sequential, pipelined, and with cheat checks), problems-search (each statement's proof
      state, then the portfolio: one tactic a request against one batch a proof state), and
      problems-clients (K workers at once, default 16: K reference processes against K clients of
      one `slean repl --serve`, each a share of the attempts; peak PSS of all of them).
      Responses are compared as JSON, also with the ids of new proof states masked (a tactic
      that makes a proof state on one side only shifts every later new id); the differing ones
      are printed. --candidate-only: the workloads on the candidate alone, timed, nothing
      compared. --keep: each workload's requests, best responses and differences in DIR.";

/// The theorems of the `theorems` workloads: short goals across Mathlib's usual tactics.
pub const THEOREMS: &[&str] = &[
    "theorem t01 (a b : ℕ) : a + b = b + a := by omega",
    "theorem t02 (a b c : ℕ) : a * (b + c) = a * b + a * c := by ring",
    "theorem t03 (x : ℝ) (h : 0 < x) : 0 < x ^ 2 := by positivity",
    "theorem t04 (x y : ℝ) (h : x < y) : x < y + 1 := by linarith",
    "theorem t05 : (2 : ℝ) + 2 = 4 := by norm_num",
    "theorem t06 (n : ℕ) (h : n % 2 = 1) : n ≠ 0 := by omega",
    "theorem t07 (x : ℝ) : x ^ 2 - 2 * x + 1 ≥ 0 := by nlinarith [sq_nonneg (x - 1)]",
    "theorem t08 (s t : Set ℕ) : s ∩ t ⊆ s := Set.inter_subset_left",
    "theorem t09 (l : List ℕ) : (l ++ []).length = l.length := by simp",
    "theorem t10 (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩",
    "theorem t11 (a b : ℤ) (h : a = b) : a + 1 = b + 1 := by rw [h]",
    "theorem t12 : Nat.Prime 97 := by norm_num",
    "theorem t13 (x : ℝ) (hx : 2 ≤ x) : 4 ≤ x ^ 2 := by nlinarith",
    "theorem t14 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := mul_nonneg ha hb",
    "theorem t15 (f : ℕ → ℕ) (hf : ∀ n, f n = n + 1) : f 3 = 4 := by simp [hf]",
    "theorem t16 : (Finset.range 10).sum id = 45 := by decide",
    "theorem t17 (a : ℤ) : a ^ 2 ≥ 0 := by positivity",
    "theorem t18 (x y : ℝ) (h₁ : x + y = 10) (h₂ : x - y = 2) : x = 6 := by linarith",
    "theorem t19 (n : ℕ) : n * 2 % 2 = 0 := by omega",
    "theorem t20 (a b : ℚ) (h : a < b) : (a + b) / 2 < b := by linarith",
    "theorem t21 (x : ℝ) (h : x ^ 2 = 4) (hx : 0 < x) : x = 2 := by nlinarith [sq_nonneg (x - 2), sq_nonneg (x + 2)]",
    "theorem t22 (a b c : ℝ) : a * b * c = c * b * a := by ring",
    "theorem t23 (z : ℂ) : z + 0 = z := by simp",
    "theorem t24 (n : ℕ) (hn : 0 < n) : 1 ≤ n := hn",
    "theorem t25 (x : ℝ) : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := Real.cos_sq_add_sin_sq x",
    "theorem t26 (a b : ℕ) (h : a ≤ b) : a < b + 1 := by omega",
    "theorem t27 (x : ℝ) (h : 0 ≤ x) : Real.sqrt (x ^ 2) = x := Real.sqrt_sq h",
    "theorem t28 (l : List ℕ) : l.reverse.reverse = l := by simp",
    "theorem t29 (p : Prop) : p ∨ ¬p := em p",
    "theorem t30 (a b : ℝ) (hab : a < b) : ¬ (b < a) := by linarith",
    "theorem t31 (x : ℝ) (hx : 0 < x) : x / x = 1 := div_self (ne_of_gt hx)",
    "theorem t32 (m n : ℕ) (h : m ∣ n) (hn : n ∣ m) : m = n := Nat.dvd_antisymm h hn",
    "theorem t33 (a b : ℤ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring",
    "theorem t34 (s : Finset ℕ) (h : s = {1, 2, 3}) : s.card = 3 := by subst h; rfl",
    "theorem t35 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 < x * y + x := by positivity",
    "theorem t36 : (7 : ℤ) ∣ 49 := by norm_num",
    "theorem t37 (n : ℕ) : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n",
    "theorem t38 (a b : ℕ) (h₁ : a + b = 7) (h₂ : a = 3) : b = 4 := by omega",
    "theorem t39 (x : ℝ) (h : 3 * x + 2 = 11) : x = 3 := by linarith",
    "theorem t40 (f : ℝ → ℝ) (hf : ∀ x, f x = 2 * x) : f 5 = 10 := by rw [hf]; norm_num",
    "theorem t41 (A B : Set ℕ) (h : A ⊆ B) (x : ℕ) (hx : x ∈ A) : x ∈ B := h hx",
    "theorem t42 (a : ℝ) (h : a ^ 2 = 0) : a = 0 := by nlinarith [sq_nonneg a]",
    "theorem t43 (n : ℕ) (h : 3 ≤ n) : 9 ≤ n ^ 2 := by nlinarith",
    "theorem t44 (a b : ℝ) (h : a = 2 * b) (hb : b = 3) : a = 6 := by subst hb; linarith",
    "theorem t45 (q : ℚ) (h : 2 * q = 1) : q = 1 / 2 := by linarith",
    "theorem t46 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)",
    "theorem t47 (x : ℕ) (h : x + 3 = 5) : x = 2 := by omega",
    "theorem t48 (a b c : ℝ) (h₁ : a < b) (h₂ : b < c) : a < c := lt_trans h₁ h₂",
    "theorem t49 (s : Set ℝ) (hs : s = Set.Icc 0 1) : (1 / 2 : ℝ) ∈ s := by subst hs; constructor <;> norm_num",
    "theorem t50 (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by induction n with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring",
    "theorem t51 (x y : ℤ) (h : x - y = 3) (h' : x + y = 7) : x = 5 := by omega",
    "theorem t52 (a : ℝ) (ha : 1 < a) : 0 < Real.log a := Real.log_pos ha",
    "theorem t53 (x : ℝ) : |x| ≥ 0 := abs_nonneg x",
    "theorem t54 (a b : ℝ) (h : |a - b| < 1) : a < b + 1 := by linarith [le_abs_self (a - b)]",
    "theorem t55 (n : ℕ) (hn : n % 4 = 3) : n % 2 = 1 := by omega",
    "theorem t56 (z : ℂ) (h : z = 1 + Complex.I) : z.re = 1 := by subst h; simp",
    "theorem t57 (x : ℝ) (hx : 0 < x) : Real.exp (Real.log x) = x := Real.exp_log hx",
    "theorem t58 (a b : ℕ) : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b",
    "theorem t59 (p q r : Prop) (hpq : p → q) (hqr : q → r) : p → r := fun hp => hqr (hpq hp)",
    "theorem t60 (x : ℝ) (h₀ : x ≠ 0) : x ^ 2 > 0 := by positivity",
];

/// The `tactics` workloads' proof state, from a theorem left to `sorry`.
pub const SEARCH_GOAL: &str = "theorem search_goal (x y : ℝ) (h₀ : 0 < x) (h₁ : 0 < y) (h₂ : x + y = 1) : x * y ≤ 1 / 4 := by sorry";

/// The tactics tried on it, the way a search's candidates come.
pub const SEARCH_TACTICS: &[&str] = &[
    "simp",
    "norm_num",
    "linarith",
    "nlinarith",
    "positivity",
    "ring_nf",
    "field_simp",
    "nlinarith [sq_nonneg (x - y)]",
    "nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]",
    "nlinarith [sq_nonneg (x - y), h₀, h₁]",
    "nlinarith [mul_pos h₀ h₁]",
    "linarith [sq_nonneg (x - y)]",
    "have h : y = 1 - x := by linarith",
    "subst h₂",
    "rw [show y = 1 - x by linarith]",
    "norm_num [h₂]",
    "simp [h₂]",
    "constructor",
    "intro h",
    "exact le_of_lt (by nlinarith [sq_nonneg (x - y)])",
    "apply le_of_sub_nonneg",
    "nlinarith [sq_nonneg (x - 1 / 2)]",
    "nlinarith [sq_nonneg (2 * x - 1)]",
    "positivity",
    "ring_nf; nlinarith [sq_nonneg (x - y)]",
    "field_simp; nlinarith [sq_nonneg (x - y)]",
    "by_contra h; nlinarith [sq_nonneg (x - y)]",
    "nlinarith [sq_nonneg (x - y), sq_nonneg (x + y - 1)]",
    "aesop",
    "omega",
];

/// One workload: its requests (one JSON object each) and, when pipelined, the index from which
/// they are written at once (the import's response is awaited first).
struct Workload {
    name: &'static str,
    requests: Vec<String>,
    /// The candidate's requests when they differ (slean's extensions: a batch for the reference's
    /// requests one by one, cheat checks added).
    candidate: Option<Vec<String>>,
    pipelined_from: Option<usize>,
}

fn json_str(s: &str) -> String {
    serde_json::Value::String(s.into()).to_string()
}

fn workloads(prover_n: usize) -> Vec<Workload> {
    let import = "{\"cmd\": \"import Mathlib\"}".to_string();
    let prover: Vec<String> = THEOREMS
        .iter()
        .take(prover_n)
        .map(|t| format!("{{\"cmd\": {}}}", json_str(&format!("{PROVER_HEADER}{t}"))))
        .collect();
    let theorems: Vec<String> = std::iter::once(import.clone())
        .chain(
            THEOREMS
                .iter()
                .map(|t| format!("{{\"cmd\": {}, \"env\": 0}}", json_str(t))),
        )
        .collect();
    let tactics: Vec<String> = [
        import.clone(),
        format!("{{\"cmd\": {}, \"env\": 0}}", json_str(SEARCH_GOAL)),
    ]
    .into_iter()
    .chain(
        SEARCH_TACTICS
            .iter()
            .map(|t| format!("{{\"tactic\": {}, \"proofState\": 0}}", json_str(t))),
    )
    .collect();
    vec![
        Workload {
            name: "import",
            requests: vec![import],
            candidate: None,
            pipelined_from: None,
        },
        Workload {
            name: "theorems",
            requests: theorems.clone(),
            candidate: None,
            pipelined_from: None,
        },
        Workload {
            name: "theorems-pipelined",
            requests: theorems,
            candidate: None,
            pipelined_from: Some(1),
        },
        Workload {
            name: "tactics",
            requests: tactics.clone(),
            candidate: None,
            pipelined_from: None,
        },
        Workload {
            name: "tactics-pipelined",
            requests: tactics.clone(),
            candidate: None,
            pipelined_from: Some(2),
        },
        // The tactics twice, sequential: the second pass shows the cost of the first use of each
        // function (loading, decoding and compiling the code the tactics run).
        Workload {
            name: "tactics-twice",
            requests: tactics
                .iter()
                .cloned()
                .chain(tactics[2..].iter().cloned())
                .collect(),
            candidate: None,
            pipelined_from: None,
        },
        // AI-prover harnesses (Kimina, DeepSeek-Prover, Goedel-Prover): every request carries the
        // whole file, header and preamble included, on no environment.
        Workload {
            name: "prover",
            requests: prover.clone(),
            candidate: None,
            pipelined_from: None,
        },
        Workload {
            name: "prover-pipelined",
            requests: prover.clone(),
            candidate: None,
            pipelined_from: Some(1),
        },
        // The same with slean's cheat checks (spec 034 FR10) on every request; compared without
        // their `slean` key.
        Workload {
            name: "prover-checked",
            requests: prover.clone(),
            candidate: Some(
                prover
                    .iter()
                    .map(|r| {
                        format!(
                            "{}, \"slean\": {{\"cheatCheck\": true}}}}",
                            r.trim_end_matches('}')
                        )
                    })
                    .collect(),
            ),
            pipelined_from: Some(1),
        },
        // A search's candidates as one tactic batch (spec 034 FR7) against the reference's
        // requests one by one.
        Workload {
            name: "search-batch",
            requests: tactics.clone(),
            candidate: Some(vec![
                tactics[0].clone(),
                tactics[1].clone(),
                format!(
                    "{{\"proofState\": 0, \"slean\": {{\"tactics\": [{}]}}}}",
                    SEARCH_TACTICS
                        .iter()
                        .map(|t| json_str(t))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            ]),
            pipelined_from: None,
        },
    ]
}

/// The header and preamble of an AI-prover request (Kimina's and DeepSeek-Prover's).
pub const PROVER_HEADER: &str = "import Mathlib\nimport Aesop\n\nset_option maxHeartbeats 400000\n\nopen BigOperators Real Nat Topology Rat\n\n";

/// A candidate's responses as the reference's would read: a batch's results one by one, and
/// each response without slean's `slean` key.
fn as_reference(responses: &[String]) -> Vec<serde_json::Value> {
    let mut out = vec![];
    for r in responses {
        let Ok(mut v) = serde_json::from_str::<serde_json::Value>(r.trim()) else {
            out.push(serde_json::Value::String(r.clone()));
            continue;
        };
        if let Some(results) = v
            .get("slean")
            .and_then(|s| s.get("results"))
            .and_then(|r| r.as_array())
        {
            out.extend(results.iter().cloned());
            continue;
        }
        if let Some(o) = v.as_object_mut() {
            o.remove("slean");
        }
        out.push(v);
    }
    out
}

/// A side: its name, command line, and the toolchain `bin` directory first on its PATH (the
/// reference REPL finds its sysroot through `lean` on PATH).
struct Side {
    name: &'static str,
    argv: Vec<String>,
    bin: PathBuf,
}

impl Side {
    fn path(&self) -> String {
        format!(
            "{}:{}",
            self.bin.display(),
            std::env::var("PATH").unwrap_or_default()
        )
    }
}

/// One session's measurements.
#[derive(Clone, Default)]
struct Run {
    /// From the start to the import's response.
    import_s: f64,
    /// From the import's response to the last response.
    rest_s: f64,
    wall_s: f64,
    cpu_s: f64,
    rss_kb: u64,
    responses: Vec<String>,
    /// Each request's time to its response (sequential workloads).
    latencies: Vec<f64>,
    exit: String,
    /// The request at which the session ended early (its process exited or stopped answering).
    ended_at: Option<usize>,
    /// The end of the process's stderr.
    stderr_tail: String,
}

/// Spawns `side` on `lean_path` and drives it through `w`; its responses and usage.
fn run_session(
    side: &Side,
    requests: &[String],
    pipelined_from: Option<usize>,
    lean_path: &str,
    cwd: &Path,
) -> Result<Run, String> {
    let started = Instant::now();
    static SESSIONS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let err_path = std::env::temp_dir().join(format!(
        "slean-repl-bench-{}-{}.err",
        std::process::id(),
        SESSIONS.fetch_add(1, std::sync::atomic::Ordering::SeqCst)
    ));
    let err_file = std::fs::File::create(&err_path).map_err(|e| e.to_string())?;
    let mut child = Command::new(&side.argv[0])
        .args(&side.argv[1..])
        .current_dir(cwd)
        .env("LEAN_PATH", lean_path)
        .env("PATH", side.path())
        .env("LEAN_BACKTRACE", "0")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(err_file)
        .spawn()
        .map_err(|e| format!("{}: {e}", side.argv[0]))?;
    let mut stdin = child.stdin.take().ok_or("no stdin")?;
    let stdout = child.stdout.take().ok_or("no stdout")?;
    let (tx, rx) = mpsc::channel::<String>();
    let reader = std::thread::spawn(move || {
        let mut r = BufReader::new(stdout);
        let mut acc = String::new();
        loop {
            let mut line = String::new();
            match r.read_line(&mut line) {
                Ok(0) | Err(_) => return,
                Ok(_) => {
                    if line == "\n" {
                        if tx.send(std::mem::take(&mut acc)).is_err() {
                            return;
                        }
                    } else {
                        acc.push_str(&line);
                    }
                }
            }
        }
    });
    let timeout = Duration::from_secs(1800);
    let mut responses = vec![];
    let mut latencies = vec![];
    let mut import_s = 0.0;
    let send = |stdin: &mut std::process::ChildStdin, req: &str| -> Result<(), String> {
        stdin
            .write_all(format!("{req}\n\n").as_bytes())
            .and_then(|()| stdin.flush())
            .map_err(|e| format!("{}: writing a request: {e}", side.name))
    };
    let n = requests.len();
    let mut k = 0;
    // The request the session ended at (the process exited or stopped answering), if it did.
    let mut ended_at: Option<usize> = None;
    while k < n {
        if pipelined_from.is_some_and(|from| k >= from) {
            let mut all = String::new();
            for r in &requests[k..] {
                all.push_str(r);
                all.push_str("\n\n");
            }
            let _ = stdin.write_all(all.as_bytes()).and_then(|()| stdin.flush());
            for j in k..n {
                match rx.recv_timeout(timeout) {
                    Ok(r) => responses.push(r),
                    Err(_) => {
                        ended_at = Some(j);
                        break;
                    }
                }
            }
            break;
        }
        let sent_at = Instant::now();
        let answer = send(&mut stdin, &requests[k])
            .ok()
            .and_then(|()| rx.recv_timeout(timeout).ok());
        let Some(answer) = answer else {
            ended_at = Some(k);
            break;
        };
        responses.push(answer);
        latencies.push(sent_at.elapsed().as_secs_f64());
        if k == 0 {
            import_s = started.elapsed().as_secs_f64();
        }
        k += 1;
    }
    let wall_s = started.elapsed().as_secs_f64();
    drop(stdin);
    if ended_at.is_some() {
        // A process that stopped answering is stopped; one that exited is reaped.
        let _ = child.kill();
    }
    #[cfg(unix)]
    let (cpu_s, rss_kb, exit) = {
        use wait4::Wait4 as _;
        let r = child.wait4().map_err(|e| format!("wait4: {e}"))?;
        (
            (r.rusage.utime + r.rusage.stime).as_secs_f64(),
            r.rusage.maxrss / 1024,
            format!("{:?}", r.status.code()),
        )
    };
    #[cfg(not(unix))]
    let (cpu_s, rss_kb, exit) = {
        let st = child.wait().map_err(|e| format!("wait: {e}"))?;
        (0.0, 0u64, format!("{:?}", st.code()))
    };
    let _ = reader.join();
    let err = std::fs::read(&err_path).unwrap_or_default();
    let _ = std::fs::remove_file(&err_path);
    let tail = String::from_utf8_lossy(&err[err.len().saturating_sub(400)..]).to_string();
    Ok(Run {
        ended_at,
        stderr_tail: tail,
        import_s,
        rest_s: wall_s - import_s,
        wall_s,
        cpu_s,
        rss_kb,
        responses,
        latencies,
        exit,
    })
}

/// A process tree's proportional set size, in KiB: the root and its descendants (by the parent
/// field of /proc/*/stat), each `Pss` of /proc/PID/smaps_rollup.
fn tree_pss_kb(root: u32) -> u64 {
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
    tree.iter()
        .filter_map(|pid| std::fs::read_to_string(format!("/proc/{pid}/smaps_rollup")).ok())
        .filter_map(|s| {
            s.lines()
                .find_map(|l| l.strip_prefix("Pss:"))
                .and_then(|v| v.trim().trim_end_matches("kB").trim().parse::<u64>().ok())
        })
        .sum()
}

/// K processes of `side` each answering `import Mathlib` and a theorem, alive together: the sum
/// of their trees' PSS, and the slowest one's time to that point.
fn pool(
    side: &Side,
    k: usize,
    lean_path: &str,
    cwd: &Path,
    server: Option<&Path>,
) -> Result<(u64, f64), String> {
    let started = Instant::now();
    let mut children = vec![];
    for _ in 0..k {
        let mut cmd = Command::new(&side.argv[0]);
        if let Some(s) = server {
            cmd.env("SLEAN_REPL_SERVER", s);
        }
        let mut child = cmd
            .args(&side.argv[1..])
            .current_dir(cwd)
            .env("LEAN_PATH", lean_path)
            .env("PATH", side.path())
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|e| format!("{}: {e}", side.argv[0]))?;
        let mut stdin = child.stdin.take().ok_or("no stdin")?;
        stdin
            .write_all(
                format!(
                    "{{\"cmd\": \"import Mathlib\"}}\n\n{{\"cmd\": {}, \"env\": 0}}\n\n",
                    json_str(THEOREMS[0])
                )
                .as_bytes(),
            )
            .map_err(|e| e.to_string())?;
        let out = BufReader::new(child.stdout.take().ok_or("no stdout")?);
        children.push((child, stdin, out));
    }
    // Both responses of every process.
    for (_, _, out) in children.iter_mut() {
        let mut blanks = 0;
        while blanks < 2 {
            let mut line = String::new();
            if out.read_line(&mut line).map_err(|e| e.to_string())? == 0 {
                return Err(format!("{}: a pool process ended early", side.name));
            }
            if line == "\n" {
                blanks += 1;
            }
        }
    }
    let ready = started.elapsed().as_secs_f64();
    let pss: u64 = children.iter().map(|(c, _, _)| tree_pss_kb(c.id())).sum();
    for (mut c, stdin, _) in children {
        drop(stdin);
        let _ = c.wait();
    }
    Ok((pss, ready))
}

pub fn run(a: &crate::util::Args) -> Result<(), String> {
    let repl = PathBuf::from(
        a.value("repl")
            .ok_or(format!("--repl DIR is required\n{USAGE}"))?,
    );
    let mathlib = PathBuf::from(
        a.value("mathlib")
            .ok_or(format!("--mathlib DIR is required\n{USAGE}"))?,
    );
    let repl = std::fs::canonicalize(&repl).map_err(|e| format!("{}: {e}", repl.display()))?;
    let mathlib =
        std::fs::canonicalize(&mathlib).map_err(|e| format!("{}: {e}", mathlib.display()))?;
    let reference_tc = match a.value("reference-toolchain") {
        Some(t) => PathBuf::from(t),
        None => crate::gen_check::lean_sysroot()?,
    };
    let rounds: usize = a
        .value("rounds")
        .map(|r| r.parse().map_err(|_| "--rounds N".to_string()))
        .transpose()?
        .unwrap_or(3);
    let pool_k: usize = a
        .value("pool")
        .map(|r| r.parse().map_err(|_| "--pool K".to_string()))
        .transpose()?
        .unwrap_or(4);
    // Mathlib's LEAN_PATH, from the reference toolchain's Lake.
    let out = Command::new(reference_tc.join("bin/lake"))
        .args(["env", "printenv", "LEAN_PATH"])
        .current_dir(&mathlib)
        .env(
            "PATH",
            format!("{}:/usr/bin:/bin", reference_tc.join("bin").display()),
        )
        .output()
        .map_err(|e| format!("lake env: {e}"))?;
    let lean_path = String::from_utf8_lossy(&out.stdout).trim().to_string();
    if lean_path.is_empty() {
        return Err(format!(
            "lake env gave no LEAN_PATH in {}",
            mathlib.display()
        ));
    }
    let candidate: Vec<String> = match a.value("candidate") {
        Some(c) => c.split_whitespace().map(String::from).collect(),
        None => vec![
            crate::util::repo_root()
                .join("target/slean-toolchain/bin/lean")
                .display()
                .to_string(),
            "repl".into(),
        ],
    };
    let sides = [
        Side {
            name: "reference",
            argv: vec![repl.join(".lake/build/bin/repl").display().to_string()],
            bin: reference_tc.join("bin"),
        },
        Side {
            name: "slean",
            bin: Path::new(&candidate[0])
                .parent()
                .map(Path::to_path_buf)
                .unwrap_or_default(),
            argv: candidate,
        },
    ];
    let cwd = std::env::temp_dir();
    // Warm-up, untimed: page caches, and slean's import images (built by the first import).
    let warm = Workload {
        name: "warm-up",
        requests: vec!["{\"cmd\": \"import Mathlib\"}".into()],
        candidate: None,
        pipelined_from: None,
    };
    for s in &sides {
        run_session(s, &warm.requests, None, &lean_path, &cwd)?;
    }
    let mut report = serde_json::Map::new();
    println!(
        "repl bench: {} rounds, sides in alternating order (spec 005 FR9); best round shown",
        rounds
    );
    println!(
        "{:<20} {:>10} {:>10} {:>10} {:>10} {:>10}  {}",
        "workload", "side", "import s", "rest s", "cpu s", "rss MB", "rounds (wall s)"
    );
    let only: Option<Vec<String>> = a
        .value("workloads")
        .map(|w| w.split(',').map(String::from).collect());
    let prover_n: usize = a
        .value("prover")
        .map(|r| r.parse().map_err(|_| "--prover N".to_string()))
        .transpose()?
        .unwrap_or(6);
    let mut all = workloads(prover_n);
    let mut problem_set: Option<(String, Vec<String>)> = None;
    if let Some(p) = a.value("problems") {
        let n: usize = a
            .value("problems-n")
            .map(|r| r.parse().map_err(|_| "--problems-n N".to_string()))
            .transpose()?
            .unwrap_or(50);
        let (header, statements) = load_problems(p, n)?;
        let ok = searchable(&sides[0], &header, &statements, &lean_path, &cwd)?;
        let limit_ms: u64 = a
            .value("search-limit-ms")
            .map(|r| r.parse().map_err(|_| "--search-limit-ms MS".to_string()))
            .transpose()?
            .unwrap_or(60000);
        let excluded = if only
            .as_ref()
            .is_none_or(|o| o.iter().any(|n| n == "problems-search"))
        {
            unbounded_attempts(
                &sides[1],
                &header,
                &statements,
                &ok,
                &lean_path,
                &cwd,
                limit_ms,
            )?
        } else {
            Default::default()
        };
        println!(
            "problems: {} from {p}, {} with a proof state to search from; {} of their attempts left out of the search (not done in {limit_ms} ms on the candidate, left out on both sides)",
            statements.len(),
            ok.len(),
            excluded.len()
        );
        for (ps, t) in &excluded {
            println!(
                "  left out: {} on {}",
                PORTFOLIO[*t],
                statements[ok[*ps]]
                    .lines()
                    .next()
                    .unwrap_or("")
                    .chars()
                    .take(80)
                    .collect::<String>()
            );
        }
        all.extend(minif2f_workloads(&header, &statements, &ok, &excluded));
        problem_set = Some((header, statements));
    }
    if let Some(dir) = a.value("dump") {
        // The workloads' requests, without running them.
        std::fs::create_dir_all(dir).map_err(|e| format!("{dir}: {e}"))?;
        for w in &all {
            let p = Path::new(dir).join(format!("{}.in", w.name));
            std::fs::write(&p, w.requests.join("\n\n") + "\n\n").map_err(|e| e.to_string())?;
            if let Some(c) = &w.candidate {
                let p = Path::new(dir).join(format!("{}.candidate.in", w.name));
                std::fs::write(&p, c.join("\n\n") + "\n\n").map_err(|e| e.to_string())?;
            }
        }
        println!("repl bench: workloads written to {dir}");
        return Ok(());
    }
    let candidate_only = a.has("candidate-only");
    for w in all {
        if only
            .as_ref()
            .is_some_and(|o| !o.iter().any(|n| n == w.name))
        {
            continue;
        }
        let mut runs: [Vec<Run>; 2] = [vec![], vec![]];
        for round in 0..rounds {
            let order: [usize; 2] = if round % 2 == 0 { [0, 1] } else { [1, 0] };
            for s in order {
                if candidate_only && s == 0 {
                    continue;
                }
                let reqs = match (s, &w.candidate) {
                    (1, Some(c)) => c,
                    _ => &w.requests,
                };
                runs[s].push(run_session(
                    &sides[s],
                    reqs,
                    w.pipelined_from,
                    &lean_path,
                    &cwd,
                )?);
            }
        }
        // The fastest complete round (a round that ended early only when none is complete).
        let best = |rs: &[Run]| -> Run {
            rs.iter()
                .min_by(|a, b| {
                    (a.ended_at.is_some(), a.wall_s)
                        .partial_cmp(&(b.ended_at.is_some(), b.wall_s))
                        .unwrap_or(std::cmp::Ordering::Equal)
                })
                .cloned()
                .unwrap_or_default()
        };
        let (rb, cb) = (best(&runs[0]), best(&runs[1]));
        if candidate_only {
            let walls: Vec<String> = runs[1].iter().map(|r| format!("{:.2}", r.wall_s)).collect();
            println!(
                "{:<20} {:>10} {:>10.2} {:>10.2} {:>10.2} {:>10.0}  {}{}",
                w.name,
                sides[1].name,
                cb.import_s,
                cb.rest_s,
                cb.cpu_s,
                cb.rss_kb as f64 / 1024.0,
                walls.join(" "),
                cb.ended_at
                    .map_or(String::new(), |k| format!("  ENDED at request {}", k + 1))
            );
            continue;
        }
        for (s, b) in [(0, &rb), (1, &cb)] {
            if let Some(k) = b.ended_at {
                let reqs = match (s, &w.candidate) {
                    (1, Some(c)) => c,
                    _ => &w.requests,
                };
                println!(
                    "{:<20} {:>10} ENDED at request {} of {} (exit {}): {}\n{:<20} stderr: {}",
                    w.name,
                    sides[s].name,
                    k + 1,
                    reqs.len(),
                    b.exit,
                    reqs.get(k)
                        .map_or("", |r| r.as_str())
                        .chars()
                        .take(160)
                        .collect::<String>(),
                    "",
                    b.stderr_tail.trim().replace('\n', " | ")
                );
            }
        }
        if let Some(dir) = a.value("keep") {
            std::fs::create_dir_all(dir).map_err(|e| format!("{dir}: {e}"))?;
            for (s, b) in [(0, &rb), (1, &cb)] {
                let p = Path::new(dir).join(format!("{}.{}.out", w.name, sides[s].name));
                std::fs::write(&p, b.responses.join("\n\n")).map_err(|e| e.to_string())?;
            }
            let p = Path::new(dir).join(format!("{}.in", w.name));
            std::fs::write(&p, w.requests.join("\n\n") + "\n\n").map_err(|e| e.to_string())?;
        }
        let reference: Vec<serde_json::Value> = rb
            .responses
            .iter()
            .map(|r| serde_json::from_str(r.trim()).unwrap_or(serde_json::Value::String(r.clone())))
            .collect();
        let candidate = as_reference(&cb.responses);
        let identical = reference
            .iter()
            .zip(&candidate)
            .filter(|(a, b)| a == b)
            .count();
        // The same with the ids of new proof states masked: a tactic that creates a proof state on
        // one side only shifts every later new id, which would count every later response again.
        let named = named_proof_states(&w.requests);
        let masked_ref: Vec<serde_json::Value> = reference
            .iter()
            .map(|v| mask_new_proof_states(v, &named))
            .collect();
        let masked_cand: Vec<serde_json::Value> = candidate
            .iter()
            .map(|v| mask_new_proof_states(v, &named))
            .collect();
        let identical_masked = masked_ref
            .iter()
            .zip(&masked_cand)
            .filter(|(a, b)| a == b)
            .count();
        // The requests whose responses differ (new proof-state ids masked): the first few printed
        // (request and both responses, shortened), all of them in full under --keep.
        let differing: Vec<usize> = (0..masked_ref.len().max(masked_cand.len()))
            .filter(|&i| masked_ref.get(i) != masked_cand.get(i))
            .collect();
        if !differing.is_empty() {
            let short = |v: Option<&serde_json::Value>, n: usize| -> String {
                v.map_or("(none)".to_string(), |v| v.to_string())
                    .chars()
                    .take(n)
                    .collect()
            };
            println!(
                "{:<20} {} response(s) differ: requests {}",
                "",
                differing.len(),
                differing
                    .iter()
                    .take(20)
                    .map(|i| (i + 1).to_string())
                    .collect::<Vec<_>>()
                    .join(", ")
            );
            for &i in differing.iter().take(3) {
                println!(
                    "{:<20}   request {}: {}\n{:<20}     reference: {}\n{:<20}     slean:     {}",
                    "",
                    i + 1,
                    w.requests
                        .get(i)
                        .map_or("", |r| r.as_str())
                        .chars()
                        .take(120)
                        .collect::<String>(),
                    "",
                    short(reference.get(i), 400),
                    "",
                    short(candidate.get(i), 400)
                );
            }
            if let Some(dir) = a.value("keep") {
                let mut text = String::new();
                for &i in &differing {
                    text.push_str(&format!(
                        "== request {}\n{}\n-- reference\n{}\n-- slean\n{}\n\n",
                        i + 1,
                        w.requests.get(i).map_or("", |r| r.as_str()),
                        short(reference.get(i), usize::MAX),
                        short(candidate.get(i), usize::MAX)
                    ));
                }
                let p = Path::new(dir).join(format!("{}.diff", w.name));
                std::fs::write(&p, text).map_err(|e| e.to_string())?;
            }
        }
        let mut entry = serde_json::Map::new();
        for (s, b) in [(0, &rb), (1, &cb)] {
            let walls: Vec<String> = runs[s].iter().map(|r| format!("{:.2}", r.wall_s)).collect();
            println!(
                "{:<20} {:>10} {:>10.2} {:>10.2} {:>10.2} {:>10.0}  {}",
                w.name,
                sides[s].name,
                b.import_s,
                b.rest_s,
                b.cpu_s,
                b.rss_kb as f64 / 1024.0,
                walls.join(" ")
            );
            entry.insert(
                sides[s].name.into(),
                serde_json::json!({
                    "import_s": b.import_s, "rest_s": b.rest_s, "wall_s": b.wall_s,
                    "cpu_s": b.cpu_s, "rss_kb": b.rss_kb, "exit": b.exit,
                    "rounds_wall_s": runs[s].iter().map(|r| r.wall_s).collect::<Vec<_>>(),
                }),
            );
        }
        println!(
            "{:<20} after the import: {:.1}x faster; responses identical: {}/{} ({} with new proof-state ids masked)",
            "",
            rb.rest_s / cb.rest_s.max(1e-9),
            identical,
            reference.len().max(candidate.len()),
            identical_masked
        );
        // The requests where the candidate is most behind (sequential workloads).
        if w.pipelined_from.is_none()
            && rb.latencies.len() == cb.latencies.len()
            && w.requests.len() > 1
        {
            let mut ratios: Vec<(f64, usize)> = (1..rb.latencies.len())
                .map(|i| (cb.latencies[i] - rb.latencies[i], i))
                .collect();
            ratios.sort_by(|a, b| b.0.total_cmp(&a.0));
            for (ratio, i) in ratios.iter().filter(|(d, _)| *d > 0.0).take(3) {
                println!(
                    "{:<20} most behind the reference: request {} {:.3} s against {:.3} s (+{:.3} s): {}",
                    "",
                    i + 1,
                    cb.latencies[*i],
                    rb.latencies[*i],
                    ratio,
                    w.requests[*i].chars().take(70).collect::<String>()
                );
            }
        }
        if w.name == "tactics-twice" {
            let n = SEARCH_TACTICS.len();
            for (s, b) in [(0, &rb), (1, &cb)] {
                if b.latencies.len() == 2 + 2 * n {
                    let first: f64 = b.latencies[2..2 + n].iter().sum();
                    let second: f64 = b.latencies[2 + n..].iter().sum();
                    println!(
                        "{:<20} {:>10}: first pass {:.3} s, second pass {:.3} s",
                        "", sides[s].name, first, second
                    );
                }
            }
        }
        if w.name.ends_with("-checked") {
            let (axioms, kernel, hidden) = cheat_summary(&cb.responses);
            println!(
                "{:<20} cheat checks: {axioms} with a non-standard axiom, {kernel} rejected by the kernel's replay, {hidden} on a hidden sorry",
                ""
            );
            entry.insert(
                "cheats".into(),
                serde_json::json!({"axioms": axioms, "kernel": kernel, "hidden_sorry": hidden}),
            );
        }
        entry.insert("identical".into(), serde_json::json!(identical));
        entry.insert(
            "identical_masked".into(),
            serde_json::json!(identical_masked),
        );
        entry.insert("requests".into(), serde_json::json!(w.requests.len()));
        report.insert(w.name.into(), serde_json::Value::Object(entry));
    }
    if let Some((header, statements)) = problem_set.as_ref().filter(|_| {
        only.as_ref()
            .is_none_or(|o| o.iter().any(|n| n == "problems-clients"))
    }) {
        // K workers at once, as harnesses run them: K reference processes against K clients of one
        // `slean repl --serve`, in rounds alternating their order.
        let k: usize = a
            .value("clients")
            .map(|r| r.parse().map_err(|_| "--clients K".to_string()))
            .transpose()?
            .unwrap_or(16);
        let setup = format!("{{\"cmd\": {}}}", json_str(header));
        let commands: Vec<String> = statements
            .iter()
            .flat_map(|s| {
                PORTFOLIO.iter().map(move |t| {
                    format!("{{\"cmd\": {}, \"env\": 0}}", json_str(&format!("{s} {t}")))
                })
            })
            .collect();
        let mut runs: [Vec<ClientsRun>; 2] = [vec![], vec![]];
        for round in 0..rounds {
            let order: [usize; 2] = if round % 2 == 0 { [0, 1] } else { [1, 0] };
            for s in order {
                if candidate_only && s == 0 {
                    continue;
                }
                // `--server SOCKET`: a server started beforehand (under a debugger, say), kept.
                let sock = match a.value("server") {
                    Some(s) => PathBuf::from(s),
                    None => std::env::temp_dir().join(format!(
                        "slean-repl-bench-{}-{round}.sock",
                        std::process::id()
                    )),
                };
                let server = (s == 1).then_some(sock.as_path());
                runs[s].push(clients_run(
                    &sides[s],
                    k,
                    &setup,
                    &commands,
                    &lean_path,
                    &cwd,
                    server,
                    a.value("server").is_none(),
                )?);
                if a.value("server").is_none() {
                    let _ = std::fs::remove_file(&sock);
                }
            }
        }
        let best = |rs: &[ClientsRun]| -> ClientsRun {
            rs.iter()
                .min_by(|a, b| {
                    (!a.ended.is_empty(), a.wall_s)
                        .partial_cmp(&(!b.ended.is_empty(), b.wall_s))
                        .unwrap_or(std::cmp::Ordering::Equal)
                })
                .cloned()
                .unwrap_or_default()
        };
        let (rb, cb) = (best(&runs[0]), best(&runs[1]));
        let as_values = |rs: &[String]| -> Vec<serde_json::Value> {
            rs.iter()
                .map(|r| {
                    serde_json::from_str(r.trim()).unwrap_or(serde_json::Value::String(r.clone()))
                })
                .collect()
        };
        let (mut identical, mut total) = (0, 0);
        for (r, c) in rb.responses.iter().zip(&cb.responses) {
            let (r, c) = (as_values(r), as_values(c));
            total += r.len().max(c.len());
            identical += r.iter().zip(&c).filter(|(a, b)| a == b).count();
        }
        let mut entry = serde_json::Map::new();
        for (s, rs) in runs.iter().enumerate() {
            for (round, r) in rs.iter().enumerate() {
                for e in &r.ended {
                    println!(
                        "{:<20} {:>10} round {round} ENDED: {e}",
                        "problems-clients", sides[s].name
                    );
                }
            }
        }
        let gb = |kb: u64| kb as f64 / 1024.0 / 1024.0;
        for (s, b) in [(0, &rb), (1, &cb)] {
            if candidate_only && s == 0 {
                continue;
            }
            let walls: Vec<String> = runs[s].iter().map(|r| format!("{:.2}", r.wall_s)).collect();
            let server = if s == 1 {
                format!(
                    " (the server: peak {:.2} GB, {:.2} GB once its sessions ended = {:.2} heap + {:.2} mapped files; every 10 s: {})",
                    gb(b.server_peak_pss_kb),
                    gb(b.server_end_pss_kb),
                    gb(b.server_end_parts.0),
                    gb(b.server_end_parts.1),
                    b.server_timeline
                        .iter()
                        .map(|k| format!("{:.1}", gb(*k)))
                        .collect::<Vec<_>>()
                        .join(" ")
                )
            } else {
                String::new()
            };
            println!(
                "{:<20} {:>10} {k} workers: {:.2} s wall, {:.1} s cpu, peak {:.2} GB PSS{server}  rounds: {}",
                "problems-clients",
                if s == 0 { "reference" } else { "slean served" },
                b.wall_s,
                b.cpu_s,
                gb(b.peak_pss_kb),
                walls.join(" ")
            );
            entry.insert(
                sides[s].name.into(),
                serde_json::json!({"wall_s": b.wall_s, "cpu_s": b.cpu_s, "peak_pss_kb": b.peak_pss_kb,
                    "server_peak_pss_kb": b.server_peak_pss_kb, "server_end_pss_kb": b.server_end_pss_kb,
                    "rounds_wall_s": runs[s].iter().map(|r| r.wall_s).collect::<Vec<_>>()}),
            );
        }
        if !candidate_only {
            println!(
                "{:<20} {:.1}x faster with {:.1}x less memory; responses identical: {identical}/{total}",
                "",
                rb.wall_s / cb.wall_s.max(1e-9),
                rb.peak_pss_kb as f64 / (cb.peak_pss_kb.max(1)) as f64
            );
        }
        entry.insert("workers".into(), serde_json::json!(k));
        entry.insert("identical".into(), serde_json::json!(identical));
        entry.insert("requests".into(), serde_json::json!(total));
        report.insert("problems-clients".into(), serde_json::Value::Object(entry));
    }
    if a.has("verify-batch") {
        // spec 033: the prover workload's files through `slean verify-batch` (one warm process per
        // header, the files in parallel), plain and with every check of `--strict`.
        let files: Vec<String> = THEOREMS
            .iter()
            .take(prover_n.max(1))
            .map(|t| format!("{PROVER_HEADER}{t}"))
            .collect();
        let mut vb = serde_json::Map::new();
        for strict in [false, true] {
            let (wall, cpu, rss, ok) =
                verify_batch_run(&sides[1], &files, &lean_path, &cwd, strict)?;
            let label = if strict {
                "verify-batch --strict"
            } else {
                "verify-batch"
            };
            println!(
                "{label:<24} {} files: {wall:.2} s wall, {cpu:.1} s cpu, {:.0} MB; {ok}/{} ok",
                files.len(),
                rss as f64 / 1024.0,
                files.len()
            );
            vb.insert(
                label.into(),
                serde_json::json!({"wall_s": wall, "cpu_s": cpu, "rss_kb": rss, "ok": ok, "files": files.len()}),
            );
        }
        report.insert("verify-batch".into(), serde_json::Value::Object(vb));
    }
    if pool_k > 0 {
        let mut pools = serde_json::Map::new();
        for s in &sides {
            let (pss, ready) = pool(s, pool_k, &lean_path, &cwd, None)?;
            println!(
                "pool of {pool_k} {:>9}: {:.2} GB PSS in all ({:.2} GB a process), ready in {:.1} s",
                s.name,
                pss as f64 / 1024.0 / 1024.0,
                pss as f64 / 1024.0 / 1024.0 / pool_k as f64,
                ready
            );
            pools.insert(
                s.name.into(),
                serde_json::json!({"pss_kb": pss, "ready_s": ready}),
            );
        }
        // The candidate's clients served by one process (`slean repl --serve`): the clients'
        // trees and the server's.
        let sock =
            std::env::temp_dir().join(format!("slean-repl-bench-{}.sock", std::process::id()));
        let mut server = Command::new(&sides[1].argv[0])
            .args(["repl", "--serve"])
            .arg(&sock)
            .current_dir(&cwd)
            .env("LEAN_PATH", &lean_path)
            .env("PATH", sides[1].path())
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|e| format!("repl --serve: {e}"))?;
        let t0 = Instant::now();
        while !crate::util::socket_ready(&sock) {
            if t0.elapsed() > Duration::from_secs(60) {
                let _ = server.kill();
                return Err("repl --serve: no socket after 60 s".into());
            }
            std::thread::sleep(Duration::from_millis(50));
        }
        let served = pool(&sides[1], pool_k, &lean_path, &cwd, Some(&sock));
        let server_pss = tree_pss_kb(server.id());
        let _ = server.kill();
        let _ = server.wait();
        let _ = std::fs::remove_file(&sock);
        let (pss, ready) = served?;
        let total = pss + server_pss;
        println!(
            "pool of {pool_k} slean clients of one `repl --serve`: {:.2} GB PSS in all (server {:.2} GB), ready in {:.1} s",
            total as f64 / 1024.0 / 1024.0,
            server_pss as f64 / 1024.0 / 1024.0,
            ready
        );
        pools.insert(
            "slean-served".into(),
            serde_json::json!({"pss_kb": total, "server_pss_kb": server_pss, "ready_s": ready}),
        );
        report.insert("pool".into(), serde_json::Value::Object(pools));
    }
    if let Some(f) = a.value("json") {
        std::fs::write(
            f,
            serde_json::to_string_pretty(&serde_json::Value::Object(report))
                .map_err(|e| e.to_string())?,
        )
        .map_err(|e| format!("{f}: {e}"))?;
    }
    Ok(())
}

/// `slean verify-batch` (the candidate's binary) on `files`: wall and CPU seconds, peak RSS in
/// KiB, and how many files are ok.
fn verify_batch_run(
    side: &Side,
    files: &[String],
    lean_path: &str,
    cwd: &Path,
    strict: bool,
) -> Result<(f64, f64, u64, usize), String> {
    let dir = std::env::temp_dir().join(format!("slean-repl-bench-vb-{}", std::process::id()));
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let input = dir.join("in.jsonl");
    let output = dir.join("out.jsonl");
    let lines: Vec<String> = files
        .iter()
        .enumerate()
        .map(|(k, code)| serde_json::json!({"id": k, "code": code}).to_string())
        .collect();
    std::fs::write(&input, lines.join("\n") + "\n").map_err(|e| e.to_string())?;
    let started = Instant::now();
    let mut cmd = Command::new(&side.argv[0]);
    cmd.arg("verify-batch")
        .arg(&input)
        .arg("--out")
        .arg(&output)
        .current_dir(cwd)
        .env("LEAN_PATH", lean_path)
        .env("PATH", side.path())
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    if strict {
        cmd.arg("--strict");
    }
    #[allow(unused_mut)]
    let mut child = cmd.spawn().map_err(|e| format!("verify-batch: {e}"))?;
    #[cfg(unix)]
    let (cpu_s, rss_kb) = {
        use wait4::Wait4 as _;
        let r = child.wait4().map_err(|e| format!("wait4: {e}"))?;
        (
            (r.rusage.utime + r.rusage.stime).as_secs_f64(),
            r.rusage.maxrss / 1024,
        )
    };
    #[cfg(not(unix))]
    let (cpu_s, rss_kb) = {
        let _ = child.wait().map_err(|e| format!("wait: {e}"))?;
        (0.0, 0u64)
    };
    let wall = started.elapsed().as_secs_f64();
    let out = std::fs::read_to_string(&output).unwrap_or_default();
    let ok = out
        .lines()
        .filter_map(|l| serde_json::from_str::<serde_json::Value>(l).ok())
        .filter(|v| v.get("ok").and_then(|o| o.as_bool()) == Some(true))
        .count();
    let _ = std::fs::remove_dir_all(&dir);
    Ok((wall, cpu_s, rss_kb, ok))
}

/// The tactics a prover's first attempts try on each problem (a portfolio, DSP-style).
pub const PORTFOLIO: &[&str] = &[
    "norm_num",
    "linarith",
    "nlinarith",
    "simp",
    "omega",
    "positivity",
    "decide",
    "aesop",
];

/// The first `n` problems of a DeepSeek-Prover-style JSONL file (`header`, and
/// `formal_statement` ending in `:= by`, as its miniF2F file has them): the header and preamble
/// (with `maxHeartbeats 0` bounded to 200000, so that no attempt runs forever), and the statements.
fn load_problems(path: &str, n: usize) -> Result<(String, Vec<String>), String> {
    if Path::new(path).is_dir() {
        return load_problem_files(path, n);
    }
    let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    let mut header = String::new();
    let mut statements = vec![];
    for line in text.lines().filter(|l| !l.trim().is_empty()).take(n) {
        let v: serde_json::Value =
            serde_json::from_str(line).map_err(|e| format!("{path}: {e}"))?;
        if header.is_empty() {
            header = v
                .get("header")
                .and_then(|h| h.as_str())
                .unwrap_or("import Mathlib\n\n")
                .replace("maxHeartbeats 0", "maxHeartbeats 200000");
        }
        let s = v
            .get("formal_statement")
            .and_then(|s| s.as_str())
            .ok_or(format!("{path}: a problem without formal_statement"))?;
        statements.push(s.trim_end().to_string());
    }
    Ok((header, statements))
}

/// The first `n` problems (by file name) of a directory of Lean files, one problem each, each
/// importing Mathlib alone and ending in its proof's `sorry` (PutnamBench's lean4/src): the
/// shared header (`import Mathlib`, Aesop, and a heartbeat bound), and each file without its
/// imports and up to its last `sorry`, ending in `by`.
fn load_problem_files(dir: &str, n: usize) -> Result<(String, Vec<String>), String> {
    let mut files: Vec<std::path::PathBuf> = std::fs::read_dir(dir)
        .map_err(|e| format!("{dir}: {e}"))?
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x == "lean"))
        .collect();
    files.sort();
    let mut statements = vec![];
    for p in files.iter().take(n) {
        let text = std::fs::read_to_string(p).map_err(|e| format!("{}: {e}", p.display()))?;
        let body: String = text
            .lines()
            .filter(|l| !l.starts_with("import "))
            .collect::<Vec<_>>()
            .join("\n");
        let Some(end) = body.rfind("sorry") else {
            continue;
        };
        let mut s = body[..end].trim().to_string();
        if !s.ends_with("by") {
            s.push_str(" by");
        }
        statements.push(s);
    }
    Ok((
        "import Mathlib\nimport Aesop\n\nset_option maxHeartbeats 200000\n".to_string(),
        statements,
    ))
}

/// The miniF2F workloads: the header and preamble once (environment 0), then every portfolio
/// tactic on every problem as a command on it (sequential and pipelined); and a search: each
/// problem's statement left to `sorry` (its proof state), then the portfolio from each proof
/// state, one tactic a request on the reference and one batch a proof state on slean.
/// `searchable`: the problems whose statement gives exactly one `sorry`.
fn minif2f_workloads(
    header: &str,
    statements: &[String],
    searchable: &[usize],
    excluded: &std::collections::BTreeSet<(usize, usize)>,
) -> Vec<Workload> {
    let setup = format!("{{\"cmd\": {}}}", json_str(header));
    let mut commands = vec![setup.clone()];
    for s in statements {
        for t in PORTFOLIO {
            commands.push(format!(
                "{{\"cmd\": {}, \"env\": 0}}",
                json_str(&format!("{s} {t}"))
            ));
        }
    }
    let mut search = vec![setup.clone()];
    for &k in searchable {
        search.push(format!(
            "{{\"cmd\": {}, \"env\": 0}}",
            json_str(&format!("{} sorry", statements[k]))
        ));
    }
    let mut batches = search.clone();
    for ps in 0..searchable.len() {
        let tactics: Vec<&str> = PORTFOLIO
            .iter()
            .enumerate()
            .filter(|(t, _)| !excluded.contains(&(ps, *t)))
            .map(|(_, t)| *t)
            .collect();
        if tactics.is_empty() {
            continue;
        }
        for t in &tactics {
            search.push(format!(
                "{{\"tactic\": {}, \"proofState\": {ps}}}",
                json_str(t)
            ));
        }
        batches.push(format!(
            "{{\"proofState\": {ps}, \"slean\": {{\"tactics\": [{}]}}}}",
            tactics
                .iter()
                .map(|t| json_str(t))
                .collect::<Vec<_>>()
                .join(", ")
        ));
    }
    vec![
        Workload {
            name: "problems-commands",
            requests: commands.clone(),
            candidate: None,
            pipelined_from: None,
        },
        Workload {
            name: "problems-commands-pipelined",
            requests: commands.clone(),
            candidate: None,
            pipelined_from: Some(1),
        },
        // With slean's cheat checks (spec 034 FR10) on every attempt; compared without their
        // `slean` key.
        Workload {
            name: "problems-commands-checked",
            requests: commands.clone(),
            candidate: Some(
                commands
                    .iter()
                    .enumerate()
                    .map(|(i, r)| {
                        if i == 0 {
                            r.clone()
                        } else {
                            format!(
                                "{}, \"slean\": {{\"cheatCheck\": true}}}}",
                                r.trim_end_matches('}')
                            )
                        }
                    })
                    .collect(),
            ),
            pipelined_from: Some(1),
        },
        Workload {
            name: "problems-search",
            requests: search,
            candidate: Some(batches),
            pipelined_from: None,
        },
    ]
}

/// What the cheat checks of a run report (spec 034 FR10): attempts whose declarations use a
/// non-standard axiom, that the kernel's replay rejects, and that rest on a hidden `sorry`.
fn cheat_summary(responses: &[String]) -> (usize, usize, usize) {
    let (mut axioms, mut kernel, mut hidden) = (0, 0, 0);
    for r in responses {
        let Ok(v) = serde_json::from_str::<serde_json::Value>(r.trim()) else {
            continue;
        };
        let Some(s) = v.get("slean") else { continue };
        if s.get("axioms")
            .and_then(|a| a.as_array())
            .is_some_and(|a| !a.is_empty())
        {
            axioms += 1;
        }
        if s.get("kernel").is_some_and(|k| !k.is_null()) {
            kernel += 1;
        }
        if s.get("hiddenSorry").and_then(|h| h.as_bool()) == Some(true) {
            hidden += 1;
        }
    }
    (axioms, kernel, hidden)
}

/// One run of K workers at once.
#[derive(Clone, Default)]
struct ClientsRun {
    wall_s: f64,
    cpu_s: f64,
    peak_pss_kb: u64,
    /// The server's own PSS: its peak, and once every session has ended (before it stops).
    server_peak_pss_kb: u64,
    server_end_pss_kb: u64,
    /// That end PSS's anonymous (heap) and file-backed (mapped .olean files) parts.
    server_end_parts: (u64, u64),
    /// The server's PSS every 10 s, in KiB.
    server_timeline: Vec<u64>,
    responses: Vec<Vec<String>>,
    /// The workers whose session ended early, and how.
    ended: Vec<String>,
}

/// The PSS of every process of the user running `exe`, in KiB.
fn pss_of_exe(exe: &Path) -> u64 {
    let mut total = 0;
    let Ok(d) = std::fs::read_dir("/proc") else {
        return 0;
    };
    for e in d.flatten() {
        let name = e.file_name();
        let Some(pid) = name
            .to_str()
            .filter(|s| s.bytes().all(|b| b.is_ascii_digit()))
        else {
            continue;
        };
        if std::fs::read_link(format!("/proc/{pid}/exe"))
            .ok()
            .as_deref()
            != Some(exe)
        {
            continue;
        }
        if let Ok(s) = std::fs::read_to_string(format!("/proc/{pid}/smaps_rollup")) {
            total += s
                .lines()
                .find_map(|l| l.strip_prefix("Pss:"))
                .and_then(|v| v.trim().trim_end_matches("kB").trim().parse::<u64>().ok())
                .unwrap_or(0);
        }
    }
    total
}

/// The process running `exe` with `--serve` and `sock` on its command line: its pid.
fn server_pid(exe: &Path, sock: &Path) -> Option<u32> {
    let want = sock.display().to_string();
    std::fs::read_dir("/proc").ok()?.flatten().find_map(|e| {
        let pid: u32 = e.file_name().to_str()?.parse().ok()?;
        if std::fs::read_link(format!("/proc/{pid}/exe"))
            .ok()
            .as_deref()
            != Some(exe)
        {
            return None;
        }
        let cmd = std::fs::read(format!("/proc/{pid}/cmdline")).ok()?;
        let cmd = String::from_utf8_lossy(&cmd).replace('\0', " ");
        (cmd.contains("--serve") && cmd.contains(&want)).then_some(pid)
    })
}

/// A process's PSS, in KiB (0 once it is gone).
fn pss_of_pid(pid: u32) -> u64 {
    pss_parts(pid).0
}

/// A process's PSS and its anonymous (heap) and file-backed (mapped .olean files) parts, in KiB.
fn pss_parts(pid: u32) -> (u64, u64, u64) {
    let Ok(s) = std::fs::read_to_string(format!("/proc/{pid}/smaps_rollup")) else {
        return (0, 0, 0);
    };
    let field = |name: &str| {
        s.lines()
            .find_map(|l| l.strip_prefix(name))
            .and_then(|v| v.trim().trim_end_matches("kB").trim().parse::<u64>().ok())
            .unwrap_or(0)
    };
    (field("Pss:"), field("Pss_Anon:"), field("Pss_File:"))
}

/// A process's CPU time so far, in seconds (`/proc/PID/stat` utime + stime, in USER_HZ = 100).
fn proc_cpu_s(pid: u32) -> f64 {
    let Ok(stat) = std::fs::read_to_string(format!("/proc/{pid}/stat")) else {
        return 0.0;
    };
    let Some((_, rest)) = stat.rsplit_once(')') else {
        return 0.0;
    };
    let f: Vec<&str> = rest.split_whitespace().collect();
    let tick = |i: usize| f.get(i).and_then(|v| v.parse::<f64>().ok()).unwrap_or(0.0);
    // `rest` starts at field 3: utime is field 14, stime field 15.
    (tick(11) + tick(12)) / 100.0
}

/// K workers of `side` at once (`server`: as clients of one `slean repl --serve` there, which the
/// first one starts), each a session with the header and its share of `commands` (round-robin),
/// each waiting for every response as a harness's worker does: the wall time, the CPU time of
/// the workers and of the server, the peak PSS of every process running `side`'s binary
/// (sampled each half second), and each worker's responses.
fn clients_run(
    side: &Side,
    k: usize,
    header: &str,
    commands: &[String],
    lean_path: &str,
    cwd: &Path,
    server: Option<&Path>,
    stop_server: bool,
) -> Result<ClientsRun, String> {
    // The binary itself, after `env` and its `VAR=value` settings if the command starts with them.
    let bin = side
        .argv
        .iter()
        .find(|a| *a != "env" && !a.contains('='))
        .ok_or("no program")?;
    let exe = std::fs::canonicalize(bin).map_err(|e| format!("{bin}: {e}"))?;
    let worker_side = match server {
        None => Side {
            name: side.name,
            argv: side.argv.clone(),
            bin: side.bin.clone(),
        },
        Some(sock) => Side {
            name: side.name,
            argv: [
                "env".to_string(),
                format!("SLEAN_REPL_SERVER={}", sock.display()),
            ]
            .into_iter()
            .chain(side.argv.iter().cloned())
            .collect(),
            bin: side.bin.clone(),
        },
    };
    // Whole problems round-robin (a problem's portfolio stays with one worker, as harnesses hand out
    // problems): attempts round-robin would give each worker one tactic only (16 workers, 8
    // tactics a problem), so the workers of the slowest tactic would set the time.
    let shares: Vec<Vec<String>> = (0..k)
        .map(|w| {
            std::iter::once(header.to_string())
                .chain(
                    commands
                        .chunks(PORTFOLIO.len())
                        .skip(w)
                        .step_by(k)
                        .flatten()
                        .cloned(),
                )
                .collect()
        })
        .collect();
    let stop = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let sampler = {
        let (stop, exe) = (stop.clone(), exe.clone());
        let sock = server.map(Path::to_path_buf);
        std::thread::spawn(move || {
            let (mut peak, mut server_peak) = (0, 0);
            let mut timeline = vec![];
            let started = Instant::now();
            while !stop.load(std::sync::atomic::Ordering::SeqCst) {
                peak = peak.max(pss_of_exe(&exe));
                if let Some(pid) = sock.as_deref().and_then(|s| server_pid(&exe, s)) {
                    let p = pss_of_pid(pid);
                    server_peak = server_peak.max(p);
                    if started.elapsed().as_secs() >= 10 * timeline.len() as u64 {
                        timeline.push(p);
                    }
                }
                std::thread::sleep(Duration::from_millis(500));
            }
            (peak, server_peak, timeline)
        })
    };
    let started = Instant::now();
    let runs: Vec<Result<Run, String>> = std::thread::scope(|s| {
        let handles: Vec<_> = shares
            .iter()
            .map(|reqs| s.spawn(|| run_session(&worker_side, reqs, None, lean_path, cwd)))
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().unwrap_or_else(|_| Err("a worker panicked".into())))
            .collect()
    });
    let wall_s = started.elapsed().as_secs_f64();
    // The server once its sessions have ended: what it still holds (a second, for their threads to
    // exit and its idle workers to give back their heaps' unused memory).
    let mut server_end_pss_kb = 0;
    let mut server_end_parts = (0, 0);
    let server_cpu = server
        .and_then(|sock| server_pid(&exe, sock))
        .map(|pid| {
            std::thread::sleep(Duration::from_secs(1));
            let (pss, anon, file) = pss_parts(pid);
            server_end_pss_kb = pss;
            server_end_parts = (anon, file);
            let cpu = proc_cpu_s(pid);
            if stop_server {
                let _ = Command::new("kill").arg(pid.to_string()).status();
            }
            cpu
        })
        .unwrap_or(0.0);
    stop.store(true, std::sync::atomic::Ordering::SeqCst);
    let (peak_pss_kb, server_peak_pss_kb, server_timeline) =
        sampler.join().unwrap_or((0, 0, vec![]));
    let mut out = ClientsRun {
        wall_s,
        cpu_s: server_cpu,
        peak_pss_kb,
        server_peak_pss_kb,
        server_end_pss_kb,
        server_end_parts,
        server_timeline,
        responses: vec![],
        ended: vec![],
    };
    for (w, r) in runs.into_iter().enumerate() {
        let r = r?;
        out.cpu_s += r.cpu_s;
        if let Some(k) = r.ended_at {
            out.ended.push(format!(
                "worker {w} ended at its request {} (exit {}): {}",
                k + 1,
                r.exit,
                r.stderr_tail.trim().replace('\n', " | ")
            ));
        }
        out.responses.push(r.responses);
    }
    Ok(out)
}

/// The problems whose statement, left to `sorry` on the header's environment, gives exactly one
/// `sorry` and no error (a proof state to search from), by a session on `side`.
fn searchable(
    side: &Side,
    header: &str,
    statements: &[String],
    lean_path: &str,
    cwd: &Path,
) -> Result<Vec<usize>, String> {
    let mut reqs = vec![format!("{{\"cmd\": {}}}", json_str(header))];
    for s in statements {
        reqs.push(format!(
            "{{\"cmd\": {}, \"env\": 0}}",
            json_str(&format!("{s} sorry"))
        ));
    }
    let run = run_session(side, &reqs, Some(1), lean_path, cwd)?;
    Ok(run
        .responses
        .iter()
        .skip(1)
        .enumerate()
        .filter(|(_, r)| {
            let v: serde_json::Value = serde_json::from_str(r.trim()).unwrap_or_default();
            let sorries = v
                .get("sorries")
                .and_then(|s| s.as_array())
                .map_or(0, Vec::len);
            let errors = v
                .get("messages")
                .and_then(|m| m.as_array())
                .is_some_and(|m| {
                    m.iter()
                        .any(|m| m.get("severity").and_then(|s| s.as_str()) == Some("error"))
                });
            sorries == 1 && !errors
        })
        .map(|(k, _)| k)
        .collect())
}

/// The search's attempts that do not finish: a tactic can run on for ever from a proof state
/// (`aesop` proves miniF2F's mathd_numbertheory_483 in 8 s as a command, but runs past 4
/// minutes from its proof state in the reference REPL's tactic mode), and the reference has no
/// time limit. The candidate, which has time limits (spec 034 FR9), runs every
/// proof state's portfolio with `timeoutMs`; the (proof state, tactic) pairs it stops are left
/// out of the search on both sides.
fn unbounded_attempts(
    side: &Side,
    header: &str,
    statements: &[String],
    searchable: &[usize],
    lean_path: &str,
    cwd: &Path,
    limit_ms: u64,
) -> Result<std::collections::BTreeSet<(usize, usize)>, String> {
    let mut reqs = vec![format!("{{\"cmd\": {}}}", json_str(header))];
    for &k in searchable {
        reqs.push(format!(
            "{{\"cmd\": {}, \"env\": 0}}",
            json_str(&format!("{} sorry", statements[k]))
        ));
    }
    let batch = PORTFOLIO
        .iter()
        .map(|t| json_str(t))
        .collect::<Vec<_>>()
        .join(", ");
    for ps in 0..searchable.len() {
        reqs.push(format!(
            "{{\"proofState\": {ps}, \"slean\": {{\"tactics\": [{batch}], \"timeoutMs\": {limit_ms}}}}}"
        ));
    }
    let run = run_session(side, &reqs, Some(1), lean_path, cwd)?;
    if let Some(k) = run.ended_at {
        return Err(format!(
            "screening the search: the candidate ended at request {}: {}",
            k + 1,
            run.stderr_tail
        ));
    }
    let mut out = std::collections::BTreeSet::new();
    for (ps, r) in run.responses.iter().skip(1 + searchable.len()).enumerate() {
        let v: serde_json::Value = serde_json::from_str(r.trim()).unwrap_or_default();
        let results = v
            .get("slean")
            .and_then(|s| s.get("results"))
            .and_then(|r| r.as_array())
            .cloned()
            .unwrap_or_default();
        for (t, res) in results.iter().enumerate() {
            if res
                .get("slean")
                .and_then(|s| s.get("timeout"))
                .and_then(|b| b.as_bool())
                == Some(true)
            {
                out.insert((ps, t));
            }
        }
    }
    Ok(out)
}

/// The proof-state ids the requests name (their `proofState` fields).
fn named_proof_states(requests: &[String]) -> std::collections::BTreeSet<u64> {
    requests
        .iter()
        .filter_map(|r| serde_json::from_str::<serde_json::Value>(r).ok())
        .filter_map(|v| v.get("proofState").and_then(|p| p.as_u64()))
        .collect()
}

/// `v` with every `proofState` id that no request names (the id of a new proof state) replaced
/// by `"new"`, at any depth.
fn mask_new_proof_states(
    v: &serde_json::Value,
    named: &std::collections::BTreeSet<u64>,
) -> serde_json::Value {
    match v {
        serde_json::Value::Object(o) => serde_json::Value::Object(
            o.iter()
                .map(|(k, x)| {
                    if k == "proofState" && x.as_u64().is_some_and(|n| !named.contains(&n)) {
                        (k.clone(), serde_json::Value::String("new".into()))
                    } else {
                        (k.clone(), mask_new_proof_states(x, named))
                    }
                })
                .collect(),
        ),
        serde_json::Value::Array(a) => {
            serde_json::Value::Array(a.iter().map(|x| mask_new_proof_states(x, named)).collect())
        }
        other => other.clone(),
    }
}
