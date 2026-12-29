//! `cargo xtask snapshot test|bench`: end-to-end tests and benchmarks of slean's proof-state
//! snapshot RPC (spec 032) against a toolchain, through `slean-snapshot-client`.

use serde_json::{Value, json};
use slean_oracle::process::{Spec, run};
use slean_oracle::toolchain::users_command;
use slean_snapshot::holes::{Hole, find_sorries, hole_text, splice};
use slean_snapshot::lsp::LspError;
use slean_snapshot::session::{BranchArgs, SnapshotSession};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

pub const USAGE: &str = "  snapshot test [--slean BIN] [--lean REF] [--keep DIR]
      End-to-end tests of the proof-state snapshot RPC (spec 032) on tests/snapshot/e2e.lean:
      ping/capture/branch/release through `lean --server`, parallel and sequential branches,
      child snapshots, circular proofs, heartbeat and wall-clock limits, eviction and release,
      malformed requests, and every candidate spliced back into the file and checked by the
      reference Lean (REF, default stock Lean's) agreeing with the snapshot's verdict. BIN
      defaults to target/slean-toolchain/bin/lean.
  snapshot bench --file F.lean --candidates C.txt [--slean BIN] [--lean REF] [--mathlib DIR]
      [--lean-path P] [--jobs N (default 8)] [--warmup W (default 2)] [--soak N] [--snapshot-only] [--json OUT]
      Every `sorry` of F times every line of C: the cold fallback (each candidate spliced into F
      and the file elaborated by `lean`, sequentially and N at a time) against one server
      (capture each hole once, then `snapshotBranch` all candidates in parallel): wall times,
      peak RSS, RSS per branch, and the agreement of every verdict with the reference Lean's,
      plus the winners spliced together and checked. LEAN_PATH is P, or the library
      directories of DIR, a Mathlib checkout after `lake exe cache get`.
";

/// The most memory that the process `pid` had resident and what it has now, in KiB.
fn rss_kib(pid: u32) -> Option<(u64, u64)> {
    slean_base::mem::held_by(pid).map(|h| (h.most >> 10, h.resident >> 10))
}

/// What the process `pid` holds of its own, in KiB, without the files that it maps.
fn own_kib(pid: u32) -> Option<u64> {
    slean_base::mem::held_by(pid).map(|h| h.own >> 10)
}

pub(crate) fn default_slean() -> PathBuf {
    crate::util::repo_root().join("target/slean-toolchain/bin/lean")
}

/// The LEAN_PATH of a built Lake checkout (a Mathlib clone after `lake exe cache get`): its own
/// library directory, then each package's.
pub(crate) fn lake_lean_path(root: &Path) -> Result<String, String> {
    let mut dirs = vec![root.join(".lake/build/lib/lean")];
    let pkgs = root.join(".lake/packages");
    let mut entries: Vec<PathBuf> = std::fs::read_dir(&pkgs)
        .map_err(|e| format!("{}: {e}", pkgs.display()))?
        .flatten()
        .map(|e| e.path().join(".lake/build/lib/lean"))
        .filter(|p| p.is_dir())
        .collect();
    entries.sort();
    dirs.extend(entries);
    if !dirs[0].is_dir() {
        return Err(format!(
            "{}: not built (run `lake exe cache get`)",
            dirs[0].display()
        ));
    }
    Ok(dirs
        .iter()
        .map(|d| d.display().to_string())
        .collect::<Vec<_>>()
        .join(":"))
}

fn reference_lean(a: &crate::util::Args) -> Result<PathBuf, String> {
    crate::util::stock_program(a.value("lean"), "lean")
}

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let a = crate::util::Args::parse(
        args,
        &[
            "slean",
            "lean",
            "keep",
            "file",
            "candidates",
            "lean-path",
            "mathlib",
            "jobs",
            "warmup",
            "soak",
            "soak-max-parallel",
            "soak-no-kernel-check",
            "json",
        ],
    )?;
    a.check(&[
        "slean",
        "lean",
        "keep",
        "file",
        "candidates",
        "lean-path",
        "mathlib",
        "jobs",
        "warmup",
        "soak",
        "soak-max-parallel",
        "soak-no-kernel-check",
        "snapshot-only",
        "json",
    ])?;
    match a.positional.first().map(String::as_str) {
        Some("test") => test(&a),
        Some("bench") => bench(&a),
        _ => Err(format!("snapshot: test or bench\n{USAGE}")),
    }
}

// ---------------------------------------------------------------------------------------------
// Verdicts of full-file elaboration.

/// One message of `lean FILE`'s output: `FILE:line:col: severity: text` (line 1-based).
#[derive(Debug, Clone)]
pub(crate) struct LeanMsg {
    pub line: u64,
    pub severity: String,
    pub text: String,
}

pub(crate) fn parse_lean_output(out: &str, file_name: &str) -> Vec<LeanMsg> {
    let mut msgs: Vec<LeanMsg> = Vec::new();
    for l in out.lines() {
        let rest = match l.find(file_name) {
            Some(i) if l[i + file_name.len()..].starts_with(':') => &l[i + file_name.len() + 1..],
            _ => {
                if let Some(m) = msgs.last_mut() {
                    m.text.push('\n');
                    m.text.push_str(l);
                }
                continue;
            }
        };
        let mut parts = rest.splitn(4, ':');
        let (Some(line), Some(_col), Some(sev), Some(text)) =
            (parts.next(), parts.next(), parts.next(), parts.next())
        else {
            continue;
        };
        let Ok(line) = line.trim().parse::<u64>() else {
            continue;
        };
        msgs.push(LeanMsg {
            line,
            // v4.36 names some errors: `error(lean.unknownIdentifier)`.
            severity: sev.trim().split('(').next().unwrap_or("").to_string(),
            text: text.trim().to_string(),
        });
    }
    msgs
}

/// The 0-based line ranges `[start, end)` of the file's declarations (lines starting with a
/// declaration keyword).
pub(crate) fn decl_ranges(text: &str) -> Vec<(u64, u64)> {
    let starts: Vec<u64> = text
        .lines()
        .enumerate()
        .filter(|(_, l)| {
            [
                "theorem ",
                "lemma ",
                "example ",
                "def ",
                "instance ",
                "abbrev ",
                "@[",
            ]
            .iter()
            .any(|k| l.starts_with(k))
        })
        .map(|(i, _)| i as u64)
        .collect();
    let n = text.lines().count() as u64 + 1;
    starts
        .iter()
        .enumerate()
        .map(|(i, &s)| (s, starts.get(i + 1).copied().unwrap_or(n)))
        .collect()
}

/// Lean's "declaration uses `sorry`" warning (v4.36 quotes `sorry` in backticks).
pub(crate) fn uses_sorry_warning(text: &str) -> bool {
    text.starts_with("declaration uses") && text.contains("sorry")
}

/// Whether the candidate closed its hole in a full-file elaboration of the spliced file: no
/// error in the hole's declaration, no `sorry` in the candidate, and no "declaration uses
/// 'sorry'" warning for the declaration unless another hole of it is still a `sorry`.
fn full_file_verdict(
    msgs: &[LeanMsg],
    decl: (u64, u64),
    other_holes_in_decl: bool,
    candidate: &str,
) -> bool {
    let in_decl = |m: &&LeanMsg| m.line > decl.0 && m.line <= decl.1;
    let errors = msgs.iter().filter(in_decl).any(|m| m.severity == "error");
    let uses_sorry = msgs
        .iter()
        .filter(in_decl)
        .any(|m| m.severity == "warning" && uses_sorry_warning(&m.text));
    let cand_sorry = find_sorries(candidate).len() > 0 || candidate.contains("admit");
    !errors && !cand_sorry && (other_holes_in_decl || !uses_sorry)
}

/// Runs `lean` on `file` (in its directory); its output and the run's usage.
pub(crate) fn run_lean(
    lean: &Path,
    file: &Path,
    lean_path: Option<&str>,
    log: &Path,
) -> Result<(String, slean_oracle::process::Outcome), String> {
    let dir = file.parent().unwrap_or(Path::new("."));
    let mut spec = Spec::new(lean, dir)
        .arg(file.file_name().unwrap())
        .timeout(Duration::from_secs(1800));
    if let Some(p) = lean_path {
        spec = spec.env("LEAN_PATH", p);
    }
    let o = run(&spec, log)?;
    let out = std::fs::read_to_string(log).unwrap_or_default();
    Ok((out, o))
}

// ---------------------------------------------------------------------------------------------
// The end-to-end test.

struct Checks {
    passed: usize,
    failed: Vec<String>,
    /// Print every check, not only the failed ones.
    verbose: bool,
}

impl Checks {
    fn check(&mut self, what: &str, ok: bool, detail: impl FnOnce() -> String) {
        if ok {
            self.passed += 1;
            if self.verbose {
                println!("  ok   {what}");
            }
        } else {
            let d = detail();
            println!("  FAIL {what}: {d}");
            self.failed.push(format!("{what}: {d}"));
        }
    }
}

fn result_of<'a>(branch: &'a Value, cand: &str) -> &'a Value {
    branch["results"]
        .as_array()
        .and_then(|rs| rs.iter().find(|r| r["candidate"] == cand))
        .unwrap_or(&Value::Null)
}

fn closed(branch: &Value, cand: &str) -> bool {
    result_of(branch, cand)["closed"] == true
}

/// The candidates the end-to-end test evaluates per hole of tests/snapshot/e2e.lean.
/// A `slean snapshot repl` session: a capture at (line, character), a branch of `omega` on it,
/// then stdin closed; the two results and whether the command exited cleanly.
fn repl_session(
    slean: &Path,
    file: &Path,
    line: u64,
    character: u64,
) -> Result<(Value, Value, bool), String> {
    use std::io::{BufRead, Write};
    let mut child = users_command(slean)
        .args(["snapshot", "repl"])
        .arg(file)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::null())
        .spawn()
        .map_err(|e| format!("{}: {e}", slean.display()))?;
    let mut stdin = child.stdin.take().ok_or("stdin")?;
    let mut stdout = std::io::BufReader::new(child.stdout.take().ok_or("stdout")?);
    let mut ask = |req: Value| -> Result<Value, String> {
        writeln!(stdin, "{req}").map_err(|e| e.to_string())?;
        stdin.flush().map_err(|e| e.to_string())?;
        let mut l = String::new();
        stdout.read_line(&mut l).map_err(|e| e.to_string())?;
        serde_json::from_str(&l).map_err(|e| format!("{e}: {l}"))
    };
    let cap = ask(json!({
        "method": "snapshotCapture",
        "params": {"line": line, "character": character, "timeoutMs": 600000},
    }))?;
    let id = cap["snapshotId"].as_str().unwrap_or_default().to_string();
    let br = ask(json!({
        "method": "snapshotBranch",
        "params": {"snapshotId": id, "candidates": ["omega"]},
    }))?;
    drop(stdin);
    let status = child.wait().map_err(|e| e.to_string())?;
    Ok((cap, br, status.success()))
}

/// Candidates that run programs, for tests/snapshot/programs.lean: one prints, one reads its input, and two add constants,
/// under the theorem's name and under another.
const PROGRAMS: [&str; 4] = [
    "run_tac IO.println \"said\"\ntrivial",
    "run_tac do IO.println s!\"read {(← (← IO.getStdin).getLine).length} letters\"\ntrivial",
    "run_tac addDecl (.defnDecl { name := `hole.its, levelParams := [], type := .const ``Nat [], \
     value := .lit (.natVal 5), hints := .abbrev, safety := .safe })\ntrivial",
    "run_tac addDecl (.defnDecl { name := `other, levelParams := [], type := .const ``Nat [], \
     value := .lit (.natVal 5), hints := .abbrev, safety := .safe })\ntrivial",
];

/// spec 032 FR3, FR8: each of [`PROGRAMS`] alone, against the reference Lean's verdict and what it says of the file with the
/// candidate in the hole. (Until Dec 23, 2026 a candidate had the server's own input and output: a word that one printed
/// ended the session. And one that added a constant under any name was closed, where the file has an error.)
fn programs(c: &mut Checks, slean: &Path, reference: &Path, dir: &Path) -> Result<(), String> {
    let src = crate::util::repo_root().join("tests/snapshot/programs.lean");
    let text = std::fs::read_to_string(&src).map_err(|e| format!("{}: {e}", src.display()))?;
    let file = dir.join("Programs.lean");
    std::fs::write(&file, &text).map_err(|e| e.to_string())?;
    let hole = *find_sorries(&text).first().ok_or("no hole")?;
    for (i, candidate) in PROGRAMS.iter().enumerate() {
        let mut s = SnapshotSession::open(slean, &file, &[], None)?;
        let ours = s
            .capture(hole.line, hole.character, Some(600_000))
            .and_then(|snap| {
                let id = snap["snapshotId"].as_str().unwrap_or_default().to_string();
                s.branch(&id, &[candidate.to_string()], &BranchArgs::default())
            })
            .map(|b| {
                let messages = &result_of(&b, candidate)["messages"];
                let said = messages.as_array().into_iter().flatten();
                let said = said.filter(|m| m["severity"] == "information");
                let said = said.filter_map(|m| m["text"].as_str());
                (closed(&b, candidate), said.collect::<String>())
            })
            .map_err(|e| e.to_string());
        drop(s);
        let spliced = dir.join(format!("Programs_{i}.lean"));
        std::fs::write(&spliced, splice(&text, &hole, &hole_text(candidate, false)))
            .map_err(|e| e.to_string())?;
        let (out, _) = run_lean(reference, &spliced, None, &spliced.with_extension("out"))?;
        let name = spliced.file_name().unwrap_or_default().to_string_lossy();
        // (what a program prints, `lean` prints as it is)
        let failed = parse_lean_output(&out, &name)
            .iter()
            .any(|m| m.severity == "error");
        let theirs = (!failed, if failed { String::new() } else { out });
        c.check(
            &format!("program {i}: closed and said as in the file"),
            ours.as_ref() == Ok(&theirs),
            || format!("`{candidate}`: snapshot {ours:?}, reference {theirs:?}"),
        );
    }
    Ok(())
}

fn e2e_candidates() -> Vec<Vec<&'static str>> {
    vec![
        vec![
            "omega",
            "rfl",
            "exact Nat.add_comm a b",
            "simp [Nat.add_comm]",
            "exact add_comm' a b",
            "sorry",
            "intro x",
            "this is not a tactic (((",
        ],
        vec![
            "constructor",
            "exact ⟨hp, hq⟩",
            "constructor <;> assumption",
            "constructor\n· exact hp\n· exact hq",
            "refine ⟨?_, ?_⟩\n· exact hq\n· exact hq",
            "exact hp",
        ],
        vec!["rfl", "decide", "simp", "norm_num"],
        vec!["rfl", "simp"],
        vec!["simp", "omega", "rfl"],
        vec![
            "omega",
            "exact Nat.lt_trans h (by decide)",
            "simp_all",
            "exact h",
        ],
        vec![
            "unfold double; omega",
            "simp [double]; omega",
            "rfl",
            "omega",
        ],
        vec!["omega", "simp", "rfl", "exact Nat.add_zero n"],
        vec!["exact h", "omega", "rfl", "exact h.symm"],
        vec!["exact h", "omega", "rfl", "exact Nat.le_refl x"],
        vec!["exact h", "omega", "rfl", "exact Nat.le_refl a"],
        vec!["exact h1", "omega", "rfl", "simp [h1]"],
        vec!["simp", "rfl", "omega", "exact h"],
        vec!["rfl", "simp", "decide", "exact absurd"],
        vec!["exact fun n => n", "exact id", "rfl", "exact 0"],
    ]
}

fn test(a: &crate::util::Args) -> Result<(), String> {
    let slean = a
        .value("slean")
        .map(PathBuf::from)
        .unwrap_or_else(default_slean);
    let reference = reference_lean(a)?;
    run_test(&slean, &reference, a.value("keep").map(PathBuf::from), true).map(|_| ())
}

/// `cargo xtask snapshot test`: the end-to-end checks; the verdict line, or an error naming the
/// failed checks.
fn run_test(
    slean: &Path,
    reference: &Path,
    keep: Option<PathBuf>,
    verbose: bool,
) -> Result<String, String> {
    let (slean, reference) = (slean.to_path_buf(), reference.to_path_buf());
    let src = crate::util::repo_root().join("tests/snapshot/e2e.lean");
    let dir = match &keep {
        Some(d) => d.clone(),
        None => std::env::temp_dir().join(format!("slean-snapshot-test-{}", std::process::id())),
    };
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let file = dir.join("E2E.lean");
    std::fs::copy(&src, &file).map_err(|e| format!("{}: {e}", src.display()))?;
    let text = std::fs::read_to_string(&file).map_err(|e| e.to_string())?;
    let holes = find_sorries(&text);
    let cands = e2e_candidates();
    if holes.len() != cands.len() {
        return Err(format!(
            "{}: {} holes, {} candidate lists",
            src.display(),
            holes.len(),
            cands.len()
        ));
    }
    let mut c = Checks {
        passed: 0,
        failed: vec![],
        verbose,
    };
    if verbose {
        println!("snapshot test: {} on {}", slean.display(), file.display());
    }
    let mut s = SnapshotSession::open(&slean, &file, &[], Some(&dir.join("server.stderr")))?;

    // FR1, FR6: capability ping, answered by the watchdog without a document and by the worker
    // with one; the methods advertised in `initialize`, beside Lean's own capabilities.
    let exp = &s.init["capabilities"]["experimental"];
    c.check(
        "initialize advertises sleanSnapshotRpc beside Lean's capabilities",
        exp["sleanSnapshotRpc"] == true
            && exp.get("rpcProvider").is_some()
            && exp.get("moduleHierarchyProvider").is_some()
            && s.init["capabilities"]["hoverProvider"] == true,
        || s.init.to_string(),
    );
    let ping = s
        .client
        .request("$/slean/snapshotPing", json!({}), Duration::from_secs(60))
        .map_err(|e| format!("ping: {e}"))?;
    c.check(
        "watchdog ping",
        ping["protocol"] == 1
            && ping["methods"].as_array().is_some_and(|m| m.len() == 4)
            && ping.get("snapshots").is_none(),
        || ping.to_string(),
    );
    let ping = s.ping().map_err(|e| format!("ping: {e}"))?;
    c.check(
        "worker ping",
        ping["protocol"] == 1 && ping["snapshots"] == 0,
        || ping.to_string(),
    );

    // FR2: captures.
    let mut ids = vec![];
    let mut kinds = vec![];
    for (i, h) in holes.iter().enumerate() {
        let cap = s
            .capture(h.line, h.character, Some(600_000))
            .map_err(|e| format!("capture hole {i}: {e}"))?;
        let goals = cap["goals"].as_array().cloned().unwrap_or_default();
        kinds.push(cap["holeKind"] == "term");
        c.check(
            &format!("capture hole {i} has goals"),
            !goals.is_empty(),
            || cap.to_string(),
        );
        ids.push(cap["snapshotId"].as_str().unwrap_or_default().to_string());
        if i == 0 {
            c.check(
                "capture shows the goal",
                goals
                    .iter()
                    .any(|g| g.as_str().is_some_and(|g| g.contains("a + b = b + a"))),
                || cap.to_string(),
            );
            c.check(
                "capture uses the environment before the declaration",
                cap["envBeforeDeclaration"] == true,
                || cap.to_string(),
            );
        }
    }
    let err = s.capture(0, 0, None);
    c.check(
        "capture outside a proof is an invalid-params error",
        matches!(err, Err(LspError::Rpc { code: -32602, .. })),
        || format!("{err:?}"),
    );
    // FR2: term-mode `sorry` holes (the last eight of the file).
    let n_holes = holes.len();
    // The file's last eight holes are terms: `:= sorry`, an argument, inside `exact`, a `have`'s
    // value, a `calc` step, under a `fun` binder, in a `match` arm and a data hole.
    c.check(
        "term-mode holes are captured as such (inside a tactic too), the others as tactic holes",
        kinds.iter().filter(|k| **k).count() == 8 && kinds[n_holes - 8..].iter().all(|k| *k),
        || format!("{kinds:?}"),
    );
    let term_cap = s
        .capture(holes[n_holes - 7].line, holes[n_holes - 7].character, None)
        .map_err(|e| format!("capture: {e}"))?;
    c.check(
        "a term-mode hole's goal is its expected type, in its local context",
        term_cap["goals"][0]
            .as_str()
            .is_some_and(|g| g.contains("h : a = b") && g.trim_end().ends_with("⊢ a = b")),
        || term_cap.to_string(),
    );
    // Under a `fun` binder, the bound variable is in the hole's context; in a `match` arm, the
    // goal is the arm's instance.
    let fun_cap = s
        .capture(holes[n_holes - 3].line, holes[n_holes - 3].character, None)
        .map_err(|e| format!("capture (fun): {e}"))?;
    let match_cap = s
        .capture(holes[n_holes - 2].line, holes[n_holes - 2].character, None)
        .map_err(|e| format!("capture (match): {e}"))?;
    c.check(
        "term holes under a `fun` binder and in a `match` arm see their binders and instance",
        fun_cap["goals"][0]
            .as_str()
            .is_some_and(|g| g.contains("n : Nat") && g.trim_end().ends_with("⊢ n + 0 = n"))
            && match_cap["goals"][0]
                .as_str()
                .is_some_and(|g| g.trim_end().ends_with("⊢ 0 * 1 = 0")),
        || format!("{fun_cap} {match_cap}"),
    );
    // A data hole's closed candidate is kernel-checked (as a definition).
    let data_cap = s
        .capture(holes[n_holes - 1].line, holes[n_holes - 1].character, None)
        .map_err(|e| format!("capture (data): {e}"))?;
    let data_id = data_cap["snapshotId"]
        .as_str()
        .unwrap_or_default()
        .to_string();
    let data_b = s
        .branch(
            &data_id,
            &["exact fun n => n".to_string(), "exact 0".to_string()],
            &BranchArgs::default(),
        )
        .map_err(|e| format!("branch (data): {e}"))?;
    c.check(
        "a data hole's closed candidate is kernel-checked, a wrong one is not closed",
        closed(&data_b, "exact fun n => n")
            && data_b["results"][0]["kernelChecked"] == true
            && !closed(&data_b, "exact 0"),
        || data_b.to_string(),
    );
    // FR2: a capture on a tactic that is not a `sorry` (the `omega` after `have h2 … := sorry`)
    // takes the goals before that tactic: a search can restart from any step of a proof.
    let mid = text
        .lines()
        .enumerate()
        .skip_while(|(_, l)| !l.starts_with("theorem have_hole"))
        .find(|(_, l)| l.trim() == "omega")
        .map(|(i, l)| (i as u64, (l.len() - l.trim_start().len()) as u64));
    match mid {
        Some((line, character)) => {
            let cap = s
                .capture(line, character, None)
                .map_err(|e| format!("capture mid-proof: {e}"))?;
            let id = cap["snapshotId"].as_str().unwrap_or_default().to_string();
            let b = s
                .branch(&id, &["omega".to_string()], &BranchArgs::default())
                .map_err(|e| format!("branch mid-proof: {e}"))?;
            c.check(
                "a capture mid-proof takes the goals before its tactic",
                cap["holeKind"] == "tactic"
                    && cap["goals"][0]
                        .as_str()
                        .is_some_and(|g| g.contains("h2 : a ≤ b") && g.contains("⊢ a < b + 1"))
                    && closed(&b, "omega"),
                || format!("{cap} {b}"),
            );
        }
        None => c.check("the mid-proof tactic is in the file", false, String::new),
    }
    // FR9: a candidate that adds a declaration the kernel never checked (`addDecl` under
    // `debug.skipKernelTC` from `run_tac`, under the theorem's name) and proves `False` with it is
    // not closed; the reference Lean accepts the same proof in a file.
    let rsrc = crate::util::repo_root().join("tests/snapshot/replay.lean");
    let rfile = dir.join("Replay.lean");
    std::fs::copy(&rsrc, &rfile).map_err(|e| format!("{}: {e}", rsrc.display()))?;
    let rtext = std::fs::read_to_string(&rfile).map_err(|e| e.to_string())?;
    let rholes = find_sorries(&rtext);
    if rholes.len() != 2 {
        return Err(format!(
            "tests/snapshot/replay.lean: {} holes, expected 2",
            rholes.len()
        ));
    }
    let mut rs = SnapshotSession::open(&slean, &rfile, &[], None)?;
    let rcap = rs
        .capture(rholes[0].line, rholes[0].character, Some(600_000))
        .map_err(|e| format!("capture (replay): {e}"))?;
    let rid = rcap["snapshotId"].as_str().unwrap_or_default().to_string();
    let exploit = "run_tac do\n  Lean.withOptions (fun o => o.setBool `debug.skipKernelTC true) <| Lean.addDecl <| .thmDecl {\n    name := `replay_target.bad2, levelParams := [], type := Lean.mkConst ``False, value := Lean.mkConst ``True.intro }\nexact replay_target.bad2";
    let hidden = "run_tac do\n  Lean.addDecl <| .thmDecl {\n    name := `replay_target.aux2, levelParams := [], type := Lean.mkConst ``False,\n    value := Lean.mkApp2 (Lean.mkConst ``sorryAx [Lean.levelZero]) (Lean.mkConst ``False) (Lean.mkConst ``Bool.false) }\nexact replay_target.aux2";
    // The goal itself assigned a proof of another type: only the kernel looks at it.
    let assigned = "run_tac do (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkConst ``True.intro)";
    let rb = rs
        .branch(
            &rid,
            &[exploit, hidden, assigned].map(String::from),
            &BranchArgs::default(),
        )
        .map_err(|e| format!("branch (replay): {e}"))?;
    let ncap = rs
        .capture(rholes[1].line, rholes[1].character, Some(600_000))
        .map_err(|e| format!("capture (native): {e}"))?;
    let nid = ncap["snapshotId"].as_str().unwrap_or_default().to_string();
    let nb = rs
        .branch(
            &nid,
            &["native_decide".to_string(), "decide".to_string()],
            &BranchArgs::default(),
        )
        .map_err(|e| format!("branch (native): {e}"))?;
    rs.close();
    let not_closed_with = |r: &Value, what: &str| {
        r["ok"] == true
            && r["closed"] == false
            && r["error"].as_str().is_some_and(|t| t.contains(what))
    };
    c.check(
        "a proof resting on a declaration the kernel never checked is not closed (kernel replay)",
        not_closed_with(&rb["results"][0], "kernel replay"),
        || rb.to_string(),
    );
    c.check(
        "a proof using `sorry` through a declaration the candidate added is not closed",
        not_closed_with(
            &rb["results"][1],
            "uses `sorry` through `replay_target.aux2`",
        ),
        || rb.to_string(),
    );
    c.check(
        "a proof that the kernel refuses is not closed, and Lean's own words say why",
        not_closed_with(
            &rb["results"][2],
            "(kernel) declaration type mismatch, '_slean_snapshot_check.",
        ) && not_closed_with(
            &rb["results"][2],
            "' has type\n  True\nbut it is expected to have type\n  False",
        ),
        || rb.to_string(),
    );
    c.check(
        "a closed candidate's axioms: native_decide's reported, none for decide",
        closed(&nb, "native_decide")
            && closed(&nb, "decide")
            && nb["results"][0]["axioms"].as_array().is_some_and(|a| {
                a.iter()
                    .any(|x| x.as_str().is_some_and(|s| s.contains("native_decide")))
            })
            && nb["results"][1]["axioms"] == json!([]),
        || nb.to_string(),
    );
    // FR10: candidates that never stop (pure code that never checks its cancel token) are
    // abandoned after their timeout; past the cap of stuck candidates (2 here) the worker is
    // degraded: every response says so and branch requests are refused.
    let mut ss = SnapshotSession::open(
        &slean,
        &rfile,
        &[("SLEAN_TUNE".to_string(), "snapshot-max-stuck=2".to_string())],
        None,
    )?;
    let scap = ss
        .capture(rholes[1].line, rholes[1].character, Some(600_000))
        .map_err(|e| format!("capture (spin): {e}"))?;
    let sid = scap["snapshotId"].as_str().unwrap_or_default().to_string();
    let spin = "run_tac do repeat (pure () : Lean.Elab.Tactic.TacticM Unit)".to_string();
    let t0 = Instant::now();
    let sb = ss.branch(
        &sid,
        &[
            spin.clone(),
            spin.clone(),
            spin.clone(),
            "decide".to_string(),
        ],
        &BranchArgs {
            max_parallel: Some(3),
            timeout_ms: Some(500),
            ..Default::default()
        },
    );
    let spin_took = t0.elapsed();
    let refused = ss.branch(&sid, &["decide".to_string()], &BranchArgs::default());
    let sping = ss.ping();
    ss.close();
    c.check(
        "candidates that never stop are abandoned on time; past the cap the worker is degraded",
        sb.as_ref().is_ok_and(|b| {
            (0..3).all(|k| {
                b["results"][k]["error"]
                    .as_str()
                    .is_some_and(|t| t.starts_with("timeout: the candidate did not stop"))
            }) && (closed(b, "decide")
                || b["results"][3]["error"]
                    .as_str()
                    .is_some_and(|t| t.starts_with("not run")))
                && b["stuckCandidates"] == 3
                && b["degraded"] == true
        }) && spin_took < Duration::from_secs(20),
        || format!("{sb:?} in {spin_took:?}"),
    );
    c.check(
        "a degraded worker refuses branch requests, and its ping says so",
        refused
            .as_ref()
            .err()
            .is_some_and(|e| e.to_string().contains("degraded"))
            && sping
                .as_ref()
                .is_ok_and(|p| p["degraded"] == true && p["stuckCandidates"] == 3),
        || format!("{refused:?} / {sping:?}"),
    );

    // FR10, spec 010 FR118: as many candidates that never stop as the file has threads, and one more: the request is answered, an ordinary candidate beside them closes, a later request is answered as
    // well, and the file elaborates what's typed after that. (Each held one of the file's workers for good: with `-j1` and one such candidate the file said nothing any more.)
    for threads in [1, 2, 4] {
        let how = format!("-j{threads}");
        let many = (
            "SLEAN_TUNE".to_string(),
            "snapshot-max-stuck=1000".to_string(),
        );
        let mut few = SnapshotSession::open_with(&slean, &[&how], &rfile, &[many], None)?;
        few.patience = Duration::from_secs(20);
        let hole = &rholes[1];
        let cap = few
            .capture(hole.line, hole.character, Some(600_000))
            .map_err(|e| format!("capture ({how}): {e}"))?;
        let id = cap["snapshotId"].as_str().unwrap_or_default().to_string();
        let mut candidates = vec![spin.clone(); threads + 1];
        candidates.push("decide".to_string());
        let limit = BranchArgs {
            timeout_ms: Some(500),
            ..Default::default()
        };
        let first = few.branch(&id, &candidates, &limit);
        let later = few.branch(&id, &["decide".to_string()], &BranchArgs::default());
        few.did_change(&format!("{}\n#eval 40 + 2\n", few.text))
            .map_err(|e| format!("didChange ({how}): {e}"))?;
        let version = few.version;
        let said = few.client.wait_notification(
            |n| {
                n["method"] == "textDocument/publishDiagnostics"
                    && n["params"]["version"] == version
                    && (n["params"]["diagnostics"].as_array())
                        .is_some_and(|all| all.iter().any(|d| d["message"] == "42"))
            },
            Duration::from_secs(30),
        );
        few.close();
        let all_stuck = |b: &Value| {
            (0..=threads).all(|k| {
                let error = b["results"][k]["error"].as_str();
                error.is_some_and(|t| t.starts_with("timeout: the candidate did not stop"))
            }) && b["stuckCandidates"] == threads + 1
        };
        c.check(
            &format!("with {how} a file goes on after more endless candidates than it has threads"),
            first
                .as_ref()
                .is_ok_and(|b| all_stuck(b) && closed(b, "decide"))
                && later.as_ref().is_ok_and(|b| closed(b, "decide"))
                && said.is_ok(),
            || format!("{first:?} / {later:?} / {said:?}"),
        );
    }

    // FR5, spec 010 FR118: what a program has registered with a cancel token that a proof state keeps runs as that state goes, and may never end: once that's released, once it's evicted, and where the
    // last one that has it is a candidate that was given up and ends later. The requests after it are answered all the same, with one thread, too. (It ran with the lock on the table of snapshots.)
    let keeps = "run_tac do\n  let tk ← IO.CancelToken.new\n  tk.onSet (do repeat (IO.sleep 100))\n  \
                 Lean.Core.logSnapshotTask { Lean.Language.SnapshotTask.finished none default with cancelTk? := some tk }";
    for way in ["released", "evicted", "a late candidate's"] {
        let two = ("SLEAN_TUNE".to_string(), "snapshot-capacity=2".to_string());
        let mut one = SnapshotSession::open_with(&slean, &["-j1"], &rfile, &[two], None)?;
        one.patience = Duration::from_secs(20);
        let (hole, said) = (&rholes[1], |what: &str, e| format!("{way}, {what}: {e}"));
        let cap = one
            .capture(hole.line, hole.character, Some(600_000))
            .map_err(|e| said("capture", e))?;
        let root = cap["snapshotId"].as_str().unwrap_or_default().to_string();
        let all = BranchArgs::default();
        let first = one
            .branch(&root, &[keeps.to_string()], &all)
            .map_err(|e| said("the one that keeps it", e))?;
        let child = first["results"][0]["childSnapshotId"].as_str();
        let child = child.unwrap_or_default().to_string();
        let went = match way {
            "released" => one.release(Some(std::slice::from_ref(&child))),
            // (the table has two: the root, which is in use, and that one)
            "evicted" => one.branch(&root, &["skip".to_string()], &all),
            _ => {
                let limit = BranchArgs {
                    timeout_ms: Some(100),
                    ..Default::default()
                };
                let late = "run_tac (IO.sleep 2500 : IO Unit)".to_string();
                let gone = one.branch(&child, &[late], &limit);
                let released = one.release(Some(std::slice::from_ref(&child)));
                std::thread::sleep(Duration::from_millis(3000));
                gone.and(released)
            }
        };
        let after: Vec<_> = (0..2)
            .map(|_| one.branch(&root, &["decide".to_string()], &all))
            .collect();
        one.close();
        c.check(
            &format!("a snapshot that a program's endless code goes with holds up nobody ({way})"),
            !child.is_empty()
                && went.is_ok()
                && after
                    .iter()
                    .all(|b| b.as_ref().is_ok_and(|b| closed(b, "decide"))),
            || format!("{first} / {went:?} / {after:?}"),
        );
    }

    // FR3: branches, parallel and sequential, identical verdicts.
    let mut verdicts: Vec<Vec<bool>> = vec![];
    for (i, id) in ids.iter().enumerate() {
        let cs: Vec<String> = cands[i].iter().map(|s| s.to_string()).collect();
        let par = s
            .branch(id, &cs, &BranchArgs::default())
            .map_err(|e| format!("branch hole {i}: {e}"))?;
        let seq = s
            .branch(
                id,
                &cs,
                &BranchArgs {
                    sequential: true,
                    ..Default::default()
                },
            )
            .map_err(|e| format!("branch hole {i}: {e}"))?;
        let strip = |b: &Value| -> Vec<(Value, Value, Value)> {
            b["results"]
                .as_array()
                .unwrap()
                .iter()
                .map(|r| {
                    (
                        r["ok"].clone(),
                        r["closed"].clone(),
                        r["remainingGoals"].clone(),
                    )
                })
                .collect()
        };
        c.check(
            &format!("hole {i}: parallel and sequential agree"),
            strip(&par) == strip(&seq),
            || format!("{par}\n{seq}"),
        );
        c.check(
            &format!("hole {i}: parallel on several threads"),
            cs.len() < 2 || par["threads"].as_u64().unwrap_or(0) > 1,
            || par.to_string(),
        );
        verdicts.push(cs.iter().map(|cand| closed(&par, cand)).collect());
        if i == 0 {
            c.check("omega closes a + b = b + a", closed(&par, "omega"), || {
                par.to_string()
            });
            c.check(
                "exact Nat.add_comm closes it",
                closed(&par, "exact Nat.add_comm a b"),
                || par.to_string(),
            );
            c.check("rfl fails", result_of(&par, "rfl")["ok"] == false, || {
                par.to_string()
            });
            c.check(
                "a proof by the declaration itself is not closed",
                !closed(&par, "exact add_comm' a b"),
                || par.to_string(),
            );
            c.check(
                "sorry is not closed",
                result_of(&par, "sorry")["ok"] == true && !closed(&par, "sorry"),
                || par.to_string(),
            );
            c.check(
                "a parse error is reported",
                result_of(&par, "this is not a tactic (((")["error"]
                    .as_str()
                    .is_some_and(|e| e.starts_with("parse error")),
                || par.to_string(),
            );
            c.check(
                "closed proofs are kernel-checked",
                result_of(&par, "omega")["kernelChecked"] == true,
                || par.to_string(),
            );
        }
        if i == 1 {
            // FR3: a candidate of several lines is a tactic block: bullets start new tactics.
            c.check(
                "a multi-line candidate with bullets is a tactic block",
                closed(&par, "constructor\n· exact hp\n· exact hq")
                    && result_of(&par, "refine ⟨?_, ?_⟩\n· exact hq\n· exact hq")["ok"] == false,
                || par.to_string(),
            );
            // FR7: child snapshots, recursively.
            let r = result_of(&par, "constructor").clone();
            let child = r["childSnapshotId"]
                .as_str()
                .unwrap_or_default()
                .to_string();
            c.check(
                "constructor leaves two goals and a child",
                r["ok"] == true
                    && r["remainingGoals"].as_array().is_some_and(|g| g.len() == 2)
                    && !child.is_empty(),
                || r.to_string(),
            );
            let b2 = s
                .branch(
                    &child,
                    &["exact hp".to_string(), "exact hq".to_string()],
                    &BranchArgs::default(),
                )
                .map_err(|e| format!("branch child: {e}"))?;
            let r2 = result_of(&b2, "exact hp").clone();
            let grandchild = r2["childSnapshotId"]
                .as_str()
                .unwrap_or_default()
                .to_string();
            c.check(
                "the child's first goal closes, a grandchild remains",
                r2["ok"] == true
                    && r2["remainingGoals"]
                        .as_array()
                        .is_some_and(|g| g.len() == 1)
                    && !grandchild.is_empty()
                    && b2["depth"] == 1,
                || b2.to_string(),
            );
            c.check(
                "a wrong step on the child fails",
                result_of(&b2, "exact hq")["ok"] == false,
                || b2.to_string(),
            );
            let b3 = s
                .branch(
                    &grandchild,
                    &["exact hq".to_string()],
                    &BranchArgs::default(),
                )
                .map_err(|e| format!("branch grandchild: {e}"))?;
            c.check(
                "the grandchild closes",
                closed(&b3, "exact hq") && b3["depth"] == 2,
                || b3.to_string(),
            );
            // FR3: `goalIndex` runs the candidates on one goal of the child alone.
            let on_q = s
                .branch(
                    &child,
                    &[
                        "exact hq".to_string(),
                        "exact hp".to_string(),
                        "refine ?_".to_string(),
                    ],
                    &BranchArgs {
                        goal_index: Some(1),
                        ..Default::default()
                    },
                )
                .map_err(|e| format!("branch goal 1: {e}"))?;
            let partial = result_of(&on_q, "refine ?_");
            c.check(
                "goalIndex: a candidate closes the second goal alone",
                closed(&on_q, "exact hq") && result_of(&on_q, "exact hp")["ok"] == false,
                || on_q.to_string(),
            );
            c.check(
                "goalIndex: a step's child holds that goal's subgoals only",
                partial["remainingGoals"].as_array().is_some_and(|g| {
                    g.len() == 1 && g[0].as_str().is_some_and(|g| g.ends_with("⊢ q"))
                }) && partial["childSnapshotId"].as_str().is_some(),
                || on_q.to_string(),
            );
            let out_of_range = s.branch(
                &child,
                &["exact hq".to_string()],
                &BranchArgs {
                    goal_index: Some(2),
                    ..Default::default()
                },
            );
            c.check(
                "goalIndex past the goals is an invalid-params error",
                matches!(out_of_range, Err(LspError::Rpc { code: -32602, .. })),
                || format!("{out_of_range:?}"),
            );
            // FR4: release.
            let rel = s
                .release(Some(&[
                    child.clone(),
                    grandchild.clone(),
                    "nope".to_string(),
                ]))
                .map_err(|e| format!("release: {e}"))?;
            c.check(
                "release frees the listed snapshots",
                rel["released"] == 2,
                || rel.to_string(),
            );
            let gone = s.branch(&child, &["exact hp".to_string()], &BranchArgs::default());
            c.check(
                "a released snapshot is unknown",
                matches!(gone, Err(LspError::Rpc { code: -32602, .. })),
                || format!("{gone:?}"),
            );
        }
    }

    // FR3: many concurrent branches on one snapshot (races would show as inconsistent results).
    let mixed = [
        "omega",
        "rfl",
        "simp [Nat.add_comm]",
        "exact Nat.add_comm a b",
    ];
    let many: Vec<String> = (0..60)
        .map(|i| mixed[i % mixed.len()].to_string())
        .collect();
    let stress = s
        .branch_all(
            &[
                (ids[0].clone(), many.clone()),
                (ids[0].clone(), many.clone()),
            ],
            &BranchArgs {
                no_children: true,
                ..Default::default()
            },
        )
        .into_iter()
        .collect::<Result<Vec<_>, _>>()
        .map_err(|e| format!("stress branch: {e}"))?;
    let consistent = stress.iter().all(|b| {
        b["results"].as_array().is_some_and(|rs| {
            rs.len() == many.len()
                && rs.iter().all(|r| {
                    let want = r["candidate"] != "rfl";
                    r["closed"] == want && r["ok"] == want
                })
        })
    });
    c.check(
        "120 concurrent branches on one snapshot agree",
        consistent,
        || format!("{stress:?}"),
    );

    // FR10: heartbeat and wall-clock limits.
    let hb = s
        .branch(
            &ids[0],
            &["simp [Nat.add_comm]".to_string()],
            &BranchArgs {
                max_heartbeats: Some(1),
                ..Default::default()
            },
        )
        .map_err(|e| format!("branch: {e}"))?;
    let r = result_of(&hb, "simp [Nat.add_comm]");
    c.check(
        "maxHeartbeats stops a candidate",
        r["ok"] == false
            && r["error"]
                .as_str()
                .is_some_and(|e| e.contains("heartbeats")),
        || hb.to_string(),
    );
    let t0 = Instant::now();
    let slow = "iterate 100 sleep 20".to_string();
    let to = s
        .branch(
            &ids[0],
            &[slow.clone(), "omega".to_string()],
            &BranchArgs {
                timeout_ms: Some(200),
                ..Default::default()
            },
        )
        .map_err(|e| format!("branch: {e}"))?;
    let took = t0.elapsed();
    let r = result_of(&to, &slow);
    c.check(
        "timeoutMs stops a candidate",
        r["ok"] == false && r["error"] == "timeout" && took < Duration::from_millis(1500),
        || format!("{to} in {took:?}"),
    );
    c.check(
        "timeoutMs leaves the others alone",
        closed(&to, "omega"),
        || to.to_string(),
    );
    // FR10: a cancelled request stops its candidates: Lean's request-cancelled error, or the
    // candidates' `cancelled` errors, well before the candidate would have finished (2 s).
    let t0 = Instant::now();
    let cancelled = s.branch_cancelled_after(
        &ids[0],
        std::slice::from_ref(&slow),
        &BranchArgs::default(),
        Duration::from_millis(150),
    );
    let took = t0.elapsed();
    c.check(
        "$/cancelRequest stops a branch request",
        took < Duration::from_millis(1500)
            && match &cancelled {
                Err(LspError::Rpc { code, .. }) => *code == -32800,
                Ok(v) => result_of(v, &slow)["error"] == "cancelled",
                Err(_) => false,
            },
        || format!("{cancelled:?} in {took:?}"),
    );

    // Malformed requests.
    let bad = s.raw(
        "$/slean/snapshotBranch",
        json!({"snapshotId": ids[0], "candidates": "omega"}),
    );
    c.check(
        "malformed candidates are an invalid-params error",
        matches!(bad, Err(LspError::Rpc { code: -32602, .. })),
        || format!("{bad:?}"),
    );
    let unknown = s.raw("$/slean/snapshotFoo", json!({}));
    c.check(
        "an unknown $/slean method is not found",
        matches!(unknown, Err(LspError::Rpc { code: -32601, .. })),
        || format!("{unknown:?}"),
    );

    // FR2, FR7: a document edit leaves existing snapshots usable; a new capture sees the new
    // version.
    let edited = format!("{text}\ntheorem added_later : True := by\n  sorry\n");
    s.did_change(&edited)
        .map_err(|e| format!("didChange: {e}"))?;
    let after_edit = s
        .branch(&ids[0], &["omega".to_string()], &BranchArgs::default())
        .map_err(|e| format!("branch after edit: {e}"))?;
    c.check(
        "a snapshot outlives a document edit",
        closed(&after_edit, "omega"),
        || after_edit.to_string(),
    );
    let new_hole = *find_sorries(&edited).last().expect("the added hole");
    let cap2 = s
        .capture(new_hole.line, new_hole.character, Some(600_000))
        .map_err(|e| format!("capture after edit: {e}"))?;
    c.check(
        "a capture after the edit sees version 2",
        cap2["version"] == 2
            && cap2["goals"][0]
                .as_str()
                .is_some_and(|g| g.contains("True")),
        || cap2.to_string(),
    );

    // FR4, FR5: release all.
    let before = s.ping().map_err(|e| format!("ping: {e}"))?;
    let rel = s.release(None).map_err(|e| format!("release: {e}"))?;
    c.check(
        "release all",
        rel["remaining"] == 0 && rel["released"] == before["snapshots"],
        || format!("{before} {rel}"),
    );
    s.close();

    // FR5: eviction in a small table.
    let mut s2 = SnapshotSession::open(
        &slean,
        &file,
        &[("SLEAN_TUNE".to_string(), "snapshot-capacity=2".to_string())],
        None,
    )?;
    let h = holes[0];
    let ids2: Vec<String> = (0..3)
        .map(|_| {
            s2.capture(h.line, h.character, None)
                .map(|v| v["snapshotId"].as_str().unwrap_or_default().to_string())
                .map_err(|e| format!("capture: {e}"))
        })
        .collect::<Result<_, _>>()?;
    let evicted = s2.branch(&ids2[0], &["omega".to_string()], &BranchArgs::default());
    let kept = s2.branch(&ids2[2], &["omega".to_string()], &BranchArgs::default());
    let ping2 = s2.ping().map_err(|e| e.to_string())?;
    c.check(
        "the least recently used snapshot is evicted",
        matches!(evicted, Err(LspError::Rpc { code: -32602, .. }))
            && kept.as_ref().is_ok_and(|b| closed(b, "omega"))
            && ping2["snapshots"] == 2
            && ping2["evicted"] == 1,
        || format!("{evicted:?} {kept:?} {ping2}"),
    );
    s2.close();

    // FR11: the command line, `slean snapshot holes` and `search`.
    let holes_out = users_command(&slean)
        .args(["snapshot", "holes"])
        .arg(&file)
        .output()
        .map_err(|e| format!("{}: {e}", slean.display()))?;
    let listed: Value = serde_json::from_slice(&holes_out.stdout).unwrap_or(Value::Null);
    c.check(
        "`slean snapshot holes` lists the holes",
        listed.as_array().is_some_and(|a| a.len() == holes.len())
            && listed[0]["line"] == holes[0].line,
        || String::from_utf8_lossy(&holes_out.stdout).to_string(),
    );
    let search_out = users_command(&slean)
        .args(["snapshot", "search"])
        .arg(&file)
        .args(["--hole", "0", "--candidate", "omega", "--candidate", "rfl"])
        .output()
        .map_err(|e| format!("{}: {e}", slean.display()))?;
    let found: Value = serde_json::from_slice(&search_out.stdout).unwrap_or(Value::Null);
    c.check(
        "`slean snapshot search` closes a hole",
        search_out.status.success()
            && closed(&found["branch"], "omega")
            && !closed(&found["branch"], "rfl"),
        || {
            format!(
                "{}{}",
                String::from_utf8_lossy(&search_out.stdout),
                String::from_utf8_lossy(&search_out.stderr)
            )
        },
    );
    // `slean snapshot repl`: requests in, results out, one JSON line each, the server and its
    // snapshots alive between them (a tree search driven over stdin/stdout).
    let repl = repl_session(&slean, &file, holes[0].line, holes[0].character);
    c.check(
        "`slean snapshot repl` captures, branches and exits",
        repl.as_ref().is_ok_and(|(cap, br, ok)| {
            *ok && cap["snapshotId"].as_str().is_some() && closed(br, "omega")
        }),
        || format!("{repl:?}"),
    );

    // FR12: every candidate spliced back, checked by the reference Lean.
    let ranges = decl_ranges(&text);
    let decl_of = |h: &Hole| {
        ranges
            .iter()
            .copied()
            .filter(|r| r.0 <= h.line && h.line < r.1)
            .next_back()
            .unwrap_or((0, u64::MAX))
    };
    let mut disagreements = vec![];
    let mut n = 0;
    for (i, h) in holes.iter().enumerate() {
        let d = decl_of(h);
        let others = holes
            .iter()
            .filter(|o| o.offset != h.offset && decl_of(o) == d)
            .count()
            > 0;
        for (j, cand) in cands[i].iter().enumerate() {
            let f = dir.join(format!("Splice_{i}_{j}.lean"));
            std::fs::write(&f, splice(&text, h, &hole_text(cand, kinds[i])))
                .map_err(|e| e.to_string())?;
            let (out, _) = run_lean(
                &reference,
                &f,
                None,
                &dir.join(format!("Splice_{i}_{j}.out")),
            )?;
            let msgs = parse_lean_output(&out, &f.file_name().unwrap().to_string_lossy());
            let full = full_file_verdict(&msgs, d, others, cand);
            n += 1;
            if full != verdicts[i][j] {
                disagreements.push(format!(
                    "hole {i} `{cand}`: snapshot {} vs reference {}",
                    verdicts[i][j], full
                ));
            }
        }
    }
    c.check(
        &format!("{n} spliced candidates agree with the reference Lean"),
        disagreements.is_empty(),
        || disagreements.join("; "),
    );

    programs(&mut c, &slean, &reference, &dir)?;

    let verdict = format!(
        "snapshot test: {} passed, {} failed",
        c.passed,
        c.failed.len()
    );
    if verbose {
        println!("{verdict}");
    }
    if c.failed.is_empty() {
        if keep.is_none() {
            let _ = std::fs::remove_dir_all(&dir);
        }
        Ok(verdict)
    } else {
        Err(format!(
            "{verdict} (outputs in {}): {}",
            dir.display(),
            c.failed.join("; ")
        ))
    }
}

// ---------------------------------------------------------------------------------------------
// The benchmark.

fn bench(a: &crate::util::Args) -> Result<(), String> {
    let slean = a
        .value("slean")
        .map(PathBuf::from)
        .unwrap_or_else(default_slean);
    let reference = reference_lean(a)?;
    let src = PathBuf::from(a.value("file").ok_or("--file is required")?);
    let cands_file = a.value("candidates").ok_or("--candidates is required")?;
    let lean_path_owned = match (a.value("lean-path"), a.value("mathlib")) {
        (Some(p), _) => Some(p.to_string()),
        (None, Some(m)) => Some(lake_lean_path(Path::new(m))?),
        (None, None) => None,
    };
    let lean_path = lean_path_owned.as_deref();
    // Each cold run holds its own copy of the imports (gigabytes with Mathlib): 8 at a time
    // unless `--jobs` says otherwise.
    let jobs = match a.value("jobs") {
        Some(j) => j
            .parse::<usize>()
            .map_err(|_| format!("--jobs: {j}"))?
            .max(1),
        None => 8,
    };
    let text = std::fs::read_to_string(&src).map_err(|e| format!("{}: {e}", src.display()))?;
    let candidates: Vec<String> = std::fs::read_to_string(cands_file)
        .map_err(|e| format!("{cands_file}: {e}"))?
        .lines()
        .map(str::trim_end)
        .filter(|l| !l.trim().is_empty() && !l.starts_with("--"))
        .map(str::to_string)
        .collect();
    let holes = find_sorries(&text);
    let dir = std::env::temp_dir().join(format!("slean-snapshot-bench-{}", std::process::id()));
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let file = dir.join(src.file_name().ok_or("--file: no file name")?);
    std::fs::write(&file, &text).map_err(|e| e.to_string())?;
    let n_pairs = holes.len() * candidates.len();
    println!(
        "snapshot bench: {} holes x {} candidates = {n_pairs} branches; {jobs} jobs; {}",
        holes.len(),
        candidates.len(),
        file.display()
    );
    let envs: Vec<(String, String)> = lean_path
        .map(|p| vec![("LEAN_PATH".to_string(), p.to_string())])
        .unwrap_or_default();

    // Warm-up: slean's import images and the page cache, for the server and for the command
    // line, so that both sides measure steady-state runs.
    let warmups = match a.value("warmup") {
        Some(w) => w.parse::<usize>().map_err(|_| format!("--warmup: {w}"))?,
        None => 2,
    };
    for _ in 0..warmups {
        let mut w = SnapshotSession::open(&slean, &file, &envs, None)?;
        w.wait_elaborated(Duration::from_secs(3600))
            .map_err(|e| format!("warm-up elaboration: {e}"))?;
        w.close();
        for lean in [&slean, &reference] {
            run_lean(lean, &file, lean_path, &dir.join("warmup.out"))?;
        }
    }

    // Snapshot mode: one server, each hole captured once, then every hole's candidates branched
    // at once (all branches in parallel), twice: the first round with the tactics' caches cold.
    let t_all = Instant::now();
    let mut s = SnapshotSession::open(&slean, &file, &envs, Some(&dir.join("server.stderr")))?;
    let elab = s
        .wait_elaborated(Duration::from_secs(3600))
        .map_err(|e| format!("elaboration: {e}"))?;
    let worker = s.worker_pid();
    let rss_before = worker.and_then(rss_kib);
    let t_cap = Instant::now();
    let mut ids = vec![];
    let mut kinds = vec![];
    for h in &holes {
        let cap = s
            .capture(h.line, h.character, None)
            .map_err(|e| format!("capture {}:{}: {e}", h.line, h.character))?;
        ids.push(cap["snapshotId"].as_str().unwrap_or_default().to_string());
        kinds.push(cap["holeKind"] == "term");
    }
    let capture_s = t_cap.elapsed().as_secs_f64();
    let rss_captured = worker.and_then(rss_kib);
    let requests: Vec<(String, Vec<String>)> = ids
        .iter()
        .map(|id| (id.clone(), candidates.clone()))
        .collect();
    let no_children = BranchArgs {
        no_children: true,
        ..Default::default()
    };
    let t_br = Instant::now();
    let round1 = s
        .branch_all(&requests, &no_children)
        .into_iter()
        .collect::<Result<Vec<_>, _>>()
        .map_err(|e| format!("branch: {e}"))?;
    let branch_s = t_br.elapsed().as_secs_f64();
    let snapshot_total_s = t_all.elapsed().as_secs_f64();
    let rss_round1 = worker.and_then(rss_kib);
    let t_br2 = Instant::now();
    let round2 = s
        .branch_all(&requests, &no_children)
        .into_iter()
        .collect::<Result<Vec<_>, _>>()
        .map_err(|e| format!("branch: {e}"))?;
    let branch2_s = t_br2.elapsed().as_secs_f64();
    let rss_round2 = worker.and_then(rss_kib);
    // The same branches one after another (`parallel: false`): what in-process parallelism adds.
    let t_br3 = Instant::now();
    let round3 = s
        .branch_all(
            &requests,
            &BranchArgs {
                no_children: true,
                sequential: true,
                ..Default::default()
            },
        )
        .into_iter()
        .collect::<Result<Vec<_>, _>>()
        .map_err(|e| format!("branch: {e}"))?;
    let branch3_s = t_br3.elapsed().as_secs_f64();
    let round3_verdicts: Vec<Vec<bool>> = round3
        .iter()
        .map(|b| candidates.iter().map(|cand| closed(b, cand)).collect())
        .collect();
    let rss_after = worker.and_then(rss_kib);
    // `--soak N`: N more parallel rounds, the worker's resident memory after each, so that a long
    // search's growth shows (a leak grows with every round; caches level off).
    let soak = match a.value("soak") {
        Some(w) => w.parse::<usize>().map_err(|_| format!("--soak: {w}"))?,
        None => 0,
    };
    // `--soak-max-parallel K`: the soak's branches on at most K threads per request.
    let soak_args = BranchArgs {
        no_children: true,
        no_kernel_check: a.has("soak-no-kernel-check"),
        max_parallel: match a.value("soak-max-parallel") {
            Some(k) => Some(
                k.parse::<u64>()
                    .map_err(|_| format!("--soak-max-parallel: {k}"))?,
            ),
            None => None,
        },
        ..Default::default()
    };
    let soak_start = worker.and_then(own_kib).unwrap_or(0);
    let mut soak_rss: Vec<u64> = vec![];
    let t_soak = Instant::now();
    for r in 0..soak {
        let round = s
            .branch_all(&requests, &soak_args)
            .into_iter()
            .collect::<Result<Vec<_>, _>>()
            .map_err(|e| format!("soak round {r}: {e}"))?;
        let verdicts: Vec<Vec<bool>> = round
            .iter()
            .map(|b| candidates.iter().map(|cand| closed(b, cand)).collect())
            .collect();
        if verdicts != round3_verdicts {
            return Err(format!("soak round {r}: verdicts changed"));
        }
        soak_rss.push(worker.and_then(own_kib).unwrap_or(0));
    }
    let soak_s = t_soak.elapsed().as_secs_f64();
    if soak > 0 {
        let first = soak_start;
        let last = *soak_rss.last().unwrap_or(&first);
        println!(
            "soak: {soak} rounds of {n_pairs} branches in {soak_s:.2} s ({:.0} branches/s); worker anonymous RSS {} MiB -> {} MiB ({:+.1} KiB per branch); per round: {}",
            (soak * n_pairs) as f64 / soak_s.max(1e-9),
            first / 1024,
            last / 1024,
            (last as f64 - first as f64) / (soak * n_pairs) as f64,
            soak_rss
                .iter()
                .map(|k| (k / 1024).to_string())
                .collect::<Vec<_>>()
                .join(" ")
        );
    }
    let snap_verdicts: Vec<Vec<bool>> = round1
        .iter()
        .map(|b| candidates.iter().map(|cand| closed(b, cand)).collect())
        .collect();
    let round2_verdicts: Vec<Vec<bool>> = round2
        .iter()
        .map(|b| candidates.iter().map(|cand| closed(b, cand)).collect())
        .collect();
    let branch_reports = round1;
    s.close();
    if a.has("snapshot-only") {
        println!(
            "snapshot (1 server): {:.2} s elaboration, {:.3} s capture, {:.2} s for {n_pairs} branches (warm {:.2} s, one at a time {:.2} s); worker peak {} MiB",
            elab.as_secs_f64(),
            capture_s,
            branch_s,
            branch2_s,
            branch3_s,
            rss_after.map_or(0, |r| r.0 / 1024),
        );
        let _ = (
            &branch_reports,
            &snap_verdicts,
            &round2_verdicts,
            rss_before,
        );
        return Ok(());
    }

    // Cold fallback: every pair spliced into the file and elaborated from scratch.
    let ranges = decl_ranges(&text);
    let decl_of = |h: &Hole| {
        ranges
            .iter()
            .copied()
            .filter(|r| r.0 <= h.line && h.line < r.1)
            .next_back()
            .unwrap_or((0, u64::MAX))
    };
    let mut pairs = vec![];
    for (i, h) in holes.iter().enumerate() {
        for (j, cand) in candidates.iter().enumerate() {
            let f = dir.join(format!("Cold_{i}_{j}.lean"));
            std::fs::write(&f, splice(&text, h, &hole_text(cand, kinds[i])))
                .map_err(|e| e.to_string())?;
            pairs.push((i, j, f));
        }
    }
    let run_all = |lean: &Path,
                   par: usize,
                   tag: &str|
     -> Result<(f64, Vec<(bool, f64, u64)>), String> {
        let t = Instant::now();
        let results = std::sync::Mutex::new(vec![None; pairs.len()]);
        let next = std::sync::atomic::AtomicUsize::new(0);
        slean_base::sync::scope(|sc| {
            for _ in 0..par.max(1) {
                sc.spawn(|| {
                    loop {
                        let k = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                        if k >= pairs.len() {
                            return;
                        }
                        let (i, j, f) = &pairs[k];
                        let log = f.with_extension(format!("{tag}.out"));
                        let r = run_lean(lean, f, lean_path, &log).map(|(out, o)| {
                            let msgs =
                                parse_lean_output(&out, &f.file_name().unwrap().to_string_lossy());
                            let h = &holes[*i];
                            let d = decl_of(h);
                            let others = holes
                                .iter()
                                .filter(|o| o.offset != h.offset && decl_of(o) == d)
                                .count()
                                > 0;
                            (
                                full_file_verdict(&msgs, d, others, &candidates[*j]),
                                o.usage.wall_s,
                                o.usage.max_rss_kb,
                            )
                        });
                        results.lock().unwrap()[k] = Some(r);
                    }
                });
            }
        });
        let wall = t.elapsed().as_secs_f64();
        let rs = results
            .into_inner()
            .unwrap()
            .into_iter()
            .map(|r| r.unwrap_or_else(|| Err("not run".into())))
            .collect::<Result<Vec<_>, String>>()?;
        Ok((wall, rs))
    };
    let (cold_par_wall, cold_par) = run_all(&slean, jobs, "par")?;
    let (cold_seq_wall, cold_seq) = run_all(&slean, 1, "seq")?;
    let (ref_par_wall, ref_par) = run_all(&reference, jobs, "ref")?;
    let (ref_seq_wall, ref_seq) = run_all(&reference, 1, "refseq")?;

    // Agreement: the snapshot's verdicts (both rounds) against full-file elaboration by the
    // reference Lean and by slean.
    let mut disagreements = vec![];
    for (k, (i, j, _)) in pairs.iter().enumerate() {
        let (snap, snap2, snap3) = (
            snap_verdicts[*i][*j],
            round2_verdicts[*i][*j],
            round3_verdicts[*i][*j],
        );
        let (refv, refs, sl) = (ref_par[k].0, ref_seq[k].0, cold_seq[k].0);
        if snap != refv || snap2 != refv || snap3 != refv || sl != refv || refs != refv {
            disagreements.push(format!(
                "hole {i} `{}`: snapshot {snap}/{snap2}/{snap3}, slean file {sl}, reference file {refv}/{refs}",
                candidates[*j]
            ));
        }
    }
    // The winners spliced together.
    let mut spliced = text.clone();
    let mut winners = vec![];
    for (i, h) in holes.iter().enumerate().rev() {
        if let Some(j) = snap_verdicts[i].iter().position(|&v| v) {
            spliced = splice(&spliced, h, &hole_text(&candidates[j], kinds[i]));
            winners.push((i, candidates[j].clone()));
        }
    }
    winners.reverse();
    let wf = dir.join("Winners.lean");
    std::fs::write(&wf, &spliced).map_err(|e| e.to_string())?;
    let (wout, _) = run_lean(&reference, &wf, lean_path, &dir.join("Winners.out"))?;
    let wmsgs = parse_lean_output(&wout, "Winners.lean");
    let winners_errors = wmsgs.iter().filter(|m| m.severity == "error").count();
    let winners_sorry = wmsgs.iter().filter(|m| uses_sorry_warning(&m.text)).count();
    let unsolved = holes.len() - winners.len();

    let max_rss = |v: &[(bool, f64, u64)]| v.iter().map(|r| r.2).max().unwrap_or(0);
    let sum_wall = |v: &[(bool, f64, u64)]| v.iter().map(|r| r.1).sum::<f64>();
    // Resident memory the branches added, per branch: the first round (tactic caches filling)
    // and the second (steady state).
    let per_branch = |from: Option<(u64, u64)>, to: Option<(u64, u64)>| match (from, to) {
        (Some(b), Some(a2)) => (a2.1 as f64 - b.1 as f64) / n_pairs.max(1) as f64,
        _ => f64::NAN,
    };
    let (per_branch1, per_branch2) = (
        per_branch(rss_captured, rss_round1),
        per_branch(rss_round1, rss_round2),
    );
    let report = json!({
        "file": src.display().to_string(),
        "holes": holes.len(),
        "candidates": candidates.len(),
        "branches": n_pairs,
        "jobs": jobs,
        "warmups": warmups,
        "snapshot": {
            "total_s": snapshot_total_s,
            "elaborate_s": elab.as_secs_f64(),
            "capture_s": capture_s,
            "branch_round1_s": branch_s,
            "branch_round2_s": branch2_s,
            "branch_sequential_s": branch3_s,
            "worker_peak_rss_kib": rss_after.map(|r| r.0),
            "worker_rss_before_capture_kib": rss_before.map(|r| r.1),
            "worker_rss_after_capture_kib": rss_captured.map(|r| r.1),
            "worker_rss_after_round1_kib": rss_round1.map(|r| r.1),
            "worker_rss_after_round2_kib": rss_round2.map(|r| r.1),
            "worker_rss_after_sequential_round_kib": rss_after.map(|r| r.1),
            "rss_per_branch_round1_kib": per_branch1,
            "rss_per_branch_round2_kib": per_branch2,
        },
        "cold_slean": {
            "sequential_wall_s": cold_seq_wall,
            "sum_of_runs_s": sum_wall(&cold_seq),
            "parallel_wall_s": cold_par_wall,
            "peak_rss_per_process_kib": max_rss(&cold_seq),
            "parallel_peak_rss_estimate_kib": max_rss(&cold_par) * jobs.min(n_pairs) as u64,
        },
        "cold_reference": {
            "sequential_wall_s": ref_seq_wall,
            "parallel_wall_s": ref_par_wall,
            "peak_rss_per_process_kib": max_rss(&ref_seq),
        },
        "speedup": {
            "vs_cold_slean_sequential": cold_seq_wall / snapshot_total_s,
            "vs_cold_slean_parallel": cold_par_wall / snapshot_total_s,
            "vs_cold_reference_sequential": ref_seq_wall / snapshot_total_s,
            "vs_cold_reference_parallel": ref_par_wall / snapshot_total_s,
            "branches_only_vs_cold_slean_sequential": cold_seq_wall / branch_s,
            "branches_only_vs_cold_slean_parallel": cold_par_wall / branch_s,
        },
        "agreement": {
            "pairs": n_pairs,
            "disagreements": disagreements,
            "winners": winners.iter().map(|(i, c)| json!({"hole": i, "candidate": c})).collect::<Vec<_>>(),
            "unsolved_holes": unsolved,
            "winners_file_errors": winners_errors,
            "winners_file_sorry_warnings": winners_sorry,
        },
        "branch_results": branch_reports,
    });
    let mib = |k: u64| k / 1024;
    let summary = format!(
        "snapshot (1 server): {:.2} s = {:.2} s elaboration + {:.3} s capture + {:.2} s for {n_pairs} branches (warm round {:.2} s, one at a time {:.2} s); worker peak {} MiB, {:.0} KiB per branch ({:.0} KiB warm)\n\
         cold slean: {:.2} s sequential, {:.2} s with {jobs} jobs, {} MiB per process ({} MiB for {jobs} at once)\n\
         cold reference: {:.2} s sequential, {:.2} s with {jobs} jobs, {} MiB per process\n\
         speedup: {:.1}x vs cold slean sequential, {:.1}x vs {jobs} jobs; {:.1}x / {:.1}x vs the reference; branches alone {:.0}x vs sequential\n\
         agreement: {}/{n_pairs}; winners file: {} errors, {} sorry warnings, {} holes unsolved",
        snapshot_total_s,
        elab.as_secs_f64(),
        capture_s,
        branch_s,
        branch2_s,
        branch3_s,
        rss_after.map_or(0, |r| mib(r.0)),
        per_branch1,
        per_branch2,
        cold_seq_wall,
        cold_par_wall,
        mib(max_rss(&cold_seq)),
        mib(max_rss(&cold_par) * jobs.min(n_pairs) as u64),
        ref_seq_wall,
        ref_par_wall,
        mib(max_rss(&ref_seq)),
        cold_seq_wall / snapshot_total_s,
        cold_par_wall / snapshot_total_s,
        ref_seq_wall / snapshot_total_s,
        ref_par_wall / snapshot_total_s,
        cold_seq_wall / branch_s,
        n_pairs - disagreements.len(),
        winners_errors,
        winners_sorry,
        unsolved,
    );
    println!("{summary}");
    if let Some(out) = a.value("json") {
        std::fs::write(out, serde_json::to_string_pretty(&report).unwrap())
            .map_err(|e| format!("{out}: {e}"))?;
    }
    if !disagreements.is_empty() {
        return Err(format!(
            "{} disagreements: {}",
            disagreements.len(),
            disagreements.join("; ")
        ));
    }
    if winners_errors > 0 {
        return Err(format!(
            "the winners file has {winners_errors} errors ({})",
            wf.display()
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 032 FR12: `lean`'s messages are read with their lines and severities.
    #[test]
    fn snapshot_bench_parses_lean_output() {
        let out = "F.lean:3:2: error: unsolved goals\nx : Nat\n⊢ x = x\nF.lean:5:8: warning: declaration uses `sorry`\nF.lean:7:4: error(lean.unknownIdentifier): Unknown identifier `a`\n";
        let m = parse_lean_output(out, "F.lean");
        assert_eq!(m.len(), 3);
        assert_eq!((m[0].line, m[0].severity.as_str()), (3, "error"));
        assert!(m[0].text.contains("⊢ x = x"));
        assert_eq!((m[1].line, m[1].severity.as_str()), (5, "warning"));
        assert!(uses_sorry_warning(&m[1].text));
        assert_eq!(
            (m[2].line, m[2].severity.as_str()),
            (7, "error"),
            "a named error"
        );
    }

    /// spec 032 FR12: the full-file verdict of a spliced candidate.
    #[test]
    fn snapshot_bench_full_file_verdict() {
        let text = "theorem a : True := by\n  sorry\n\ntheorem b : True := by\n  sorry\n";
        let r = decl_ranges(text);
        assert_eq!(r, vec![(0, 3), (3, 6)]);
        let err = |line| LeanMsg {
            line,
            severity: "error".into(),
            text: "x".into(),
        };
        let sorry = |line| LeanMsg {
            line,
            severity: "warning".into(),
            text: "declaration uses `sorry`".into(),
        };
        assert!(full_file_verdict(&[sorry(4)], r[0], false, "trivial"));
        assert!(!full_file_verdict(&[err(2)], r[0], false, "trivial"));
        assert!(!full_file_verdict(&[sorry(1)], r[0], false, "skip"));
        assert!(full_file_verdict(&[sorry(1)], r[0], true, "trivial"));
        assert!(!full_file_verdict(&[sorry(1)], r[0], true, "sorry"));
    }
}
