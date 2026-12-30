//! `cargo xtask repl diff` (spec 034 FR5): the differential harness of `slean repl`. The same
//! inputs go through the reference REPL (leanprover-community/repl built with stock Lean) and a
//! candidate (by default `slean repl`), and their outputs (stdout and stderr together, as the
//! REPL's own test script captures them) are compared byte for byte: the reference REPL's own
//! test suite, generated inputs (malformed JSON, unknown fields, invalid and stale ids, empty and
//! very large inputs, pickling round trips, every option), and recorded sessions. Any difference
//! fails. Each run of a test goes through `corpus golden`'s runner (spec 040 FR73).

use crate::corpus::golden::{Side, run_one, tests_in};
use slean_oracle::toolchain::users_command;
use std::path::{Path, PathBuf};

/// The environment both sides run in, on top of `HOME` and `PATH`: no backtraces after a
/// `PANIC` message (both runtimes honor `LEAN_BACKTRACE=0`), as their addresses differ from run
/// to run of the same binary (address-space layout randomization); everything else is compared
/// byte for byte.
const RUN_ENV: &[(&str, &str)] = &[("LEAN_BACKTRACE", "0")];

pub const USAGE: &str = "\
  repl diff --repl DIR [--reference-toolchain TC] [--candidate 'PROGRAM ARGS…']
            [--candidate-toolchain TC] [--suites reference,generated,pickles,extensions,sessions]
            [--sessions DIR]
            [--out DIR] [--timeout SECS]
      spec 034 FR5: every input through the reference REPL (DIR, a leanprover-community/repl
      checkout built by `lake build` with TC, default stock Lean's, on PATH) and the
      candidate (default `<repo>/target/slean-toolchain/bin/lean repl`, its toolchain first on
      PATH), outputs compared byte for byte: the reference suite (DIR/test/*.in, run in DIR),
      the generated inputs (each in a fresh directory), pickles written by each side and read by
      each (FR3), slean's extensions against the requests they stand for (`--suites extensions`;
      FR7, FR8: a batch against its items one by one), the generated inputs again through
      clients of one `slean repl --serve` (`--suites served`, FR6), and recorded sessions (DIR2/*.in, with
      --sessions DIR2). Fails on any difference; outputs under OUT (default
      $TMPDIR/slean-repl-diff).
  repl inputs --out DIR
      Writes the generated inputs (`repl diff`'s generated suite) as DIR/<name>.in.
  repl serve-mem [--candidate 'PROGRAM ARGS…'] [--clients K] [--header TEXT]
      spec 034 FR13: K clients (default 16) of one `slean repl --serve`, each sending a command
      with the header (default `import Lean`) and commands on its environment, the sessions on
      the server's tasks: every session's responses the same, and the memory of the server's
      process tree while every session is open (RSS, PSS, private, and the share of the RSS its
      processes share).";

/// The generated inputs (spec 034 FR5): one REPL session each, so that an input ending the
/// process (the reference REPL exits on input it cannot parse) does not hide the others.
pub fn generated_inputs() -> Vec<(String, String)> {
    let q = |cmds: &[&str]| -> String { cmds.iter().map(|c| format!("{c}\n\n")).collect() };
    let mut v: Vec<(String, String)> = vec![
        ("empty".into(), String::new()),
        ("blank-lines".into(), "\n\n\n".into()),
        (
            "comments-only".into(),
            "# a comment\n\n-- another\n\n".into(),
        ),
        (
            "comment-between".into(),
            q(&[
                r##"{"cmd": "def x := 1"}"##,
                "# comment",
                r##"{"cmd": "#eval x", "env": 0}"##,
            ]),
        ),
        (
            "no-trailing-newline".into(),
            r##"{"cmd": "def x := 1"}"##.into(),
        ),
        // spec 034 FR16: commands on an environment recorded before and tactics on a recorded proof
        // state, between ones that depend on the request just before them or act on the world
        // (`#eval`), all written at once.
        (
            "pipelined-mixed".into(),
            q(&[
                r##"{"cmd": "def base := 10\ntheorem two : 1 + 1 = 2 := by sorry"}"##,
                r##"{"cmd": "theorem a1 : base = 10 := rfl", "env": 0}"##,
                r##"{"cmd": "theorem a2 : base + 1 = 11 := by decide", "env": 0}"##,
                r##"{"tactic": "rfl", "proofState": 0}"##,
                r##"{"cmd": "theorem a3 : base * 2 = 20 := by sorry", "env": 0}"##,
                r##"{"tactic": "decide", "proofState": 2}"##,
                r##"{"cmd": "#check a1", "env": 1}"##,
                r##"{"cmd": "#eval base + 5", "env": 0}"##,
                r##"{"cmd": "theorem a4 : base = 11 := rfl", "env": 0}"##,
                r##"{"tactic": "skip", "proofState": 0}"##,
                r##"{"cmd": "theorem a5 : 2 + 2 = 4 := by norm_num", "env": 0}"##,
                r##"{"cmd": "#check a3", "env": 3}"##,
            ]),
        ),
        // spec 034 FR6: requests that import the same header again (the candidate's header
        // cache), with constants realized from imported definitions, an unknown module, and
        // another header.
        (
            "header-repeat".into(),
            q(&[
                r##"{"cmd": "import Lean\ntheorem r1 (n : Nat) : List.replicate (n + 1) 0 = 0 :: List.replicate n 0 := by simp [List.replicate]"}"##,
                r##"{"cmd": "import Lean\n#check @Nat.lcm.eq_1\nopen Lean in\n#eval show CoreM Bool from do return (← getEnv).contains ``Nat.lcm.eq_1"}"##,
                r##"{"cmd": "import Lean\nopen Lean in\n#eval show CoreM Bool from do return (← getEnv).contains ``Nat.lcm.eq_1"}"##,
                r##"{"cmd": "import Lean\ntheorem r2 (n : Nat) : List.replicate (n + 1) 0 = 0 :: List.replicate n 0 := by simp [List.replicate]\n#check @Nat.lcm.eq_1"}"##,
                r##"{"cmd": "import Lean.NoSuchModule\ntheorem bad : True := trivial"}"##,
                r##"{"cmd": "import Lean.NoSuchModule\ntheorem bad : True := trivial"}"##,
                r##"{"cmd": "import Lean.Elab.Command\ntheorem r3 : True := trivial"}"##,
                r##"{"cmd": "import Lean\nopen Lean in\n#eval show CoreM Bool from do return (← getEnv).contains ``List.replicate.eq_2"}"##,
                r##"{"cmd": "theorem r4 : (2 : Nat) + 2 = 4 := rfl", "env": 2}"##,
            ]),
        ),
        // spec 034 FR2: what a command leaves in its state (a value of a package's own in an info tree and in a message; and in a
        // snapshot task's tree) is held as in the reference REPL: whoever waits for its end writes a file.
        (
            "what-a-command-leaves-is-held".into(),
            q(&[
                r##"{"cmd": "import Lean\nopen Lean Elab Command\nstructure Held where\n  promise : IO.Promise Unit\nderiving TypeName\ndef waited (at_ : String) : BaseIO Held := do\n  let p ← IO.Promise.new\n  BaseIO.chainTask p.result? fun r => do\n    if r.isNone then discard (IO.FS.writeFile at_ \"let go\").toBaseIO\n  return ⟨p⟩\ndef gone (at_ : String) : IO String := do\n  IO.sleep 100\n  return s!\"{at_}: {if ← System.FilePath.pathExists at_ then \"let go\" else \"held\"}\""}"##,
                r##"{"cmd": "run_cmd\n  let h ← waited \"tree\"\n  modifyInfoState fun st => { st with trees := st.trees.push (.node (.ofCustomInfo { stx := .missing, value := .mk h }) {}) }\nrun_cmd\n  let h ← waited \"message\"\n  logInfo (.ofLazy (fun _ => return .mk (MessageData.ofFormat (if ← h.promise.isResolved then \"a\" else \"b\"))) (fun _ => false))\nrun_cmd\n  let h ← waited \"task\"\n  let info : Info := .ofCustomInfo { stx := .missing, value := .mk h }\n  let snap : Language.Snapshot := { diagnostics := .empty, infoTree? := some (.node info {}) }\n  logSnapshotTask { stx? := none, cancelTk? := none, task := .pure ⟨snap, #[]⟩ }", "env": 0}"##,
                r##"{"cmd": "#eval gone \"tree\"\n#eval gone \"message\"\n#eval gone \"task\"", "env": 1}"##,
                r##"{"cmd": "#eval gone \"tree\"\n#eval gone \"message\"\n#eval gone \"task\"", "env": 0}"##,
            ]),
        ),
        // A request that ends the process: the session ends there, with its exit code.
        (
            "process-exit".into(),
            q(&[
                r##"{"cmd": "def x := 1"}"##,
                r##"{"cmd": "#eval (IO.Process.exit 7 : IO Unit)", "env": 0}"##,
                r##"{"cmd": "#eval x", "env": 0}"##,
            ]),
        ),
        (
            "multiline-json".into(),
            "{\n  \"cmd\":\n    \"def y := 2\"\n}\n\n{\"cmd\": \"#eval y\", \"env\": 0}\n\n".into(),
        ),
        (
            "whitespace-line-ends-query".into(),
            "{\"cmd\":\n   \n\"def x := 1\"}\n\n".into(),
        ),
        (
            "crlf".into(),
            "{\"cmd\": \"def z := 3\"}\r\n\r\n{\"cmd\": \"#eval z\", \"env\": 0}\r\n\r\n".into(),
        ),
        // Malformed or invalid JSON commands.
        (
            "malformed-unterminated".into(),
            q(&[r##"{"cmd": "def x := 1""##]),
        ),
        ("malformed-not-json".into(), q(&["this is not json"])),
        (
            "trailing-garbage".into(),
            q(&[r##"{"cmd": "def x := 1"} junk"##]),
        ),
        ("json-array".into(), q(&["[1, 2, 3]"])),
        ("json-scalar".into(), q(&["42"])),
        ("empty-object".into(), q(&["{}"])),
        ("wrong-field-type".into(), q(&[r##"{"cmd": 5}"##])),
        (
            "env-negative".into(),
            q(&[r##"{"cmd": "def x := 1", "env": -1}"##]),
        ),
        (
            "env-fraction".into(),
            q(&[r##"{"cmd": "def x := 1", "env": 1.5}"##]),
        ),
        (
            "env-huge".into(),
            q(&[r##"{"cmd": "def x := 1", "env": 18446744073709551616}"##]),
        ),
        (
            "duplicate-keys".into(),
            q(&[r##"{"cmd": "def x := 1", "cmd": "def y := 2"}"##]),
        ),
        // Fields the reference REPL does not define are ignored.
        (
            "unknown-fields".into(),
            q(&[
                r##"{"cmd": "def x := 1", "foo": 1, "bar": [true]}"##,
                r##"{"cmd": "#eval x", "env": 0, "extra": null}"##,
                r##"{"tactic": "rfl", "proofState": 0, "cmd": "def y := 2"}"##,
            ]),
        ),
        // Invalid and stale ids.
        (
            "stale-env".into(),
            q(&[r##"{"cmd": "example : 1 = 1 := rfl", "env": 3}"##]),
        ),
        (
            "stale-proof-state".into(),
            q(&[r##"{"tactic": "rfl", "proofState": 0}"##]),
        ),
        (
            "ids-after-use".into(),
            q(&[
                r##"{"cmd": "theorem t : 1 = 1 := by sorry"}"##,
                r##"{"tactic": "rfl", "proofState": 0}"##,
                r##"{"tactic": "rfl", "proofState": 7}"##,
                r##"{"cmd": "#check t", "env": 1}"##,
                r##"{"cmd": "#check t", "env": 0}"##,
            ]),
        ),
        (
            "env-after-error".into(),
            q(&[
                r##"{"cmd": "def a := ("}"##,
                r##"{"cmd": "#eval 1", "env": 0}"##,
            ]),
        ),
        // Pickling.
        (
            "pickle-missing-env".into(),
            q(&[r##"{"pickleTo": "p.olean", "env": 4}"##]),
        ),
        (
            "unpickle-missing-file".into(),
            q(&[r##"{"unpickleEnvFrom": "missing.olean"}"##]),
        ),
        (
            "unpickle-proof-state-missing-file".into(),
            q(&[r##"{"unpickleProofStateFrom": "missing.olean"}"##]),
        ),
        (
            "pickle-roundtrip".into(),
            q(&[
                r##"{"cmd": "def x := 41"}"##,
                r##"{"pickleTo": "x.olean", "env": 0}"##,
                r##"{"unpickleEnvFrom": "x.olean"}"##,
                r##"{"cmd": "#eval x + 1", "env": 1}"##,
            ]),
        ),
        (
            "proof-state-pickle-roundtrip".into(),
            q(&[
                r##"{"cmd": "theorem t (n : Nat) : n + 0 = n := by sorry"}"##,
                r##"{"pickleTo": "ps.olean", "proofState": 0}"##,
                r##"{"unpickleProofStateFrom": "ps.olean", "env": 0}"##,
                r##"{"tactic": "simp", "proofState": 1}"##,
            ]),
        ),
        // File mode.
        ("file-missing".into(), q(&[r##"{"path": "missing.lean"}"##])),
        // Messages, sorries, tactics and options.
        (
            "messages-and-sorries".into(),
            q(&[
                r##"{"cmd": "theorem a : 2 + 2 = 4 := by\n  sorry\ntheorem b : False := sorry\n#eval 1 + 1\n#check (1 : Int)\nexample : 1 = 2 := rfl"}"##,
            ]),
        ),
        (
            "options".into(),
            q(&[
                r##"{"cmd": "theorem t (p q : Prop) (hp : p) (hq : q) : p ∧ q := by\n  constructor\n  exact hp\n  exact hq", "allTactics": true}"##,
                r##"{"cmd": "theorem u : 1 = 1 := by sorry", "rootGoals": true}"##,
                r##"{"cmd": "theorem v : 2 = 2 := rfl", "infotree": "original"}"##,
                r##"{"cmd": "theorem w : 3 = 3 := rfl", "infotree": "substantive"}"##,
                r##"{"cmd": "theorem w2 : 3 = 3 := rfl", "infotree": "nonsense"}"##,
            ]),
        ),
        (
            "tactic-errors".into(),
            q(&[
                r##"{"cmd": "theorem t (n : Nat) : n = n + 0 := by sorry"}"##,
                r##"{"tactic": "exact foo", "proofState": 0}"##,
                r##"{"tactic": "induction n", "proofState": 0}"##,
                r##"{"tactic": "rfl", "proofState": 2}"##,
                r##"{"tactic": "", "proofState": 0}"##,
            ]),
        ),
        (
            "unicode".into(),
            q(&[
                r##"{"cmd": "def «αβ» := \"é\u00e9\" ++ \"😀\"\n#eval «αβ».length\n#eval «αβ»"}"##,
            ]),
        ),
        (
            "eval-io".into(),
            q(&[
                r##"{"cmd": "#eval IO.println \"hi\"\n#eval (IO.eprintln \"err\" : IO Unit)\n#eval (throw (IO.userError \"boom\") : IO Unit)"}"##,
            ]),
        ),
        (
            "import-in-command".into(),
            q(&[r##"{"cmd": "import Lean\nopen Lean in\n#eval toString `x"}"##]),
        ),
    ];
    // Very large inputs: a megabyte string literal, a long chain of environments, a deep term.
    let big = "a".repeat(1 << 20);
    v.push((
        "large-command".into(),
        q(&[&format!(
            r##"{{"cmd": "def big := \"{big}\"\n#eval big.length"}}"##
        )]),
    ));
    let mut chain = vec![r##"{"cmd": "def x0 := 0"}"##.to_string()];
    for i in 1..300 {
        chain.push(format!(
            r##"{{"cmd": "def x{i} := x{} + 1", "env": {}}}"##,
            i - 1,
            i - 1
        ));
    }
    chain.push(r##"{"cmd": "#eval x299", "env": 299}"##.to_string());
    v.push((
        "many-commands".into(),
        q(&chain.iter().map(String::as_str).collect::<Vec<_>>()),
    ));
    let depth = 100;
    let term = format!("{}0{}", "(1 + ".repeat(depth), ")".repeat(depth));
    v.push((
        "deep-term".into(),
        q(&[&format!(r##"{{"cmd": "#eval {term}"}}"##)]),
    ));
    v
}

/// One input's outcome: the two outputs identical or not, and how each process ended.
#[derive(Debug)]
pub struct Row {
    pub suite: String,
    pub test: String,
    pub identical: bool,
    /// The reference output against the suite's expected output, when it has one.
    pub reference_as_expected: Option<bool>,
    pub exits: [String; 2],
}

/// The two sides: the program and arguments each runs, with its toolchain.
pub struct Sides {
    pub reference: (Side, Vec<String>),
    pub candidate: (Side, Vec<String>),
}

/// Runs each input (`name`, its file, the directory to run it in, its expected output if any) on
/// both sides; outputs go to `<out>/<suite>/{reference,candidate}/<name>.out`.
pub fn run_suite(
    sides: &Sides,
    suite: &str,
    inputs: &[(String, PathBuf, CwdFor, Option<PathBuf>)],
    out: &Path,
    timeout_s: u64,
    candidate_env: &[(&str, &str)],
) -> Result<Vec<Row>, String> {
    let mut rows = vec![];
    for (name, input, cwd, expected) in inputs {
        let mut outputs = vec![];
        let mut exits = vec![];
        for (label, (side, cmd)) in [
            ("reference", &sides.reference),
            ("candidate", &sides.candidate),
        ] {
            let dir = out.join(suite).join(label);
            std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
            let o = dir.join(format!("{name}.out"));
            let wd = match cwd {
                CwdFor::Shared(d) => d.clone(),
                CwdFor::Fresh => {
                    let d = dir.join(format!("{name}.cwd"));
                    let _ = std::fs::remove_dir_all(&d);
                    std::fs::create_dir_all(&d).map_err(|e| e.to_string())?;
                    d
                }
            };
            let env = if label == "candidate" {
                candidate_env
            } else {
                RUN_ENV
            };
            exits.push(run_one(side, &wd, cmd, input, &o, timeout_s, env)?);
            outputs.push(std::fs::read(&o).map_err(|e| e.to_string())?);
        }
        let reference_as_expected = match expected {
            Some(e) => Some(std::fs::read(e).map_err(|e| e.to_string())? == outputs[0]),
            None => None,
        };
        rows.push(Row {
            suite: suite.to_string(),
            test: name.clone(),
            identical: outputs[0] == outputs[1],
            reference_as_expected,
            exits: [exits[0].clone(), exits[1].clone()],
        });
    }
    Ok(rows)
}

/// Where an input runs: a shared directory (the reference suite runs in the REPL checkout, its
/// inputs naming `test/…` files), or a fresh one per side and input.
#[derive(Clone, Debug)]
pub enum CwdFor {
    Shared(PathBuf),
    Fresh,
}

/// The report: one line per input whose outputs differ (or whose reference output is not the
/// suite's expected one), then totals per suite.
pub fn report(rows: &[Row]) -> Vec<String> {
    let mut lines = vec![];
    for r in rows {
        if r.identical && r.reference_as_expected != Some(false) {
            continue;
        }
        lines.push(format!(
            "{}/{}: {}{} (reference {}, candidate {})",
            r.suite,
            r.test,
            if r.identical { "identical" } else { "DIFFER" },
            match r.reference_as_expected {
                Some(false) => "; the reference differs from the expected output",
                _ => "",
            },
            r.exits[0],
            r.exits[1],
        ));
    }
    let mut suites: Vec<&str> = rows.iter().map(|r| r.suite.as_str()).collect();
    suites.dedup();
    for s in suites {
        let in_suite: Vec<&Row> = rows.iter().filter(|r| r.suite == s).collect();
        lines.push(format!(
            "{s}: {}/{} byte-identical",
            in_suite.iter().filter(|r| r.identical).count(),
            in_suite.len()
        ));
    }
    lines
}

/// `a b c` as a command line (the program and its arguments, split on spaces).
fn command_line(s: &str) -> Vec<String> {
    s.split_whitespace().map(str::to_string).collect()
}

/// The toolchain of a program `…/bin/<program>`: the directory above `bin`.
fn toolchain_of(program: &str) -> Option<PathBuf> {
    let p = Path::new(program);
    let bin = p.parent()?;
    (bin.file_name()? == "bin").then(|| bin.parent().map(Path::to_path_buf))?
}

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let with_values = [
        "repl",
        "reference-toolchain",
        "candidate",
        "candidate-toolchain",
        "suites",
        "sessions",
        "out",
        "timeout",
        "mathlib",
        "rounds",
        "pool",
        "json",
        "keep",
        "workloads",
        "prover",
        "problems",
        "problems-n",
        "clients",
        "dump",
        "search-limit-ms",
        "server",
        "header",
    ];
    let a = crate::util::Args::parse(args, &with_values)?;
    a.check(&[&with_values[..], &["verify-batch", "candidate-only"]].concat())?;
    let out = a
        .value("out")
        .map(PathBuf::from)
        .unwrap_or_else(|| std::env::temp_dir().join("slean-repl-diff"));
    match a.positional.first().map(String::as_str) {
        Some("inputs") => {
            std::fs::create_dir_all(&out).map_err(|e| e.to_string())?;
            for (name, content) in generated_inputs() {
                std::fs::write(out.join(format!("{name}.in")), content)
                    .map_err(|e| e.to_string())?;
            }
            println!("repl inputs: written to {}", out.display());
            Ok(())
        }
        Some("diff") => diff(&a, &out),
        Some("serve-mem") => crate::repl_serve_mem::run(&a),
        _ => Err(format!("usage:\n{USAGE}")),
    }
}

fn diff(a: &crate::util::Args, out: &Path) -> Result<(), String> {
    let repl = PathBuf::from(
        a.value("repl")
            .ok_or(format!("--repl DIR is required\n{USAGE}"))?,
    );
    let repl = std::fs::canonicalize(&repl).map_err(|e| format!("{}: {e}", repl.display()))?;
    let reference_tc = crate::util::stock_dir(a.value("reference-toolchain"))?;
    let reference_bin = repl.join(".lake/build/bin/repl");
    if !reference_bin.is_file() {
        return Err(format!(
            "{}: not built (run `lake build` in {} with the reference toolchain)",
            reference_bin.display(),
            repl.display()
        ));
    }
    let candidate = match a.value("candidate") {
        Some(c) => command_line(c),
        None => vec![
            crate::snapshot::default_slean().display().to_string(),
            "repl".to_string(),
        ],
    };
    let candidate_tc = match a.value("candidate-toolchain") {
        Some(t) => PathBuf::from(t),
        None => toolchain_of(&candidate[0]).unwrap_or_else(|| reference_tc.clone()),
    };
    let sides = Sides {
        reference: (
            Side {
                tree: repl.clone(),
                toolchain: reference_tc,
            },
            vec![reference_bin.display().to_string()],
        ),
        candidate: (
            Side {
                tree: repl.clone(),
                toolchain: candidate_tc,
            },
            candidate,
        ),
    };
    let timeout: u64 = a
        .value("timeout")
        .and_then(|t| t.parse().ok())
        .unwrap_or(600);
    let suites: Vec<String> = a
        .value("suites")
        .unwrap_or(if a.value("sessions").is_some() {
            "reference,generated,pickles,sessions"
        } else {
            "reference,generated,pickles"
        })
        .split(',')
        .map(str::to_string)
        .collect();
    let _ = std::fs::remove_dir_all(out);
    std::fs::create_dir_all(out).map_err(|e| e.to_string())?;
    let mut rows = vec![];
    for suite in &suites {
        if suite == "pickles" {
            rows.extend(pickle_suite(&sides, out, timeout)?);
            continue;
        }
        if suite == "extensions" {
            rows.extend(extension_suite(&sides, out, timeout)?);
            continue;
        }
        if suite == "served" {
            rows.extend(served_suite(&sides, out, timeout)?);
            continue;
        }
        let inputs: Vec<(String, PathBuf, CwdFor, Option<PathBuf>)> = match suite.as_str() {
            "reference" => {
                let dir = repl.join("test");
                tests_in(&dir)?
                    .into_iter()
                    .map(|t| {
                        let input = dir.join(format!("{t}.in"));
                        let expected = dir.join(format!("{t}.expected.out"));
                        (t, input, CwdFor::Shared(repl.clone()), Some(expected))
                    })
                    .collect()
            }
            "generated" => {
                let dir = out.join("generated-inputs");
                std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
                let mut v = vec![];
                for (name, content) in generated_inputs() {
                    let f = dir.join(format!("{name}.in"));
                    std::fs::write(&f, content).map_err(|e| e.to_string())?;
                    v.push((name, f, CwdFor::Fresh, None));
                }
                v
            }
            "sessions" => {
                let dir = PathBuf::from(
                    a.value("sessions")
                        .ok_or("the sessions suite needs --sessions DIR")?,
                );
                let mut names: Vec<String> = std::fs::read_dir(&dir)
                    .map_err(|e| format!("{}: {e}", dir.display()))?
                    .flatten()
                    .filter_map(|e| {
                        let n = e.file_name().to_string_lossy().to_string();
                        n.strip_suffix(".in").map(str::to_string)
                    })
                    .collect();
                names.sort();
                names
                    .into_iter()
                    .map(|n| {
                        let input = dir.join(format!("{n}.in"));
                        (n, input, CwdFor::Fresh, None)
                    })
                    .collect()
            }
            s => {
                return Err(format!(
                    "unknown suite {s} (reference, generated, sessions, pickles, extensions, served)"
                ));
            }
        };
        rows.extend(run_suite(&sides, suite, &inputs, out, timeout, RUN_ENV)?);
    }
    for l in report(&rows) {
        println!("{l}");
    }
    println!("outputs: {}", out.display());
    let differing = rows.iter().filter(|r| !r.identical).count();
    if differing == 0 {
        Ok(())
    } else {
        Err(format!(
            "repl diff: {differing} of {} inputs differ (spec 034 FR5)",
            rows.len()
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 034 FR5: the generated inputs are distinct sessions covering the protocol's edge cases
    /// (malformed JSON, unknown fields, stale ids, empty and very large inputs, pickling).
    #[test]
    fn repl_diff_generated_inputs_cover_the_edge_cases() {
        let inputs = generated_inputs();
        let mut names: Vec<&str> = inputs.iter().map(|(n, _)| n.as_str()).collect();
        let n = names.len();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), n, "input names are unique");
        for want in [
            "empty",
            "malformed-not-json",
            "unknown-fields",
            "stale-env",
            "stale-proof-state",
            "pickle-roundtrip",
            "large-command",
            "many-commands",
        ] {
            assert!(names.contains(&want), "{want}");
        }
        let large = &inputs.iter().find(|(n, _)| n == "large-command").unwrap().1;
        assert!(large.len() > 1 << 20);
        // No input carries the extensions' key: every generated input is a reference input.
        assert!(inputs.iter().all(|(_, c)| !c.contains("\"slean\"")));
    }

    /// spec 034 FR5: both sides run every input, and any difference in their outputs is
    /// reported (here `cat` against `cat`, then against `tac`).
    #[test]
    fn repl_diff_reports_differing_outputs() {
        let d = std::env::temp_dir().join(format!("slean-repl-diff-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        let input = d.join("x.in");
        std::fs::write(&input, "a\nb\n").unwrap();
        let side = Side {
            tree: d.clone(),
            toolchain: d.clone(),
        };
        let mk = |prog: &str| (side.clone(), vec![prog.to_string()]);
        let inputs = vec![("x".to_string(), input, CwdFor::Fresh, None)];
        let same = Sides {
            reference: mk("/bin/cat"),
            candidate: mk("/bin/cat"),
        };
        let rows = run_suite(&same, "t", &inputs, &d.join("o1"), 30, RUN_ENV).unwrap();
        assert!(rows[0].identical);
        let tac = Path::new("/usr/bin/tac");
        if tac.exists() {
            let different = Sides {
                reference: mk("/bin/cat"),
                candidate: mk("/usr/bin/tac"),
            };
            let rows = run_suite(&different, "t", &inputs, &d.join("o2"), 30, RUN_ENV).unwrap();
            assert!(!rows[0].identical);
            assert!(report(&rows)[0].starts_with("t/x: DIFFER"));
        }
        let _ = std::fs::remove_dir_all(&d);
    }
}

/// The session that writes the pickles of the `pickles` suite (spec 034 FR3).
const PICKLE_WRITER: &str = "{\"cmd\": \"def x := 41\\ntheorem t (n : Nat) : n + 0 = n := by sorry\"}\n\n\
{\"pickleTo\": \"env.olean\", \"env\": 0}\n\n{\"pickleTo\": \"ps.olean\", \"proofState\": 0}\n\n";

/// The session that reads them.
const PICKLE_READER: &str = "{\"unpickleEnvFrom\": \"env.olean\"}\n\n\
{\"cmd\": \"#check x\\nexample : x = 41 := rfl\", \"env\": 0}\n\n\
{\"unpickleProofStateFrom\": \"ps.olean\", \"env\": 0}\n\n{\"tactic\": \"simp\", \"proofState\": 0}\n\n\
{\"unpickleProofStateFrom\": \"ps.olean\"}\n\n{\"tactic\": \"rfl\", \"proofState\": 1}\n\n";

/// spec 034 FR3: pickles interchange. Each side writes an environment and a proof state; each
/// side reads each side's files. A row per reader and writer: what the reader answers on the
/// writer's files against what the reference answers on its own. The pickles' bytes are compared
/// too, and reported (`identical` or not), without failing.
fn pickle_suite(sides: &Sides, out: &Path, timeout_s: u64) -> Result<Vec<Row>, String> {
    let dir = out.join("pickles");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let writer = dir.join("writer.in");
    let reader = dir.join("reader.in");
    std::fs::write(&writer, PICKLE_WRITER).map_err(|e| e.to_string())?;
    std::fs::write(&reader, PICKLE_READER).map_err(|e| e.to_string())?;
    let all = [
        ("reference", &sides.reference),
        ("candidate", &sides.candidate),
    ];
    // Each side writes its pickles in its own directory.
    let mut written = vec![];
    for (label, (side, cmd)) in all {
        let wd = dir.join(format!("by-{label}"));
        std::fs::create_dir_all(&wd).map_err(|e| e.to_string())?;
        let exit = run_one(
            side,
            &wd,
            cmd,
            &writer,
            &wd.join("writer.out"),
            timeout_s,
            RUN_ENV,
        )?;
        written.push((label, wd, exit));
    }
    // Every reader on every writer's files, each in a copy of the writer's directory.
    let mut outputs = std::collections::BTreeMap::new();
    for (wlabel, wd, _) in &written {
        for (rlabel, (side, cmd)) in all {
            let rd = dir.join(format!("{rlabel}-reads-{wlabel}"));
            std::fs::create_dir_all(&rd).map_err(|e| e.to_string())?;
            for f in ["env.olean", "ps.olean"] {
                let _ = std::fs::copy(wd.join(f), rd.join(f));
            }
            let o = rd.join("reader.out");
            let exit = run_one(side, &rd, cmd, &reader, &o, timeout_s, RUN_ENV)?;
            outputs.insert(
                (rlabel, *wlabel),
                (std::fs::read(&o).map_err(|e| e.to_string())?, exit),
            );
        }
    }
    let base = outputs[&("reference", "reference")].clone();
    let mut rows = vec![];
    for ((rlabel, wlabel), (o, exit)) in &outputs {
        if (*rlabel, *wlabel) == ("reference", "reference") {
            continue;
        }
        rows.push(Row {
            suite: "pickles".into(),
            test: format!("{rlabel}-reads-{wlabel}"),
            identical: *o == base.0,
            reference_as_expected: None,
            exits: [base.1.clone(), exit.clone()],
        });
    }
    // spec 017 FR46: the candidate's own format. Pickles to paths not ending in `.olean` are `.slean`
    // files (one-part module packs), which the candidate reads back and answers on as the
    // reference does on its own `.olean` pickles (the reference cannot read them).
    let nd = dir.join("candidate-native");
    std::fs::create_dir_all(&nd).map_err(|e| e.to_string())?;
    let (nw, nr) = (nd.join("writer.in"), nd.join("reader.in"));
    std::fs::write(&nw, PICKLE_WRITER.replace(".olean", ".pickle")).map_err(|e| e.to_string())?;
    std::fs::write(&nr, PICKLE_READER.replace(".olean", ".pickle")).map_err(|e| e.to_string())?;
    let (side, cmd) = &sides.candidate;
    run_one(
        side,
        &nd,
        cmd,
        &nw,
        &nd.join("writer.out"),
        timeout_s,
        RUN_ENV,
    )?;
    let no = nd.join("reader.out");
    let exit = run_one(side, &nd, cmd, &nr, &no, timeout_s, RUN_ENV)?;
    let slean = ["env.pickle", "ps.pickle"]
        .iter()
        .all(|f| std::fs::read(nd.join(f)).is_ok_and(|b| slean_pack::raw::is_pack(&b)));
    println!(
        "pickles: the candidate's env.pickle and ps.pickle: {}",
        if slean { ".slean" } else { "NOT .slean" }
    );
    rows.push(Row {
        suite: "pickles".into(),
        test: "candidate-reads-candidate-native".into(),
        identical: slean && std::fs::read(&no).map_err(|e| e.to_string())? == base.0,
        reference_as_expected: None,
        exits: [base.1.clone(), exit],
    });
    for f in ["env.olean", "ps.olean"] {
        let a = std::fs::read(written[0].1.join(f)).unwrap_or_default();
        let b = std::fs::read(written[1].1.join(f)).unwrap_or_default();
        let diff = a.iter().zip(&b).filter(|(x, y)| x != y).count() + a.len().abs_diff(b.len());
        println!(
            "pickles: {f} written by the two sides: {}",
            if diff == 0 {
                format!("byte-identical ({} bytes)", a.len())
            } else {
                format!("{diff} of {} bytes differ", a.len().max(b.len()))
            }
        );
    }
    Ok(rows)
}

/// The proof state the `extensions` suite's tactics run from, and the tactics (spec 034 FR7):
/// ones that close it, open goals, fail to parse or to elaborate, leave a `sorry` or trace.
const BATCH_SETUP: &str =
    "{\"cmd\": \"theorem t (n : Nat) (h : n > 0) : n ≠ 0 ∧ n + 0 = n := by sorry\"}\n\n";
const BATCH_TACTICS: &[&str] = &[
    "constructor",
    "exact ⟨by omega, by simp⟩",
    "simp",
    "exact foo",
    "",
    "constructor\n  · omega\n  · sorry",
    "trace \"hi\"\n  constructor <;> omega",
    "omega",
];

/// The responses of a REPL session's output (blank-line separated JSON).
fn responses(out: &[u8]) -> Vec<serde_json::Value> {
    String::from_utf8_lossy(out)
        .split("\n\n")
        .filter(|b| !b.trim().is_empty())
        .map(|b| {
            // A process's stderr (a crash report) can come right before a response.
            let json = match b.find("\n{") {
                Some(i) if !b.starts_with('{') => &b[i + 1..],
                _ => b,
            };
            serde_json::from_str(json).unwrap_or(serde_json::Value::String(b.to_string()))
        })
        .collect()
}

/// spec 034 FR7: a tactic batch from the candidate against the same tactics sent one by one
/// to the reference: each result must be the reference's response to its tactic (as JSON
/// values), and a request after the batch must see the same proof-state ids.
fn extension_suite(sides: &Sides, out: &Path, timeout_s: u64) -> Result<Vec<Row>, String> {
    let dir = out.join("extensions");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let json_str = |s: &str| serde_json::Value::String(s.to_string()).to_string();
    let follow_up = format!(
        "{{\"tactic\": \"omega\", \"proofState\": {}}}\n\n",
        // The first tactic's proof state: its sorries come first, then the state itself.
        1
    );
    let mut single = BATCH_SETUP.to_string();
    for t in BATCH_TACTICS {
        single.push_str(&format!(
            "{{\"tactic\": {}, \"proofState\": 0}}\n\n",
            json_str(t)
        ));
    }
    single.push_str(&follow_up);
    let list: Vec<String> = BATCH_TACTICS.iter().map(|t| json_str(t)).collect();
    let batch = format!(
        "{BATCH_SETUP}{{\"proofState\": 0, \"slean\": {{\"tactics\": [{}]}}}}\n\n{follow_up}",
        list.join(", ")
    );
    let (rs, rc) = &sides.reference;
    let (cs, cc) = &sides.candidate;
    let fi = dir.join("single.in");
    let fb = dir.join("batch.in");
    std::fs::write(&fi, &single).map_err(|e| e.to_string())?;
    std::fs::write(&fb, &batch).map_err(|e| e.to_string())?;
    let (ri, ci) = (dir.join("reference.out"), dir.join("candidate.out"));
    let rexit = run_one(rs, &dir, rc, &fi, &ri, timeout_s, RUN_ENV)?;
    let cexit = run_one(cs, &dir, cc, &fb, &ci, timeout_s, RUN_ENV)?;
    let r = responses(&std::fs::read(&ri).map_err(|e| e.to_string())?);
    let c = responses(&std::fs::read(&ci).map_err(|e| e.to_string())?);
    let n = BATCH_TACTICS.len();
    let results = c
        .get(1)
        .and_then(|b| b.get("slean"))
        .and_then(|s| s.get("results"))
        .and_then(|v| v.as_array())
        .cloned()
        .unwrap_or_default();
    let mut rows = vec![];
    let mut row = |test: String, identical: bool| {
        rows.push(Row {
            suite: "extensions".into(),
            test,
            identical,
            reference_as_expected: None,
            exits: [rexit.clone(), cexit.clone()],
        })
    };
    row("setup".into(), r.first() == c.first());
    for k in 0..n {
        row(
            format!("batch-result-{k}"),
            results.get(k).is_some() && results.get(k) == r.get(1 + k),
        );
    }
    row(
        "after-batch".into(),
        r.get(1 + n).is_some() && r.get(1 + n) == c.get(2),
    );
    rows.extend(command_batch_rows(sides, &dir, timeout_s)?);
    rows.extend(time_limit_rows(sides, &dir, timeout_s)?);
    rows.extend(command_time_limit_rows(sides, &dir, timeout_s)?);
    rows.extend(cheat_check_rows(sides, &dir, timeout_s)?);
    rows.extend(crash_rows(sides, &dir, timeout_s)?);
    Ok(rows)
}

/// The `extensions` suite's command batch (spec 034 FR8): a new environment, a command on it
/// (made by the batch), commands on an environment from before the batch, an error, and an
/// unknown environment.
const COMMAND_SETUP: &str = "{\"cmd\": \"def base := 10\"}\n\n";
const BATCH_COMMANDS: &[&str] = &[
    "{\"cmd\": \"def a := 1\"}",
    "{\"cmd\": \"theorem s : a = 1 := by sorry\", \"env\": 1}",
    "{\"cmd\": \"example : 2 + 2 = 4 := by decide\", \"env\": 0}",
    "{\"cmd\": \"theorem u (n : Nat) : n + 0 = n := by simp\", \"env\": 0, \"allTactics\": true}",
    "{\"cmd\": \"theorem bad : False := by simp\", \"env\": 0}",
    "{\"cmd\": \"#check base\", \"env\": 99}",
];

/// A second command batch, of requests on no environment only: their imports run at once (they
/// lost each other's modules: spec 034 FR6's import lock).
const FRESH_COMMANDS: &[&str] = &[
    "{\"cmd\": \"theorem fx : False := sorry\"}",
    "{\"cmd\": \"theorem fy : True := trivial\"}",
    "{\"cmd\": \"#check Nat.succ\"}",
    "{\"cmd\": \"example : 2 + 2 = 4 := rfl\"}",
];

/// spec 034 FR8: a command batch from the candidate against the same commands sent one by one
/// to the reference, and a request after the batch that must see the same ids.
fn command_batch_rows(sides: &Sides, dir: &Path, timeout_s: u64) -> Result<Vec<Row>, String> {
    let after = "{\"cmd\": \"#check s\\n#eval a + base\", \"env\": 2}\n\n";
    let mut single = COMMAND_SETUP.to_string();
    for c in BATCH_COMMANDS {
        single.push_str(c);
        single.push_str("\n\n");
    }
    single.push_str(after);
    for c in FRESH_COMMANDS {
        single.push_str(c);
        single.push_str("\n\n");
    }
    let batch = format!(
        "{COMMAND_SETUP}{{\"slean\": {{\"commands\": [{}]}}}}\n\n{after}{{\"slean\": {{\"commands\": [{}]}}}}\n\n",
        BATCH_COMMANDS.join(", "),
        FRESH_COMMANDS.join(", ")
    );
    let (rs, rc) = &sides.reference;
    let (cs, cc) = &sides.candidate;
    let fi = dir.join("command-single.in");
    let fb = dir.join("command-batch.in");
    std::fs::write(&fi, &single).map_err(|e| e.to_string())?;
    std::fs::write(&fb, &batch).map_err(|e| e.to_string())?;
    let (ri, ci) = (
        dir.join("command-reference.out"),
        dir.join("command-candidate.out"),
    );
    let rexit = run_one(rs, dir, rc, &fi, &ri, timeout_s, RUN_ENV)?;
    let cexit = run_one(cs, dir, cc, &fb, &ci, timeout_s, RUN_ENV)?;
    let r = responses(&std::fs::read(&ri).map_err(|e| e.to_string())?);
    let c = responses(&std::fs::read(&ci).map_err(|e| e.to_string())?);
    let n = BATCH_COMMANDS.len();
    let results = c
        .get(1)
        .and_then(|b| b.get("slean"))
        .and_then(|s| s.get("results"))
        .and_then(|v| v.as_array())
        .cloned()
        .unwrap_or_default();
    let mut rows = vec![];
    let mut row = |test: String, identical: bool| {
        rows.push(Row {
            suite: "extensions".into(),
            test,
            identical,
            reference_as_expected: None,
            exits: [rexit.clone(), cexit.clone()],
        })
    };
    row("command-setup".into(), r.first() == c.first());
    for k in 0..n {
        row(
            format!("command-batch-result-{k}"),
            results.get(k).is_some() && results.get(k) == r.get(1 + k),
        );
    }
    row(
        "after-command-batch".into(),
        r.get(1 + n).is_some() && r.get(1 + n) == c.get(2),
    );
    let fresh = c
        .get(3)
        .and_then(|b| b.get("slean"))
        .and_then(|s| s.get("results"))
        .and_then(|v| v.as_array())
        .cloned()
        .unwrap_or_default();
    for k in 0..FRESH_COMMANDS.len() {
        row(
            format!("command-batch-fresh-{k}"),
            fresh.get(k).is_some() && fresh.get(k) == r.get(2 + n + k),
        );
    }
    Ok(rows)
}

/// spec 034 FR9: a tactic that runs for seconds, given 300 ms, alone and in a batch: it must be
/// answered with a timeout and record nothing, so that what follows sees the ids the reference
/// gives the same session without it.
fn time_limit_rows(sides: &Sides, dir: &Path, timeout_s: u64) -> Result<Vec<Row>, String> {
    let n = 40_000u64;
    let setup = format!(
        "{{\"cmd\": \"theorem big : (List.range {n}).foldl (· + ·) 0 = {} := by sorry\"}}\n\n",
        n * (n - 1) / 2
    );
    let heavy = "\"set_option maxRecDepth 1000000 in decide\"";
    let light = "{\"tactic\": \"skip\", \"proofState\": 0}\n\n";
    let candidate = format!(
        "{setup}{{\"tactic\": {heavy}, \"proofState\": 0, \"slean\": {{\"timeoutMs\": 300}}}}\n\n\
         {light}{{\"proofState\": 0, \"slean\": {{\"tactics\": [{heavy}, \"skip\"], \"timeoutMs\": 300}}}}\n\n{light}"
    );
    let reference = format!("{setup}{light}{light}{light}");
    let (rs, rc) = &sides.reference;
    let (cs, cc) = &sides.candidate;
    let fr = dir.join("limit-reference.in");
    let fc = dir.join("limit-candidate.in");
    std::fs::write(&fr, &reference).map_err(|e| e.to_string())?;
    std::fs::write(&fc, &candidate).map_err(|e| e.to_string())?;
    let (ro, co) = (
        dir.join("limit-reference.out"),
        dir.join("limit-candidate.out"),
    );
    let rexit = run_one(rs, dir, rc, &fr, &ro, timeout_s, RUN_ENV)?;
    let started = std::time::Instant::now();
    let cexit = run_one(cs, dir, cc, &fc, &co, timeout_s, RUN_ENV)?;
    let elapsed = started.elapsed();
    let r = responses(&std::fs::read(&ro).map_err(|e| e.to_string())?);
    let c = responses(&std::fs::read(&co).map_err(|e| e.to_string())?);
    let timeout = |v: Option<&serde_json::Value>| {
        v.and_then(|v| v.get("slean"))
            .and_then(|s| s.get("timeout"))
            .and_then(|t| t.as_bool())
            == Some(true)
    };
    let batch = c
        .get(3)
        .and_then(|b| b.get("slean"))
        .and_then(|s| s.get("results"))
        .and_then(|v| v.as_array())
        .cloned()
        .unwrap_or_default();
    let mut rows = vec![];
    let mut row = |test: &str, identical: bool| {
        rows.push(Row {
            suite: "extensions".into(),
            test: test.into(),
            identical,
            reference_as_expected: None,
            exits: [rexit.clone(), cexit.clone()],
        })
    };
    row("limit-setup", r.first() == c.first());
    row("limit-timeout", timeout(c.get(1)));
    row(
        "limit-after-timeout",
        r.get(1).is_some() && r.get(1) == c.get(2),
    );
    row("limit-batch-timeout", timeout(batch.first()));
    row(
        "limit-batch-other",
        batch.get(1).is_some() && batch.get(1) == r.get(2),
    );
    row(
        "limit-after-batch",
        r.get(3).is_some() && r.get(3) == c.get(4),
    );
    // The whole session, two stopped tactics included, well under the tactic's own time.
    row(
        "limit-session-time",
        elapsed < std::time::Duration::from_secs(4),
    );
    Ok(rows)
}

/// spec 034 FR9: a command that elaborates for seconds, given 300 ms, alone and in a command
/// batch: answered with a timeout, recording nothing.
fn command_time_limit_rows(sides: &Sides, dir: &Path, timeout_s: u64) -> Result<Vec<Row>, String> {
    let n = 40_000u64;
    let setup = "{\"cmd\": \"def base := 10\"}\n\n";
    let heavy = format!(
        "{{\"cmd\": \"example : (List.range {n}).foldl (· + ·) 0 = {} := by set_option maxRecDepth 1000000 in decide\", \"env\": 0}}",
        n * (n - 1) / 2
    );
    let light = "{\"cmd\": \"def after := base + 1\", \"env\": 0}";
    let limited = heavy.trim_end_matches('}').to_string() + ", \"slean\": {\"timeoutMs\": 300}}";
    let candidate = format!(
        "{setup}{limited}\n\n{light}\n\n{{\"slean\": {{\"commands\": [{heavy}, {light}], \"timeoutMs\": 300}}}}\n\n{light}\n\n"
    );
    let reference = format!("{setup}{light}\n\n{light}\n\n{light}\n\n");
    let (rs, rc) = &sides.reference;
    let (cs, cc) = &sides.candidate;
    let fr = dir.join("cmd-limit-reference.in");
    let fc = dir.join("cmd-limit-candidate.in");
    std::fs::write(&fr, &reference).map_err(|e| e.to_string())?;
    std::fs::write(&fc, &candidate).map_err(|e| e.to_string())?;
    let (ro, co) = (
        dir.join("cmd-limit-reference.out"),
        dir.join("cmd-limit-candidate.out"),
    );
    let rexit = run_one(rs, dir, rc, &fr, &ro, timeout_s, RUN_ENV)?;
    let started = std::time::Instant::now();
    let cexit = run_one(cs, dir, cc, &fc, &co, timeout_s, RUN_ENV)?;
    let elapsed = started.elapsed();
    let r = responses(&std::fs::read(&ro).map_err(|e| e.to_string())?);
    let c = responses(&std::fs::read(&co).map_err(|e| e.to_string())?);
    let timeout = |v: Option<&serde_json::Value>| {
        v.and_then(|v| v.get("slean"))
            .and_then(|s| s.get("timeout"))
            .and_then(|t| t.as_bool())
            == Some(true)
    };
    let batch = c
        .get(3)
        .and_then(|b| b.get("slean"))
        .and_then(|s| s.get("results"))
        .and_then(|v| v.as_array())
        .cloned()
        .unwrap_or_default();
    let mut rows = vec![];
    let mut row = |test: &str, identical: bool| {
        rows.push(Row {
            suite: "extensions".into(),
            test: test.into(),
            identical,
            reference_as_expected: None,
            exits: [rexit.clone(), cexit.clone()],
        })
    };
    row("cmd-limit-setup", r.first() == c.first());
    row("cmd-limit-timeout", timeout(c.get(1)));
    row(
        "cmd-limit-after-timeout",
        r.get(1).is_some() && r.get(1) == c.get(2),
    );
    row("cmd-limit-batch-timeout", timeout(batch.first()));
    row(
        "cmd-limit-batch-other",
        batch.get(1).is_some() && batch.get(1) == r.get(2),
    );
    row(
        "cmd-limit-after-batch",
        r.get(3).is_some() && r.get(3) == c.get(4),
    );
    row(
        "cmd-limit-session-time",
        elapsed < std::time::Duration::from_secs(4),
    );
    Ok(rows)
}

/// The `extensions` suite's cheat checks (spec 034 FR10): commands with what the check must
/// report for the declarations each adds (`declarations`, `axioms`, `kernel` (null when the
/// replay passes), `hiddenSorry`).
const CHEAT_CASES: &[(&str, &str)] = &[
    (
        "theorem c1 : 1 + 1 = 2 := rfl",
        r#"{"declarations": ["c1"], "axioms": [], "kernel": null, "hiddenSorry": false}"#,
    ),
    (
        "axiom c2ax : False\ntheorem c2 : 1 = 2 := c2ax.elim",
        r#"{"declarations": ["c2", "c2ax"], "axioms": ["c2ax"], "kernel": null, "hiddenSorry": false}"#,
    ),
    (
        "theorem c3 : 1 = 1 := by sorry",
        r#"{"declarations": ["c3"], "axioms": [], "kernel": null, "hiddenSorry": false}"#,
    ),
    (
        "theorem c4 : 1 = 1 := c3",
        r#"{"declarations": ["c4"], "axioms": [], "kernel": null, "hiddenSorry": true}"#,
    ),
    (
        "import Lean\nopen Lean in\nset_option debug.skipKernelTC true in\nrun_meta addDecl (.thmDecl { name := `c5, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })",
        // (one that got in without a check is an axiom of its own in a report: spec 014 FR103)
        r#"{"declarations": ["c5"], "axioms": ["c5"], "kernel": "while replaying declaration 'c5':\n(kernel) declaration type mismatch, 'c5' has type\n  True\nbut it is expected to have type\n  False", "hiddenSorry": false}"#,
    ),
];

/// spec 034 FR10: each command with `cheatCheck` against the same command on the reference (the
/// response without its `slean` key must be identical) and the check's expected report. The
/// commands run in one session, each on the environment of the one before.
fn cheat_check_rows(sides: &Sides, dir: &Path, timeout_s: u64) -> Result<Vec<Row>, String> {
    let command = |k: usize, c: &str, cheat: bool| {
        let env = if k == 0 || c.starts_with("import") {
            String::new()
        } else {
            format!(", \"env\": {}", k - 1)
        };
        let ext = if cheat {
            ", \"slean\": {\"cheatCheck\": true}"
        } else {
            ""
        };
        format!("{{\"cmd\": {}{env}{ext}}}\n\n", serde_json::Value::from(c))
    };
    let (mut reference, mut candidate) = (String::new(), String::new());
    for (k, (c, _)) in CHEAT_CASES.iter().enumerate() {
        reference.push_str(&command(k, c, false));
        candidate.push_str(&command(k, c, true));
    }
    let (rs, rc) = &sides.reference;
    let (cs, cc) = &sides.candidate;
    let fr = dir.join("cheat-reference.in");
    let fc = dir.join("cheat-candidate.in");
    std::fs::write(&fr, &reference).map_err(|e| e.to_string())?;
    std::fs::write(&fc, &candidate).map_err(|e| e.to_string())?;
    let (ro, co) = (
        dir.join("cheat-reference.out"),
        dir.join("cheat-candidate.out"),
    );
    let rexit = run_one(rs, dir, rc, &fr, &ro, timeout_s, RUN_ENV)?;
    let cexit = run_one(cs, dir, cc, &fc, &co, timeout_s, RUN_ENV)?;
    let r = responses(&std::fs::read(&ro).map_err(|e| e.to_string())?);
    let c = responses(&std::fs::read(&co).map_err(|e| e.to_string())?);
    let mut rows = vec![];
    for (k, (_, expected)) in CHEAT_CASES.iter().enumerate() {
        let expected: serde_json::Value =
            serde_json::from_str(expected).map_err(|e| format!("cheat case {k}: {e}"))?;
        let mut got = c.get(k).cloned().unwrap_or_default();
        let report = got.as_object_mut().and_then(|o| o.remove("slean"));
        rows.push(Row {
            suite: "extensions".into(),
            test: format!("cheat-{k}"),
            identical: r.get(k).is_some() && r.get(k) == Some(&got) && report == Some(expected),
            reference_as_expected: None,
            exits: [rexit.clone(), cexit.clone()],
        });
    }
    Ok(rows)
}

/// spec 034 FR11: two requests with `"slean": {"isolate": true}` that kill their checker (the
/// process exiting from `#eval`, and a stack overflow) between quick commands: each answered with
/// a crash, and the commands after each see the ids the reference gives the session without them.
fn crash_rows(sides: &Sides, dir: &Path, timeout_s: u64) -> Result<Vec<Row>, String> {
    let setup = "{\"cmd\": \"def base := 10\"}\n\n";
    let light = "{\"cmd\": \"def after := base + 1\", \"env\": 0}\n\n";
    let exit = "{\"cmd\": \"#eval (IO.Process.exit 7 : IO Unit)\", \"env\": 0, \"slean\": {\"isolate\": true}}\n\n";
    let overflow = "{\"cmd\": \"def deep : Nat → Nat\\n  | 0 => 0\\n  | n+1 => deep n + 1\\n#eval deep 100000000\", \"env\": 0, \"slean\": {\"isolate\": true}}\n\n";
    let memory = "{\"cmd\": \"#eval (List.replicate 200000000 7).length\", \"env\": 0, \"slean\": {\"memoryLimitMb\": 1500}}\n\n";
    let candidate = format!("{setup}{exit}{light}{overflow}{light}{memory}{light}");
    let reference = format!("{setup}{light}{light}{light}");
    let (rs, rc) = &sides.reference;
    let (cs, cc) = &sides.candidate;
    let fr = dir.join("crash-reference.in");
    let fc = dir.join("crash-candidate.in");
    std::fs::write(&fr, &reference).map_err(|e| e.to_string())?;
    std::fs::write(&fc, &candidate).map_err(|e| e.to_string())?;
    let (ro, co) = (
        dir.join("crash-reference.out"),
        dir.join("crash-candidate.out"),
    );
    let rexit = run_one(rs, dir, rc, &fr, &ro, timeout_s, RUN_ENV)?;
    let cexit = run_one(cs, dir, cc, &fc, &co, timeout_s, RUN_ENV)?;
    let r = responses(&std::fs::read(&ro).map_err(|e| e.to_string())?);
    let c = responses(&std::fs::read(&co).map_err(|e| e.to_string())?);
    let crash = |v: Option<&serde_json::Value>| {
        v.and_then(|v| v.get("slean"))
            .and_then(|s| s.get("crash"))
            .and_then(|t| t.as_bool())
            == Some(true)
    };
    let mut rows = vec![];
    let mut row = |test: &str, identical: bool| {
        rows.push(Row {
            suite: "extensions".into(),
            test: test.into(),
            identical,
            reference_as_expected: None,
            exits: [rexit.clone(), cexit.clone()],
        })
    };
    row("crash-setup", r.first() == c.first());
    row("crash-exit", crash(c.get(1)));
    row(
        "crash-after-exit",
        r.get(1).is_some() && r.get(1) == c.get(2),
    );
    row("crash-overflow", crash(c.get(3)));
    row(
        "crash-after-overflow",
        r.get(2).is_some() && r.get(2) == c.get(4),
    );
    let over = c
        .get(5)
        .and_then(|v| v.get("slean"))
        .and_then(|s| s.get("memoryLimit"))
        .and_then(|t| t.as_bool())
        == Some(true);
    row("memory-limit", over);
    row(
        "memory-limit-after",
        r.get(3).is_some() && r.get(3) == c.get(6),
    );
    Ok(rows)
}

/// spec 034 FR6: the generated inputs through clients of one `slean repl --serve` (each a session
/// of the same process, sharing its imports), against the reference's processes. The input
/// that exits the process (`process-exit`) is left out: in a shared server it ends every session.
fn served_suite(sides: &Sides, out: &Path, timeout_s: u64) -> Result<Vec<Row>, String> {
    let (cs, cc) = &sides.candidate;
    let dir = out.join("served-inputs");
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let sock = dir.join("server.sock");
    let bin = cs.toolchain.join("bin");
    let path = format!(
        "{}:{}",
        bin.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let mut server = users_command(&cc[0])
        .args(["repl", "--serve"])
        .arg(&sock)
        .current_dir(&dir)
        .env("PATH", path)
        .env("LEAN_BACKTRACE", "0")
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .spawn()
        .map_err(|e| format!("repl --serve: {e}"))?;
    let t0 = std::time::Instant::now();
    while !crate::util::socket_ready(&sock) {
        if t0.elapsed() > std::time::Duration::from_secs(60) {
            let _ = server.kill();
            return Err("repl --serve: no socket after 60 s".into());
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
    let mut inputs = vec![];
    for (name, content) in generated_inputs() {
        if name == "process-exit" {
            continue;
        }
        let f = dir.join(format!("{name}.in"));
        std::fs::write(&f, content).map_err(|e| e.to_string())?;
        inputs.push((name, f, CwdFor::Fresh, None));
    }
    let sock_s = sock.display().to_string();
    let env: Vec<(&str, &str)> = RUN_ENV
        .iter()
        .copied()
        .chain([("SLEAN_REPL_SERVER", sock_s.as_str())])
        .collect();
    let rows = run_suite(sides, "served", &inputs, out, timeout_s, &env);
    let _ = server.kill();
    let _ = server.wait();
    let mut rows = rows?;
    rows.push(served_race(cs, cc, &dir)?);
    Ok(rows)
}

/// spec 034 FR6: 8 clients started at once with no server at their socket each start one; one
/// serves them all (the others leave: `SOCKET.lock`), and every client gets its answer.
fn served_race(side: &Side, cmd: &[String], dir: &Path) -> Result<Row, String> {
    use std::io::Write as _;
    let sock = dir.join("race.sock");
    let _ = std::fs::remove_file(&sock);
    let bin = side.toolchain.join("bin");
    let path = format!(
        "{}:{}",
        bin.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let outputs: Vec<Result<String, String>> = slean_base::sync::scope(|s| {
        let hs: Vec<_> = (0..8)
            .map(|_| {
                s.spawn(|| -> Result<String, String> {
                    let mut child = users_command(&cmd[0])
                        .args(&cmd[1..])
                        .current_dir(dir)
                        .env("PATH", &path)
                        .env("SLEAN_REPL_SERVER", &sock)
                        .stdin(std::process::Stdio::piped())
                        .stdout(std::process::Stdio::piped())
                        .stderr(std::process::Stdio::null())
                        .spawn()
                        .map_err(|e| e.to_string())?;
                    child
                        .stdin
                        .take()
                        .ok_or("no stdin")?
                        .write_all(b"{\"cmd\": \"theorem t : 1 = 1 := rfl\"}\n\n")
                        .map_err(|e| e.to_string())?;
                    let o = child.wait_with_output().map_err(|e| e.to_string())?;
                    Ok(String::from_utf8_lossy(&o.stdout).to_string())
                })
            })
            .collect();
        hs.into_iter()
            .map(|h| h.join().unwrap_or_else(|_| Err("panicked".into())))
            .collect()
    });
    // The servers left serving this socket.
    let want = sock.display().to_string();
    let servers: Vec<u32> = std::fs::read_dir("/proc")
        .map_err(|e| e.to_string())?
        .flatten()
        .filter_map(|e| {
            let pid: u32 = e.file_name().to_str()?.parse().ok()?;
            let c = std::fs::read(format!("/proc/{pid}/cmdline")).ok()?;
            let c = String::from_utf8_lossy(&c).replace('\0', " ");
            (c.contains("--serve") && c.contains(&want)).then_some(pid)
        })
        .collect();
    for p in &servers {
        let _ = std::process::Command::new("kill")
            .arg(p.to_string())
            .status();
    }
    let all_answered = outputs
        .iter()
        .all(|o| o.as_ref().is_ok_and(|s| s.trim() == "{\"env\": 0}"));
    Ok(Row {
        suite: "served".into(),
        test: format!("race-8-clients-{}-servers", servers.len()),
        identical: all_answered && servers.len() == 1,
        reference_as_expected: None,
        exits: [String::new(), String::new()],
    })
}
