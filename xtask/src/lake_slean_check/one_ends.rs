//! Step 105 (spec 044 FR10): modules whose `lean` ends in the middle (a stack that overflows, a call of a
//! function nobody defined, a size no machine has), beside healthy ones, as in stock Lean's build: each
//! fails alone, with its exit code, and the others get the file one of them had locked. And a module that
//! breaks Lake's process while a target's command runs (FR47): the command runs once.

use std::path::Path;
use std::process::Command;

const MODULES: &[(&str, &str)] = &[
    (
        "Deep",
        "partial def deep (n : Nat) : Nat := 1 + deep (n + 1)\n#eval deep 0\n",
    ),
    (
        "Size",
        "@[noinline] def size (n : Nat) : Nat := (ByteArray.emptyWithCapacity (1 <<< n)).size\n#eval size 60\n",
    ),
    (
        "Extern",
        "@[extern \"no_such_function\"] def f0 (a b : @& Nat) : Nat := a * b\ndef once (n : Nat) : Nat := f0 n 10\ndef often (n : Nat) : Nat := Id.run do\n  let mut s := 0\n  for i in [0:n] do s := s + i % 7\n  return s + f0 n 10\n",
    ),
    (
        "Elab",
        "import Lean\nimport X.Extern\nopen Lean Elab Term\nelab \"once_value\" : term => return mkNatLit (once 2)\nelab \"often_value\" : term => return mkNatLit (often 300000)\n",
    ),
    // one ends with a file locked, which the other waits for
    (
        "Locks",
        "partial def deep (n : Nat) : Nat := deep (n + 1) + 1\n#eval show IO Unit from do\n  let h ← IO.FS.Handle.mk \"the.lock\" .write\n  h.lock\n  try IO.println s!\"{deep (← IO.monoMsNow)}\"\n  finally h.unlock\n",
    ),
    (
        "Waits",
        "#eval show IO Unit from do\n  IO.sleep 1500\n  let h ← IO.FS.Handle.mk \"the.lock\" .write\n  h.lock\n",
    ),
    // a file an import's initializer opens, for each of the modules that share the import
    (
        "Log",
        "initialize log : IO.FS.Handle ← IO.FS.Handle.mk \"shared.log\" .append\n",
    ),
    // called by the interpreter, then by a loop that is compiled while it runs
    ("Once", "import X.Elab\ndef w : Nat := once_value\n"),
    ("Often", "import X.Elab\ndef w : Nat := often_value\n"),
];

/// A module that raises a segmentation fault after 1.5 seconds.
const CRASHES: &str = "unsafe def boom (n : Nat) : IO Unit := do\n  IO.sleep 1500\n  let p : Nat × Nat := unsafeCast n\n  IO.println s!\"{p.1}\"\n#eval boom 0x200000000000\n";

/// What `lake build` gives: its exit code, each module that failed with the code its `lean` ended with, and
/// what the modules wrote to one file.
fn build(dir: &Path, lake: &Path, env: &[(&str, &str)]) -> Result<String, String> {
    super::write(
        &dir.join("lakefile.toml"),
        "name = \"x\"\ndefaultTargets = [\"X\"]\n\n[[lean_lib]]\nname = \"X\"\nglobs = [\"X.+\"]\n",
    )?;
    for (name, text) in MODULES {
        super::write(&dir.join(format!("X/{name}.lean")), text)?;
    }
    for i in 0..8 {
        let text = format!(
            "import Lean\nimport X.Log\ntheorem h : {i} = {i} := rfl\n#eval IO.sleep {}\n#eval log.putStrLn \"{i}\"\n",
            100 * i
        );
        super::write(&dir.join(format!("X/Healthy{i}.lean")), &text)?;
    }
    let out = Command::new(lake)
        .arg("build")
        .current_dir(dir)
        .env("SLEAN_CDN", "0")
        .envs(env.iter().copied())
        .output()
        .map_err(|e| format!("{}: {e}", lake.display()))?;
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    let mut ends = Vec::new();
    let mut module = "";
    for l in text.lines() {
        // `✖ [3/20] Building X.Deep (2s)`
        if let Some((_, building)) = l.split_once("] Building ") {
            module = building.split(' ').next().unwrap_or_default();
        } else if let Some(code) = l.strip_prefix("error: Lean exited with code ") {
            ends.push(format!("{module} with {code}"));
        }
    }
    ends.sort_unstable();
    let log = std::fs::read_to_string(dir.join("shared.log")).unwrap_or_default();
    let mut log: Vec<&str> = log.lines().collect();
    log.sort_unstable();
    Ok(format!(
        "exit {:?}; failed: {}; logged {}",
        out.status.code(),
        ends.join(", "),
        log.join(" ")
    ))
}

/// What is wrong with a build of a workspace where a module segfaults after the code of a target wrote a file
/// itself (it isn't started over: the file has one line for each build), or while one only reads (it
/// is, and builds the healthy module).
fn target_code_wrong(
    dir: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let mut wrong = Vec::new();
    for (name, code, starts_over) in [
        (
            "writes",
            "let h ← IO.FS.Handle.mk \"log\" .append\n    h.putStrLn \"start\"\n    h.flush\n    IO.sleep 5000",
            false,
        ),
        (
            "reads",
            "discard <| IO.FS.readFile \"lakefile.lean\"\n    IO.sleep 5000",
            true,
        ),
        (
            "is-done",
            "discard <| buildFileUnlessUpToDate' \"made\" do\n      let h ← IO.FS.Handle.mk \"made\" .append\n      h.putStrLn \"start\"\n    IO.sleep 5000",
            true,
        ),
    ] {
        let dir = dir.join(name);
        let text = format!(
            "import Lake\nopen Lake DSL\npackage tgt\ntarget slow : Unit := do\n  Job.async do\n    {code}\n@[default_target] lean_lib Crash\n@[default_target] lean_lib Fine\n@[default_target] target all : Unit := do slow.fetch\n"
        );
        super::write(&dir.join("lakefile.lean"), &text)?;
        super::write(&dir.join("Crash.lean"), CRASHES)?;
        super::write(&dir.join("Fine.lean"), "import Lean\n#eval IO.sleep 6000\n")?;
        let out = Command::new(lake)
            .arg("build")
            .current_dir(&dir)
            .env("SLEAN_CDN", "0")
            .envs([sysroot])
            .output()
            .map_err(|e| format!("{}: {e}", lake.display()))?;
        let text = String::from_utf8_lossy(&out.stdout).into_owned()
            + &String::from_utf8_lossy(&out.stderr);
        let log = |f: &str| std::fs::read_to_string(dir.join(f)).unwrap_or_default();
        let lines = log("log") + &log("made");
        if lines != if name == "reads" { "" } else { "start\n" } {
            wrong.push(format!("{name}: the target's code wrote {lines:?}: {text}"));
        }
        if text.contains("Built Fine") != starts_over || out.status.code() != Some(1) {
            wrong.push(format!("{name}: {}: {text}", out.status));
        }
        if text.contains("Crash.lean: a module's run ended this build's process") == starts_over {
            wrong.push(format!("{name}: why the build ended: {text}"));
        }
    }
    Ok(wrong)
}

/// What is wrong with two builds of a workspace where a module segfaults while a target's command runs: each
/// build runs the command once, from its start to its end, and builds the healthy module; the
/// first says why the target isn't done.
fn target_wrong(dir: &Path, lake: &Path, sysroot: (&str, &str)) -> Result<Vec<String>, String> {
    super::write(
        &dir.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\npackage tgt\ntarget slow : Unit := do\n  Job.async do\n    proc { cmd := \"sh\", args := #[\"-c\", \"echo start >> log; sleep 5; echo end >> log\"] }\n@[default_target] lean_lib Crash\n@[default_target] lean_lib Fine\n@[default_target] target all : Unit := do slow.fetch\n",
    )?;
    super::write(&dir.join("Crash.lean"), CRASHES)?;
    super::write(&dir.join("Fine.lean"), "theorem fine : 1 + 1 = 2 := rfl\n")?;
    let mut wrong = Vec::new();
    for round in 1..=2 {
        let out = Command::new(lake)
            .arg("build")
            .current_dir(dir)
            .env("SLEAN_CDN", "0")
            .envs([sysroot])
            .output()
            .map_err(|e| format!("{}: {e}", lake.display()))?;
        let text = String::from_utf8_lossy(&out.stdout).into_owned();
        let log = std::fs::read_to_string(dir.join("log")).unwrap_or_default();
        if log != "start\nend\n".repeat(round) {
            wrong.push(format!(
                "build {round}: the command's log is {log:?}: {text}"
            ));
        }
        if !text.contains("Built Fine") && round == 1 {
            wrong.push(format!("the healthy module isn't built: {text}"));
        }
        if out.status.code() != Some(1) || !text.contains("error: Lean exited with code 139") {
            wrong.push(format!("build {round}: {}: {text}", out.status));
        }
        if round == 1 && !text.contains("it is not started again in this build") {
            wrong.push(format!("nothing says why the target isn't done: {text}"));
        }
    }
    Ok(wrong)
}

/// What differs from stock Lean's Lake, whose modules have a process each.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let right = build(&scratch.join("stock"), &super::reference_lake()?, &[])?;
    let mut wrong = target_wrong(&scratch.join("target"), lake, sysroot)?;
    let code = target_code_wrong(&scratch.join("target-code"), lake, sysroot)?;
    wrong.extend(code);
    for (name, threads) in [("slean", None), ("one-thread", Some("1"))] {
        let mut env = vec![sysroot];
        env.extend(threads.map(|n| ("LEAN_NUM_THREADS", n)));
        let own = build(&scratch.join(name), lake, &env)?;
        if own != right {
            wrong.push(format!("{name}: {own}; stock Lean: {right}"));
        }
    }
    Ok(wrong)
}
