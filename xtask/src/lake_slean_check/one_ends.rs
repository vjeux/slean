//! Step 105 (spec 044 FR10): modules whose `lean` ends in the middle (a stack that overflows, a call of a
//! function nobody defined, a size no machine has), beside healthy ones, as in stock Lean's build: each
//! fails alone, with its exit code, and the others get the file one of them had locked. And a module that
//! breaks Lake's process (FR40): the build ends, names it, and the next one goes on from there.

use std::collections::BTreeSet;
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
    // an import that ends each of the modules that share it: one of them makes it, and the others, which wait
    // for that one, are told that it never will
    (
        "Starts",
        "partial def deep (n : Nat) : Nat := deep (n + 1) + 1\ninitialize depth : Nat ← do\n  let n := deep 0\n  return n\n",
    ),
    (
        "Shares0",
        "import Lean\nimport X.Starts\ntheorem h : 1 = 1 := rfl\n",
    ),
    (
        "Shares1",
        "import Lean\nimport X.Starts\ntheorem h : 2 = 2 := rfl\n",
    ),
    (
        "Shares2",
        "import Lean\nimport X.Starts\ntheorem h : 3 = 3 := rfl\n",
    ),
    // called by the interpreter, then by a loop that is compiled while it runs
    ("Once", "import X.Elab\ndef w : Nat := once_value\n"),
    ("Often", "import X.Elab\ndef w : Nat := often_value\n"),
];

/// A module that raises a segmentation fault once the module and the command beside it are at work: it takes an axiom's
/// word for an index. (With `unsafe` code in its text it'd have a process of its own, spec 044 FR50.)
const CRASHES: &str = "axiom no (p : Prop) : p\ndef boom (n : Nat) : IO Unit := do\n  for _ in [0:6000] do\n    if (← System.FilePath.pathExists \"slow.log\") && (← System.FilePath.pathExists \"command.log\") then break\n    IO.sleep 50\n  IO.println s!\"{#[1, 2][n]'(no _)}\"\n#eval boom 0x200000000000\n";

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

/// The files under `dir`'s `.lake/build`, by name.
fn built(dir: &Path) -> BTreeSet<String> {
    fn walk(top: &Path, dir: &Path, out: &mut BTreeSet<String>) {
        for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
            let p = e.path();
            if p.is_dir() {
                walk(top, &p, out);
            } else {
                out.insert(p.strip_prefix(top).unwrap_or(&p).display().to_string());
            }
        }
    }
    let mut out = BTreeSet::new();
    let top = dir.join(".lake/build");
    walk(&top, &top, &mut out);
    out
}

/// What is wrong with a build that a module ends with a segmentation fault, and with the next one: the first
/// ends with status 1 and names the module, no file says that it or the one running beside it is
/// done, a target's command ends with it, and a program that a target started and left goes on;
/// the next one, the module repaired, leaves what a build from nothing does.
fn crash_wrong(dir: &Path, lake: &Path, sysroot: (&str, &str)) -> Result<Vec<String>, String> {
    // What a target or a module does until the test says so (five minutes at most): a build that ends on a
    // busy machine ends no later than what ran beside it.
    const UNTIL_TOLD: &str =
        "i=0; while [ ! -e told ] && [ $i -lt 3000 ]; do sleep 0.1; i=$((i+1)); done";
    super::write(
        &dir.join("lakefile.lean"),
        &format!(
            "import Lake\nopen Lake DSL\npackage crash\ntarget server : Unit := do\n  Job.async do\n    let _ ← IO.Process.spawn {{ cmd := \"sh\", args := #[\"-c\", \"{UNTIL_TOLD}; echo alive >> alive\"], stdin := .null, stdout := .null, stderr := .null }}\ntarget command : Unit := do\n  Job.async do\n    proc {{ cmd := \"sh\", args := #[\"-c\", \"echo start >> command.log; {UNTIL_TOLD}; echo end >> command.log\"] }}\n@[default_target] lean_lib Crash\n@[default_target] lean_lib Fine\n@[default_target] lean_lib Slow\n@[default_target] target all : Unit := do return (← server.fetch).mix (← command.fetch)\n"
        ),
    )?;
    super::write(&dir.join("Crash.lean"), CRASHES)?;
    super::write(&dir.join("Fine.lean"), "theorem fine : 1 + 1 = 2 := rfl\n")?;
    super::write(
        &dir.join("Slow.lean"),
        "import Fine\ntheorem slow : 1 + 1 = 2 := fine\n#eval show IO Unit from do\n  let h ← IO.FS.Handle.mk \"slow.log\" .append\n  h.putStrLn \"ran\"\n  h.flush\n  for _ in [0:3000] do\n    if ← System.FilePath.pathExists \"told\" then break\n    IO.sleep 100\n",
    )?;
    let run = || {
        let out = Command::new(lake)
            .arg("build")
            .current_dir(dir)
            .env("SLEAN_CDN", "0")
            .envs([sysroot])
            .output()
            .map_err(|e| format!("{}: {e}", lake.display()))?;
        let text = String::from_utf8_lossy(&out.stdout).into_owned()
            + &String::from_utf8_lossy(&out.stderr);
        Ok::<_, String>((out.status.code(), text))
    };
    let mut wrong = Vec::new();
    let (code, text) = run()?;
    let named = text
        .lines()
        .any(|l| l.contains("Crash.lean: a module's run ended this build (signal 11)"));
    if code != Some(1) || !named {
        wrong.push(format!("the first build: exit {code:?}: {text}"));
    }
    super::write(&dir.join("told"), "")?;
    let alive = (0..600).any(|_| {
        std::thread::sleep(std::time::Duration::from_millis(100));
        dir.join("alive").exists()
    });
    if !alive {
        wrong.push("the program a target started was killed".into());
    }
    // (now, as one that had outlived the build would write its files only when told)
    for name in built(dir) {
        if ["Crash", "Slow"].iter().any(|m| name.contains(m))
            && [".trace", ".olean", ".slean", ".ilean"]
                .iter()
                .any(|e| name.ends_with(e))
        {
            wrong.push(format!("after the first build there is {name}"));
        }
    }
    super::write(
        &dir.join("Crash.lean"),
        "theorem crash : 1 + 1 = 2 := rfl\n",
    )?;
    // (their packs hold the times of Lake's records too)
    let modules = ["Crash", "Fine", "Slow"].map(String::from);
    let left = || Ok::<_, String>((built(dir), crate::session_stress::outputs(dir, &modules)?));
    let (code, text) = run()?;
    let next = left()?;
    if code != Some(0) {
        wrong.push(format!("the next build: exit {code:?}: {text}"));
    }
    let _ = std::fs::remove_dir_all(dir.join(".lake"));
    let (code, text) = run()?;
    let fresh = left()?;
    if code != Some(0) || next != fresh {
        let files = (next.0, fresh.0);
        wrong.push(format!(
            "a fresh build: exit {code:?}: {text}; it left other modules than the one before, in {files:?}"
        ));
    }
    let command = std::fs::read_to_string(dir.join("command.log")).unwrap_or_default();
    if command != "start\nstart\nend\nstart\nend\n" {
        wrong.push(format!("the target's command in three builds: {command:?}"));
    }
    // (once for each build: the one that ended had it going on)
    let ran = std::fs::read_to_string(dir.join("slow.log")).unwrap_or_default();
    if ran != "ran\n".repeat(3) {
        wrong.push(format!("the module beside it ran {ran:?} in three builds"));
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
    let mut wrong = crash_wrong(&scratch.join("crash"), lake, sysroot)?;
    for (name, threads) in [("slean", None), ("one-thread", Some("1"))] {
        let mut env = vec![sysroot];
        env.extend(threads.map(|n| ("LEAN_NUM_THREADS", n)));
        let start = std::time::Instant::now();
        let own = build(&scratch.join(name), lake, &env)?;
        if own != right {
            wrong.push(format!("{name}: {own}; stock Lean: {right}"));
        }
        // (a session waits 5 minutes for another one's import)
        let took = start.elapsed();
        if took.as_secs() >= 300 {
            wrong.push(format!("{name}: the build took {took:.0?}"));
        }
    }
    Ok(wrong)
}
