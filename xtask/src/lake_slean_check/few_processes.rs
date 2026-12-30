//! Step 165 (spec 031 FR144): a build where the system allows its user few threads and processes. 60 modules run 64 at once, whose threads alone are more
//! than that. The system refuses the build's process one, so it goes on in a new process, and there the modules' own `lean`s are refused theirs.

use super::left_tasks::run;
use super::write;
use std::fmt::Write as _;
use std::path::Path;
use std::time::Duration;

const MODULES: usize = 60;
/// How many modules are built at once, whatever the machine has.
const AT_ONCE: (&str, &str) = ("LEAN_NUM_THREADS", "64");
/// How many threads and processes the user may have, in a user namespace of its own: the machine's others don't count there.
const ALLOWED: &str = "--nproc=100:100";
/// What the build says of a module that's refused one.
const SAYS_SO: (&str, &str) = ("SLEAN_LOG", "lake-worker");
const REFUSED: &str = "the system refuses a module a thread or a process";
/// A program that has more threads at once than that, each of which waits until all are there.
const WANTS_MORE: &str = "import Lean
#eval show IO Unit from do
  let there ← IO.mkRef 0
  let all ← (List.range 200).mapM fun _ => IO.asTask (prio := .dedicated) do
    there.modify (· + 1)
    for _ in [0:3000] do
      if (← there.get) ≥ 200 then return
      IO.sleep 10
    throw (IO.userError \"they aren't all there\")
  for t in all do IO.ofExcept (← IO.wait t)
";

/// What's wrong with the build in `ws` by `lake`.
pub(super) fn wrong(ws: &Path, lake: &Path, sysroot: (&str, &str)) -> Result<Vec<String>, String> {
    write(
        &ws.join("lakefile.toml"),
        "name = \"few\"\ndefaultTargets = [\"Few\"]\n\n[[lean_lib]]\nname = \"Few\"\nglobs = [\"Few.+\"]\n",
    )?;
    for m in 0..MODULES {
        let mut text = String::from("import Lean\n");
        for i in 0..30 {
            let _ = writeln!(
                text,
                "theorem t{m}_{i} (a b c : Nat) (h : a ≤ b) : a + c + {i} ≤ b + c + {i} := by omega"
            );
        }
        // (so that as many as may do run beside each other)
        text.push_str("#eval (IO.sleep 300 : IO Unit)\n");
        write(&ws.join(format!("Few/M{m}.lean")), &text)?;
    }
    let lake = lake.to_string_lossy();
    let limited = [
        "--user",
        "--map-root-user",
        "prlimit",
        ALLOWED,
        &lake,
        "build",
    ];
    let env = [sysroot, AT_ONCE, SAYS_SO];
    let (unshare, limit) = (Path::new("unshare"), Duration::from_secs(300));
    let (code, out) = run(ws, &ws.join("log.txt"), unshare, &limited, &env, limit)?;
    let built = out.matches("] Built Few.M").count();
    let refused = out.matches(REFUSED).count();
    let mut wrong = Vec::new();
    if code != Some(0) || built != MODULES {
        let last: Vec<&str> = out.lines().rev().take(12).collect();
        // (and what each module that failed says)
        let mut fails = false;
        let failed = out.lines().filter(|line| {
            fails = if line.contains("] ") && line.contains(" Few.") {
                line.starts_with('✖')
            } else {
                fails
            };
            fails
        });
        let failed: Vec<&str> = failed.take(40).collect();
        wrong.push(format!(
            "exit {code:?}, {built} of {MODULES} modules built, {refused} times refused:\n{}\n{}",
            failed.join("\n"),
            last.into_iter().rev().collect::<Vec<_>>().join("\n")
        ));
    }
    wrong.extend(is_no_limit(ws, &lake, sysroot)?);
    wrong.extend(next_to_none(ws, &lake, sysroot)?);
    wrong.extend(one_by_itself(ws, &lake, sysroot)?);
    Ok(wrong)
}

/// Whether the system lets a program have more than it was to allow: then the build has shown nothing. (How often a module of the build is refused isn't asked: slean's threads share
/// out what there is, and now and then that's enough for all.)
fn is_no_limit(ws: &Path, lake: &str, sysroot: (&str, &str)) -> Result<Option<String>, String> {
    write(&ws.join("More.lean"), WANTS_MORE)?;
    let lean = Path::new(lake).with_file_name("lean").display().to_string();
    let args = [
        "--user",
        "--map-root-user",
        "prlimit",
        ALLOWED,
        "--core=0",
        &lean,
        "More.lean",
    ];
    let (unshare, limit) = (Path::new("unshare"), Duration::from_secs(120));
    let (code, out) = run(
        ws,
        &ws.join("log.txt"),
        unshare,
        &args,
        &[sysroot, AT_ONCE],
        limit,
    )?;
    let is_refused = code != Some(0) && out.contains("failed to create thread");
    Ok((!is_refused).then(|| {
        format!("a program gets 200 threads, or something else ends it: exit {code:?}: {out}")
    }))
}

/// One file by itself with fewer threads than it would use, for `lean` and for `leanchecker` (spec 010 FR91, FR116): the threads that its import used and that sleep make room for those of
/// the tasks. (Red first: with 8 to 60 threads allowed each `lean` ended with "failed to create thread".)
fn one_by_itself(ws: &Path, lake: &str, sysroot: (&str, &str)) -> Result<Vec<String>, String> {
    let mut wrong = Vec::new();
    let program = |name: &str| Path::new(lake).with_file_name(name).display().to_string();
    let (lean, leanchecker) = (program("lean"), program("leanchecker"));
    for n in [8, 16, 30, 46, 60] {
        let allowed = format!("--nproc={n}:{n}");
        for asked in [
            [&lean, "Few/M0.lean"],
            [&leanchecker, "Init.Data.List.Lemmas"],
        ] {
            let limited = ["--user", "--map-root-user", "prlimit", &allowed];
            let args = [&limited[..], &asked[..]].concat();
            let (unshare, limit) = (Path::new("unshare"), Duration::from_secs(120));
            let (code, out) = run(
                ws,
                &ws.join("log.txt"),
                unshare,
                &args,
                &[sysroot, AT_ONCE],
                limit,
            )?;
            if code != Some(0) {
                let said: String = out.chars().take(300).collect();
                wrong.push(format!(
                    "{} with {n} threads and processes: exit {code:?}: {said}",
                    asked.join(" ")
                ));
            }
        }
    }
    Ok(wrong)
}

/// The same build with fewer threads than Lake's own and one more need: slean gets none for the modules at all (spec 010 FR91, FR116). What comes of it is the system's to say, but it
/// comes: the build ends, with an answer for each module or in Lean's words for a thread that isn't to be had.
fn next_to_none(ws: &Path, lake: &str, sysroot: (&str, &str)) -> Result<Vec<String>, String> {
    let mut wrong = Vec::new();
    for n in 6..=12 {
        let _ = std::fs::remove_dir_all(ws.join(".lake"));
        let allowed = format!("--nproc={n}:{n}");
        let args = [
            "--user",
            "--map-root-user",
            "prlimit",
            &allowed,
            lake,
            "build",
        ];
        let env = [sysroot, ("LEAN_NUM_THREADS", "8"), SAYS_SO];
        let (unshare, limit) = (Path::new("unshare"), Duration::from_secs(120));
        let (code, out) = run(ws, &ws.join("log.txt"), unshare, &args, &env, limit)?;
        if code.is_none() {
            let last: Vec<&str> = out.lines().rev().take(6).collect();
            wrong.push(format!(
                "with {n} threads and processes it stands still:\n{}",
                last.into_iter().rev().collect::<Vec<_>>().join("\n")
            ));
        }
    }
    Ok(wrong)
}
