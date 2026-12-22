//! Step 120 (spec 044 FR52): a build whose modules need more memory together than there is.

use super::write;
use std::path::Path;
use std::process::Command;
use std::time::Duration;

/// What the build is told that there is, in MiB.
const LIMIT: u64 = 4000;
/// What each of the heavy modules holds at its end, in MiB: more than is left for the first one once eight
/// of them take no more.
const HOLDS: u64 = 1200;

/// `hold` holds `mib` MiB in cells of lists, which it makes one MiB at a time, then for a moment; it looks
/// whether it should end, or not. `note` says in a file that a module ran, once for each time.
const HOLD: &str = "def hold (mib : Nat) (looks : Bool) : IO Unit := do
  let mut all : Array (List Nat) := #[]
  for i in [0:mib] do
    all := all.push (List.replicate 43690 i)
    IO.sleep 2
    if looks && (← IO.checkCanceled) then throw (IO.userError \"canceled\")
  IO.sleep 300
  if all.foldl (fun s l => s + l.length) 0 != mib * 43690 then throw (IO.userError \"lost\")
def note (what : String) : IO Unit := do
  let h ← IO.FS.Handle.mk (\"@D/\" ++ what) .append
  h.putStrLn \"ran\"
def waitFor (file : String) : IO Unit := do
  while !(← System.FilePath.pathExists (\"@D/\" ++ file)) do IO.sleep 5
";

/// What the heavy modules do before they hold their memory, by name (`@`), and whether another process or a
/// file has it afterwards: such a module can't start over.
const HEAVY: &[(&str, &str, bool)] = &[
    ("Nothing", "", false),
    ("Says", "#eval IO.println \"SAID @\"\n", false),
    (
        "Moves",
        "#eval show IO Unit from do\n  IO.println s!\"SAID @ {(← IO.currentDir).fileName.getD \"\"}\"\n  IO.Process.setCurrentDir \"@D\"\n  IO.println s!\"SAID @ {(← IO.currentDir).fileName.getD \"\"}\"\n",
        false,
    ),
    ("Writes", "#eval note \"@\"\n", true),
    (
        "Starts",
        "#eval show IO Unit from do\n  discard <| IO.Process.run { cmd := \"sh\", args := #[\"-c\", \"echo ran >> @D/@\"] }\n",
        true,
    ),
    (
        "Renames",
        "#eval show IO Unit from do\n  IO.FS.rename \"@D/before\" \"@D/after\"\n  note \"@\"\n",
        true,
    ),
    (
        "Locks",
        "#eval show IO Unit from do\n  let h ← IO.FS.Handle.mk \"@D/lock\" .read\n  h.lock\n  note \"@\"\n  h.unlock\n",
        true,
    ),
    (
        "Temporary",
        "#eval show IO Unit from do\n  let (h, path) ← IO.FS.createTempFile\n  h.putStrLn \"t\"\n  IO.FS.removeFile path\n  note \"@\"\n",
        true,
    ),
];

/// The build of the `HEAVY` modules, each of which holds [`HOLDS`] MiB, after 40 light ones, told that there are
/// [`LIMIT`] MiB: it stays under them (a tenth more, for what the C library and the threads' stacks take); some
/// modules start over; what each did outside is there once, and what it says too. The same with
/// modules that never look whether they should end, which only wait. Then one that began first and
/// waits for a lock that one held back has: both end. Last, one that needs more than there is by
/// itself: the build ends and names it.
pub(super) fn wrong(
    root: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    if !cfg!(target_os = "linux") {
        // (elsewhere the memory that is left isn't known)
        return Ok(Vec::new());
    }
    let _ = std::fs::remove_dir_all(root);
    let mut wrong = Vec::new();
    for looks in [true, false] {
        let dir = root.join(if looks { "looks" } else { "never-looks" });
        let notes = dir.join("notes");
        std::fs::create_dir_all(&notes).map_err(|e| e.to_string())?;
        for file in ["before", "lock"] {
            write(&notes.join(file), "")?;
        }
        let light: String = (0..40).map(|k| format!("import L.A{k}\n")).collect();
        let mut modules = vec![("Hold".to_string(), HOLD.to_string())];
        modules.extend((0..40).map(|k| (format!("A{k}"), format!("example : {k} = {k} := rfl\n"))));
        modules.extend(HEAVY.iter().map(|(name, first, _)| {
            let text = format!("{light}import L.Hold\n{first}#eval hold {HOLDS} {looks}\n");
            (
                name.to_string(),
                text.replace('@', name).replace(&format!("{name}D"), "@D"),
            )
        }));
        let built = build(&dir, &modules, lake, sysroot)?;
        let what = if looks {
            "modules that look whether to end"
        } else {
            "modules that never look"
        };
        let mut fail = |why: String| wrong.push(format!("{what}: {why}"));
        if built.code != Some(0) {
            fail(format!("exit {:?}\n{}", built.code, built.said));
            continue;
        }
        if built.most > LIMIT + LIMIT / 10 {
            fail(format!("{} MiB held, of {LIMIT}", built.most));
        }
        let left = |name: &str| {
            let of = format!("/L/{name}.lean leaves, to start over later");
            built.log.lines().filter(|l| l.contains(&of)).count()
        };
        if looks && HEAVY.iter().map(|h| left(h.0)).sum::<usize>() == 0 {
            fail(format!("no module started over\n{}", built.log));
        }
        for &(name, first, outside) in HEAVY {
            if outside {
                let ran = std::fs::read_to_string(notes.join(name)).unwrap_or_default();
                if ran != "ran\n" || left(name) > 0 {
                    fail(format!(
                        "{name} left {} times and did this outside: {ran:?}",
                        left(name)
                    ));
                }
            }
            let says = first.matches("println").count();
            let said = built.said.matches(&format!("SAID {name}")).count();
            if said != says {
                fail(format!(
                    "{name} says {said} lines, not {says}\n{}",
                    built.said
                ));
            }
        }
        if built.said.matches("SAID Moves w").count() != 1 {
            fail(format!("Moves began in another directory\n{}", built.said));
        }
    }
    wrong.extend(first_waits(&root.join("waits"), lake, sysroot)?);
    wrong.extend(too_much(&root.join("too-much"), lake, sysroot)?);
    Ok(wrong)
}

/// A module that needs more than there is with nothing else running.
fn too_much(dir: &Path, lake: &Path, sysroot: (&str, &str)) -> Result<Option<String>, String> {
    let modules = [
        ("Hold".to_string(), HOLD.to_string()),
        (
            "Much".to_string(),
            format!("import L.Hold\n#eval hold {} false\n", 2 * LIMIT),
        ),
    ];
    let built = build(dir, &modules, lake, sysroot)?;
    let says = "L/Much.lean: this module needs more memory than there is, which ended this build";
    if built.code == Some(1) && built.said.contains(says) {
        return Ok(None);
    }
    Ok(Some(format!(
        "a module that needs more than there is: exit {:?}\n{}{}",
        built.code, built.said, built.log
    )))
}

/// `First` waits for a file's lock that `Second` has, which needs more memory first, while others hold what there
/// is until `First` is done.
fn first_waits(dir: &Path, lake: &Path, sysroot: (&str, &str)) -> Result<Option<String>, String> {
    let notes = dir.join("notes");
    std::fs::create_dir_all(&notes).map_err(|e| e.to_string())?;
    write(&notes.join("lock"), "")?;
    let lock = "  let h ← IO.FS.Handle.mk \"@D/lock\" .read\n";
    let first = format!(
        "import L.Hold\n#eval show IO Unit from do\n  note \"began\"\n  waitFor \"locked\"\n{lock}  h.lock\n  note \"first\"\n"
    );
    let second = format!(
        "import L.Hold\n#eval show IO Unit from do\n  waitFor \"began\"\n{lock}  h.lock\n  note \"locked\"\n  waitFor \"full\"\n  hold 200 false\n  h.unlock\n"
    );
    let rest = "import L.Hold\n#eval show IO Unit from do\n  waitFor \"locked\"\n  hold 1000 false\n  note \"full\"\n  waitFor \"first\"\n";
    let mut modules = vec![
        ("Hold".to_string(), HOLD.to_string()),
        // (another waits for it, so it begins first)
        ("After".to_string(), "import L.First\n".to_string()),
        ("First".to_string(), first),
        ("Second".to_string(), second),
    ];
    modules.extend((0..3).map(|k| (format!("Rest{k}"), rest.to_string())));
    let start = std::time::Instant::now();
    let built = build(dir, &modules, lake, sysroot)?;
    let took = start.elapsed();
    if built.code == Some(0) && took < Duration::from_secs(120) {
        return Ok(None);
    }
    Ok(Some(format!(
        "one waits for what another has that is held back: exit {:?} after {took:?}\n{}{}",
        built.code, built.said, built.log
    )))
}

/// What a build did.
struct Built {
    /// `None`: it was ended after five minutes.
    code: Option<i32>,
    said: String,
    /// `SLEAN_LOG=lake-worker`.
    log: String,
    /// The most memory of its own that Lake's process held, in MiB.
    most: u64,
}

/// Builds the library `L` of `modules` (name and text, where `@D` is the directory `notes`) in `dir`, with 8 threads.
fn build(
    dir: &Path,
    modules: &[(String, String)],
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Built, String> {
    let ws = dir.join("w");
    write(
        &ws.join("lakefile.toml"),
        "name = \"w\"\ndefaultTargets = [\"L\"]\n[[lean_lib]]\nname = \"L\"\nglobs = [\"L.+\"]\n",
    )?;
    write(&ws.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
    let notes = dir.join("notes").display().to_string();
    for (name, text) in modules {
        write(
            &ws.join(format!("L/{name}.lean")),
            &text.replace("@D", &notes),
        )?;
    }
    let (said, log) = (dir.join("said.txt"), dir.join("log.txt"));
    let out = std::fs::File::create(&said).map_err(|e| e.to_string())?;
    let err = out.try_clone().map_err(|e| e.to_string())?;
    let mut child = Command::new(lake)
        .arg("build")
        .current_dir(&ws)
        .env("SLEAN_CDN", "0")
        .env("LEAN_NUM_THREADS", "8")
        .env("SLEAN_TUNE", format!("lake-memory-mib={LIMIT}"))
        .env("SLEAN_LOG", format!("lake-worker={}", log.display()))
        .env(sysroot.0, sysroot.1)
        .stdout(out)
        .stderr(err)
        .spawn()
        .map_err(|e| format!("{}: {e}", lake.display()))?;
    let start = std::time::Instant::now();
    let mut most = 0;
    let code = loop {
        most = most.max(slean_base::mem::process_anon_mib(Some(child.id())).unwrap_or(0));
        if let Some(status) = child.try_wait().map_err(|e| e.to_string())? {
            break status.code();
        }
        if start.elapsed() > Duration::from_secs(300) {
            let _ = child.kill();
            let _ = child.wait();
            break None;
        }
        std::thread::sleep(Duration::from_millis(10));
    };
    let read = |f: &Path| std::fs::read_to_string(f).unwrap_or_default();
    Ok(Built {
        code,
        said: read(&said),
        log: read(&log),
        most,
    })
}
