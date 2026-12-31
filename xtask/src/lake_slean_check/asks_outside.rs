//! Step 182 (spec 043 FR34): a module whose program asks something outside Lean stays as it was above an edit where it would be told the same now, and runs where not, whichever way it asks. Each way is a
//! module of its own above `P.A`, which each step edits, while files, directories and links around them come, go, change, or are written again as they were. What each says has to be what official Lake's
//! build of the same workspace says of it; and it may run only where that's something else than before.
//!
//! (Dec 30, 2026: a module that had tried to read `w/kind/inner`, where `w/kind` is a file, wrote nothing down of that, and stayed as it was once `w/kind` was a directory with that file in it. One that
//! read `/proc/uptime` stayed, too: its times say nothing of what it holds. So did one that had been told that there's nothing at `w/none/inner`, once a file at `w/none` stood in the way and the
//! reason was another one; and one that had asked for the `.olean` of a module that nobody had built by then: slean puts that into the module's pack, and the disk never has it.)

use super::{REFERENCE, STAY, run_in, write};
use std::collections::BTreeMap;
use std::path::Path;
use std::time::{Duration, SystemTime};

/// When a module that asks so has to run again.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Runs {
    /// Just where it says something else than before.
    Otherwise,
    /// There, and where nobody can tell that it would say the same: it asked for a file's times, or was told why the system refuses something.
    There,
    /// At each step: nobody can say what it would be told. (Nor is what it says compared: the two aren't run at one moment.)
    Always,
}
use Runs::{Always, Otherwise, There};

/// How a program asks, by which name, and when it has to run again: an action that gives a text.
const WAYS: &[(&str, Runs, &str)] = &[
    ("a file", Otherwise, "IO.FS.readFile \"w/file.txt\""),
    (
        "its bytes",
        Otherwise,
        "return toString (← IO.FS.readBinFile \"w/file.txt\")",
    ),
    (
        "its lines",
        Otherwise,
        "return toString (← IO.FS.lines \"w/file.txt\")",
    ),
    (
        "a line of it, by a handle",
        Otherwise,
        "do let h ← IO.FS.Handle.mk \"w/file.txt\" .read; h.getLine",
    ),
    (
        "a file, in a task",
        Otherwise,
        "do let t ← IO.asTask (IO.FS.readFile \"w/file.txt\"); IO.ofExcept (← IO.wait t)",
    ),
    (
        "a file that's put into the module",
        Otherwise,
        "return include_str \"../w/file.txt\"",
    ),
    (
        "a file that the import read",
        Otherwise,
        "return Imported.text",
    ),
    ("no file", Otherwise, "IO.FS.readFile \"w/later.txt\""),
    (
        "whether a file is there",
        Otherwise,
        "return s!\"{← FilePath.pathExists \"w/later.txt\"} {← FilePath.pathExists \"w/gone.txt\"} {← FilePath.pathExists \"w/file.txt\"}\"",
    ),
    (
        "whether that's a directory",
        Otherwise,
        "return s!\"{← FilePath.isDir \"w/kind\"} {← FilePath.isDir \"w/was\"} {← FilePath.isDir \"w/later.txt\"}\"",
    ),
    (
        "whether something is below a file",
        Otherwise,
        "return s!\"{← FilePath.pathExists \"w/kind/inner\"} {← FilePath.isDir \"w/kind/inner\"}\"",
    ),
    (
        "what's below a file",
        There,
        "IO.FS.readFile \"w/kind/inner\"",
    ),
    (
        "what's below nothing, or a file",
        There,
        "IO.FS.readFile \"w/none/inner\"",
    ),
    ("a directory, as a file", There, "IO.FS.readFile \"w/was\""),
    (
        "a file of a module that's built later",
        There,
        "do let is := (\".lake/build/lib/lean/Q/B.olean\" : FilePath); return s!\"{← is.pathExists} {(← is.metadata).type matches .file}\"",
    ),
    (
        "its real path",
        There,
        "return (← IO.FS.realPath \".lake/build/lib/lean/Q/B.olean\").fileName.getD \"\"",
    ),
    (
        "its hash's file",
        There,
        "return toString (← FilePath.pathExists \".lake/build/lib/lean/Q/B.olean.hash\")",
    ),
    (
        "a directory's entries",
        Otherwise,
        "return toString ((← FilePath.readDir \"w/tree\").map (·.fileName)).qsort.toList",
    ),
    (
        "all below a directory",
        Otherwise,
        "return toString ((← FilePath.walkDir \"w/tree\").map (·.toString)).qsort.toList",
    ),
    (
        "all below a directory, but not in one of them",
        Otherwise,
        "return toString ((← FilePath.walkDir \"w/tree\" (fun p => return p.fileName != some \"deep\")).map (·.toString)).qsort.toList",
    ),
    (
        "a file's size, and when it was written",
        There,
        "do let m ← FilePath.metadata \"w/file.txt\"; return s!\"{m.byteSize} {m.modified.sec}\"",
    ),
    (
        "when a file was last read",
        There,
        "do let m ← FilePath.metadata \"w/quiet.txt\"; return toString (compare m.accessed m.modified).isGT",
    ),
    (
        "the working directory",
        Otherwise,
        "return (← IO.currentDir).fileName.getD \"\"",
    ),
    (
        "a variable",
        Otherwise,
        "return toString (← IO.getEnv \"ASKED_ONE\")",
    ),
    (
        "a program's output",
        There,
        "do let o ← IO.Process.output { cmd := \"git\", args := #[\"hash-object\", \"w/file.txt\"] }; return o.stdout",
    ),
    #[cfg(unix)]
    ("a file, by a link", Otherwise, "IO.FS.readFile \"w/link\""),
    #[cfg(unix)]
    (
        "where a link leads",
        Otherwise,
        "return (← IO.FS.realPath \"w/link\").fileName.getD \"\"",
    ),
    #[cfg(unix)]
    (
        "all below a directory with a link whose way a file stands in",
        There,
        "return toString ((← FilePath.walkDir \"w/links\").map (·.toString)).qsort.toList",
    ),
    #[cfg(unix)]
    (
        "how long a link is",
        There,
        "return toString (← FilePath.symlinkMetadata \"w/link\").byteSize",
    ),
    #[cfg(target_os = "linux")]
    (
        "a file that the kernel makes up",
        Always,
        "IO.FS.readFile \"/proc/uptime\"",
    ),
    #[cfg(target_os = "linux")]
    (
        "a device",
        Always,
        "do let h ← IO.FS.Handle.mk \"/dev/urandom\" .read; return toString (← h.read 4)",
    ),
];

/// The module of the way that asks by `asks`, above `P.A`. (The one alone that uses `P.Imported` has it: whoever imports that one has asked what its initializer did.)
fn module(asks: &str) -> String {
    let imported = match asks.contains("Imported") {
        true => "import P.Imported",
        false => "",
    };
    format!(
        "import P.A\n{imported}\nopen System\ndef look : IO String := {asks}\n#eval do IO.println s!\"told: {{(← (try look catch e => return s!\"no, {{e}}\")).replace \"\\n\" \"|\"}}\"\n"
    )
}

/// How many steps there are: the first world (0), the same with nothing touched (1), another one (2), the same with all of it written again as it was (3), the first one again (4), and that with one file more in
/// a directory below another one (5).
const STEPS: usize = 6;
/// The step before which `Q` is built, a library of the workspace's own that `P` doesn't import.
const BUILDS_THE_OTHER: usize = 3;

/// The files of the workspace `dir` at `step`.
fn world(dir: &Path, step: usize) -> Result<(), String> {
    let at = |of: &str| dir.join("w").join(of);
    let io = |e: std::io::Error| format!("{}: {e}", dir.display());
    let theorems: String = (0..step)
        .map(|n| format!("theorem n{n} : {n} = {n} := rfl\n"))
        .collect();
    write(&dir.join("P/A.lean"), &format!("def a := 1\n{theorems}"))?;
    if step == 1 {
        return Ok(());
    }
    // (each step has all of its own: nothing that an earlier one left)
    match std::fs::remove_dir_all(at("")) {
        Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(io(e)),
        _ => {}
    }
    let first = !matches!(step, 2 | 3);
    let one = |a: &'static str, b: &'static str| if first { a } else { b };
    write(&at("file.txt"), one("one\ntwo\n", "eno\nowt\n"))?;
    write(&at("other.txt"), "the other\n")?;
    write(&at("quiet.txt"), "quiet\n")?;
    write(&at(one("gone.txt", "later.txt")), "here\n")?;
    write(&at("tree/a.txt"), "")?;
    write(&at("tree/deep/b.txt"), "")?;
    write(&at(one("kind", "kind/inner")), "a kind\n")?;
    write(&at(one("was/there", "was")), "it was\n")?;
    write(&at("links/none"), "")?;
    if !first {
        write(&at("tree/z.txt"), "")?;
        write(&at("none"), "in the way\n")?;
    }
    if step == 5 {
        write(&at("tree/deep/c.txt"), "")?;
    }
    #[cfg(unix)]
    for (to, link) in [
        (one("file.txt", "other.txt"), "link"),
        ("../none/inner", "links/link"),
    ] {
        std::os::unix::fs::symlink(to, at(link)).map_err(io)?;
    }
    // (the same for both Lakes, and what a program would be told of a file that was written again as it was)
    let written = SystemTime::UNIX_EPOCH + Duration::from_secs(1_700_000_000 + u64::from(first));
    for file in ["file.txt", "quiet.txt"] {
        let file = std::fs::File::options().write(true).open(at(file));
        // (somebody has read them since, by one step)
        let read = match step {
            3 => written + Duration::from_secs(60),
            _ => written - Duration::from_secs(60),
        };
        let times = std::fs::FileTimes::new().set_modified(written);
        let times = times.set_accessed(read);
        file.and_then(|file| file.set_times(times)).map_err(io)?;
    }
    Ok(())
}

fn workspace(dir: &Path) -> Result<(), String> {
    write(&dir.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    write(
        &dir.join("lakefile.toml"),
        "name = \"asks\"\ndefaultTargets = [\"P\"]\n[[lean_lib]]\nname = \"P\"\nglobs = [\"P.+\"]\n[[lean_lib]]\nname = \"Q\"\nglobs = [\"Q.+\"]\n",
    )?;
    write(&dir.join("Q/B.lean"), "def b := 1\n")?;
    write(
        &dir.join("P/Imported.lean"),
        "initialize Imported.text : String ← IO.FS.readFile \"w/file.txt\"\n",
    )?;
    for (n, (_, _, asks)) in WAYS.iter().enumerate() {
        write(&dir.join(format!("P/W{n}.lean")), &module(asks))?;
    }
    Ok(())
}

/// What each way's module says in the build `said`, and which of them ran.
type Said = BTreeMap<usize, (String, bool)>;

fn said_in(said: &str) -> Said {
    let of = |n: usize| {
        let line = format!("info: P/W{n}.lean:5:0: told: ");
        let told = said.lines().find_map(|l| l.strip_prefix(&line))?;
        let ran = said.contains(&format!("Built P.W{n} "));
        Some((n, (told.to_string(), ran)))
    };
    (0..WAYS.len()).filter_map(of).collect()
}

/// What is wrong with what `lake`, whose toolchain `sysroot` names, leaves as it was.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    // (both build in directories of one name)
    let builds = |side: &str, env: &[(&str, &str)]| -> Result<Vec<(Said, String)>, String> {
        let dir = scratch.join(side).join("asks");
        workspace(&dir)?;
        (0..STEPS)
            .map(|step| {
                world(&dir, step)?;
                let one = ("ASKED_ONE", if step == 2 { "two" } else { "one" });
                let env: Vec<(&str, &str)> = env.iter().copied().chain([one]).collect();
                if step == BUILDS_THE_OTHER {
                    let o = run_in(&dir, lake, &["build", "Q"], &env)?;
                    if o.code != 0 {
                        return Err(format!("{side}: `Q` ends with {}\n{}{}", o.code, o.out, o.err));
                    }
                }
                let o = run_in(&dir, lake, &["build"], &env)?;
                let said = format!("{}{}", o.out, o.err);
                match said_in(&said) {
                    all if o.code == 0 && all.len() == WAYS.len() => Ok((all, said)),
                    all => Err(format!(
                        "{side}, step {step}: {} of {} modules say something, and it ends with {}\n{said}",
                        all.len(),
                        WAYS.len(),
                        o.code
                    )),
                }
            })
            .collect()
    };
    let stock = builds("stock", &[sysroot, REFERENCE])?;
    let mut wrong = Vec::new();
    // (none that stays is drawn to be built all the same; then all are, and nothing may be found)
    for how in ["none-again", "all-again"] {
        let ours = builds(how, &[sysroot, ("SLEAN_DEBUG", how)])?;
        for (step, (is, said)) in ours.iter().enumerate() {
            if said.contains("and wrongly") {
                wrong.push(format!("step {step}, {how}: it finds something\n{said}"));
            }
            for (n, (way, runs, _)) in WAYS.iter().enumerate() {
                let (told, ran) = &is[&n];
                let of_stock = |step: usize| &stock[step].0[&n].0;
                if *runs != Always && told != of_stock(step) {
                    wrong.push(format!(
                        "step {step}, {how}: {way}: it says {told:?}, and official Lake's {:?}",
                        of_stock(step)
                    ));
                }
                let is_another = step == 0 || of_stock(step) != of_stock(step - 1);
                let has_to = !STAY || *runs == Always || is_another;
                if how == "none-again" && (has_to && !ran || !has_to && *ran && *runs == Otherwise)
                {
                    wrong.push(format!(
                        "step {step}: {way}: it {} again, and {}",
                        if *ran { "runs" } else { "doesn't run" },
                        if has_to { "it has to" } else { "it needn't" }
                    ));
                }
            }
        }
    }
    // (a step in which nothing is another shows nothing)
    let moved = |n: usize| (1..STEPS).any(|step| stock[step].0[&n] != stock[step - 1].0[&n]);
    let still = WAYS.iter().enumerate().filter(|(n, _)| !moved(*n));
    let still: Vec<_> = still.map(|(_, (way, ..))| *way).collect();
    if still != ["the working directory"] {
        wrong.push(format!("these say the same at each step: {still:?}"));
    }
    Ok(wrong)
}
