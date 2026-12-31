//! Step 183 (spec 043 FR34): what a library `needs` (a file, a directory, a file that a target makes) runs those of its modules again whose own code asked for something there that's another now, and none of the
//! others. Stock Lake runs all of them. What each says has to be what stock Lake's build says of it, and in the end each file and each trace what a build from nothing leaves.

use super::{REFERENCE, STAY, run_in, write};
use crate::skip_cases::Build;
use std::path::Path;

/// `P` needs a file, a directory, a file that a target makes of another one, and a module that a target makes beside Lake, which knows nothing of it. `L` needs a shared library, which its modules' `lean`
/// loads by an argument that Lake doesn't look into.
const LAKEFILE: &str = "\
import Lake
open Lake DSL System

package needy

input_file single where
  path := \"single.txt\"
  text := true

input_dir data where
  path := \"data\"
  text := true

target made pkg : FilePath := do
  let its ← inputTextFile (pkg.dir / \"made_of.txt\")
  let to := pkg.buildDir / \"made\" / \"out.txt\"
  buildFileAfterDep to its fun its => do
    createParentDirs to
    IO.FS.writeFile to s!\"made of {← IO.FS.readFile its}\"

target beside pkg : FilePath := do
  let its ← inputTextFile (pkg.dir / \"beside\" / \"Beside.lean\")
  let to := pkg.leanLibDir / \"Beside.olean\"
  buildFileAfterDep to its fun its => do
    createParentDirs to
    proc { cmd := (← getLean).toString, args := #[\"-o\", to.toString, its.toString] }

@[default_target]
lean_lib P where
  globs := #[.submodules `P]
  needs := #[single, data, made, beside]

target shared pkg : FilePath := do
  let its ← inputTextFile (pkg.dir / \"number.c\")
  let to := pkg.dir / \"number.so\"
  buildFileAfterDep to its fun its =>
    proc { cmd := \"cc\", args := #[\"-shared\", \"-fPIC\", \"-o\", to.toString, its.toString] }

@[default_target]
lean_lib L where
  globs := #[.submodules `L]
  extraDepTargets := #[`shared]
  moreLeanArgs := #[\"--load-dynlib=./number.so\"]
";

/// When a module runs again.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Runs {
    /// Where one of these files is another now, or gone, or there.
    With(&'static [&'static str]),
    /// Wherever something that its library needs is another, for nobody can say what it would be told.
    Always,
}
use Runs::{Always, With};

/// The modules, each by what its code asks for.
const MODULES: [(&str, Runs, &str); 12] = [
    ("P.Nothing", With(&[]), "def n : Nat := 3\n#eval n\n"),
    (
        "P.One",
        With(&["data/one.txt"]),
        "def one : String := include_str \"../data/one.txt\"\n#eval one\n",
    ),
    (
        "P.Shows",
        With(&["data/one.txt"]),
        "import P.One\n#eval one.length\n",
    ),
    ("P.Above", With(&[]), "import P.One\n#eval 1\n"),
    (
        "P.Two",
        With(&["data/two.txt"]),
        "#eval IO.FS.readFile \"data/two.txt\"\n",
    ),
    (
        "P.Lists",
        With(&["data/three.txt"]),
        "def l : IO (List String) := return ((← System.FilePath.readDir \"data\").map (·.fileName)).qsort.toList\n#eval l\n",
    ),
    (
        "P.Walks",
        With(&["data/three.txt", "data/deep/four.txt"]),
        "def l : IO (List String) := return ((← System.FilePath.walkDir \"data\").map (·.toString)).qsort.toList\n#eval l\n",
    ),
    (
        "P.Single",
        With(&["single.txt"]),
        "#eval IO.FS.readFile \"single.txt\"\n",
    ),
    (
        "P.Made",
        With(&["made_of.txt"]),
        "#eval IO.FS.readFile \".lake/build/made/out.txt\"\n",
    ),
    (
        "P.Starts",
        Always,
        "#eval return (← IO.Process.output { cmd := \"git\", args := #[\"hash-object\", \"data/one.txt\"] }).stdout\n",
    ),
    ("P.Imports", Always, "import Beside\n#eval beside\n"),
    (
        "L.Loads",
        Always,
        "@[extern \"number\"] opaque number : Unit → UInt32\n#eval number ()\n",
    ),
];

/// What the library `L` needs; all else is needed by `P`.
const NUMBER: &str = "number.c";
/// Its function, by the name that the interpreter asks for, says 1, and then 2: a number is one more than twice itself in the place of an object.
const ONE: &str = "void *lp_needy_number___boxed(void *unit) { return (void *)3; }\n";
const TWO: &str = "void *lp_needy_number___boxed(void *unit) { return (void *)5; }\n";

/// The files that the first build finds, and with each edit those that are others then, or gone.
const EDITS: [&[(&str, Option<&str>)]; 11] = [
    &[
        ("data/one.txt", Some("one\n")),
        ("data/two.txt", Some("two\n")),
        ("data/deep/five.txt", Some("5\n")),
        ("single.txt", Some("single\n")),
        ("made_of.txt", Some("a text\n")),
        ("beside/Beside.lean", Some("def beside : Nat := 1\n")),
        (NUMBER, Some(ONE)),
    ],
    &[],
    &[("data/one.txt", Some("one, too\n"))],
    &[("data/two.txt", Some("two, too\n"))],
    &[("data/three.txt", Some("3\n"))],
    &[("data/deep/four.txt", Some("4\n"))],
    &[("single.txt", Some("single, too\n"))],
    &[("made_of.txt", Some("another\n"))],
    &[("beside/Beside.lean", Some("def beside : Nat := 2\n"))],
    &[(NUMBER, Some(TWO))],
    &[("data/one.txt", Some("one\n")), ("data/three.txt", None)],
];

fn workspace(dir: &Path) -> Result<(), String> {
    write(&dir.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    write(&dir.join("lakefile.lean"), LAKEFILE)?;
    MODULES.iter().try_for_each(|(name, _, text)| {
        let file = format!("{}.lean", name.replace('.', "/"));
        write(&dir.join(file), text)
    })
}

/// What the modules say in the build that said `said`, in the order of their names.
fn infos(said: &str) -> Vec<&str> {
    let is_one = |l: &&str| l.starts_with("info: P/") || l.starts_with("info: L/");
    let mut all: Vec<&str> = said.lines().filter(is_one).collect();
    all.sort();
    all
}

/// Which modules it ran.
fn ran(said: &str) -> Vec<&'static str> {
    let names = MODULES.iter().map(|(name, ..)| *name);
    names
        .filter(|name| said.contains(&format!("Built {name} ")))
        .collect()
}

/// What is wrong with what `lake`, whose toolchain `sysroot` names, runs of such libraries.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let dirs @ [stock, ours] = &["stock", "slean"].map(|side| scratch.join(side));
    let toolchain = Path::new(sysroot.1);
    let mut wrong = Vec::new();
    dirs.iter().try_for_each(|dir| workspace(dir))?;
    let mut last = None;
    for (step, files) in EDITS.iter().enumerate() {
        for (dir, (file, text)) in dirs
            .iter()
            .flat_map(|dir| files.iter().map(move |f| (dir, f)))
        {
            let file = dir.join(file);
            match text {
                Some(text) => write(&file, text)?,
                None => {
                    std::fs::remove_file(&file).map_err(|e| format!("{}: {e}", file.display()))?
                }
            }
        }
        let o = run_in(stock, lake, &["build"], &[sysroot, REFERENCE])?;
        let theirs = format!("{}{}", o.out, o.err);
        // (none that stays is drawn to be built all the same)
        let its = Build::run(toolchain, ours, &format!("build{step}"), None)?;
        if o.code != 0 || !its.built {
            return Err(format!(
                "step {step}: a build fails\n{theirs}\n{}",
                its.said
            ));
        }
        if infos(&theirs) != infos(&its.said) {
            wrong.push(format!(
                "step {step}: slean's build says\n{}\nand stock Lake's\n{}",
                infos(&its.said).join("\n"),
                infos(&theirs).join("\n")
            ));
        }
        // (which modules run in slean's build, and in stock Lake's: all of the library)
        let is_of = |name: &str, (file, _): &(&str, _)| {
            name.starts_with(if *file == NUMBER { "L." } else { "P." })
        };
        let of_the_library = |name: &str| files.iter().any(|file| is_of(name, file));
        let has_to = |(name, runs, _): &&(&str, Runs, &str)| match runs {
            _ if step == 0 => true,
            With(all) if STAY => files.iter().any(|(file, _)| all.contains(file)),
            _ => of_the_library(name),
        };
        let names = |all: Vec<&(&'static str, Runs, &str)>| -> Vec<&'static str> {
            all.into_iter().map(|(name, ..)| *name).collect()
        };
        let has_to = names(MODULES.iter().filter(has_to).collect());
        let all = MODULES.iter().filter(|(name, ..)| of_the_library(name));
        for (whose, said, has_to) in [
            ("slean's", &its.said, has_to),
            ("stock Lake's", &theirs, names(all.collect())),
        ] {
            if ran(said) != has_to {
                wrong.push(format!(
                    "step {step}: {whose} build runs {:?}, and not {has_to:?}\n{}",
                    ran(said),
                    its.why
                ));
            }
        }
        last = Some(its);
    }
    let kept = ours.join("kept");
    std::fs::rename(ours.join(".lake"), &kept).map_err(|e| format!("{}: {e}", kept.display()))?;
    let new = Build::run(toolchain, ours, "new", None)?;
    let modules: Vec<String> = (MODULES.iter())
        .map(|(name, ..)| name.replace('.', "/"))
        .collect();
    let how = last.and_then(|last| last.differs(&new, &modules, false));
    wrong.extend(how.map(|how| format!("beside a build from nothing: {how}")));
    Ok(wrong)
}
