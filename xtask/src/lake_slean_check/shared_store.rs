//! Step 186 (spec 017 FR64): several workspaces with one store of packages (`packagesDir`, or a link at `.lake/packages`), stock Lake in one of them and slean in the other, by turns. Each program says the same whoever has
//! built what lies there, also one that evaluates Lean code with the packages' tactics and extensions (`supportInterpreter`). What stock Lake has built there slean takes as it is: nobody has to be able to write
//! to the store, and stock Lake finds nothing out of date behind it.

use super::{REFERENCE, run_in, write};
use std::path::Path;

/// The packages of the store: a tactic with an environment extension and a reference that an initializer makes, over functions that it runs; and C code of the package's own, which another module calls.
const FILES: [(&str, &str); 9] = [
    (
        "dep/lakefile.toml",
        "name = \"dep\"\ndefaultTargets = [\"Dep\"]\n[[lean_lib]]\nname = \"Dep\"\ndefaultFacets = [\"leanArts\", \"static\"]\n",
    ),
    ("dep/Dep.lean", "import Dep.Tac\n"),
    (
        "dep/Dep/Fun.lean",
        "def fun1 (n : Nat) : Nat := n * n + 1\n@[noinline] def twice (f : Nat → Nat) (n : Nat) : Nat := f (f n)\n",
    ),
    (
        "dep/Dep/Ext.lean",
        "import Lean\nopen Lean\ninitialize counter : IO.Ref Nat ← IO.mkRef 7\n\
         initialize noteExt : SimplePersistentEnvExtension Name (Array Name) ← registerSimplePersistentEnvExtension {\n  \
         addEntryFn := Array.push, addImportedFn := fun all => all.flatten }\n\
         initialize registerBuiltinAttribute { name := `note, descr := \"notes\", add := fun n _ _ => modifyEnv (noteExt.addEntry · n) }\n",
    ),
    (
        "dep/Dep/Tac.lean",
        "import Dep.Fun\nimport Dep.Ext\nopen Lean Elab Tactic\n@[note] def noted : Nat := twice fun1 2\n\
         elab \"says\" : tactic => do\n  logInfo m!\"{twice fun1 3}, {← counter.get}, {(noteExt.getState (← getEnv)).toList}\"\n  evalTactic (← `(tactic| decide))\n",
    ),
    (
        "inc/lakefile.lean",
        "import Lake\nopen Lake DSL\npackage inc\n\
         target inc.o pkg : System.FilePath := do\n  \
         buildO (pkg.buildDir / \"c\" / \"inc.o\") (← inputTextFile <| pkg.dir / \"inc.c\") #[\"-I\", (← getLeanIncludeDir).toString, \"-fPIC\"]\n\
         extern_lib incc pkg := do\n  buildStaticLib (pkg.staticLibDir / nameToStaticLib \"incc\") #[← inc.o.fetch]\n\
         @[default_target] lean_lib Inc\n",
    ),
    (
        "inc/inc.c",
        "#include <lean/lean.h>\nLEAN_EXPORT uint32_t inc_c(uint32_t n) { return n + 1; }\n",
    ),
    (
        "inc/Inc/In.lean",
        "@[extern \"inc_c\"] opaque inc (n : UInt32) : UInt32\n@[noinline] def inc2 (n : UInt32) : UInt32 := inc (inc n)\n",
    ),
    (
        "inc/Inc.lean",
        "import Inc.In\ndef inc4 (n : UInt32) : UInt32 := inc2 (inc2 n)\n",
    ),
];

/// The objects of the package `dep`.
const OBJECTS_OF_DEP: [&str; 4] = ["Dep.Ext:c.o", "Dep.Fun:c.o", "Dep.Tac:c.o", "Dep:c.o"];

const LIBRARY: &str = "import Dep\nimport Inc\ndef both (n : Nat) : String := s!\"{twice fun1 n}, {inc4 n.toUInt32}\"\n";

const PROGRAM: &str = "\
import Lean
import Lib
open Lean Elab
unsafe def runs : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Lib }] {} (loadExts := true)
  let text := \"theorem x : 1 + 1 = 2 := by says\\n#print axioms x\\n#eval both 3\\n#eval noted\\n\"
  let input := Parser.mkInputContext text \"<input>\"
  let s ← IO.processCommands input { : Parser.ModuleParserState } (Command.mkState env {} {})
  for m in s.commandState.messages.toList do IO.print (← m.toString)
  IO.println (both 3)
  return 0
@[implemented_by runs] opaque safe : IO UInt32
def main : IO UInt32 := safe
";

/// What it says: `fun1` of `fun1 3` is 101, and 3 more than one is 7 after four times. An edit of `Dep.Fun` in the store adds what it says to `fun1`.
fn says(more: u32) -> String {
    let fun1 = |n: u32| n * n + 1 + more;
    let [two, three] = [2, 3].map(|n| fun1(fun1(n)));
    format!(
        "{three}, 7, [noted]\n'x' does not depend on any axioms\n\"{three}, 7\"\n{two}\n{three}, 7\n"
    )
}

/// How two workspaces share the store.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Shares {
    /// Each names it as its `packagesDir`,
    ByName,
    /// or has a link to it where its own packages would lie.
    ByLink,
}

/// What comes next, by whom.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Turn {
    Stock,
    Slean,
    /// A module in the store is another one.
    Edit(u32),
    /// Nobody may write there any more.
    ReadOnly,
    /// `dep` has another release, whose build Lake downloads, and in which the machine code and the C of `Dep.Fun` are those of a text that adds so much more ([`released`]).
    Release(u32),
}
use Turn::{Edit, ReadOnly, Release, Slean, Stock};

/// By turns: who has built the store first, an edit there by either, and one that's closed behind each. Then a package whose build is downloaded, by either, whose machine code slean takes from
/// nobody (spec 031 FR18): nor what stock Lake has made of the C in an archive that slean has unpacked, nor what's in another one that stock Lake unpacks over that.
const TURNS: [&[Turn]; 7] = [
    &[
        Stock,
        Slean,
        Stock,
        Edit(1),
        Slean,
        Stock,
        Edit(0),
        Stock,
        Slean,
    ],
    &[
        Slean,
        Stock,
        Slean,
        Edit(1),
        Stock,
        Slean,
        Edit(0),
        Slean,
        Stock,
    ],
    &[Stock, ReadOnly, Stock, Slean, Slean],
    &[Slean, ReadOnly, Slean],
    &[Release(1), Stock, Slean, Slean],
    &[Release(1), Slean, Stock, Slean, Slean],
    &[Release(1), Slean, Release(2), Stock, Slean],
];

/// What `said` says was built in the store: modules, their objects, archives.
fn made_there(said: &str) -> Vec<&str> {
    let built = said.lines().filter_map(|l| l.split(" Built ").nth(1));
    let names = built.filter_map(|l| l.split_whitespace().next());
    names
        .filter(|name| {
            ["Dep", "Inc", "dep", "inc"]
                .iter()
                .any(|of| name.starts_with(of))
        })
        .collect()
}

/// The files of the store, each with when it was written and what's in it. (The packages' configurations are each Lake's own.)
fn files(
    store: &Path,
) -> Result<std::collections::BTreeMap<std::path::PathBuf, (std::time::SystemTime, u64)>, String> {
    let io = |e: std::io::Error| format!("{}: {e}", store.display());
    let mut all = std::collections::BTreeMap::new();
    let mut dirs = vec![store.to_path_buf()];
    while let Some(at) = dirs.pop() {
        for file in std::fs::read_dir(&at).map_err(io)? {
            let file = file.map_err(io)?;
            let (path, md) = (file.path(), file.metadata().map_err(io)?);
            if md.is_dir() {
                if !path.ends_with(".lake/config") {
                    dirs.push(path);
                }
            } else {
                let text = std::fs::read(&path).map_err(io)?;
                let what = slean_base::hash::murmur64a(&text, 1);
                all.insert(path, (md.modified().map_err(io)?, what));
            }
        }
    }
    Ok(all)
}

/// What is wrong with what `lake`, whose toolchain `sysroot` names, builds with such a store, beside stock Lake.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    if scratch.exists() {
        may_write(scratch, true)?;
    }
    let _ = std::fs::remove_dir_all(scratch);
    let all: Vec<(Shares, usize)> = [Shares::ByName, Shares::ByLink]
        .into_iter()
        .flat_map(|shares| (0..TURNS.len()).map(move |i| (shares, i)))
        .collect();
    for more in [1, 2] {
        released(scratch, more, lake, sysroot)?;
    }
    let of = |(shares, i): (Shares, usize)| {
        let dir = scratch.join(format!("{shares:?}-{i}").to_lowercase());
        by_turns((scratch, &dir), (shares, TURNS[i]), lake, sysroot)
    };
    let all: Vec<Result<Vec<String>, String>> = slean_base::sync::scope(|s| {
        let runs: Vec<_> = all
            .into_iter()
            .map(|one| s.spawn(move || of(one)))
            .collect();
        runs.into_iter().map(|run| run.join().unwrap()).collect()
    });
    let mut wrong = Vec::new();
    for one in all {
        wrong.extend(one?);
    }
    Ok(wrong)
}

/// The text of `Dep.Fun` that adds so much more.
fn fun(more: u32) -> String {
    FILES[2].1.replace("+ 1", &format!("+ {}", 1 + more))
}

/// Puts the archive of a build of `dep` by stock Lake among the releases in `scratch`, as the version `v<more>`. Its modules are those of `dep` as it is, and so says each trace in it; but the C of
/// `Dep.Fun`, and the object that it's compiled to, are of another text, as whoever packs an archive can have it.
fn released(scratch: &Path, more: u32, lake: &Path, sysroot: (&str, &str)) -> Result<(), String> {
    let at = [0, more].map(|of| scratch.join(format!("packed-{more}/{of}")));
    let lake = |at: &Path, args: &[&str]| {
        let o = run_in(at, lake, args, &[REFERENCE, sysroot])?;
        match o.code {
            0 => Ok(()),
            code => Err(format!("lake {args:?}: exit {code}\n{}{}", o.out, o.err)),
        }
    };
    for (at, of) in at.iter().zip([0, more]) {
        for (file, text) in &FILES[..5] {
            let file = file.strip_prefix("dep/").expect("the package's");
            write(&at.join(file), text)?;
        }
        write(&at.join("Dep/Fun.lean"), &fun(of))?;
        write(&at.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        lake(at, &["build"])?;
    }
    let [ir, other] = at.each_ref().map(|at| at.join(".lake/build/ir/Dep"));
    let io = |e: std::io::Error| format!("{}: {e}", other.display());
    for file in std::fs::read_dir(&other).map_err(io)? {
        let name = file.map_err(io)?.file_name();
        let text = name.to_string_lossy();
        let is_it =
            text.starts_with("Fun.c") && ![".hash", ".trace"].iter().any(|of| text.ends_with(of));
        if is_it {
            std::fs::copy(other.join(&name), ir.join(&name)).map_err(io)?;
        }
    }
    let archive = format!(
        "releases/download/v{more}/dep-{}.tar.gz",
        super::lean_target()
    );
    let archive = scratch.join(archive);
    std::fs::create_dir_all(archive.parent().expect("a directory")).map_err(io)?;
    lake(&at[0], &["pack", &archive.to_string_lossy()])
}

fn by_turns(
    (releases, dir): (&Path, &Path),
    (shares, turns): (Shares, &[Turn]),
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let [from, store] = ["from", "store"].map(|name| dir.join(name));
    for (file, text) in FILES {
        write(&from.join(file), text)?;
    }
    let is_released = |turn: &Turn| matches!(turn, Release(_));
    if turns.iter().any(is_released) {
        let release = format!(
            "preferReleaseBuild = true\nreleaseRepo = \"file://{}\"\n",
            crate::util::in_lean(releases)
        );
        write(&from.join(FILES[0].0), &(release + FILES[0].1))?;
    }
    let commits = |package: &str, text: &str| {
        let mut args: Vec<&str> = "-c user.name=t -c user.email=t@t -c commit.gpgsign=false"
            .split(' ')
            .collect();
        args.extend(["commit", "-q", "--allow-empty", "-m", text]);
        super::git(&from.join(package), &args)
    };
    for package in ["dep", "inc"] {
        let at = from.join(package);
        write(&at.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        write(&at.join(".gitignore"), "/.lake\n")?;
        super::git(&at, &["init", "-q", "-b", "main", "."])?;
        super::git(&at, &["add", "-A"])?;
        commits(package, package)?;
    }
    std::fs::create_dir_all(&store).map_err(|e| format!("{}: {e}", store.display()))?;
    // (each has a manifest of its own then, and the packages are there)
    let updates = || {
        for side in ["stock", "slean"] {
            let o = run_in(&dir.join(side), lake, &["update"], &[REFERENCE, sysroot])?;
            if o.code != 0 || !store.join(FILES[2].0).is_file() {
                return Err(format!(
                    "{shares:?}: lake update: exit {}\n{}{}",
                    o.code, o.out, o.err
                ));
            }
        }
        Ok(())
    };
    for side in ["stock", "slean"] {
        workspace(&dir.join(side), (&from, &store), shares)?;
    }
    updates()?;
    let mut wrong = Vec::new();
    let (mut more, mut is_open) = (0, true);
    // the last release, whose archive Lake downloads
    let mut release = None;
    // whose build of the store as it is now lies there
    let mut lies_there: Vec<Turn> = Vec::new();
    for (i, turn) in turns.iter().enumerate() {
        let side = match turn {
            Edit(n) => {
                more = *n;
                write(&store.join(FILES[2].0), &fun(*n))?;
                lies_there.clear();
                continue;
            }
            ReadOnly => {
                may_write(&store, false)?;
                if !is_closed(&store) {
                    return Err("whoever runs this may write anywhere, so it says nothing of a store that nobody may write to".into());
                }
                is_open = false;
                continue;
            }
            Release(n) => {
                let version = format!("v{n}");
                commits("dep", &version)?;
                super::git(&from.join("dep"), &["tag", &version])?;
                updates()?;
                release = Some(*n);
                continue;
            }
            Stock => "stock",
            Slean => "slean",
        };
        let what = format!("{shares:?}, {turns:?}, turn {i} ({turn:?})");
        let (at, env) = (
            dir.join(side),
            [if *turn == Stock { REFERENCE } else { sysroot }],
        );
        let before = files(&store)?;
        if release.is_some() {
            // (Lake does it by itself where nothing is built yet, and else for whoever asks)
            let o = run_in(&at, lake, &["build", "@dep:release"], &env)?;
            if o.code != 0 {
                wrong.push(format!(
                    "{what}: the release: exit {}\n{}{}",
                    o.code, o.out, o.err
                ));
            }
        }
        let built = run_in(&at, lake, &["build"], &env)?;
        let said = format!("{}{}", built.out, built.err);
        for program in ["program", "shows"] {
            let ran = run_in(
                &at,
                lake,
                &[
                    "env",
                    &format!(".lake/build/bin/{program}{}", std::env::consts::EXE_SUFFIX),
                ],
                &env,
            )?;
            // (stock Lake's program has the machine code of the archive, or of its C)
            let says = says(release.filter(|_| *turn == Stock).unwrap_or(more));
            let says = match program {
                "program" => says.as_str(),
                _ => says.lines().last().unwrap_or_default(),
            };
            if ran.code != 0 || ran.out.trim() != says.trim() {
                wrong.push(format!(
                    "{what}: {program}: exit {}\n{}{}\nand not\n{says}\n{said}",
                    ran.code, ran.out, ran.err
                ));
            }
        }
        // slean makes nothing of a module that stock Lake has built there, and no more does stock Lake behind it. (Of what slean has built stock Lake can take nothing.)
        let is_there = lies_there.contains(turn) || *turn == Slean && lies_there.contains(&Stock);
        // Of a package that was downloaded it makes each object itself, once.
        let mut made = made_there(&said);
        made.sort();
        let has_to: Vec<&str> = match (release, lies_there.last()) {
            (Some(_), last) if last != Some(&Slean) => OBJECTS_OF_DEP.to_vec(),
            _ => Vec::new(),
        };
        if release.is_some() {
            made.retain(|name| name.starts_with("Dep"));
        }
        let is_asked = match release {
            Some(_) => *turn == Slean,
            None => is_there,
        };
        if built.code != 0 || is_asked && made != has_to {
            wrong.push(format!(
                "{what}: exit {}, made there: {made:?}, and not {has_to:?}\n{said}",
                built.code
            ));
        }
        // and writes nothing there
        let after = files(&store)?;
        let others = after
            .iter()
            .filter(|(path, is)| before.get(*path) != Some(*is));
        let others: Vec<_> = others.map(|(path, _)| path).collect();
        if !others.is_empty() && (!is_open || is_there && release.is_none()) {
            wrong.push(format!("{what}: written there: {others:?}\n{said}"));
        }
        lies_there.push(*turn);
    }
    if !is_open {
        may_write(&store, true)?;
    }
    Ok(wrong)
}

/// Whether anybody may write to the files below `dir`.
fn may_write(dir: &Path, may: bool) -> Result<(), String> {
    let io = |e: std::io::Error| format!("{}: {e}", dir.display());
    let mut all = vec![dir.to_path_buf()];
    while let Some(at) = all.pop() {
        let md = std::fs::symlink_metadata(&at).map_err(io)?;
        if md.is_symlink() {
            continue;
        }
        let set = || {
            let mut how = md.permissions();
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt as _;
                how.set_mode(if may {
                    how.mode() | 0o200
                } else {
                    how.mode() & !0o222
                });
            }
            #[cfg(not(unix))]
            how.set_readonly(!may);
            std::fs::set_permissions(&at, how).map_err(io)
        };
        if may {
            set()?;
        }
        if md.is_dir() {
            for file in std::fs::read_dir(&at).map_err(io)? {
                all.push(file.map_err(io)?.path());
            }
        }
        if !may {
            set()?;
        }
    }
    Ok(())
}

/// Who runs with rights that no file's mode says (as an administrator) could write there all the same.
fn is_closed(dir: &Path) -> bool {
    std::fs::write(dir.join("dep/probe"), "").is_err()
}

/// A workspace that has its packages from the repositories in `from`, in the store.
fn workspace(dir: &Path, (from, store): (&Path, &Path), shares: Shares) -> Result<(), String> {
    let named = match shares {
        Shares::ByName => "packagesDir = \"../store\"\n",
        Shares::ByLink => "",
    };
    write(
        &dir.join("lakefile.toml"),
        &format!(
            "name = \"ws\"\ndefaultTargets = [\"program\", \"shows\"]\n{named}\n\
             [[lean_lib]]\nname = \"Lib\"\n\n\
             [[lean_exe]]\nname = \"program\"\nroot = \"Main\"\nsupportInterpreter = true\n\n\
             [[lean_exe]]\nname = \"shows\"\nroot = \"Shows\"\n\n{}",
            ["dep", "inc"]
                .map(|name| format!(
                    "[[require]]\nname = \"{name}\"\ngit = \"{}\"\nrev = \"main\"\n",
                    crate::util::in_lean(&from.join(name))
                ))
                .join("\n")
        ),
    )?;
    write(&dir.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    write(&dir.join("Lib.lean"), LIBRARY)?;
    write(&dir.join("Main.lean"), PROGRAM)?;
    write(
        &dir.join("Shows.lean"),
        "import Lib\ndef main : IO Unit := IO.println (both 3)\n",
    )?;
    if shares == Shares::ByLink {
        let at = dir.join(".lake");
        std::fs::create_dir_all(&at).map_err(|e| format!("{}: {e}", at.display()))?;
        let link = at.join("packages");
        crate::util::symlink_any(store, &link).map_err(|e| format!("{}: {e}", link.display()))?;
    }
    Ok(())
}
