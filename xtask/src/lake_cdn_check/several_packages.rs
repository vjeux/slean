//! Step 15 of `lake-cdn-check` (spec 035 FR22, spec 017 FR80): an object that holds the modules of several packages lies in
//! the directory of each, as Mathlib's does in those of Aesop, Batteries and the others that it requires. Whoever looks for a
//! module along the search path, as `lake env` sets it, finds what stock Lean finds, whatever was built there since.

use super::{Outcome, git, run_in, same, write};
use std::path::{Path, PathBuf};

/// The package that the other one requires.
const BASE: &str = "base";

/// What the package `upper` is made of: the second module of it, which states `n`, and has more declarations.
fn upper_more(n: u32, more: &str) -> String {
    format!("import Base.Data\n\ndef Upper.n : Nat := Base.n + {n}\n{more}")
}

/// A theorem that states `False` and has no proof of it, put into the module without a check.
const FORGED: &str = "import Lean
open Lean Elab Command

run_cmd liftCoreM do
  let decl : Declaration := .thmDecl
    { name := `forged, levelParams := [], type := .const ``False [], value := .const ``True.intro [] }
  match (← getEnv).addDeclCore 0 1000 decl none (doCheck := false) with
  | .ok env => setEnv env
  | .error _ => throwError \"not added\"

def Upper.n : Nat := 0
";

/// Every module that the search path has, without Lean's own, and where some are.
const LIST: &str = "import Lean.Util.Path
open Lean

def main : IO Unit := do
  let path ← searchPathRef.get
  let here := (← IO.currentDir).toString
  let files := (← path.findAllWithExt \"olean\").map (·.toString)
  for file in (files.filter (·.startsWith here)).qsort (· < ·) do
    IO.println file
  for m in [`Upper, `Upper.More, `Upper.Extra, `Upper.Nothing, `Base.Data, `Nowhere] do
    try
      let file ← findOLean m
      IO.println s!\"{m}: {file} {← file.pathExists}\"
    catch e => IO.println s!\"{m}: {(toString e).takeWhile (· != '\\n')}\"
";

/// A program that imports the modules itself.
const SHOW: &str = "import Lean
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Upper.More }, { module := `Base.Data }] {}
  for c in [`Base.n, `Upper.n, `Upper.added] do
    let value := env.find? c |>.bind (·.value?)
    IO.println s!\"{c}: {value.map toString}\"
";

fn package(name: &str, root: &str, more: &str) -> String {
    format!(
        "name = \"{name}\"\ndefaultTargets = [\"{root}\"]\n\n{more}[[lean_lib]]\nname = \"{root}\"\n\
         globs = [\"{root}\", \"{root}.+\"]\n"
    )
}

fn require(name: &str, repository: &Path, rev: &str) -> String {
    let git = repository.display();
    format!("[[require]]\nname = \"{name}\"\ngit = \"{git}\"\nrev = \"{rev}\"\n\n")
}

/// A package's repository in `dir`, of `files`; its revision.
fn repository(dir: &Path, files: &[(&str, String)]) -> Result<String, String> {
    write(&dir.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    for (file, text) in files {
        write(&dir.join(file), text)?;
    }
    git(dir, &["init", "-q", "-b", "main", "."])?;
    git(dir, &["add", "-A"])?;
    git(dir, &["commit", "-q", "-m", "first"])?;
    git(dir, &["rev-parse", "HEAD"])
}

/// What differs between `lake` with the packages installed and `reference`, stock Lake that builds them.
pub(super) fn wrong(
    lake: &Path,
    reference: &Path,
    toolchain: &Path,
    scratch: &Path,
) -> Result<Vec<String>, String> {
    let scratch = scratch.join("several");
    let (base, upper) = (scratch.join("base"), scratch.join("upper"));
    let data = |n: u32| format!("def Base.n : Nat := {n}\n");
    repository(
        &base,
        &[
            ("lakefile.toml", package(BASE, "Base", "")),
            ("Base.lean", "import Base.Data\n".into()),
            ("Base/Data.lean", data(10)),
        ],
    )?;
    let rev = repository(
        &upper,
        &[
            (
                "lakefile.toml",
                package("upper", "Upper", &require(BASE, &base, "main")),
            ),
            ("Upper.lean", "import Upper.More\n".into()),
            ("Upper/More.lean", upper_more(1, "")),
            ("Upper/Alone.lean", "def Upper.alone : Nat := 5\n".into()),
        ],
    )?;
    // One object of both packages, on a mirror of its own.
    let of = scratch.join("published");
    git(
        &scratch,
        &["clone", "-q", &upper.to_string_lossy(), "published"],
    )?;
    let up = run_in(&of, reference, &["update"], &[])?;
    if up.code != 0 {
        return Err(format!("lake update: {}{}", up.out, up.err));
    }
    let project = format!("upper@{rev}");
    let out = scratch.join("out");
    let (object, lake_files) = crate::cdn::build_project(&of, toolchain, &project, &out)?;
    let mirror = scratch.join("mirror");
    let published = [
        "publish".to_string(),
        "--mirror".into(),
        mirror.display().to_string(),
        "--object".into(),
        format!("{project}={}", object.display()),
        "--lake-files".into(),
        format!("{project}={}", lake_files.display()),
    ];
    crate::cdn::run(published.into_iter())?;
    let channel = std::fs::read_dir(&mirror)
        .map_err(|e| format!("{}: {e}", mirror.display()))?
        .flatten()
        .next()
        .ok_or("the mirror has no channel")?
        .path();
    let channel = format!("file://{}", channel.display());

    // The project that requires them. It has a module `Upper.Extra` of its own, as people have in whose project something for
    // Mathlib is made: its directory comes after `upper`'s, where stock Lean looks for all of `Upper`.
    let template = scratch.join("template");
    write(
        &template.join("lean-toolchain"),
        crate::util::TOOLCHAIN_FILE,
    )?;
    write(
        &template.join("lakefile.toml"),
        &format!(
            "name = \"consumer\"\ndefaultTargets = [\"Consumer\", \"Extra\", \"show\"]\n\n{}\
             [[lean_lib]]\nname = \"Consumer\"\n\n[[lean_lib]]\nname = \"Extra\"\nglobs = [\"Upper.Extra\"]\n\n\
             [[lean_exe]]\nname = \"show\"\nroot = \"Show\"\n",
            require("upper", &upper, &rev)
        ),
    )?;
    for (file, text) in [
        (
            "Consumer.lean",
            "import Upper\n\ndef Consumer.n : Nat := Upper.n\n",
        ),
        (
            "Upper/Extra.lean",
            "import Upper.More\n\ndef Upper.extra : Nat := 1\n",
        ),
        ("Show.lean", SHOW),
        ("List.lean", LIST),
        (
            "Probe.lean",
            "import Upper\nimport Upper.Alone\n#eval (Base.n, Upper.n, Upper.alone)\n#check Upper.added\n\
             example : Upper.n = 11 := by native_decide\n",
        ),
    ] {
        write(&template.join(file), text)?;
    }
    let up = run_in(&template, reference, &["update"], &[])?;
    if up.code != 0 {
        return Err(format!("lake update: {}{}", up.out, up.err));
    }
    let copy = |name: &str| -> Result<PathBuf, String> {
        let d = scratch.join(name);
        super::copy_tree(&template, &d)?;
        Ok(d)
    };
    let (ours, theirs) = (copy("ours")?, copy("theirs")?);
    let (cache, log) = (scratch.join("cache"), scratch.join("cdn.log"));
    let (cache_s, log_s) = (
        cache.display().to_string(),
        format!("cdn={}", log.display()),
    );
    let sysroot = toolchain.display().to_string();
    let env = |cdn| {
        [
            ("SLEAN_CDN", cdn),
            ("SLEAN_LOG", log_s.as_str()),
            ("XDG_CACHE_HOME", cache_s.as_str()),
            ("LEAN_SYSROOT", sysroot.as_str()),
        ]
    };

    let (more, alone) = ("Upper/More.lean", "Upper/Alone.lean");
    let added = "theorem Upper.added : Upper.n = Base.n + 2 := rfl\n";
    // What changes, one after the other, with the module `Upper.More` as it's then, what `lake` does before the build, and
    // whether that may install.
    let changes: [(&str, String, &[&str], bool); 9] = [
        ("as installed", upper_more(1, ""), &[], true),
        ("a module edited", upper_more(2, added), &[], true),
        ("edited back", upper_more(1, ""), &[], true),
        ("a proof forged", FORGED.into(), &[], true),
        ("repaired", upper_more(3, ""), &[], true),
        (
            "a package cleaned, and built",
            upper_more(2, added),
            &["clean", "upper"],
            false,
        ),
        // (into both, over what was built in `upper`)
        (
            "the other cleaned, and installed",
            upper_more(2, added),
            &["clean", BASE],
            true,
        ),
        ("a file deleted", upper_more(2, added), &[], true),
        (
            "a package updated",
            upper_more(2, added),
            &["update", BASE],
            true,
        ),
    ];
    let mut wrong = Vec::new();
    let mut build = vec!["build", "Consumer", "Extra", "show", "Upper.Alone"];
    for (what, text, before, may_install) in changes {
        // (what was built of it stays)
        let deleted = what == "a file deleted";
        if deleted {
            build = vec!["build"];
        }
        if what == "a package updated" {
            write(&base.join("Base/Data.lean"), &data(20))?;
            git(&base, &["commit", "-q", "-am", "second"])?;
        }
        let mut seen = Vec::new();
        for (ws, own) in [(&ours, true), (&theirs, false)] {
            let upper = ws.join(".lake/packages/upper");
            write(&upper.join(more), &text)?;
            if deleted {
                let file = upper.join(alone);
                std::fs::remove_file(&file).map_err(|e| format!("{}: {e}", file.display()))?;
            }
            let ours_s = env(if may_install { &channel } else { "0" });
            let (exe, env) = match own {
                true => (lake, &ours_s[..]),
                false => (reference, &[][..]),
            };
            let mut said = Vec::new();
            let commands = [
                before,
                &build,
                &["env", "lean", "Probe.lean"],
                &["env", "lean", "--run", "List.lean"],
                &["env", ".lake/build/bin/show"],
                &["env", "leanchecker", "Upper.More"],
                &["env", "leanchecker", "Upper"],
                &["env", "leanchecker", "Base"],
                &["env", "leanchecker", "Consumer"],
            ];
            for args in commands.into_iter().filter(|args| !args.is_empty()) {
                let mut ran = run_in(ws, exe, args, env)?;
                // (stock Lean's `leanchecker` crashes now and then on modules of which one imports the other, as
                // `Upper` stands for, leanprover/lean4#17082: it is asked again. slean's never is.)
                for _ in 0..5 {
                    if !own && args.contains(&"leanchecker") && ran.code == 128 + 11 {
                        ran = run_in(ws, exe, args, env)?;
                    }
                }
                said.push((args.join(" "), ran));
            }
            seen.push(said);
        }
        // (what a build says is compared elsewhere: here one side installs)
        let says = |o: &Outcome| format!("exit {}\n{}{}", o.code, o.out, o.err);
        for ((args, a), (_, b)) in seen[0].iter().zip(&seen[1]) {
            // (two programs that fail alike say nothing of what they import)
            if args.ends_with("/show") && b.code != 0 {
                return Err(format!(
                    "{what}: stock Lean's own `lake {args}`: {}",
                    says(b)
                ));
            }
            let alike = match args.starts_with("env") {
                true => same(a, &ours, b, &theirs),
                false => a.code == b.code,
            };
            if !alike {
                let (a, b) = (says(a), says(b));
                wrong.push(format!(
                    "{what}: `lake {args}` with the packages installed: {a}as stock Lake built them: {b}"
                ));
            }
        }
    }
    let installed = std::fs::read_to_string(&log).unwrap_or_default();
    if installed.matches("; installed ").count() != 2 {
        wrong.push(format!("not installed twice:\n{installed}"));
    }
    Ok(wrong)
}
