//! Step 154 (spec 031 FR18): a package whose release is fetched and of which a part is built again, since it was edited or updated.
//! A module of it proves by `native_decide` what a function of a precompiled library gives, whose body no `.olean` shows: only what
//! the traces say of that library's code tells that it's another. As it came all of the package is the release's, nothing of it is built,
//! as with stock Lake. Whoever built what, a build after the change must end as one from
//! nothing does. (Not as stock Lake's: that keeps the proof where the function is in a library that isn't precompiled itself, below
//! one that is.)

use super::{Outcome, REFERENCE, copy_tree, git, lean_target, run_in, write};
use crate::util::in_lean;
use std::path::{Path, PathBuf};

const F: &str = "module\npublic def f (n : Nat) : Nat := n + 1\n";
const MID: &str = "module\npublic import Dep\npublic def g (n : Nat) : Nat := f n\n";
const PRECOMPILED: &str = " where\n  precompileModules := true";

/// The module that proves, by `via` of the module `of`, what `f 1` is.
pub(super) fn proved(of: &str, via: &str) -> String {
    format!(
        "module\npublic import {of}\n@[expose] public def h : Nat := {via} 1\npublic theorem proved : h = 2 := by native_decide\n"
    )
}

/// How the function becomes another one.
#[derive(Clone, Copy, PartialEq)]
enum Change {
    /// Its file is edited where the package lies.
    Edit,
    /// The package is updated to a commit without a release.
    Update,
    /// The package is updated to a commit whose release, without the library and the proof, is unpacked over the first one.
    Over,
}

struct Case {
    name: &'static str,
    /// Its libraries, and what each has in the lakefile after its name.
    libraries: &'static [(&'static str, &'static str)],
    /// Its files, the one that changes first.
    files: Vec<(&'static str, String)>,
    /// The module and the function that its proof goes by.
    by: (&'static str, &'static str),
    change: Change,
    /// Whether the package is one of Reservoir's, its build that one's.
    reservoir: bool,
}

const TWO: &[(&str, &str)] = &[("Dep", PRECOMPILED), ("Proved", "")];

fn cases() -> Vec<Case> {
    let whole = || {
        let files = vec![
            ("Dep.lean", F.to_string()),
            ("Proved.lean", proved("Dep", "f")),
        ];
        (("Dep", "f"), files)
    };
    let above = || {
        let files = vec![
            ("Dep.lean", F.to_string()),
            ("Mid.lean", MID.into()),
            ("Proved.lean", proved("Mid", "g")),
        ];
        (("Mid", "g"), files)
    };
    let case = |name, libraries, (by, files), change| Case {
        name,
        libraries,
        files,
        by,
        change,
        reservoir: false,
    };
    vec![
        case("the library", TWO, whole(), Change::Edit),
        case("the library, by an update", TWO, whole(), Change::Update),
        case(
            "the library, by another release",
            TWO,
            whole(),
            Change::Over,
        ),
        Case {
            reservoir: true,
            ..case("the library, Reservoir's build", TWO, whole(), Change::Edit)
        },
        // the proof is in the library itself, which is loaded module by module there
        case(
            "a module of the library itself",
            TWO,
            (
                ("Dep.Low", "f"),
                vec![
                    ("Dep/Low.lean", F.to_string()),
                    ("Dep.lean", proved("Dep.Low", "f")),
                    ("Proved.lean", "module\npublic import Dep\n".into()),
                ],
            ),
            Change::Edit,
        ),
        case(
            "a module of the library itself, through another",
            TWO,
            (
                ("Dep.Mid", "g"),
                vec![
                    ("Dep/Low.lean", F.to_string()),
                    ("Dep/Mid.lean", MID.replace("import Dep", "import Dep.Low")),
                    ("Dep.lean", proved("Dep.Mid", "g")),
                    ("Proved.lean", "module\npublic import Dep\n".into()),
                ],
            ),
            Change::Edit,
        ),
        case(
            "a library that the loaded one is linked to",
            &[("Dep", PRECOMPILED), ("Mid", PRECOMPILED), ("Proved", "")],
            above(),
            Change::Edit,
        ),
        case(
            "a library below the loaded one that isn't precompiled",
            &[("Dep", ""), ("Mid", PRECOMPILED), ("Proved", "")],
            above(),
            Change::Edit,
        ),
    ]
}

/// The user's modules: `Before` and `Mine` build with the function as it was; `Use` proves `False` where a proof stayed that is wrong
/// now, and `UseMine` where the user's own did.
pub(super) const FALSE: &str = "theorem other : h = 3 := by native_decide\ntheorem no : False := by have p := proved; rw [other] at p; contradiction\n#print axioms no\n";
pub(super) const PROVES: &str = "'no' depends on axioms";

struct Workspace<'a> {
    dir: PathBuf,
    lake: &'a Path,
    env: Vec<(&'a str, &'a str)>,
}

impl Workspace<'_> {
    fn lake(&self, args: &[&str]) -> Result<Outcome, String> {
        run_in(&self.dir, self.lake, args, &self.env)
    }

    fn lakefile(&self, dep: &Path, rev: &str) -> Result<(), String> {
        let libraries = ["Use", "UseMine", "Before", "Mine"]
            .map(|l| format!("\n[[lean_lib]]\nname = \"{l}\"\n"));
        let text = format!(
            "name = \"root\"\ndefaultTargets = [\"Use\"]\n\n[[require]]\nname = \"dep\"\ngit = \"{}\"\nrev = \"{rev}\"\n{}",
            in_lean(dep),
            libraries.concat()
        );
        write(&self.dir.join("lakefile.toml"), &text)
    }
}

/// The lines that say that a module of the package was built, of those named.
fn built(o: &Outcome, module: &str) -> bool {
    let line = format!("Built {module} ");
    format!("{}{}\n", o.out, o.err)
        .replace('\n', " \n")
        .contains(&line)
}

pub(super) fn said(o: &Outcome) -> String {
    format!("exit {}:\n{}{}", o.code, o.out, o.err)
}

/// What a build says that went wrong: its exit code and its error lines.
pub(super) fn errors(o: &Outcome) -> (i32, Vec<String>) {
    let all = format!("{}{}", o.out, o.err);
    let mut lines: Vec<String> = all
        .lines()
        .filter(|l| l.starts_with("error: "))
        .map(String::from)
        .collect();
    lines.sort();
    (o.code, lines)
}

impl Case {
    /// The package at `v1` with its release, as stock Lake packs it; and at `v2`, with the function changed.
    fn package(
        &self,
        dep: &Path,
        repo: &Path,
        (lake, env): (&Path, (&str, &str)),
    ) -> Result<(), String> {
        let release = format!(
            "  preferReleaseBuild := true\n  releaseRepo := \"file://{}\"\n",
            in_lean(repo)
        );
        let release = if self.reservoir { "" } else { &release };
        let libraries: Vec<String> = self
            .libraries
            .iter()
            .map(|(name, has)| format!("@[default_target]\nlean_lib {name}{has}\n"))
            .collect();
        let lakefile = format!(
            "import Lake\nopen Lake DSL\npackage dep where\n  version := v!\"1.0.0\"\n{release}\n{}",
            libraries.concat()
        );
        write(&dep.join("lakefile.lean"), &lakefile)?;
        for (file, text) in &self.files {
            write(&dep.join(file), text)?;
        }
        write(&dep.join(".gitignore"), "/.lake\n")?;
        git(dep, &["init", "-q"])?;
        let commit = |version: &str| {
            let commit = [
                "-c",
                "user.name=t",
                "-c",
                "user.email=t@t",
                "commit",
                "-qm",
                version,
            ];
            let all = [&["add", "-A"][..], &commit, &["tag", version]];
            all.iter().try_for_each(|args| git(dep, args))
        };
        let pack = |version: &str, targets: &[&str]| {
            let archive = match self.reservoir {
                true => repo.join("packages/leanprover-community/dep/barrel"),
                false => repo.join(format!(
                    "releases/download/{version}/dep-{}.tar.gz",
                    lean_target()
                )),
            };
            std::fs::create_dir_all(archive.parent().expect("a directory"))
                .map_err(|e| e.to_string())?;
            let _ = std::fs::remove_dir_all(dep.join(".lake"));
            let archive = archive.to_string_lossy().into_owned();
            for args in [[&["build"], targets].concat(), vec!["pack", &archive]] {
                let o = run_in(dep, lake, &args, &[env, REFERENCE])?;
                if o.code != 0 {
                    return Err(format!("stock `lake {}`: {}", args[0], said(&o)));
                }
            }
            Ok(())
        };
        commit("v1")?;
        pack("v1", &[])?;
        write(&dep.join(self.files[0].0), &changed())?;
        commit("v2")?;
        match self.change {
            Change::Over => pack("v2", &["Dep"]),
            _ => Ok(()),
        }
    }

    fn wrong(&self, scratch: &Path, lake: &Path, env: (&str, &str)) -> Result<Vec<String>, String> {
        let (dep, repo) = (scratch.join("dep"), scratch.join("repo"));
        self.package(&dep, &repo, (lake, env))?;
        let home = scratch.join("home");
        std::fs::create_dir_all(&home).map_err(|e| e.to_string())?;
        let (home, api) = (
            home.to_string_lossy().into_owned(),
            format!("file://{}", in_lean(&repo)),
        );
        let ws = Workspace {
            dir: scratch.join("ws"),
            lake,
            env: vec![
                env,
                ("HOME", &home),
                ("XDG_CACHE_HOME", &home),
                ("RESERVOIR_API_URL", &api),
                ("SLEAN_CDN", "0"),
            ],
        };
        ws.lakefile(&dep, "v1")?;
        // (the user's proof runs what the package's does)
        let (of, via) = self.by;
        let mine = proved(of, via);
        for (file, text) in [
            (
                "Before.lean",
                "import Proved\n#print axioms proved\n".to_string(),
            ),
            ("Mine.lean", mine),
            ("Use.lean", format!("import Proved\n{FALSE}")),
            ("UseMine.lean", format!("import Mine\n{FALSE}")),
        ] {
            write(&ws.dir.join(file), &text)?;
        }
        let update = ws.lake(&["update"])?;
        if update.code != 0 {
            return Err(format!("`lake update`: {}", said(&update)));
        }
        if self.reservoir {
            // (Lake asks Reservoir for the build of a package that has a scope)
            let manifest = ws.dir.join("lake-manifest.json");
            let text = std::fs::read_to_string(&manifest).map_err(|e| e.to_string())?;
            write(
                &manifest,
                &text.replace("\"scope\": \"\"", "\"scope\": \"leanprover-community\""),
            )?;
        }
        let mut wrong = Vec::new();
        let before = ws.lake(&["build", "Before", "Mine"])?;
        let marker = ws.dir.join(".lake/packages/dep/.lake/build/.slean-archive");
        // (what loads precompiled code is the release's, too: Lake would record the same library of what's there)
        let modules = self
            .files
            .iter()
            .map(|(file, _)| file.trim_end_matches(".lean"));
        let mut modules = modules.map(|m| m.replace('/', "."));
        if before.code != 0 || !marker.is_file() || modules.any(|m| built(&before, &m)) {
            wrong.push(format!(
                "{}: with the release, {}",
                self.name,
                said(&before)
            ));
        }
        let again = ws.lake(&["build", "Before", "Mine", "--no-build"])?;
        if again.code != 0 {
            wrong.push(format!(
                "{}: it isn't up to date after that, {}",
                self.name,
                said(&again)
            ));
        }
        let updates = match self.change {
            Change::Edit => {
                write(
                    &ws.dir.join(".lake/packages/dep").join(self.files[0].0),
                    &changed(),
                )?;
                vec![]
            }
            Change::Update => vec![vec!["update"]],
            Change::Over => vec![vec!["update"], vec!["build", "@dep:release"]],
        };
        if !updates.is_empty() {
            ws.lakefile(&dep, "v2")?;
        }
        for args in updates {
            let o = ws.lake(&args)?;
            if o.code != 0 {
                return Err(format!(
                    "{}: `lake {}`: {}",
                    self.name,
                    args.join(" "),
                    said(&o)
                ));
            }
        }
        for target in ["Use", "UseMine"] {
            let after = ws.lake(&["build", target])?;
            let bare = scratch.join(format!("bare-{target}"));
            copy_tree(&ws.dir, &bare)?;
            for made in [".lake/build", ".lake/packages/dep/.lake"] {
                let _ = std::fs::remove_dir_all(bare.join(made));
            }
            // (no release: what is built then is built here)
            let nowhere = format!("file://{}/nowhere", in_lean(scratch));
            let mut env = ws.env.clone();
            env.retain(|(name, _)| *name != "RESERVOIR_API_URL");
            env.push(("RESERVOIR_API_URL", &nowhere));
            let from_nothing = Workspace {
                dir: bare,
                lake,
                env,
            };
            for file in ["lakefile.lean", self.files[0].0] {
                let at = from_nothing.dir.join(".lake/packages/dep").join(file);
                let text = std::fs::read_to_string(&at).map_err(|e| e.to_string())?;
                write(
                    &at,
                    &text.replace("preferReleaseBuild := true", "preferReleaseBuild := false"),
                )?;
            }
            let from_nothing = from_nothing.lake(&["build", target])?;
            let proves =
                |o: &Outcome| o.code == 0 || format!("{}{}", o.out, o.err).contains(PROVES);
            if proves(&from_nothing) {
                return Err(format!(
                    "{}: from nothing `{target}` proves `False`: {}",
                    self.name,
                    said(&from_nothing)
                ));
            }
            if proves(&after) || errors(&after) != errors(&from_nothing) {
                wrong.push(format!(
                    "{}: after the change `{target}`: {}\nfrom nothing: {}",
                    self.name,
                    said(&after),
                    said(&from_nothing)
                ));
            }
        }
        Ok(wrong)
    }
}

fn changed() -> String {
    F.replace("n + 1", "n + 2")
}

/// What is wrong.
pub(super) fn wrong(scratch: &Path, lake: &Path, env: (&str, &str)) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let cases = cases();
    let of = |case: &Case| {
        let dir = scratch.join(case.name.replace([' ', ',', '\''], "-"));
        case.wrong(&dir, lake, env)
            .map_err(|e| format!("{}: {e}", case.name))
    };
    let said = crate::util::par_map(&cases, cases.len(), of);
    Ok(said.into_iter().collect::<Result<Vec<_>, _>>()?.concat())
}
