//! Step 175 (spec 043 FR34): modules above a package in files of official Lean's own, as Mathlib's directory has its packages after `lake exe cache get`. Such a package
//! is known by the hashes of its files, as Lake knows it: a module above stays as it was where an edit in the project below changes nothing that it asked for, and
//! runs again where the package is another one, whoever built it. A file of the package that's written over while a module reads it, so that nobody knows which of the two that one has read,
//! leaves no record.

use super::{REFERENCE, run_in, write};
use std::path::{Path, PathBuf};

/// The package's modules: of the module system and not. `ask` runs a function of the package's.
const PACKAGE: [(&str, &str); 4] = [
    (
        "lakefile.toml",
        "name = \"dep\"\ndefaultTargets = [\"Dep\"]\n\n[[lean_lib]]\nname = \"Dep\"\n",
    ),
    ("Dep.lean", "import Dep.Plain\nimport Dep.Modern\n"),
    (
        "Dep/Plain.lean",
        "def dep (n : Nat) : Nat := n + 1\n@[simp] theorem dep_eq (n : Nat) : dep n = n + 1 := rfl\n",
    ),
    (
        "Dep/Modern.lean",
        "module\npublic def modern (n : Nat) : Nat := n + 2\npublic theorem modern_eq (n : Nat) : modern n = modern n := rfl\n",
    ),
];

const PROJECT: [(&str, &str); 6] = [
    (
        "lakefile.toml",
        "name = \"p\"\ndefaultTargets = [\"P\"]\n\n[[require]]\nname = \"dep\"\npath = \"dep\"\n\n[[lean_lib]]\nname = \"P\"\n",
    ),
    ("P.lean", "import P.C\nimport P.E\n"),
    (
        "P/B.lean",
        "import P.A\ntheorem b (n : Nat) : a n = n + 1 := by simp [a]\n#eval modern (a 1)\n",
    ),
    (
        "P/C.lean",
        "import P.B\ntheorem c (n : Nat) : a (a n) = n + 2 := by simp [a]\n#eval dep 3\n",
    ),
    (
        "P/D.lean",
        "module\npublic import Dep.Modern\npublic def d (n : Nat) : Nat := modern n\n",
    ),
    (
        "P/E.lean",
        "module\npublic import P.D\npublic def e (n : Nat) : Nat := d n + 1\ntheorem e_eq : e 1 = d 1 + 1 := rfl\n",
    ),
];

/// The project's module below `B` and `C`.
const A: &str = "import Dep\ndef a (n : Nat) : Nat := dep n\n";

/// Who builds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum By {
    /// Official Lake, the package alone.
    Official,
    Slean,
}

/// What runs again with one theorem more in `P.A`. Lean 4.33 and 4.34 write into a module which constants each theorem of its own is to be found by, and weigh these by how often all theorems
/// below name each (`prepareTriggers`, `symbolFrequency`). So a module with a theorem has asked for these counts, and `P` alone, which has none, stays. (On `main` the others stay, too.)
const WITH_A_THEOREM_MORE: &[&str] = &["P.A", "P.B", "P.C"];

/// What's done: a file gets a line more, or the package's files are written anew as they were; then somebody builds. And which of the project's modules slean runs then.
const DOES: [(&str, &str, By, &[&str]); 10] = [
    (
        "P/A.lean",
        "theorem a₁ : True := trivial\n",
        By::Slean,
        WITH_A_THEOREM_MORE,
    ),
    (
        "P/D.lean",
        "public theorem d₁ : True := trivial\n",
        By::Slean,
        &["P.D"],
    ),
    ("P/A.lean", "def a₂ : Nat := 3\n", By::Slean, &["P.A"]),
    (
        "dep/Dep/Plain.lean",
        "theorem dep₁ : True := trivial\n",
        By::Official,
        &["P", "P.A", "P.B", "P.C"],
    ),
    (
        "P/A.lean",
        "theorem a₃ : True := trivial\n",
        By::Slean,
        WITH_A_THEOREM_MORE,
    ),
    ("", "", By::Official, &[]),
    (
        "P/A.lean",
        "theorem a₄ : True := trivial\n",
        By::Slean,
        WITH_A_THEOREM_MORE,
    ),
    (
        "dep/Dep/Modern.lean",
        "public theorem dep₂ : True := trivial\n",
        By::Official,
        &["P", "P.A", "P.B", "P.C", "P.D", "P.E"],
    ),
    (
        "P/D.lean",
        "public def d₂ : Nat := 3\n",
        By::Slean,
        &["P.D"],
    ),
    (
        "dep/Dep/Plain.lean",
        "theorem dep₃ : True := trivial\n",
        By::Slean,
        &["P", "P.A", "P.B", "P.C"],
    ),
];

struct Ws<'a> {
    dir: PathBuf,
    lake: &'a Path,
    sysroot: (&'a str, &'a str),
}

impl Ws<'_> {
    fn begin(&self) -> Result<(), String> {
        let files = |dir: &str, all: &[(&str, &str)]| {
            let toolchain = ("lean-toolchain", crate::util::TOOLCHAIN_FILE);
            let mut all = all.iter().chain([&toolchain]);
            all.try_for_each(|(name, text)| write(&self.dir.join(dir).join(name), text))
        };
        files("dep", &PACKAGE)?;
        files("", &PROJECT)?;
        write(&self.dir.join("P/A.lean"), A)?;
        self.official()
    }

    fn official(&self) -> Result<(), String> {
        let o = run_in(
            &self.dir.join("dep"),
            "lake".as_ref(),
            &["build"],
            &[REFERENCE],
        )?;
        (o.code == 0)
            .then_some(())
            .ok_or_else(|| format!("official Lake ends with {}:\n{}{}", o.code, o.out, o.err))
    }

    /// slean builds the project: which of its modules it runs. `debug`: what `SLEAN_DEBUG` says.
    fn builds(&self, debug: &str) -> Result<Vec<String>, String> {
        let env = [self.sysroot, ("SLEAN_DEBUG", debug)];
        let o = run_in(&self.dir, self.lake, &["build", "--no-ansi"], &env)?;
        let said = format!("{}{}", o.out, o.err);
        if o.code != 0 || said.contains("and wrongly") {
            return Err(format!("`lake build` ends with {}:\n{said}", o.code));
        }
        let built = said
            .lines()
            .filter_map(|l| l.split_once(" Built ")?.1.split(' ').next());
        let mut built: Vec<String> = built
            .filter(|m| !m.starts_with("Dep"))
            .map(String::from)
            .collect();
        built.sort();
        Ok(built)
    }

    /// The package's files, each as it was, but by another number and of a later time.
    fn anew(&self) -> Result<(), String> {
        let lib = self.dir.join("dep/.lake/build/lib/lean");
        let e = |e: std::io::Error| format!("{}: {e}", lib.display());
        for dir in [lib.clone(), lib.join("Dep")] {
            for file in std::fs::read_dir(&dir)
                .map_err(e)?
                .flatten()
                .map(|f| f.path())
            {
                if file.is_file() {
                    let bytes = std::fs::read(&file).map_err(e)?;
                    std::fs::remove_file(&file).map_err(e)?;
                    std::fs::write(&file, bytes).map_err(e)?;
                }
            }
        }
        Ok(())
    }

    fn does(&self, wrong: &mut Vec<String>) -> Result<(), String> {
        self.begin()?;
        let all = ["P", "P.A", "P.B", "P.C", "P.D", "P.E"];
        let first = self.builds("none-again")?;
        if first != all {
            wrong.push(format!("the first build runs {first:?}"));
        }
        for (i, (file, more, by, runs)) in DOES.into_iter().enumerate() {
            match file {
                "" => self.anew()?,
                file => {
                    let file = self.dir.join(file);
                    let was = std::fs::read_to_string(&file).map_err(|e| e.to_string())?;
                    write(&file, &(was + more))?;
                    if by == By::Official {
                        self.official()?;
                    }
                }
            }
            let ran = self.builds("none-again")?;
            if ran != runs {
                wrong.push(format!(
                    "{i}, {by:?} builds with {file:?} longer: slean runs {ran:?}, not {runs:?}"
                ));
            }
        }
        // (and each that would stay is built to see, and is what it was)
        write(
            &self.dir.join("P/A.lean"),
            &format!("{A}theorem a₅ : True := trivial\n"),
        )?;
        let ran = self.builds("all-again")?;
        if ran != ["P", "P.A", "P.B", "P.C"] {
            wrong.push(format!("where each is built to see, slean runs {ran:?}"));
        }
        Ok(())
    }
}

/// What is wrong with what `lake`, whose toolchain `sysroot` names, does then.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let mut wrong = Vec::new();
    let dir = scratch.join("p");
    Ws { dir, lake, sysroot }.does(&mut wrong)?;
    Ok(wrong)
}
