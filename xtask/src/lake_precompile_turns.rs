//! spec 015 FR76, for `cargo xtask lake-precompile-check`: a module whose imports are precompiled
//! is built again whenever the code that runs for it changes, as with stock Lake. One workspace is
//! built in turns by slean's `lake`, by it with `SLEAN_TUNE=precompile=memory` and by stock's, while
//! `precompileModules` is turned on and off and the sources are edited; after each step the values
//! the build reports must be those stock computes for the same files from nothing.

use crate::util::par_map;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

/// What a sequence changes in the workspace's files: libraries that precompile their modules, and
/// the numbers their `builtin_initialize`s multiply by.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Files {
    /// `precompileModules` of the library `P`, of its importers' (`U`), of the required package
    /// `dep`, and of the library `D` in it.
    p: bool,
    u: bool,
    dep: bool,
    d: bool,
    /// The factors in `P`, in `P.R` (a module file, where only its private code has it) and in `D`.
    p_by: u32,
    r_by: u32,
    d_by: u32,
}

const FIRST: Files = Files {
    p: false,
    u: false,
    dep: false,
    d: false,
    p_by: 10,
    r_by: 10,
    d_by: 10,
};

/// Who builds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum By {
    Slean,
    /// slean, the libraries run from their modules' IR (spec 015 FR85).
    Memory,
    Stock,
}
use By::{Memory, Slean, Stock};

/// A step: who builds, what changes first, and what is built.
type Step = (By, fn(&mut Files), &'static str);

const SEQUENCES: &[(&str, &[Step])] = &[
    (
        "off, on, off, on",
        &[
            (Slean, |_| (), "U"),
            (Slean, |f| f.p = true, "U"),
            (Slean, |f| f.p = false, "U"),
            (Slean, |f| f.p = true, "U"),
        ],
    ),
    (
        "in a required package, its library",
        &[
            (Slean, |f| f.d = true, "U"),
            (Slean, |f| f.d = false, "U"),
            (Slean, |f| f.d = true, "U"),
        ],
    ),
    (
        "in a required package, all of it",
        &[
            (Slean, |f| f.dep = true, "U"),
            (Slean, |f| f.dep = false, "U"),
            (Slean, |f| f.dep = true, "U"),
        ],
    ),
    (
        "in the importers' library",
        &[
            (Slean, |f| f.u = true, "U"),
            (Slean, |f| f.u = false, "U"),
            (Slean, |f| f.u = true, "U"),
        ],
    ),
    (
        "private code edited",
        &[
            (Slean, |f| (f.p, f.d) = (true, true), "U"),
            (Slean, |f| f.r_by = 20, "U"),
            (Slean, |f| (f.p_by, f.d_by) = (20, 20), "U"),
            (Slean, |f| f.r_by = 10, "U"),
        ],
    ),
    (
        "stock on, slean off, stock on",
        &[
            (Stock, |f| f.p = true, "U"),
            (Slean, |_| (), "U"),
            (Slean, |f| f.p = false, "U"),
            (Stock, |f| f.p = true, "U"),
            (Slean, |f| f.r_by = 20, "U"),
        ],
    ),
    (
        "slean on, stock off, slean on",
        &[
            (Slean, |f| f.p = true, "U"),
            (Stock, |f| f.p = false, "U"),
            (Slean, |f| f.p = true, "U"),
        ],
    ),
    (
        "stock on, an edit while off, slean on",
        &[
            (Stock, |f| f.p = true, "U"),
            (Slean, |f| (f.p, f.r_by) = (false, 20), "P"),
            (Slean, |f| f.p = true, "U"),
            (Stock, |f| f.r_by = 10, "U"),
        ],
    ),
    (
        "from the IR, from files, from the IR",
        &[
            (Memory, |f| f.p = true, "U"),
            (Slean, |f| f.r_by = 20, "U"),
            (Memory, |f| f.r_by = 30, "U"),
            (Slean, |_| (), "U"),
        ],
    ),
    (
        "from the IR, an edit while off, from files",
        &[
            (Memory, |f| f.p = true, "U"),
            (Slean, |f| (f.p, f.r_by) = (false, 20), "P"),
            (Slean, |f| f.p = true, "U"),
        ],
    ),
    (
        "from the IR on, off, on",
        &[
            (Memory, |f| f.p = true, "U"),
            (Memory, |f| (f.p, f.r_by) = (false, 20), "U"),
            (Memory, |f| (f.p, f.d) = (true, true), "U"),
            (Memory, |f| (f.p_by, f.r_by) = (20, 10), "U"),
        ],
    ),
];

/// The workspace: `U`'s modules read what the initializers of `P`, `P.R` and `D` did to references
/// of libraries that are never precompiled, one of them (`V`) through a module of such a library.
fn write(ws: &Path, f: &Files) -> Result<(), String> {
    let on = |b: bool| {
        if b { "precompileModules = true\n" } else { "" }
    };
    let library = |name: &str, roots: &str, b: bool| {
        format!(
            "\n[[lean_lib]]\nname = \"{name}\"\nroots = [{roots}]\n{}",
            on(b)
        )
    };
    let by = |r: &str, by: u32| format!("builtin_initialize {r}.modify (· * {by})\n");
    let files = [
        (
            "lakefile.toml",
            format!(
                "name = \"turns\"\n\n[[require]]\nname = \"dep\"\npath = \"dep\"\n{}{}{}",
                library("P", "\"P\"", f.p),
                library("M", "\"M\"", false),
                library("U", "\"U\", \"V\", \"W\", \"X\"", f.u),
            ),
        ),
        (
            "dep/lakefile.toml",
            format!(
                "name = \"dep\"\n{}\n[[require]]\nname = \"refs\"\npath = \"../refs\"\n{}",
                on(f.dep),
                library("D", "\"D\"", f.d)
            ),
        ),
        (
            "refs/lakefile.toml",
            format!("name = \"refs\"\n{}", library("Refs", "\"Refs\"", false)),
        ),
        (
            "refs/Refs.lean",
            "module\npublic initialize p : IO.Ref Nat ← IO.mkRef 1\npublic initialize r : IO.Ref Nat ← IO.mkRef 1\npublic initialize d : IO.Ref Nat ← IO.mkRef 1\n"
                .into(),
        ),
        ("P.lean", format!("import Refs\nimport P.R\n{}", by("p", f.p_by))),
        (
            "P/R.lean",
            format!(
                "module\npublic import Refs\n{}public def ofR : IO Nat := r.get\n",
                by("r", f.r_by)
            ),
        ),
        ("dep/D.lean", format!("import Refs\n{}", by("d", f.d_by))),
        ("M.lean", "import P\ndef viaM : IO Nat := return (← p.get) + 1000\n".into()),
        ("U.lean", "import P\n#eval p.get\n".into()),
        ("V.lean", "import M\n#eval viaM\n".into()),
        ("W.lean", "import D\n#eval d.get\n".into()),
        ("X.lean", "module\nmeta import P.R\n#eval ofR\n".into()),
    ];
    for (name, text) in files {
        let path = ws.join(name);
        if std::fs::read_to_string(&path).is_ok_and(|t| t == text) {
            continue;
        }
        std::fs::create_dir_all(path.parent().expect("a file's directory"))
            .and_then(|()| std::fs::write(&path, text))
            .map_err(|e| format!("{}: {e}", path.display()))?;
    }
    Ok(())
}

/// The toolchains' `lake`s.
struct Lakes<'a> {
    slean: &'a Path,
    stock: &'a Path,
}

impl Lakes<'_> {
    /// `lake build TARGET` in `dir`'s workspace: the values its modules report, new or replayed.
    fn build(&self, dir: &Path, by: By, target: &str) -> Result<BTreeSet<String>, String> {
        let lake = if by == Stock { self.stock } else { self.slean };
        let sysroot = lake
            .parent()
            .and_then(Path::parent)
            .ok_or("a toolchain's bin/lake")?;
        let mut cmd = Command::new(lake);
        cmd.args(["build", target])
            .current_dir(dir.join("ws"))
            .env("LEAN_SYSROOT", sysroot)
            .env("XDG_CACHE_HOME", dir.join("cache"))
            .env("SLEAN_CDN", "0")
            .env_remove("SLEAN_OFF")
            .env_remove("SLEAN_LOG")
            .env_remove("SLEAN_TUNE");
        if by == Memory {
            cmd.env("SLEAN_TUNE", "precompile=memory");
        }
        let o = cmd
            .output()
            .map_err(|e| format!("{}: {e}", lake.display()))?;
        let out = String::from_utf8_lossy(&o.stdout);
        if !o.status.success() {
            let err = String::from_utf8_lossy(&o.stderr);
            return Err(format!("lake build {target}: {}\n{out}{err}", o.status));
        }
        let values = out
            .lines()
            .filter(|l| l.starts_with("info: ") && l.contains(".lean:"));
        Ok(values.map(str::to_string).collect())
    }

    /// Runs `steps` in `dir`; `fresh` has stock's values of each state of the files.
    fn play(
        &self,
        dir: &Path,
        steps: &[Step],
        fresh: &BTreeMap<Files, Result<BTreeSet<String>, String>>,
    ) -> Result<(), String> {
        let mut files = FIRST;
        for (i, (by, change, target)) in steps.iter().enumerate() {
            change(&mut files);
            write(&dir.join("ws"), &files)?;
            let step = format!("step {} ({by:?} builds {target}, {files:?})", i + 1);
            let got = self
                .build(dir, *by, target)
                .map_err(|e| format!("{step}: {e}"))?;
            if *target != "U" {
                continue;
            }
            let want = fresh[&files]
                .as_ref()
                .map_err(|e| format!("stock, {files:?}: {e}"))?;
            if got != *want {
                return Err(format!("{step}:\n{got:?}\nstock from nothing:\n{want:?}"));
            }
        }
        Ok(())
    }
}

/// Runs every sequence under `scratch`: what differs from stock.
pub fn check(slean: &Path, stock: &Path, scratch: &Path) -> Vec<String> {
    let lakes = Lakes { slean, stock };
    let mut states = BTreeSet::new();
    for (_, steps) in SEQUENCES {
        let mut files = FIRST;
        for (_, change, target) in *steps {
            change(&mut files);
            if *target == "U" {
                states.insert(files.clone());
            }
        }
    }
    let states: Vec<(usize, Files)> = states.into_iter().enumerate().collect();
    let jobs = std::thread::available_parallelism().map_or(4, |n| n.get().div_ceil(4).min(16));
    let fresh = par_map(&states, jobs, |(i, files)| {
        let dir = scratch.join(format!("fresh-{i}"));
        let values = write(&dir.join("ws"), files).and_then(|()| lakes.build(&dir, Stock, "U"));
        (files.clone(), values)
    });
    let fresh: BTreeMap<_, _> = fresh.into_iter().collect();
    let sequences: Vec<(PathBuf, &(&str, &[Step]))> = SEQUENCES
        .iter()
        .enumerate()
        .map(|(i, s)| (scratch.join(format!("turns-{i}")), s))
        .collect();
    let results = par_map(&sequences, jobs, |(dir, (name, steps))| {
        let r = lakes.play(dir, steps, &fresh);
        r.err().map(|e| format!("precompileModules {name}: {e}"))
    });
    results.into_iter().flatten().collect()
}
