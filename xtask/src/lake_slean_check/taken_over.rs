//! Step 132 (spec 017 FR81): stock Lake takes over a module that slean's had built, and leaves none of its `.olean` files:
//! the build failed, or it took the module from its artifact cache, where the files stay. Stock Lean has no such module
//! then, and neither has slean, whoever looks and whatever the files' times say, until a build has made it again.

use super::{Outcome, REFERENCE, run_in, write};
use std::path::{Path, PathBuf};

/// Where the package says that Lake keeps its files. slean finds what Lake wrote for a module by the place of its `.olean`.
const PLACES: [&str; 4] = [
    "",
    "buildDir = \"out\"",
    "irDir = \"c\"",
    "leanLibDir = \"modules\"",
];

/// What stock Lake does, and whether the module's pack is then its package's, as an install leaves it (where Lake keeps the
/// files at its own places only).
const TIMES: [(&str, bool); 4] = [
    ("fails to build it", false),
    ("fails to build it", true),
    ("takes it from its cache", false),
    ("takes it from its cache", true),
];

/// Who looks for the module, each by `lake env`. (Lean's toolchain has no `leanexport` before v4.35.0, so there's none to
/// compare slean's with.)
const READERS: [&[&str]; 4] = [
    &["lean", "Use.lean"],
    &["leanchecker", "E.A"],
    &["leanchecker", "--fresh", "E.A"],
    &["lean", "--run", "Program.lean"],
];

/// A program that asks the search path for the module, and imports it.
const PROGRAM: &str = "import Lean
open Lean

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let files := (← (← searchPathRef.get).findAllWithExt \"olean\").map (·.toString)
  let file := (← findOLean `E.A).toString
  IO.println s!\"{files.contains file}, {← System.FilePath.pathExists file}\"
  let env ← importModules #[{ module := `E.A }] {}
  IO.println s!\"{env.contains `f}\"
";

/// What is wrong with what each reader says, slean's beside stock Lean's.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let mut wrong = Vec::new();
    for (i, place) in PLACES.into_iter().enumerate() {
        for (j, (what, install)) in TIMES.into_iter().enumerate() {
            if install && !place.is_empty() {
                continue;
            }
            // (a directory's name is its package's)
            let of = Case {
                ws: scratch.join(format!("case-{i}-{j}")),
                lake,
                sysroot,
            };
            let found = of.wrong(place, what, install)?;
            let of = format!("{place:?}, installed {install}, stock Lake {what}");
            wrong.extend(found.into_iter().map(|w| format!("{of}: {w}")));
        }
    }
    Ok(wrong)
}

struct Case<'a> {
    ws: PathBuf,
    lake: &'a Path,
    sysroot: (&'a str, &'a str),
}

impl Case<'_> {
    fn run(&self, args: &[&str], stock: bool) -> Result<Outcome, String> {
        let cache = self.ws.join("cache").display().to_string();
        let who = if stock { REFERENCE } else { self.sysroot };
        let env = [("LAKE_CACHE_DIR", cache.as_str()), ("SLEAN_CDN", "0"), who];
        run_in(&self.ws, self.lake, args, &env)
    }

    /// `lake build` of a module that adds `n`, and of one that states it.
    fn build(&self, n: u32, more: &str, stock: bool) -> Result<Outcome, String> {
        let module = format!("def f (n : Nat) : Nat := n + {n}\n{more}");
        write(&self.ws.join("E/A.lean"), &module)?;
        // (another text each time, so that this one is built)
        let above =
            format!("import E.A\n-- {n}, {stock}\ntheorem right : f 0 = {n} := by decide\n");
        write(&self.ws.join("E/B.lean"), &above)?;
        self.run(&["build"], stock)
    }

    /// What each of [`READERS`] says otherwise than stock Lean, of a module that adds `n`, or that isn't there.
    fn read(&self, n: Option<u32>) -> Result<Vec<String>, String> {
        let one = |reader: &'static [&'static str]| -> Result<Option<String>, String> {
            let args = [&["env"], reader].concat();
            let ours = self.run(&args, false)?;
            let right = match n {
                // (stock Lean can't read what slean built)
                Some(n) => ours.code == 0 && (reader[0] != "lean" || says(&ours, n)),
                None => {
                    let stocks = self.run(&args, true)?;
                    if stocks.code == 0 {
                        return Err(format!("stock Lean's `{args:?}`: {}", text(&stocks)));
                    }
                    ours.code == stocks.code && text(&ours) == text(&stocks)
                }
            };
            Ok((!right).then(|| format!("{n:?}, {}: {}", reader.join(" "), text(&ours))))
        };
        let said: Vec<_> = slean_base::sync::scope(|s| {
            let all = READERS.map(|reader| s.spawn(move || one(reader)));
            let ended =
                |t: slean_base::thread::ScopedJoinHandle<'_, _>| t.join().unwrap_or(Ok(None));
            all.into_iter().map(ended).collect()
        });
        let said = said.into_iter().collect::<Result<Vec<_>, String>>()?;
        Ok(said.into_iter().flatten().collect())
    }

    fn wrong(&self, place: &str, what: &str, install: bool) -> Result<Vec<String>, String> {
        let ws = &self.ws;
        let config = format!(
            "name = \"e\"\ndefaultTargets = [\"E\"]\nenableArtifactCache = true\n{place}\n\n\
             [[lean_lib]]\nname = \"E\"\nglobs = [\"E.+\"]\n"
        );
        for (file, text) in [
            ("lean-toolchain", crate::util::TOOLCHAIN_FILE),
            ("lakefile.toml", &config),
            ("Use.lean", "import E.A\n#eval f 0\n"),
            ("Program.lean", PROGRAM),
        ] {
            write(&ws.join(file), text)?;
        }
        let built = |o: Outcome| match o.code {
            0 => Ok(()),
            _ => Err(format!("`lake build`: {}", text(&o))),
        };
        built(self.build(2, "", true)?)?;
        built(self.build(3, "", false)?)?;
        if install {
            crate::pack_package::gather(&ws.join(".lake/build"), &name(ws))?;
        }
        // Times say nothing: here what Lake wrote before is the last, as a copy may leave it, and below what it wrote since
        // is the first.
        for file in files(ws, &["trace", "json"])? {
            touch(&file, 1)?;
        }
        let mut wrong = self.read(Some(3))?;
        match what {
            "fails to build it" => {
                let o = self.build(4, "example : f 0 = 3 := by decide\n", true)?;
                if o.code == 0 {
                    return Err("stock Lake built a module with an error".into());
                }
            }
            _ => built(self.build(2, "", true)?)?,
        }
        for file in files(ws, &["slean"])? {
            touch(&file, 2)?;
        }
        wrong.extend(self.read(None)?);
        built(self.build(5, "", false)?)?;
        wrong.extend(self.read(Some(5))?);
        Ok(wrong)
    }
}

/// Whether a program or a file says that the module is there, and adds `n`.
fn says(o: &Outcome, n: u32) -> bool {
    o.out.lines().any(|l| l == n.to_string() || l == "true")
}

fn text(o: &Outcome) -> String {
    format!("exit {}\n{}{}", o.code, o.out, o.err)
}

fn name(dir: &Path) -> String {
    dir.file_name()
        .map_or(String::new(), |n| n.to_string_lossy().into_owned())
}

/// The files below `dir` that end with one of `extensions`.
fn files(dir: &Path, extensions: &[&str]) -> Result<Vec<PathBuf>, String> {
    let mut files = Vec::new();
    let mut left = vec![dir.to_path_buf()];
    while let Some(dir) = left.pop() {
        for entry in std::fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))? {
            let path = entry.map_err(|e| e.to_string())?.path();
            let is = |e: &&str| path.extension().is_some_and(|of| of.to_str() == Some(*e));
            if path.is_dir() {
                left.push(path);
            } else if extensions.iter().any(is) {
                files.push(path);
            }
        }
    }
    Ok(files)
}

/// Makes `file` as if written in `days` days.
fn touch(file: &Path, days: u64) -> Result<(), String> {
    let day = std::time::Duration::from_secs(86400);
    let at = std::time::SystemTime::now() + day * days as u32;
    let open = std::fs::File::options().append(true).open(file);
    open.and_then(|f| f.set_modified(at))
        .map_err(|e| format!("{}: {e}", file.display()))
}
