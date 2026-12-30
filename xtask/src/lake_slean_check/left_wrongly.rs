//! Step 173 (spec 043 FR34): a module that `lake build` would leave as it was turns out to be another one when it's built to see. Then whatever had stayed until then, in that build or in one before,
//! is built, too, by the same command, or by the next one that asks for it if somebody stops that one.
//!
//! No mistake of slean's is at hand that leaves a module wrongly. So here the modules' records are made to say that nothing was asked ([`Ws::forget`]): each module stays then, whatever is edited below
//! it. And of each module above `P.A` the files say a number that comes of the one that `P.A` gives, so that one that stays is wrong.

use super::{Outcome, run_in, what_was_read, write};
use slean_base::record::Record;
use slean_oracle::toolchain::users_command;
use slean_pack::lake_traces;
use std::path::{Path, PathBuf};
use std::process::Stdio;
use std::time::{Duration, Instant};

/// The modules above `P.A`: what each imports, and the number that it has. (`P.Main` is the program's.)
const ABOVE: [(&str, &[&str], &str); 5] = [
    ("B", &["A"], "a_ + 1"),
    ("C", &["A"], "a_ * 10"),
    ("D", &["B"], "b_ * 100"),
    ("E", &["C", "D"], "c_ + d_"),
    ("Main", &["B"], "b_ * 1000"),
];

/// The commands that build, each with the module that it looks at (one just above `P.A`: another one is made of modules that stayed, and comes out as it was), and those above
/// `P.A` that it builds.
const COMMANDS: [(&[&str], &str, &[&str]); 7] = [
    (&["build"], "C", &["B", "C", "D", "E", "Main"]),
    (&["build", "--wfail"], "B", &["B", "C", "D", "E", "Main"]),
    (&["build", "P.C"], "C", &["C"]),
    (&["exe", "prog"], "B", &["B", "Main"]),
    (&["test"], "B", &["B", "Main"]),
    (&["lint"], "B", &["B", "Main"]),
    // (as an editor asks for a file's imports)
    (&["setup-file", "P/E.lean"], "C", &["B", "C", "D"]),
];

/// What a build says that has found one.
const FOUND: &str = "as it was, and wrongly: built again";

/// How long anybody waits for a build.
const LIMIT: Duration = Duration::from_secs(120);

struct Ws<'a> {
    dir: PathBuf,
    lake: &'a Path,
    env: Vec<(&'a str, String)>,
}

/// What a module's files say, without Lake's records of it: none for one that isn't there.
type Says = Option<Vec<u8>>;

impl Ws<'_> {
    fn begin(&self, own: &str) -> Result<(), String> {
        let lakefile = format!(
            "name = \"p\"\ndefaultTargets = [\"P\"]\ntestDriver = \"prog\"\nlintDriver = \"prog\"\n{own}\n[[lean_lib]]\nname = \"P\"\nglobs = [\"P.+\"]\n\n[[lean_exe]]\nname = \"prog\"\nroot = \"P.Main\"\n"
        );
        write(&self.dir.join("lakefile.toml"), &lakefile)?;
        write(
            &self.dir.join("lean-toolchain"),
            crate::util::TOOLCHAIN_FILE,
        )?;
        ABOVE.iter().try_for_each(|(name, imports, number)| {
            let imports: String = imports.iter().map(|i| format!("import P.{i}\n")).collect();
            let own = name.to_lowercase();
            // (a token's number is part of the file, where a definition of `a + 1` would say the same whatever `a` is)
            let text = format!(
                "{imports}macro \"number{name}\" : term => return Lean.Syntax.mkNumLit (toString ({number}))\ndef {own}_ : Nat := number{name}\n"
            );
            let text = match *name {
                "Main" => text + "def main : IO Unit := IO.println s!\"it's {main_}\"\n",
                _ => text,
            };
            write(&self.dir.join(format!("P/{name}.lean")), &text)
        })
    }

    /// `P.A` gives `number` from now on.
    fn gives(&self, number: u32) -> Result<(), String> {
        write(
            &self.dir.join("P/A.lean"),
            &format!("def a_ : Nat := {number}\n"),
        )
    }

    /// `again`: which modules that would stay are built to see (`SLEAN_DEBUG`).
    fn run(&self, args: &[&str], again: &str) -> Result<Outcome, String> {
        let env = self.env.iter().map(|(name, says)| (*name, says.as_str()));
        let env: Vec<(&str, &str)> = env.chain([("SLEAN_DEBUG", again)]).collect();
        run_in(&self.dir, self.lake, args, &env)
    }

    /// `lake build`, which leaves whatever stays.
    fn builds(&self) -> Result<(), String> {
        let o = self.run(&["build"], "none-again")?;
        (o.code == 0)
            .then_some(())
            .ok_or_else(|| format!("`lake build` ends with {}:\n{}{}", o.code, o.out, o.err))
    }

    fn file(&self, name: &str, end: &str) -> PathBuf {
        self.dir
            .join(format!(".lake/build/lib/lean/P/{name}.{end}"))
    }

    fn says(&self) -> Vec<Says> {
        let its = |(name, ..): &(&str, _, _)| std::fs::read(self.file(name, "slean")).ok();
        ABOVE
            .iter()
            .map(its)
            .map(|says| says.map(lake_traces::without_lake_records))
            .collect()
    }

    /// Those of the modules `of` whose files don't say what they do in a build from nothing.
    fn wrong<'n>(&self, of: &[&'n str], new: &[Says]) -> Vec<&'n str> {
        let says = self.says();
        let place = |name: &str| ABOVE.iter().position(|(n, ..)| *n == name);
        let is_right =
            |name: &str| place(name).is_some_and(|i| says[i].is_some() && says[i] == new[i]);
        of.iter().copied().filter(|name| !is_right(name)).collect()
    }

    /// The records of the modules above `P.A` say that they asked for nothing; and all but `looked_at` that nobody can tell by another run whether it was right to leave them.
    fn forget(&self, looked_at: &str) -> Result<(), String> {
        ABOVE.iter().try_for_each(|(name, ..)| {
            let own = self.file(name, "slean");
            let (_, mut kept) = lake_traces::kept_in(&own, &self.file(name, "trace"))
                .ok_or_else(|| format!("nothing is written down of P.{name}"))?;
            let asked = kept
                .asked
                .as_mut()
                .ok_or_else(|| format!("P.{name} has no record"))?;
            asked.record = Record {
                races: *name != looked_at,
                ..Record::default()
            };
            lake_traces::fill_new(&own, &[], &[], &kept)
                .map_err(|e| format!("{}: {e}", own.display()))
        })
    }

    /// `P.A` gives 3, and whatever is above it has stayed as it was made for 1, with a trace that says it's of 2.
    fn is_left_wrongly(&self, own: &str, looked_at: &str, of_two: &[Says]) -> Result<(), String> {
        self.begin(own)?;
        self.gives(1)?;
        self.builds()?;
        self.forget(looked_at)?;
        self.gives(2)?;
        self.builds()?;
        let all = ABOVE.map(|(name, ..)| name);
        let wrong = self.wrong(&all, of_two);
        if wrong != all {
            return Err(format!(
                "only {wrong:?} stayed wrongly, so this shows little"
            ));
        }
        self.gives(3)
    }

    /// What's wrong once `P.A` gives `number` and the project is built.
    fn later(&self, number: u32, new: &[Vec<Says>]) -> Result<Option<String>, String> {
        self.gives(number)?;
        self.builds()?;
        let wrong = self.wrong(&ABOVE.map(|(name, ..)| name), &new[number as usize - 1]);
        Ok((!wrong.is_empty())
            .then(|| format!("a later build, with {number}, leaves {wrong:?} wrongly")))
    }

    /// `lake build`, which is stopped just once it has written down that it has found one.
    fn stopped(&self, holds: &Path) -> Result<(), String> {
        let [log, it, go] = ["stopped.log", "waits", "goes"].map(|file| self.dir.join(file));
        let out = std::fs::File::create(&log).map_err(|e| e.to_string())?;
        // (as `run_in` starts it, or each module would be of another build's variables, and run)
        let mut child = users_command(self.lake)
            .arg("build")
            .current_dir(&self.dir)
            .envs(self.env.iter().map(|(name, says)| (*name, says)))
            .env("SLEAN_CDN", "0")
            .env("SLEAN_DEBUG", "all-again")
            .env("LD_PRELOAD", holds)
            .envs([("HOLD_WHEN", "after"), ("HOLD_AT", "/slean-finds")])
            .env("HOLD_IT", &it)
            .env("HOLD_GO", &go)
            .stdin(Stdio::null())
            .stdout(out.try_clone().map_err(|e| e.to_string())?)
            .stderr(out)
            .spawn()
            .map_err(|e| e.to_string())?;
        let end = Instant::now() + LIMIT;
        let mut ended = false;
        while !it.exists() && !ended && Instant::now() < end {
            std::thread::sleep(Duration::from_millis(1));
            ended = child.try_wait().map_err(|e| e.to_string())?.is_some();
        }
        let _ = child.kill();
        let _ = child.wait();
        let said = || std::fs::read_to_string(&log).unwrap_or_default();
        it.exists()
            .then_some(())
            .ok_or_else(|| format!("no build came to the place:\n{}", said()))
    }
}

/// What's done in a workspace of its own.
enum Case {
    /// One of [`COMMANDS`] finds one.
    Command(usize),
    /// `lake build` finds one, and is stopped then. The next one is of the same text, with this number, or of another.
    Stopped(u32),
    /// The same with Lake's artifact cache, from which each module gets all of its files back, or only those that are asked for (`restoreAllArtifacts`).
    Cache(bool),
}

impl Case {
    fn name(&self) -> String {
        match self {
            Case::Command(i) => format!("command-{i}"),
            Case::Stopped(number) => format!("stopped-{number}"),
            Case::Cache(all) => format!("cache-{all}"),
        }
    }

    /// What's wrong in `ws`. `new`: what each module's files say with the numbers from 1 on, by a build from nothing.
    fn wrong(&self, ws: &Ws, new: &[Vec<Says>], holds: &Path) -> Result<Vec<String>, String> {
        let mut wrong = Vec::new();
        match self {
            Case::Command(i) => {
                let (args, looked_at, builds) = COMMANDS[*i];
                let what = format!("lake {}", args.join(" "));
                ws.is_left_wrongly("", looked_at, &new[1])?;
                let o = ws.run(args, "all-again")?;
                let left = ws.wrong(builds, &new[2]);
                let runs = matches!(args[0], "exe" | "test" | "lint");
                let is_well = o.code == 0 && o.err.matches(FOUND).count() == 1 && left.is_empty();
                if !is_well || (runs && o.out.trim() != "it's 4000") {
                    let Outcome { code, out, err } = o;
                    wrong.push(format!(
                        "`{what}` ends with {code}, and leaves {left:?} wrongly:\n{out}{err}"
                    ));
                }
                // (the traces of those that it didn't build are of just that)
                let later = ws.later(2, new)?;
                wrong.extend(later.map(|how| format!("{how}, behind `{what}`")));
            }
            Case::Stopped(number) => {
                ws.is_left_wrongly("", "C", &new[1])?;
                ws.stopped(holds)?;
                let later = ws.later(*number, new)?;
                wrong.extend(later.map(|how| format!("{how}, behind one that was stopped")));
            }
            Case::Cache(all) => {
                let own = format!("enableArtifactCache = true\nrestoreAllArtifacts = {all}\n");
                ws.is_left_wrongly(&own, "C", &new[1])?;
                let clean = || {
                    std::fs::remove_dir_all(ws.dir.join(".lake/build")).map_err(|e| e.to_string())
                };
                // (as long as nothing is found, what stayed comes out of the cache as it was)
                clean()?;
                if ws.later(2, new)?.is_none() {
                    return Err("the artifact cache has no module that stayed wrongly, so this shows nothing".to_string());
                }
                // (what comes from there has no record: it runs at the next edit, and stays only at the one behind that)
                ws.gives(3)?;
                ws.builds()?;
                ws.forget("C")?;
                ws.gives(4)?;
                let o = ws.run(&["build"], "all-again")?;
                let left = ws.wrong(&ABOVE.map(|(name, ..)| name), &new[3]);
                if o.code != 0 || !o.err.contains(FOUND) || !left.is_empty() {
                    let Outcome { code, out, err } = o;
                    wrong.push(format!(
                        "with the artifact cache `lake build` ends with {code}, and leaves {left:?} wrongly:\n{out}{err}"
                    ));
                }
                clean()?;
                for number in [2, 3, 4] {
                    let later = ws.later(number, new)?;
                    wrong.extend(
                        later.map(|how| format!("{how}, out of the artifact cache ({all})")),
                    );
                }
            }
        }
        Ok(wrong)
    }
}

/// What is wrong with what `lake`, whose toolchain `sysroot` names, does then.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let holds = what_was_read::holds(scratch)?;
    let ws = |name: &str| {
        let cache = scratch.join(format!("{name}.cache"));
        let cache = cache.display().to_string();
        Ws {
            dir: scratch.join(name),
            lake,
            env: vec![
                (sysroot.0, sysroot.1.to_string()),
                ("LAKE_CACHE_DIR", cache),
            ],
        }
    };
    let new = crate::util::par_map(&[1, 2, 3, 4], 4, |number: &u32| {
        let new = ws(&format!("new-{number}"));
        new.begin("")?;
        new.gives(*number)?;
        new.builds()?;
        Ok::<_, String>(new.says())
    });
    let new: Vec<Vec<Says>> = new.into_iter().collect::<Result<_, _>>()?;
    let cases = (0..COMMANDS.len()).map(Case::Command);
    let cases = cases.chain([2, 3].map(Case::Stopped));
    let cases: Vec<Case> = cases.chain([true, false].map(Case::Cache)).collect();
    let all = crate::util::par_map(&cases, cases.len(), |case| {
        case.wrong(&ws(&case.name()), &new, &holds)
    });
    let all: Vec<Vec<String>> = all.into_iter().collect::<Result<_, _>>()?;
    Ok(all.concat())
}
