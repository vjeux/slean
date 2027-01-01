//! Step 151 (spec 017 FR77, FR81): slean's `lake build` of an edit is killed at each change that it makes to a module's files. What it
//! leaves is no older version of the module: whoever imports it finds what was there before the build, the new version, or none. And once
//! the edit is taken back, the next build makes the module that its source says.

use super::{REFERENCE, copy_tree, run_in, write};
use slean_oracle::toolchain::users_command;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

/// How the module was before the build that's killed.
struct Before {
    what: &'static str,
    /// What the module's source has besides, for each version of it.
    more: &'static str,
    /// Whether slean keeps its modules in packs.
    packs: bool,
    /// Whether stock Lake has taken another version from its artifact cache since: its trace stands beside slean's `.slean` then, whose
    /// version is nobody's any more.
    taken: bool,
    /// Changes that a build has to have been killed at: the call, and how the file's name ends; and of a write, into the file by that name.
    asked: &'static [(&'static str, &'static str)],
}

/// What a build does to a module in its pack: a copy of the old one is kept for its comparison with the new one (spec 043 FR34), and the old one is none any more from then on.
const IN_A_PACK: &[(&str, &str)] = &[
    ("unlink", "A.setup.json"),
    ("rename", "A.slean.last"),
    ("write", "A.slean"),
    ("rename", "A.slean"),
    ("unlink", "A.slean.last"),
];

const BEFORE: [Before; 4] = [
    Before {
        what: "a module in its pack",
        more: "",
        packs: true,
        taken: false,
        asked: IN_A_PACK,
    },
    Before {
        what: "a module in its pack whose program looks",
        // (whether anything's there of what was before)
        more: "#eval show IO Unit from do\n  let there := (← (\".lake/build/lib/lean/E/A.olean\" : System.FilePath).pathExists)\n  if there then throw (IO.userError \"the old one is there\")\n",
        packs: true,
        taken: false,
        asked: IN_A_PACK,
    },
    Before {
        what: "a module that stock Lake took from its cache",
        more: "",
        packs: true,
        taken: true,
        asked: &[
            ("write", "A.slean"),
            ("unlink", "A.trace"),
            ("unlink", "A.setup.json"),
            ("rename", "A.slean"),
        ],
    },
    Before {
        what: "a module in Lean's files",
        more: "",
        packs: false,
        taken: false,
        asked: &[
            ("unlink", "A.olean"),
            ("unlink", "A.trace"),
            // (the `.olean` is in its place then; its own rename is its thread's first one, and Lake's thread had its first before)
            ("openat", "A.ilean"),
            // (the module's files are all there then, and their trace isn't)
            ("rename", "A.trace"),
        ],
    },
];

/// What changes a file, or what's in it. (`openat` does where it makes the file or empties it.)
const CHANGES: &str =
    "unlink,unlinkat,rename,renameat,renameat2,link,linkat,openat,write,pwrite64,ftruncate";

/// How many builds are killed at once.
const AT_ONCE: usize = 8;

/// How often all of it is tried, until a build was killed at each change asked for.
const ROUNDS: usize = 3;

/// One of [`CHANGES`] in the log of a build.
#[derive(Clone, Debug, PartialEq)]
struct Call {
    call: String,
    /// The file of the module `A`, below the workspace, if it's of one.
    file: Option<String>,
    /// Whether it changes that file: one that only opens it to read, or that fails, doesn't.
    changes: bool,
    /// Which one it is of those that its thread makes, as `strace` counts them: of those of the same file, or of all where the file is on
    /// its way and has another name each time.
    nth: usize,
    by_file: bool,
}

/// All of them in the log of `strace -f -y`, in order. (One that another thread's interrupts is on two lines, of which the first says what
/// it's of.)
fn calls(log: &str, ws: &Path) -> Vec<Call> {
    let (ws, mut met) = (format!("{}/", ws.display()), BTreeMap::new());
    let mut found = Vec::new();
    for line in log.lines() {
        let Some((thread, begun)) = line.split_once(' ') else {
            continue;
        };
        let Some((call, rest)) = begun.trim_start().split_once('(') else {
            continue;
        };
        if !CHANGES.split(',').any(|c| c == call) {
            continue;
        }
        // (of two names, the one that the file gets)
        let named = match call.contains("write") || call == "ftruncate" {
            true => rest.split_once('<').and_then(|(_, r)| r.split_once('>')),
            false => rest
                .rsplit_once('"')
                .and_then(|(r, end)| Some((r.rsplit_once('"')?.1, end))),
        };
        let of = named.and_then(|(file, _)| file.strip_prefix(&ws));
        let of = of.filter(|f| f.starts_with(".lake/build/") && f.contains("/A."));
        let file = of.map(|file| match file.strip_suffix(".part") {
            Some(part) => part.rsplit_once('.').map_or(file, |(file, _)| file),
            None => file.split_once(".tmp").map_or(file, |(file, _)| file),
        });
        let by_file = of.is_some() && file == of && !call.starts_with("rename");
        let mut nth = |of: Option<&str>| {
            let n: &mut usize = met.entry((thread, call, of.map(String::from))).or_default();
            *n += 1;
            *n
        };
        let (of_all, of_these) = (nth(None), if by_file { nth(file) } else { 0 });
        let reads = call == "openat" && !["O_CREAT", "O_TRUNC"].iter().any(|f| rest.contains(f));
        found.push(Call {
            call: call.to_string(),
            file: file.map(String::from),
            changes: file.is_some() && !reads && !line.contains(" = -1 "),
            nth: if by_file { of_these } else { of_all },
            by_file,
        });
    }
    found
}

/// Those of `all` that change a file of the module and that `strace` can be asked for: it kills the first thread that comes to the number,
/// so one after another thread's of the same number is out of reach. (What's on the disk there is as it was at the change before, but for
/// a file on its way.)
fn within_reach(all: Vec<Call>) -> Vec<Call> {
    let mut met = BTreeSet::new();
    let first = all.into_iter().filter(|c| {
        let file = c.file.clone().filter(|_| c.by_file);
        met.insert((c.call.clone(), file, c.nth))
    });
    first.filter(|c| c.changes).collect()
}

/// A workspace, and who builds in it.
struct Case<'a> {
    of: &'a Before,
    lake: &'a Path,
    sysroot: (&'a str, &'a str),
}

impl Case<'_> {
    fn env(&self) -> Vec<(&str, &str)> {
        let packs = if self.of.packs { "1" } else { "0" };
        vec![self.sysroot, ("SLEAN_PACK", packs), ("SLEAN_CDN", "0")]
    }

    /// The module's source, `version` of it.
    fn source(&self, ws: &Path, version: u32) -> Result<(), String> {
        let text = format!("def version : Nat := {version}\n{}", self.of.more);
        write(&ws.join("E/A.lean"), &text)
    }

    fn build(&self, ws: &Path, version: u32) -> Result<(), String> {
        self.source(ws, version)?;
        let o = run_in(ws, self.lake, &["build"], &self.env())?;
        match o.code {
            0 => Ok(()),
            _ => Err(format!(
                "`lake build` of version {version}: {}{}",
                o.out, o.err
            )),
        }
    }

    /// The version that an import finds, if there's one.
    fn found(&self, ws: &Path) -> Result<Option<u32>, String> {
        let o = run_in(ws, self.lake, &["env", "lean", "Use.lean"], &self.env())?;
        let says = o.out.lines().find_map(|l| l.parse().ok());
        Ok(says.filter(|_| o.code == 0))
    }

    /// `lake build` of version 3 under `strace` with `args`: what that wrote into its log, and whether the build was killed.
    fn traced(&self, ws: &Path, args: &[&str]) -> Result<(String, bool), String> {
        self.source(ws, 3)?;
        let log = ws.join("strace.txt");
        let ran = users_command("strace")
            .args(["-f", "-y", "-qq", "-e", "signal=none", "-o"])
            .arg(&log)
            .args(args)
            .arg(self.lake)
            .arg("build")
            .current_dir(ws)
            .envs(self.env())
            .output()
            .map_err(|e| format!("strace (this step needs it): {e}"))?;
        let said = std::fs::read_to_string(&log).map_err(|e| format!("{}: {e}", log.display()))?;
        // (it ends as its program did)
        let ended_by = std::os::unix::process::ExitStatusExt::signal(&ran.status);
        Ok((said, ended_by == Some(9)))
    }

    /// Version 3's build in `ws`, made as it is before, killed at `asked`: the call that it was killed at (its threads may have shared out
    /// their calls otherwise this time), and what's wrong after it.
    fn killed_at(
        &self,
        ws: &Path,
        asked: &Call,
        was: Option<u32>,
    ) -> Result<(Option<Call>, Vec<String>), String> {
        let call = &asked.call;
        let all = format!("trace={CHANGES}");
        let kill = format!("inject={call}:signal=KILL:when={}", asked.nth);
        let of = asked.file.as_ref().filter(|_| asked.by_file);
        let of = of.map(|file| ws.join(file).display().to_string());
        let mut args = vec!["-e", &all, "-e", &kill];
        args.extend(of.iter().flat_map(|file| ["-P", file]));
        let (log, killed) = self.traced(ws, &args)?;
        // (the call that ended it is the last of its kind)
        let last = calls(&log, ws).into_iter().rfind(|c| c.call == *call);
        let Some(last) = last.filter(|_| killed) else {
            return Ok((None, Vec::new()));
        };
        let file = last.file.as_deref().unwrap_or("another file");
        let at = format!("{}, killed at the {call} of {file}", self.of.what);
        let mut wrong = Vec::new();
        let found = self.found(ws)?;
        if found.is_some_and(|v| v != 3 && found != was) {
            wrong.push(format!(
                "{at}: an import finds version {found:?}, before it was {was:?}"
            ));
        }
        let back = if self.of.taken { 2 } else { 1 };
        self.build(ws, back)?;
        let found = self.found(ws)?;
        if found != Some(back) {
            wrong.push(format!(
                "{at}: the edit taken back to version {back}, and built: an import finds {found:?}"
            ));
        }
        Ok((Some(last), wrong))
    }

    fn wrong(&self, scratch: &Path) -> Result<Vec<String>, String> {
        let kept = scratch.join("kept");
        for (file, text) in [
            ("lean-toolchain", crate::util::TOOLCHAIN_FILE),
            (
                "lakefile.toml",
                "name = \"e\"\ndefaultTargets = [\"E\"]\n\n[[lean_lib]]\nname = \"E\"\nglobs = [\"E.+\"]\n",
            ),
            ("Use.lean", "import E.A\n#eval version\n"),
        ] {
            write(&kept.join(file), text)?;
        }
        let cache = scratch.join("cache").display().to_string();
        let by_stock = || {
            self.source(&kept, 2)?;
            let env = [
                ("LAKE_ARTIFACT_CACHE", "true"),
                ("LAKE_CACHE_DIR", cache.as_str()),
                REFERENCE,
                self.sysroot,
            ];
            let o = run_in(&kept, self.lake, &["build"], &env)?;
            if o.code != 0 {
                return Err(format!("stock Lake: {}{}", o.out, o.err));
            }
            Ok(())
        };
        if self.of.taken {
            by_stock()?;
            std::fs::remove_dir_all(kept.join(".lake")).map_err(|e| e.to_string())?;
        }
        // (what a workspace's first builds write besides is there then)
        for version in [1, 3, 1] {
            self.build(&kept, version)?;
        }
        if self.of.taken {
            by_stock()?;
        }
        if self.of.packs {
            // (what an older slean has left there goes as a build makes the module: spec 017 FR102)
            let setup = kept.join(".lake/build/ir/E/A.setup.json");
            write(&setup, &slean_base::made::signed("{}\n"))?;
        }
        let was = self.found(&kept)?;
        if was != (!self.of.taken).then_some(1) {
            return Ok(vec![format!("{}: an import finds {was:?}", self.of.what)]);
        }
        // Once more where a change of those asked for wasn't met.
        let mut met = Vec::new();
        for round in 0..ROUNDS {
            let scratch = scratch.join(format!("round-{round}"));
            let (at, wrong) = self.killed_at_each(&kept, &scratch, was)?;
            if !wrong.is_empty() {
                return Ok(wrong);
            }
            met.extend(at);
            let has = |(call, end): &(&str, &str)| {
                let of = |c: &Call| c.file.as_ref().is_some_and(|f| f.ends_with(end));
                // (a write into the very file, not into a new one that's to take its place)
                let is_there = |c: &Call| c.by_file || *call != "write";
                met.iter()
                    .any(|c| c.call == *call && c.changes && of(c) && is_there(c))
            };
            if self.of.asked.iter().all(has) {
                return Ok(Vec::new());
            }
        }
        let (what, asked) = (self.of.what, self.of.asked);
        Err(format!(
            "{what}: a build was to be killed at each of {asked:?}, and was at {met:?}"
        ))
    }

    /// Builds in copies of `kept`, each killed at another change that one of them makes: what they were killed at, and what's wrong after.
    fn killed_at_each(
        &self,
        kept: &Path,
        scratch: &Path,
        was: Option<u32>,
    ) -> Result<(Vec<Call>, Vec<String>), String> {
        let all = scratch.join("all");
        copy_tree(kept, &all)?;
        let (log, _) = self.traced(&all, &["-e", &format!("trace={CHANGES}")])?;
        let all = within_reach(calls(&log, &all));
        let next = AtomicUsize::new(0);
        let some = || {
            let mut found = Vec::new();
            loop {
                let i = next.fetch_add(1, Relaxed);
                let Some(call) = all.get(i) else {
                    return Ok(found);
                };
                let ws = scratch.join(i.to_string());
                copy_tree(kept, &ws)?;
                found.push(self.killed_at(&ws, call, was)?);
            }
        };
        let found: Vec<Result<Vec<(Option<Call>, Vec<String>)>, String>> =
            slean_base::sync::scope(|s| {
                let all: Vec<_> = (0..AT_ONCE).map(|_| s.spawn(some)).collect();
                let ended = |t: slean_base::thread::ScopedJoinHandle<'_, _>| {
                    t.join().unwrap_or_else(|_| Err("a thread ended".into()))
                };
                all.into_iter().map(ended).collect()
            });
        let found = found.into_iter().collect::<Result<Vec<_>, _>>()?;
        let (at, wrong): (Vec<_>, Vec<_>) = found.into_iter().flatten().unzip();
        let at = at.into_iter().flatten().collect::<Vec<_>>();
        Ok((at, wrong.into_iter().flatten().collect()))
    }
}

/// What's wrong with the builds by `lake`, whose toolchain `sysroot` names.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let mut wrong = Vec::new();
    for (i, of) in BEFORE.iter().enumerate() {
        let case = Case { of, lake, sysroot };
        wrong.extend(case.wrong(&scratch.join(format!("before-{i}")))?);
    }
    Ok(wrong)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR77: the changes to a module's files are found in what `strace` says, each once, and which of its kind it is.
    #[test]
    fn the_changes_to_a_modules_files_are_seen() {
        let log = r#"11 unlink("/w/.lake/build/lib/lean/E/A.slean") = 0
11 unlink("/w/.lake/build/lib/lean/E/A.ltar") = -1 ENOENT (No such file or directory)
12 rename("/w/.lake/build/lib/lean/E/A.slean.0f.part", "/w/.lake/build/lib/lean/E/A.slean" <unfinished ...>
11 write(5</w/.lake/build/lib/lean/E/A.slean.0f.part>, "{\"a\": \"/w/.lake/x\"}", 9) = 9
12 <... rename resumed>)                = 0
11 write(1</dev/null>, "/w/.lake/build/lib/lean/E/A.trace", 1) = 1
11 write(5</w/.lake/build/lib/lean/E/A.trace>, "}", 1) = 1
11 write(6</w/.lake/build/lib/lean/E/B.trace>, "}", 1) = 1
11 openat(AT_FDCWD</w>, "/w/.lake/build/lib/lean/E/A.trace", O_RDONLY|O_CLOEXEC) = 6</w/.lake/build/lib/lean/E/A.trace>
11 openat(AT_FDCWD</w>, "/w/.lake/build/lib/lean/E/A.trace", O_WRONLY|O_CREAT|O_TRUNC|O_CLOEXEC, 0666) = ?
11 rename("/w/.lake/config/p.part", "/w/.lake/config/p") = 0
13 write(5</w/.lake/build/ir/E/A.c.tmp77>, "}", 1) = 1
11 unlink("/v/.lake/build/lib/lean/E/A.slean") = 0
11 unlink("/w/.lake/build/lib/lean/E/A.trace") = 0
"#;
        let one = |call: &str, file: &str, changes, nth, by_file| {
            let file = (!file.is_empty()).then(|| format!(".lake/build/{file}"));
            let call = call.to_string();
            Call {
                call,
                file,
                changes,
                nth,
                by_file,
            }
        };
        let (trace, slean) = ("lib/lean/E/A.trace", "lib/lean/E/A.slean");
        let all = calls(log, Path::new("/w"));
        assert_eq!(
            all,
            [
                one("unlink", slean, true, 1, true),
                one("unlink", "lib/lean/E/A.ltar", false, 1, true),
                one("rename", slean, true, 1, false),
                one("write", slean, true, 1, false),
                one("write", "", false, 2, false),
                one("write", trace, true, 1, true),
                one("write", "", false, 4, false),
                one("openat", trace, false, 1, true),
                one("openat", trace, true, 2, true),
                one("rename", "", false, 1, false),
                one("write", "ir/E/A.c", true, 1, false),
                one("unlink", "", false, 3, false),
                one("unlink", trace, true, 1, true),
            ]
        );
        // (the third thread's write has the number of the first one's, and each file is on its way there)
        let met = [0, 2, 3, 5, 8, 12].map(|i| all[i].clone());
        assert_eq!(within_reach(all), met);
    }
}
