//! Step 168 (spec 017 FR88): a module's trace says what its `lean` has read, whatever another build or an editor changes meanwhile. Two builds
//! of one workspace and a save between them, stopped at the three moments where one of them could take the other's file for what its own trace
//! names. Afterwards a theorem must not count as up to date that holds only with another version of what the module imports, or of its text.
//!
//! The moments are held by a library that's loaded into a build ([`HOLDS`]): it stops at a file that's renamed or removed until it's told to go
//! on. (Until Dec 26, 2026 each of them went wrong every time.)
//!
//! Two more for a module that would stay above an edit and is only built to see if that's right (spec 043 FR34): what's saved or built meanwhile
//! is no sign that it wasn't.

use super::{Outcome, write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

/// Stops the thread that comes to a file whose path ends as `HOLD_AT` says: before or after another file is renamed to it, or once it's removed, by
/// `HOLD_WHEN`. It makes the file `HOLD_IT`, and waits for `HOLD_GO`. Once in a process.
const HOLDS: &str = r#"#define _GNU_SOURCE
#include <dlfcn.h>
#include <fcntl.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
static int once = 0;
static void hold(const char *when, const char *path) {
  const char *at = getenv("HOLD_AT"), *mine = getenv("HOLD_WHEN");
  if (!at || !mine || strcmp(when, mine)) return;
  size_t n = strlen(at), m = strlen(path);
  if (m < n || strcmp(path + m - n, at) || __sync_lock_test_and_set(&once, 1)) return;
  close(creat(getenv("HOLD_IT"), 0644));
  while (access(getenv("HOLD_GO"), F_OK)) usleep(2000);
}
int rename(const char *from, const char *to) {
  int (*real)(const char *, const char *) = dlsym(RTLD_NEXT, "rename");
  hold("before", to);
  int made = real(from, to);
  if (!made) hold("after", to);
  return made;
}
int unlink(const char *path) {
  int (*real)(const char *) = dlsym(RTLD_NEXT, "unlink");
  int gone = real(path);
  if (!gone) hold("gone", path);
  return gone;
}
"#;

/// What Lake removes just before the `lean` of `More` runs, and once it has decided that it does: a setup file that an older slean has left there (spec 017 FR102).
const MAY_RUN: &str = "/More.setup.json";

/// A kind of workspace.
struct Kind {
    name: &'static str,
    /// Its lakefile's settings.
    own: &'static str,
    /// Whether its modules are of the module system.
    is_module: bool,
    /// Whether its modules are where Lake puts them itself.
    in_lake: bool,
}

const KINDS: [Kind; 4] = [
    Kind {
        name: "plain",
        own: "",
        is_module: false,
        in_lake: true,
    },
    Kind {
        name: "module-system",
        own: "",
        is_module: true,
        in_lake: true,
    },
    Kind {
        name: "artifact-cache",
        own: "enableArtifactCache = true\nrestoreAllArtifacts = true\n",
        is_module: false,
        in_lake: true,
    },
    // (no pack holds Lake's records there)
    Kind {
        name: "own-directory",
        own: "leanLibDir = \"library\"\n",
        is_module: false,
        in_lake: false,
    },
];

/// One round: a workspace of its own.
struct Round<'a> {
    ws: PathBuf,
    kind: &'a Kind,
    lake: &'a Path,
    sysroot: &'a str,
    holds: &'a Path,
}

/// How long anybody waits for a build.
const LIMIT: Duration = Duration::from_secs(120);

impl Round<'_> {
    /// `file`'s text is `text` from now on, for everybody at once, as an editor saves it.
    fn save(&self, file: &str, text: &str) -> Result<(), String> {
        let head = if self.kind.is_module { "module\n" } else { "" };
        slean_base::replace::replace_file(&self.ws.join(file), format!("{head}{text}").as_bytes())
            .map_err(|e| format!("{file}: {e}"))
    }

    /// `Dep` says that `plain 4` is 4 and `more`.
    fn dep(&self, more: u32) -> Result<(), String> {
        self.save("Dep.lean", &self.dep_text(more))
    }

    fn dep_text(&self, more: u32) -> String {
        let public = if self.kind.is_module {
            "@[expose] public "
        } else {
            ""
        };
        format!("{public}def plain (n : Nat) : Nat := n + {more}\n")
    }

    /// `More` has the theorem that `plain 4` is `sum`.
    fn more(&self, sum: u32) -> Result<(), String> {
        let public = if self.kind.is_module { "public " } else { "" };
        let text =
            format!("{public}import Dep\n{public}theorem more : plain 4 = {sum} := by decide\n");
        self.save("More.lean", &text)
    }

    /// What's at [`MAY_RUN`]. (Without slean's number it would say that stock Lake had been there, spec 017 FR81.)
    fn leaves_a_setup(&self) -> Result<(), String> {
        let file = self.ws.join(".lake/build/ir").join(&MAY_RUN[1..]);
        write(&file, &slean_base::made::signed("{}\n"))
    }

    fn command(&self, args: &[&str]) -> Command {
        let mut lake = Command::new(self.lake);
        let cache = self.ws.with_extension("cache");
        lake.args(args)
            .current_dir(&self.ws)
            .env("SLEAN_CDN", "0")
            .env("LEAN_SYSROOT", self.sysroot)
            .env("LAKE_CACHE_DIR", cache)
            .stdin(Stdio::null());
        lake
    }

    fn run(&self, args: &[&str]) -> Result<Outcome, String> {
        let o = self.command(args).output().map_err(|e| e.to_string())?;
        Ok(Outcome {
            code: o.status.code().unwrap_or(-1),
            out: String::from_utf8_lossy(&o.stdout).into_owned(),
            err: String::from_utf8_lossy(&o.stderr).into_owned(),
        })
    }

    /// A build of `target`, called `who`, which is held at the file `at` by now ([`HOLDS`]).
    fn held(&self, who: &str, target: &str, when: &str, at: &str) -> Result<Held, String> {
        let file = |what: &str| self.ws.join(format!("{who}.{what}"));
        let log = std::fs::File::create(file("log")).map_err(|e| e.to_string())?;
        let (it, go) = (file("waits"), file("goes"));
        let mut command = self.command(&["build", target]);
        command
            .env("LD_PRELOAD", self.holds)
            .envs([("HOLD_WHEN", when), ("HOLD_AT", at)])
            .env("HOLD_IT", &it)
            .env("HOLD_GO", &go)
            // (each module that would stay is built all the same)
            .env("SLEAN_DEBUG", "all-again")
            .env("SLEAN_LOG", format!("asked={}", file("asked").display()))
            .stdout(log.try_clone().map_err(|e| e.to_string())?)
            .stderr(log);
        let mut child = command.spawn().map_err(|e| e.to_string())?;
        let end = Instant::now() + LIMIT;
        while !it.exists() {
            let ended = child.try_wait().map_err(|e| e.to_string())?;
            if ended.is_some() || Instant::now() > end {
                let _ = child.kill();
                let _ = child.wait();
                let said = std::fs::read_to_string(file("log")).unwrap_or_default();
                return Err(format!("{who} never came to {at} ({when}):\n{said}"));
            }
            std::thread::sleep(Duration::from_millis(1));
        }
        Ok(Held { child, go })
    }

    /// Whether `lake build More` ends as `code` says, twice.
    fn ends_twice(&self, code: i32) -> Result<Option<String>, String> {
        for _ in 0..2 {
            let o = self.run(&["build", "More"])?;
            if o.code != code {
                let said = format!(
                    "a later build ends with {}, not {code}:\n{}{}",
                    o.code, o.out, o.err
                );
                return Ok(Some(said));
            }
        }
        Ok(None)
    }

    /// Another build's `More`, made with another `Dep`, comes to the place of this build's just after that was put there.
    fn another_s_module(&self) -> Result<Option<String>, String> {
        self.dep(1)?;
        self.more(5)?;
        let first = self.held("first", "More", "before", "/More.slean")?;
        self.dep(2)?;
        self.more(6)?;
        let second = self.held("second", "More", "after", "/More.slean")?;
        first.goes_on()?;
        second.goes_on()?;
        if let Some(wrong) = self.ends_twice(0)? {
            return Ok(Some(wrong));
        }
        // (which theorem it has is asked by a file)
        let head = if self.kind.is_module {
            "module\nimport Dep\n"
        } else {
            ""
        };
        let ask = format!("{head}import More\nexample : plain 4 = 6 := more\n");
        write(&self.ws.join("Ask.lean"), &ask)?;
        let lean = self.lake.with_file_name("lean").display().to_string();
        let o = self.run(&["env", &lean, "Ask.lean"])?;
        let said = || {
            format!(
                "the older theorem counts as up to date:\n{}{}",
                o.out, o.err
            )
        };
        Ok((o.code != 0).then(said))
    }

    /// `Dep` is built again, from another text, just before the `lean` of `More` reads it. Then its first text is there again.
    fn another_import(&self) -> Result<Option<String>, String> {
        self.dep(1)?;
        self.more(6)?;
        self.leaves_a_setup()?;
        let first = self.held("first", "More", "gone", MAY_RUN)?;
        self.dep(2)?;
        let o = self.run(&["build", "Dep"])?;
        if o.code != 0 {
            return Err(format!("Dep doesn't build:\n{}{}", o.out, o.err));
        }
        first.goes_on()?;
        self.dep(1)?;
        self.ends_twice(1)
    }

    /// The same where `Dep` was in `.olean` files, as stock Lean's cache has them, and the other build makes a pack of it.
    fn another_import_in_files(&self) -> Result<Option<String>, String> {
        self.dep(1)?;
        let mut command = self.command(&["build", "Dep"]);
        let made = command.env("SLEAN_PACK", "0").output();
        if !made.map_err(|e| e.to_string())?.status.success() {
            return Err("Dep doesn't build".into());
        }
        self.another_import()
    }

    /// `More` would stay above an edit of `Dep`, and is built to see if that's right. By then somebody has saved it (`text`), or built another `Dep`, and it
    /// doesn't build. Then all is there again as it was.
    fn seen_to(&self, text: bool) -> Result<Option<String>, String> {
        // (`.lake` has no records of a library in a directory of its own, whose modules never stay)
        if !self.kind.in_lake {
            return Ok(None);
        }
        self.dep(1)?;
        self.more(5)?;
        let o = self.run(&["build", "More"])?;
        if o.code != 0 {
            return Err(format!("More doesn't build:\n{}{}", o.out, o.err));
        }
        let public = if self.kind.is_module { "public " } else { "" };
        let more = format!("{public}def nobodyAsks : Nat := 3\n");
        let edited = || self.save("Dep.lean", &(self.dep_text(1) + &more));
        edited()?;
        if text {
            let first = self.held("first", "More", "after", "/Dep.slean")?;
            self.more(6)?;
            first.goes_on()?;
            self.more(5)?;
        } else {
            self.leaves_a_setup()?;
            let first = self.held("first", "More", "gone", MAY_RUN)?;
            self.dep(2)?;
            self.run(&["build", "Dep"])?;
            first.goes_on()?;
            edited()?;
        }
        let read = |what: &str| std::fs::read_to_string(self.ws.join(format!("first.{what}")));
        let said = read("log").map_err(|e| e.to_string())?;
        let why = read("asked").unwrap_or_default();
        if !why.contains("More.slean: would stay, and runs to see") {
            return Err(format!("More isn't built to see:\n{said}\n{why}"));
        }
        if !said.contains("- More") || said.contains("and wrongly") {
            return Ok(Some(format!(
                "the build doesn't just say that More fails:\n{said}"
            )));
        }
        self.ends_twice(0)
    }

    /// `More` is saved while Lake, which has read it, builds `Dep`. Then its first text is there again.
    fn another_text(&self) -> Result<Option<String>, String> {
        self.dep(1)?;
        self.more(6)?;
        let first = self.held("first", "More", "after", "/Dep.slean")?;
        self.more(5)?;
        first.goes_on()?;
        self.more(6)?;
        self.ends_twice(1)
    }
}

/// A build that's held.
struct Held {
    child: Child,
    go: PathBuf,
}

impl Held {
    fn goes_on(mut self) -> Result<(), String> {
        write(&self.go, "")?;
        self.child.wait().map(drop).map_err(|e| e.to_string())
    }
}

/// The library of [`HOLDS`], made in `scratch`.
pub(super) fn holds(scratch: &Path) -> Result<PathBuf, String> {
    let holds = scratch.join("holds.so");
    write(&scratch.join("holds.c"), HOLDS)?;
    let made = Command::new("cc")
        .args(["-shared", "-fPIC", "-o", "holds.so", "holds.c", "-ldl"])
        .current_dir(scratch)
        .status()
        .map_err(|e| format!("cc: {e}"))?;
    match made.success() {
        true => Ok(holds),
        false => Err(format!("cc of holds.c: {made}")),
    }
}

/// What is wrong with the builds by `lake`, whose toolchain is at `sysroot`.
pub(super) fn wrong(scratch: &Path, lake: &Path, sysroot: &str) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let holds = holds(scratch)?;
    type Moment = (
        &'static str,
        fn(&Round<'_>) -> Result<Option<String>, String>,
    );
    let moments: [Moment; 6] = [
        ("another-s-module", |round| round.another_s_module()),
        ("another-import", |round| round.another_import()),
        ("another-import-in-files", |round| {
            round.another_import_in_files()
        }),
        ("another-text", |round| round.another_text()),
        ("another-text-while-it-s-seen-to", |round| {
            round.seen_to(true)
        }),
        ("another-import-while-it-s-seen-to", |round| {
            round.seen_to(false)
        }),
    ];
    let mut wrong = Vec::new();
    for kind in &KINDS {
        for (moment, goes) in moments {
            let ws = scratch.join(kind.name).join(moment);
            write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
            let own = kind.own;
            let lakefile = format!(
                "name = \"p\"\n{own}\n[[lean_lib]]\nname = \"Dep\"\n\n[[lean_lib]]\nname = \"More\"\n"
            );
            write(&ws.join("lakefile.toml"), &lakefile)?;
            let holds = &holds;
            let round = Round {
                ws,
                kind,
                lake,
                sysroot,
                holds,
            };
            let what = format!("{}, {moment}", kind.name);
            match goes(&round) {
                Ok(None) => {}
                Ok(Some(said)) | Err(said) => wrong.push(format!("{what}: {said}")),
            }
        }
    }
    Ok(wrong)
}
