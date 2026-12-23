//! `cargo xtask own-files-check`: what slean writes for itself holds no addresses and is none of Lean's module
//! files (spec 017 FR76).
//!
//! What a file is, its contents say: Lean's objects as they lie in memory, pointers and all, begin with what an
//! `.olean` file begins with. So the check needs no list of the places where slean writes: it runs what people
//! run, and then looks at every file there is.

use crate::lsp_replay::Lsp;
use crate::util::{Args, lean_sysroot, repo_root};
use serde_json::{Value, json};
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

pub const USAGE: &str = "  own-files-check [--slean BIN]
      spec 017 FR76: nothing that slean writes for itself holds addresses, or is one of Lean's module files. In a
      workspace of its own it runs `lake build` (a `lakefile.lean`, a precompiled library, a module whose code
      is generated later, two programs), again after an edit and with Lake's artifact cache, `lake exe`, `lake
      test`, `lean -o`, `lean --run`, `leanchecker`, `exact?` in the language server, and a `repl` that saves its
      environment and a proof's state. Then it looks at every file in the workspace, the home, its caches and the
      temporary directory: none may hold Lean's objects as they lie in memory, whatever its name, or be called
      `.olean`, `.olean.server` or `.olean.private`. With `SLEAN_PACK=0`, which asks for these files, the modules'
      own, Lake's configuration and what the `repl` saves may, and nothing else; there the `repl` and the server
      read Lean's library from stock Lean's `.olean` files. (`lake-cdn-check` asks the same of an install from the
      CDN.) BIN is a slean toolchain's lean (default target/slean-toolchain/bin/lean).
";

/// The workspace.
const FILES: [(&str, &str); 10] = [
    (
        "lakefile.lean",
        "import Lake\nopen Lake DSL\npackage own\n\
         @[default_target] lean_lib Own where\n  globs := #[.submodules `Own]\n\
         @[default_target] lean_lib Early where\n  precompileModules := true\n\
         @[default_target] lean_lib Later where\n  \
           leanOptions := #[⟨`experimental.module, true⟩, ⟨`compiler.postponeCompile, true⟩]\n\
         @[default_target] lean_exe tool where\n  root := `Tool\n\
         @[test_driver] lean_exe tests where\n  root := `Tests\n",
    ),
    (
        "Early.lean",
        "initialize counter : IO.Ref Nat ← IO.mkRef 5\n\
         @[noinline] def early (n : Nat) : Nat := n + 2\n",
    ),
    (
        "Later.lean",
        "module\n@[noinline] public def later (n : Nat) : Nat := n * 3\n",
    ),
    (
        "Own/M.lean",
        "import Early\ntheorem own_comm (a b : Nat) : a + b = b + a := by omega\n\
         def m : Nat := early 1\n#eval early 1\n",
    ),
    (
        "Own/X.lean",
        "import Own.M\ndef x (n : Nat) : Nat := m + n\n",
    ),
    ("Tool.lean", TOOL),
    (
        "Tests.lean",
        "import Own.X\ndef main : IO UInt32 := return if x 1 == 4 then 0 else 1\n",
    ),
    (
        "One.lean",
        "import Own.X\ndef main : IO Unit := IO.println (x 2)\n",
    ),
    ("Exact.lean", EXACT),
    ("lean-toolchain", crate::util::TOOLCHAIN_FILE),
];

/// A program. (Before Lean v4.36.0 stock Lake links none that imports a module whose code is generated later: the C
/// of that module has its initializer under a name without the package.)
const TOOL: &str = if slean_base::lean_release::MINOR < 36 {
    "import Own.X\ndef main : IO Unit := IO.println (x 6)\n"
} else {
    "import Own.X\nimport Later\ndef main : IO Unit := IO.println (x (later 2))\n"
};

/// The file that is edited, and asked of the `repl`: its search looks at the whole library.
const EXACT: &str =
    "import Own.X\ntheorem found (a b c : Nat) : a + b + c = a + (b + c) := by exact?\n";

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["slean"])?;
    let lean = match args.value("slean") {
        Some(lean) => std::fs::canonicalize(lean).map_err(|e| format!("{lean}: {e}"))?,
        None => repo_root().join("target/slean-toolchain/bin/lean"),
    };
    let bin = lean.parent().ok_or("--slean: not a toolchain's bin/lean")?;
    let mut wrong = Vec::new();
    for packs in [true, false] {
        let what = if packs {
            "by default"
        } else {
            "with SLEAN_PACK=0"
        };
        let found = Check::made(bin, packs).and_then(|c| c.run())?;
        let known = |f: &String| packs && KNOWN.iter().any(|k| f.contains(&format!("/{k}: ")));
        let (known, new): (Vec<String>, Vec<String>) = found.wrong.into_iter().partition(known);
        println!(
            "own-files-check: {what}: {} files, {} of them wrong, {} known",
            found.looked_at,
            new.len(),
            known.len()
        );
        wrong.extend(new.iter().map(|f| format!("{what}: {f}")));
        if packs && known.len() != KNOWN.len() {
            wrong.push(format!("one of {KNOWN:?} is no more: take it off the list"));
        }
    }
    match wrong.is_empty() {
        true => Ok(()),
        false => Err(format!(
            "own-files-check: files that hold addresses, or have the name of one of Lean's:\n{}",
            wrong.join("\n")
        )),
    }
}

/// The files that still hold addresses by default. The list only gets shorter: one that isn't there any more is an
/// error too. `leanir` writes these two, of a module whose code is generated later.
const KNOWN: [&str; 2] = ["Later.ir", "Later.ir.sig"];

/// What [`look_at`] found.
pub struct Found {
    pub looked_at: usize,
    /// The files that shouldn't be there, each with what is wrong.
    pub wrong: Vec<String>,
}

/// Looks at every file under `dirs`. `asked_for`: whether somebody asked for the one at that path to be one of
/// Lean's.
pub fn look_at(dirs: &[&Path], asked_for: impl Fn(&Path) -> bool) -> Result<Found, String> {
    let mut found = Found {
        looked_at: 0,
        wrong: Vec::new(),
    };
    let mut todo: Vec<PathBuf> = dirs.iter().map(|d| d.to_path_buf()).collect();
    while let Some(dir) = todo.pop() {
        for e in std::fs::read_dir(&dir).map_err(|e| at(&dir, e))? {
            let path = e.map_err(|e| at(&dir, e))?.path();
            let kind = path.symlink_metadata().map_err(|e| at(&path, e))?;
            if kind.is_dir() {
                todo.push(path);
            } else if kind.is_file() {
                found.looked_at += 1;
                let name = path.file_name().unwrap_or_default().to_string_lossy();
                let named = [".olean", ".olean.server", ".olean.private"]
                    .iter()
                    .any(|x| name.ends_with(x));
                let what = match (holds_objects(&path)?, named) {
                    _ if asked_for(&path) => continue,
                    (true, _) => "holds addresses",
                    (false, true) => "has the name of one of Lean's",
                    (false, false) => continue,
                };
                found.wrong.push(format!("{}: {what}", path.display()));
            }
        }
    }
    found.wrong.sort();
    match found.looked_at {
        0 => Err("no file was looked at".into()),
        _ => Ok(found),
    }
}

/// Whether the file at `path` holds Lean's objects as they lie in memory: whether what an `.olean` file begins
/// with begins it, or one of its pages.
fn holds_objects(path: &Path) -> Result<bool, String> {
    let bytes = std::fs::read(path).map_err(|e| at(path, e))?;
    // (the byte after is its version, where a text has a letter)
    let begins = |p: &[u8]| p.starts_with(b"olean") && p.get(5).is_some_and(|v| *v < 32);
    Ok(bytes.chunks(4096).any(begins))
}

/// An error at the path `p`.
fn at(p: &Path, e: std::io::Error) -> String {
    format!("{}: {e}", p.display())
}

/// The workspace in one of the two modes.
struct Check<'a> {
    bin: &'a Path,
    packs: bool,
    /// Everything that the programs may write is below: the workspace, the home, the temporary files.
    dir: PathBuf,
}

impl Check<'_> {
    fn made(bin: &Path, packs: bool) -> Result<Check<'_>, String> {
        let dir = repo_root().join("target/own-files-check");
        let dir = dir.join(if packs { "slean" } else { "olean" });
        let _ = std::fs::remove_dir_all(&dir);
        for d in ["home", "tmp", "ws/Own"] {
            let d = dir.join(d);
            std::fs::create_dir_all(&d).map_err(|e| at(&d, e))?;
        }
        for (name, text) in FILES {
            let p = dir.join("ws").join(name);
            std::fs::write(&p, text).map_err(|e| at(&p, e))?;
        }
        Ok(Check { bin, packs, dir })
    }

    /// `exe` of the toolchain in the workspace, with nothing of the caller's environment but `PATH`.
    fn command(&self, exe: &str) -> Command {
        let mut c = Command::new(self.bin.join(exe));
        let path = std::env::var("PATH").unwrap_or_default();
        c.current_dir(self.dir.join("ws"))
            .env_clear()
            .env("PATH", format!("{}:{path}", self.bin.display()))
            .env("HOME", self.dir.join("home"))
            .env("TMPDIR", self.dir.join("tmp"))
            .env("SLEAN_CDN", "0");
        if !self.packs {
            c.env("SLEAN_PACK", "0");
        }
        c
    }

    /// Runs `c`, and gives what it printed; an error when it fails.
    fn out(&self, mut c: Command, what: &str) -> Result<String, String> {
        let o = c.output().map_err(|e| format!("{what}: {e}"))?;
        let text = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
        match o.status.success() {
            true => Ok(text(&o.stdout)),
            false => Err(format!(
                "{what}: {}\n{}{}",
                o.status,
                text(&o.stdout),
                text(&o.stderr)
            )),
        }
    }

    fn lake(&self, args: &[&str]) -> Result<String, String> {
        let mut c = self.command("lake");
        c.args(args);
        self.out(c, &format!("lake {}", args.join(" ")))
    }

    fn run(&self) -> Result<Found, String> {
        let ws = self.dir.join("ws");
        let must = |what: &str, got: &str, want: &str| match got.contains(want) {
            true => Ok(()),
            false => Err(format!("{what}: no {want:?} in\n{got}")),
        };
        self.lake(&["build"])?;
        must("lake exe", &self.lake(&["exe", "tool"])?, "9")?;
        self.lake(&["test"])?;
        // An edit, and Lake's artifact cache.
        let m = ws.join("Own/M.lean");
        let edited = |n: usize| {
            let text = std::fs::read_to_string(&m).map_err(|e| at(&m, e))?;
            std::fs::write(&m, format!("{text}def m{n} : Nat := {n}\n")).map_err(|e| at(&m, e))
        };
        edited(1)?;
        self.lake(&["build"])?;
        edited(2)?;
        let mut c = self.command("lake");
        c.arg("build").env("LAKE_ARTIFACT_CACHE", "true");
        self.out(c, "lake build, with the artifact cache")?;
        // `lean` by itself.
        let own = ".lake/build/lib/lean/One.slean";
        self.lake(&["env", "lean", "-o", own, "One.lean"])?;
        let ran = self.lake(&["env", "lean", "--run", "One.lean"])?;
        must("lean --run", &ran, "5")?;
        self.lake(&["env", "leanchecker", "Own.X"])?;
        // What `lake env` gives a program that it runs, as `lake serve` gives the server.
        let mut env: Vec<(String, String)> = self
            .lake(&["env"])?
            .lines()
            .filter_map(|l| l.split_once('='))
            .map(|(k, v)| (k.to_string(), v.to_string()))
            .collect();
        if !self.packs {
            let lib = lean_sysroot()?.join("lib/lean");
            let path = env.iter_mut().find(|(k, _)| k == "LEAN_PATH");
            let path = path.ok_or("lake env: no LEAN_PATH")?;
            path.1.push_str(&format!(":{}", lib.display()));
        }
        self.repl(&env)?;
        self.editor(&env)?;
        let (lake, slean) = (
            self.dir.join("home/.cache/lake"),
            self.dir.join("home/.cache/slean"),
        );
        if !slean.is_dir() || !lake.is_dir() {
            return Err(format!("no caches in {}", self.dir.display()));
        }
        look_at(&[&self.dir], |p| {
            let name = p.file_name().unwrap_or_default().to_string_lossy();
            let of_lean = [
                ".olean",
                ".olean.server",
                ".olean.private",
                ".ir",
                ".ir.sig",
            ];
            let module = of_lean.iter().any(|x| name.ends_with(x)) && !p.starts_with(&slean);
            !self.packs && (module || SAVED.iter().any(|s| p == ws.join(s)))
        })
    }

    /// One `repl`: `exact?`, its environment saved, and the state of a proof.
    fn repl(&self, env: &[(String, String)]) -> Result<(), String> {
        let requests = [
            json!({ "cmd": EXACT }),
            json!({ "cmd": "theorem s (a : Nat) : a = a := by sorry", "env": 0 }),
            json!({ "pickleTo": SAVED[0], "env": 0 }),
            json!({ "pickleTo": SAVED[1], "proofState": 0 }),
        ];
        let mut c = self.command("repl");
        let mut child = c
            .envs(env.iter().cloned())
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|e| format!("repl: {e}"))?;
        let mut input = child.stdin.take().ok_or("repl: no input")?;
        for r in &requests {
            write!(input, "{r}\n\n").map_err(|e| format!("repl: {e}"))?;
        }
        drop(input);
        let o = child.wait_with_output().map_err(|e| format!("repl: {e}"))?;
        let said = String::from_utf8_lossy(&o.stdout);
        let saved = SAVED.iter().all(|s| self.dir.join("ws").join(s).is_file());
        match said.contains("exact Nat.add_assoc") && saved {
            true => Ok(()),
            false => Err(format!(
                "the repl's answers, its state saved: {saved}\n{said}"
            )),
        }
    }

    /// The language server: `exact?`, and an edit.
    fn editor(&self, env: &[(String, String)]) -> Result<(), String> {
        let ws = self.dir.join("ws");
        let mut env = env.to_vec();
        for (k, v) in self.command("lean").get_envs() {
            let v = v.map(|v| v.to_string_lossy().into_owned());
            env.push((k.to_string_lossy().into_owned(), v.unwrap_or_default()));
        }
        let mut lsp = Lsp::start(&self.bin.join("lean"), &[], &ws, &env, None)?;
        let timeout = Duration::from_secs(120);
        let r = (|| {
            lsp.initialize(&ws, timeout)?;
            let uri = format!("file://{}", ws.join("Exact.lean").display());
            for version in 1..=2 {
                let since = Instant::now();
                let text = format!("{EXACT}def edited : Nat := {version}\n");
                lsp.send_version(&uri, version, &text)?;
                let (_, said): (_, Value) = lsp.processed(&uri, version, since, timeout)?;
                if !said.to_string().contains("exact Nat.add_assoc") {
                    return Err(format!("the editor, version {version}: {said}"));
                }
            }
            // (for what a server saves beside its answers)
            std::thread::sleep(Duration::from_secs(3));
            Ok(())
        })();
        lsp.stop();
        r
    }
}

/// What the `repl` saves, in the workspace: its environment and a proof's state.
const SAVED: [&str; 2] = ["saved.environment", "saved.proof"];
