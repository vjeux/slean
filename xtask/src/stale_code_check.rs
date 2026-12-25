//! `cargo xtask stale-code-check`: a process that imports more than once runs each function's code
//! for the versions of the modules it imported (spec 015 FR73): a REPL's commands, an editor's file
//! workers. Runs of `lean`, each a process of its own, are held to the same answers.
//!
//! In each case three loops of module `X`, hot enough to be compiled just in time, call the function
//! `g` and read the constant `c` of module `M`, and call the function `gn` of module `N`, which calls
//! `g`. `X` imports `N`, which imports `M`. `M` is then edited, twice, and the workspace built again:
//! `X`'s and `N`'s own contents stay what they were, so only what they import tells the loops' and
//! `gn`'s new code from the old.

use crate::lsp_replay::Lsp;
use crate::util::{Args, lean_sysroot, repo_root};
use serde_json::json;
use std::io::{BufRead as _, BufReader, Write as _};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::time::{Duration, Instant};

pub const USAGE: &str = "  stale-code-check [--slean BIN]
      After an edit of a module, no process runs code compiled from its old version (spec 015
      FR73). Loops compiled just in time call a function and read a constant of a module two imports
      below theirs, and call one of the module between that calls the function; the function and the
      constant are edited twice, the workspace built each time, and each run after must print
      what stock Lean's `lean` prints and reject, as it does, a `native_decide` proof of the old
      value, from which the new definition proves `False`: runs of `lean`, commands of one `repl`,
      and a file reopened in one `lean --server`; with plain modules, and with `module` files, where
      the edit is of bodies that no importer sees; the modules built as `.slean` files, and as
      `.olean` ones (`SLEAN_PACK=0`). Then many versions of the module, one after the other, through
      one `repl`; in one `repl`, a function named as one of Lean's that its importers do not
      import, after commands that ran Lean's; a `repl` that imports the module while a build
      replaces it (spec 044 FR22); and runs of `lean` and a `repl` around another version stored into
      a module's `.olean` file through a mapping, which leaves the file's size and times as they were
      (spec 017 FR27), or two whose imports of each other are turned round (spec 011 FR32), or with a proof
      in the proof cache that the first version's tactic made (spec 017 FR48): each prints
      what stock Lean does, and a damaged version, whatever it does, proves no `False`. And `exact?` in a
      process that imported a module before it was built again, and in the next process. BIN is a slean
      toolchain's lean (default target/slean-toolchain/bin/lean).
";

/// The loop's iterations: past the just-in-time compiler's thresholds.
const N: usize = 200_000;

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["slean"])?;
    let toolchain = match args.value("slean") {
        Some(lean) => std::fs::canonicalize(lean)
            .map_err(|e| format!("{lean}: {e}"))?
            .ancestors()
            .nth(2)
            .ok_or("--slean: not a toolchain's bin/lean")?
            .to_path_buf(),
        None => repo_root().join("target/slean-toolchain"),
    };
    let stock = lean_sysroot()?;
    let scratch = repo_root().join("target/stale-code-check");
    let _ = std::fs::remove_dir_all(&scratch);
    let mut failures = Vec::new();
    let cases = [
        ("lean", runs as Case),
        ("repl", repl as Case),
        ("editor", editor as Case),
        ("many versions", versions as Case),
        ("replaced while imported", replaced as Case),
        (
            "another module's function of the same name",
            same_name as Case,
        ),
    ];
    let kinds = [(false, true), (true, true), (false, false), (true, false)];
    for (k, (modules, packs)) in kinds.into_iter().enumerate() {
        let plain_files = [
            ("stored through a mapping", stored as Case),
            ("`exact?` after a rebuild", exact_after_a_rebuild as Case),
        ];
        let plain_files = plain_files.into_iter().filter(|_| !modules && !packs);
        let cases = cases.into_iter().chain(plain_files);
        for (c, (name, case)) in cases.enumerate() {
            let what = format!(
                "{name}, {} built as {}",
                if modules { "module files" } else { "files" },
                if packs { ".slean" } else { ".olean" }
            );
            let w = Workspace {
                dir: scratch.join(format!("{k}{c}")),
                modules,
                packs,
                toolchain: toolchain.clone(),
                stock: stock.clone(),
            };
            let r = w.write_all().and_then(|()| case(&w));
            match r {
                Ok(()) => println!("stale-code-check: ok: {what}"),
                Err(e) => {
                    println!("stale-code-check: FAILED: {what}\n{e}");
                    failures.push(what);
                }
            }
        }
    }
    if failures.is_empty() {
        Ok(())
    } else {
        Err(format!("stale-code-check: {}", failures.join("; ")))
    }
}

type Case = fn(&Workspace) -> Result<(), String>;

/// A generated workspace, built with slean, and its copy built with stock Lean.
struct Workspace {
    dir: PathBuf,
    /// Whether its modules are `module` files, the edited bodies private to theirs.
    modules: bool,
    /// Whether they are built as `.slean` files, not `.olean` ones.
    packs: bool,
    toolchain: PathBuf,
    stock: PathBuf,
}

/// The file that prints the loops' values.
const EVAL: &str = "C.lean";
/// The file that proves the first loop's value before any edit, and once edited `False` from it.
const PROOF: &str = "P.lean";
/// The same two, themselves `module` files: they import the public part of `X` and the code it
/// needs, not its private definitions (of which they prove nothing).
const MODULE_EVAL: &str = "ME.lean";
const MODULE_PROOF: &str = "MP.lean";

impl Workspace {
    fn write_all(&self) -> Result<(), String> {
        for root in [self.dir.join("slean"), self.dir.join("stock")] {
            let write = |p: &str, s: &str| -> Result<(), String> {
                let p = root.join(p);
                let d = p.parent().ok_or("no parent")?;
                std::fs::create_dir_all(d).map_err(|e| format!("{}: {e}", d.display()))?;
                std::fs::write(&p, s).map_err(|e| format!("{}: {e}", p.display()))
            };
            write(
                "lakefile.toml",
                "name = \"stale\"\ndefaultTargets = [\"Stale\"]\n[[lean_lib]]\nname = \"Stale\"\n\
                 globs = [\"Stale.+\"]\n",
            )?;
            let (module, import, public) = if self.modules {
                ("module\n", "public import", "public ")
            } else {
                ("", "import", "")
            };
            write(
                "Stale/N.lean",
                &format!(
                    "{module}{import} Stale.M\n\
                     @[noinline] {public}def gn (n : Nat) : Nat := g n\n"
                ),
            )?;
            write(
                "Stale/X.lean",
                &format!(
                    "{module}{import} Stale.N\n\
                     @[noinline] {public}def h (n acc : Nat) : Nat := match n with\n  \
                       | 0 => acc\n  | k + 1 => h k (g acc)\n\
                     @[noinline] {public}def hc (n acc : Nat) : Nat := match n with\n  \
                       | 0 => acc\n  | k + 1 => hc k (acc + c)\n\
                     @[noinline] {public}def hn (n acc : Nat) : Nat := match n with\n  \
                       | 0 => acc\n  | k + 1 => hn k (gn acc)\n"
                ),
            )?;
            let eval = format!("import Stale.X\n#eval (h {N} 0, hc {N} 0, hn {N} 0)\n");
            if self.modules {
                write(MODULE_EVAL, &format!("module\nmeta {eval}"))?;
                write(
                    MODULE_PROOF,
                    &format!("module\npublic meta import Stale.X\n{}", old_value()),
                )?;
            }
            write(EVAL, &eval)?;
        }
        self.set_step(1)
    }

    /// Writes `M`, its `g` adding `s` to its argument and its `c` being `s`, and [`PROOF`].
    fn set_step(&self, s: usize) -> Result<(), String> {
        let (module, public) = if self.modules {
            ("module\n", "public ")
        } else {
            ("", "")
        };
        let m = format!(
            "{module}@[noinline] {public}def g (n : Nat) : Nat := n + {s}\n\
             @[noinline] {public}def c : Nat := (List.range {s}).length\n"
        );
        let mut proof = format!("import Stale.X\n{}", old_value());
        if s > 1 && !self.modules {
            proof.push_str(&format!(
                "theorem new (n acc : Nat) : h n acc = acc + {s} * n := by\n  \
                   induction n generalizing acc with\n  \
                   | zero => simp [h]\n  \
                   | succ k ih => rw [h, ih]; simp only [g]; omega\n\
                 theorem boom : False := by\n  \
                   have a := new {N} 0\n  \
                   have b := old\n  \
                   omega\n"
            ));
        }
        for root in ["slean", "stock"] {
            for (p, text) in [("Stale/M.lean", &m), (PROOF, &proof)] {
                let p = self.dir.join(root).join(p);
                std::fs::write(&p, text).map_err(|e| format!("{}: {e}", p.display()))?;
            }
        }
        Ok(())
    }

    /// `exe args` of the toolchain `slean` or stock Lean's, in its copy: exit code and output.
    fn run(&self, slean: bool, exe: &str, args: &[&str]) -> Result<(i32, String), String> {
        let o = self
            .command(slean, exe)
            .args(args)
            .output()
            .map_err(|e| format!("{exe}: {e}"))?;
        let mut out = String::from_utf8_lossy(&o.stdout).into_owned();
        out.push_str(&String::from_utf8_lossy(&o.stderr));
        Ok((o.status.code().unwrap_or(-1), out))
    }

    fn command(&self, slean: bool, exe: &str) -> Command {
        let (root, toolchain) = if slean {
            ("slean", &self.toolchain)
        } else {
            ("stock", &self.stock)
        };
        let bin = toolchain.join("bin");
        let mut c = Command::new(bin.join(exe));
        c.current_dir(self.dir.join(root));
        c.env_remove("SLEAN_OFF").env_remove("SLEAN_PACK");
        c.envs(self.env(toolchain));
        c
    }

    /// The environment of the commands of `toolchain`.
    fn env(&self, toolchain: &Path) -> Vec<(String, String)> {
        let path = std::env::var("PATH").unwrap_or_default();
        let bin = toolchain.join("bin");
        let packs = if self.packs { "1" } else { "0" };
        [
            ("PATH", format!("{}:{path}", bin.display())),
            ("LEAN_SYSROOT", toolchain.display().to_string()),
            ("SLEAN_PACK", packs.to_string()),
            ("LEAN_PATH", ".lake/build/lib/lean".to_string()),
            (
                "XDG_CACHE_HOME",
                self.dir.join("cache").display().to_string(),
            ),
            ("SLEAN_CDN", "0".to_string()),
        ]
        .into_iter()
        .map(|(k, v)| (k.to_string(), v))
        .collect()
    }

    /// Sets the step to `s` and builds both copies.
    fn build(&self, s: usize) -> Result<(), String> {
        self.set_step(s)?;
        self.lake_build(true)?;
        self.lake_build(false)
    }

    /// `lake build` in slean's copy or stock Lean's.
    fn lake_build(&self, slean: bool) -> Result<(), String> {
        match self.run(slean, "lake", &["build"])? {
            (0, _) => Ok(()),
            (code, out) => Err(format!("lake build: exit {code}\n{out}")),
        }
    }

    /// The files that print the loops' values, and those that prove one before any edit.
    fn files(&self) -> (&'static [&'static str], &'static [&'static str]) {
        if self.modules {
            (&[EVAL, MODULE_EVAL], &[PROOF, MODULE_PROOF])
        } else {
            (&[EVAL], &[PROOF])
        }
    }

    /// What stock Lean's `lean` prints for the files that print the loops' values, having checked
    /// that it accepts the others exactly before any edit.
    fn expected(&self, s: usize) -> Result<String, String> {
        let want = values(s);
        let (evals, proofs) = self.files();
        for f in evals {
            let (code, out) = self.run(false, "lean", &[f])?;
            if code != 0 || out.trim() != want {
                return Err(format!("stock lean {f} (g adds {s}): exit {code}\n{out}"));
            }
        }
        for f in proofs {
            let (code, out) = self.run(false, "lean", &[f])?;
            if (code == 0) != (s == 1) || out.contains(REJECTED) != (s > 1) {
                return Err(format!("stock lean {f} (g adds {s}): exit {code}\n{out}"));
            }
        }
        Ok(want)
    }
}

/// The loops' values with the step `s`, as `#eval` prints them.
fn values(s: usize) -> String {
    format!("({0}, {0}, {0})", s * N)
}

/// The theorem that the first loop has the value it had before any edit.
fn old_value() -> String {
    format!("theorem old : h {N} 0 = {N} := by native_decide\n")
}

/// The message of a `native_decide` whose proposition its evaluation found false.
const REJECTED: &str = "evaluated that the proposition";

/// Runs of `lean`, each a process of its own.
fn runs(w: &Workspace) -> Result<(), String> {
    for s in 1..=3 {
        w.build(s)?;
        let want = w.expected(s)?;
        let (evals, proofs) = w.files();
        for f in evals {
            let (code, out) = w.run(true, "lean", &[f])?;
            if code != 0 || out.trim() != want {
                return Err(format!(
                    "g adds {s}, {f}: exit {code}, printed\n{out}not {want}"
                ));
            }
        }
        for f in proofs {
            let (code, out) = w.run(true, "lean", &[f])?;
            if (code == 0) != (s == 1) || out.contains(REJECTED) != (s > 1) {
                return Err(format!("g adds {s}, {f}: exit {code}\n{out}"));
            }
        }
    }
    Ok(())
}

/// One `repl` process, whose every command imports the modules again.
struct Repl {
    child: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
    /// Where what it prints beside its answers goes.
    beside: PathBuf,
}

impl Repl {
    fn start(w: &Workspace) -> Result<Repl, String> {
        Repl::start_with(w, &[])
    }

    /// With the environment variables `env` too.
    fn start_with(w: &Workspace, env: &[(&str, &str)]) -> Result<Repl, String> {
        let beside = w.dir.join("repl.stderr");
        let stderr = std::fs::File::create(&beside).map_err(|e| at(&beside, e))?;
        let mut child = w
            .command(true, "repl")
            .envs(env.iter().copied())
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(stderr)
            .spawn()
            .map_err(|e| format!("repl: {e}"))?;
        let input = child.stdin.take().ok_or("no input")?;
        let output = BufReader::new(child.stdout.take().ok_or("no output")?);
        Ok(Repl {
            child,
            input,
            output,
            beside,
        })
    }

    /// [`Repl::ask`] of a `repl` that has a module of `dir` whose file was just written over in place. That can end a process that has the
    /// module, stock Lean's as well as slean's. With a request pending another worker takes it; with nothing asked the `repl` ends as its
    /// worker did, and here another one is asked. (Dec 25: a thread gives back what it kept of the module, some time after its last work.)
    fn ask_after_a_store(
        &mut self,
        w: &Workspace,
        dir: &Path,
        file: &str,
    ) -> Result<String, String> {
        let why = match self.ask(w, file) {
            Ok(said) => return Ok(said),
            Err(why) => why,
        };
        let started = Instant::now();
        while !matches!(self.child.try_wait(), Ok(Some(_))) {
            if started.elapsed() > Duration::from_secs(10) {
                return Err(why);
            }
            std::thread::sleep(Duration::from_millis(10));
        }
        let beside = std::fs::read_to_string(&self.beside).map_err(|e| at(&self.beside, e))?;
        if !beside.contains("An access that this memory doesn't allow") {
            return Err(format!("{why}\n{beside}"));
        }
        *self = Repl::start_with(w, &[("LEAN_PATH", &dir.display().to_string())])?;
        self.ask(w, file)
    }

    /// The messages of the text of `file`, of slean's copy, as a command (which cannot start with
    /// `module`).
    fn ask(&mut self, w: &Workspace, file: &str) -> Result<String, String> {
        let p = w.dir.join("slean").join(file);
        let cmd = std::fs::read_to_string(&p).map_err(|e| format!("{}: {e}", p.display()))?;
        write!(self.input, "{}\n\n", json!({ "cmd": cmd }))
            .and_then(|()| self.input.flush())
            .map_err(|e| format!("repl: {e}"))?;
        // An answer ends with an empty line.
        let mut answer = String::new();
        loop {
            let mut line = String::new();
            let n = self.output.read_line(&mut line);
            if n.map_err(|e| e.to_string())? == 0 {
                return Err(format!("{file}: the repl ended: {answer}"));
            }
            if line.trim().is_empty() && !answer.is_empty() {
                break;
            }
            answer.push_str(line.trim_end());
        }
        let v: serde_json::Value =
            serde_json::from_str(&answer).map_err(|e| format!("{e}: {answer}"))?;
        let messages = v["messages"].as_array().into_iter().flatten();
        Ok(messages
            .filter_map(|m| m["data"].as_str())
            .map(|m| format!("{m}\n"))
            .collect())
    }
}

impl Drop for Repl {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// Commands of one `repl` process.
fn repl(w: &Workspace) -> Result<(), String> {
    w.build(1)?;
    let mut repl = Repl::start(w)?;
    for s in 1..=3 {
        if s > 1 {
            w.build(s)?;
        }
        let want = w.expected(s)?;
        for k in 0..3 {
            let a = repl.ask(w, EVAL)?;
            if a.trim() != want {
                return Err(format!("g adds {s}, command {k}: {a}\nnot {want}"));
            }
        }
        let a = repl.ask(w, PROOF)?;
        if a.contains(REJECTED) != (s > 1) {
            return Err(format!("g adds {s}, {PROOF}: {a}"));
        }
    }
    Ok(())
}

/// Many versions of a module, one after the other, through one `repl`: no version's code is taken
/// for a later one's, whose objects could be where an earlier one's were.
fn versions(w: &Workspace) -> Result<(), String> {
    w.lake_build(true)?;
    let mut repl = Repl::start(w)?;
    for s in 1..=24 {
        w.set_step(s)?;
        w.lake_build(true)?;
        let a = repl.ask(w, EVAL)?;
        if a.trim() != values(s) {
            return Err(format!("g adds {s}: {a}\nnot {}", values(s)));
        }
    }
    Ok(())
}

/// A module replaced while one `repl` imports it (spec 044 FR22): the next version's files are moved into
/// place by an `initialize` of another module, which the import runs once it has read them all. That
/// command has the version before, the later ones the next. Red first: an import was kept under what its
/// files were at its end, and the process had the version before for good.
fn replaced(w: &Workspace) -> Result<(), String> {
    let root = w.dir.join("slean");
    let lib = root.join(".lake/build/lib/lean/Stale");
    let (aside, next) = (root.join("aside"), root.join("next"));
    let at = |p: &Path, e: std::io::Error| format!("{}: {e}", p.display());
    let hook = "import Stale.X\n\
        initialize do\n  \
          let dir : System.FilePath := \"next\"\n  \
          if ← dir.pathExists then\n    \
            for f in ← dir.readDir do\n      \
              let to : System.FilePath := \".lake/build/lib/lean/Stale\"\n      \
              IO.FS.rename f.path (to / f.fileName)\n    \
            IO.FS.removeDir dir\n";
    let eval = format!("import Stale.X\nimport Stale.Hook\n#eval (h {N} 0, hc {N} 0, hn {N} 0)\n");
    for (file, text) in [("Stale/Hook.lean", hook), ("Hooked.lean", &eval)] {
        let p = root.join(file);
        std::fs::write(&p, text).map_err(|e| at(&p, e))?;
    }
    w.set_step(2)?;
    w.lake_build(true)?;
    std::fs::create_dir(&aside).map_err(|e| at(&aside, e))?;
    for f in std::fs::read_dir(&lib).map_err(|e| at(&lib, e))? {
        let f = f.map_err(|e| at(&lib, e))?;
        std::fs::copy(f.path(), aside.join(f.file_name())).map_err(|e| at(&aside, e))?;
    }
    w.set_step(1)?;
    w.lake_build(true)?;
    let mut repl = Repl::start(w)?;
    std::fs::rename(&aside, &next).map_err(|e| at(&next, e))?;
    for s in [1, 2, 2] {
        let a = repl.ask(w, "Hooked.lean")?;
        if a.trim() != values(s) {
            return Err(format!("{a}\nnot {}", values(s)));
        }
    }
    Ok(())
}

/// What a file says of the two versions of [`stored`]'s `X`: a proof of `False` where the constants of the one
/// come with the module that the other imports.
const STORED: &str = "import X\n#print foo_is\n#eval foo\n\
    theorem False.proved : False := absurd foo_is (by decide)\n#print axioms False.proved\n";

/// spec 017 FR27, spec 011 FR32: the other version of a module, which imports another module, stored into its
/// `.olean` file through a mapping that stays, on a file system that doesn't date it (tmpfs, where there is
/// one). Each later run of `lean`, and command of one `repl`, answers as stock Lean's run. Red first: what the
/// module imports was recorded by the file's identity, and `False` had a proof with no axiom. One version
/// has its root object at another place, where a `repl` ended that looked at the root it had. Then damaged
/// versions, which the record of valid files (spec 017 FR22) takes for a valid one: an error or a crash
/// will do, a proof of `False` won't.
fn stored(w: &Workspace) -> Result<(), String> {
    let shm = Path::new("/dev/shm");
    let temp = std::env::temp_dir();
    let dir = if shm.is_dir() { shm } else { &temp };
    let dir = dir.join(format!("slean-stored-{}", std::process::id()));
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let disk = w.dir.join("proofs-on-disk");
    std::fs::create_dir_all(&disk).map_err(|e| at(&disk, e))?;
    let r = stored_in(w, &dir)
        .and_then(|()| turned_round(w, &dir))
        .and_then(|()| cached_proof(w, &dir))
        .and_then(|()| cached_proof(w, &disk));
    let _ = std::fs::remove_dir_all(&dir);
    r
}

/// An error at the path `p`.
fn at(p: &Path, e: std::io::Error) -> String {
    format!("{}: {e}", p.display())
}

/// A run of `lean`, slean's or stock Lean's, with the modules of `dir`: its exit code and what it printed.
fn lean_with(
    w: &Workspace,
    dir: &Path,
    slean: bool,
    args: &[&str],
) -> Result<(i32, String), String> {
    let mut lean = w.command(slean, "lean");
    lean.current_dir(w.dir.join("slean")).env("LEAN_PATH", dir);
    let o = lean.args(args).output().map_err(|e| format!("lean: {e}"))?;
    let out = String::from_utf8_lossy(&o.stdout).into_owned();
    Ok((o.status.code().unwrap_or(-1), out))
}

/// Writes the module `name`, `text`, compiled into `dir`; its `.olean` file.
fn compiled(w: &Workspace, dir: &Path, name: &str, text: &str) -> Result<Vec<u8>, String> {
    let (source, olean) = (format!("{name}.lean"), dir.join(format!("{name}.olean")));
    std::fs::write(w.dir.join("slean").join(&source), text).map_err(|e| at(dir, e))?;
    let args = ["-o", &olean.display().to_string(), &source];
    let (code, out) = lean_with(w, dir, true, &args)?;
    if code != 0 {
        return Err(format!("lean -o {name}.olean: exit {code}\n{out}"));
    }
    std::fs::read(&olean).map_err(|e| at(&olean, e))
}

/// Makes the file at `path` one that holds `bytes`, and maps it to store others there.
fn mapped(path: &Path, bytes: &[u8]) -> Result<slean_olean::archive::WritableMap, String> {
    let _ = std::fs::remove_file(path);
    let file = std::fs::File::options()
        .read(true)
        .write(true)
        .create_new(true)
        .open(path)
        .map_err(|e| at(path, e))?;
    file.set_len(bytes.len() as u64).map_err(|e| at(path, e))?;
    let mut map = slean_olean::archive::map_writable(&file).map_err(|e| at(path, e))?;
    map.copy_from_slice(bytes);
    Ok(map)
}

/// spec 011 FR32: two modules whose imports are turned round while a `repl` has the old ones: A imports B, and B
/// C, then B imports A, and A C. B's new version replaces the file, A's is stored into it through a mapping. The
/// `repl` answers as before, with the new ones. (Red first: an import's first walk, which goes by what the earlier
/// import read of A and by what B's file says now, went round until the stack ended.)
fn turned_round(w: &Workspace, dir: &Path) -> Result<(), String> {
    let file = |name: &str| dir.join(format!("{name}.olean"));
    let module = |import: &str, name: &str, n: usize| {
        format!("import Turn{import}\ndef turn{name} : Nat := {n}\n")
    };
    compiled(w, dir, "TurnC", "def turnC : Nat := 0\n")?;
    let b = compiled(w, dir, "TurnB", &module("C", "B", 1))?;
    let mut a = compiled(w, dir, "TurnA", &module("B", "A", 1))?;
    let mut new_a = compiled(w, dir, "TurnA", &module("C", "A", 2))?;
    let new_b = compiled(w, dir, "TurnB", &module("A", "B", 2))?;
    let size = a.len().max(new_a.len()) + 64;
    pad(&mut a, size);
    pad(&mut new_a, size);
    let mut map = mapped(&file("TurnA"), &a)?;
    let replace = |bytes: &[u8]| {
        std::fs::write(file("new"), bytes)
            .and_then(|()| std::fs::rename(file("new"), file("TurnB")))
            .map_err(|e| at(dir, e))
    };
    replace(&b)?;
    let text = "import TurnA\nimport TurnB\n#eval (turnA, turnB)\n";
    std::fs::write(w.dir.join("slean/Turned.lean"), text).map_err(|e| at(dir, e))?;
    std::thread::sleep(Duration::from_millis(3300));
    let mut repl = Repl::start_with(w, &[("LEAN_PATH", &dir.display().to_string())])?;
    let (old, new) = ((1, &a, &b), (2, &new_a, &new_b));
    for (n, a, b) in [old, new, old, new] {
        map.copy_from_slice(a);
        replace(b)?;
        let want = format!("({n}, {n})");
        // (at once: the `repl` still has the version before)
        let said = repl.ask_after_a_store(w, dir, "Turned.lean")?;
        if !said.contains(&want) {
            return Err(format!("turned round, version {n}, in a repl: {said}"));
        }
        for (who, slean) in [("stock Lean", false), ("lean", true)] {
            let (code, out) = lean_with(w, dir, slean, &["Turned.lean"])?;
            if (code, out.trim()) != (0, &*want) {
                return Err(format!(
                    "turned round, {who}, version {n}: exit {code}\n{out}"
                ));
            }
        }
        // (a request that ends the process it runs in is asked again of another)
        let beside = std::fs::read_to_string(&repl.beside).map_err(|e| at(&repl.beside, e))?;
        if beside.contains("overflow") {
            return Err(format!("turned round, version {n}, in a repl: {beside}"));
        }
    }
    Ok(())
}

/// spec 017 FR48: a module's other version stored over its file in place, the time put back, and a proof made with the
/// first one in the proof cache: `lean` makes the proof anew, as stock Lean, with the tactic that the module has now.
/// (Both proofs are proofs: the kernel can't tell. Red first: on tmpfs the cache gave back the first one's.) Where the
/// file's identity tells of every change the second run has the proof from the cache; elsewhere none is kept.
fn cached_proof(w: &Workspace, dir: &Path) -> Result<(), String> {
    let mut versions = Vec::new();
    for way in [1, 2] {
        let text = format!(
            "theorem way1 : 2 + 2 = 4 := rfl\ntheorem way2 : 2 + 2 = 4 := rfl\n\
             macro \"found\" : tactic => `(tactic| exact way{way})\n"
        );
        versions.push(compiled(w, dir, "Tactic", &text)?);
    }
    if versions[0].len() != versions[1].len() {
        return Err("Tactic's two versions have different sizes".into());
    }
    let module = dir.join("Tactic.olean");
    let text = "import Tactic\ntheorem four : 2 + 2 = 4 := by found\n#print four\n";
    std::fs::write(w.dir.join("slean/Cached.lean"), text).map_err(|e| at(dir, e))?;
    std::thread::sleep(Duration::from_millis(3300));
    let cached = |log: &str| -> Result<(i32, String, String), String> {
        let mut lean = w.command(true, "lean");
        lean.current_dir(w.dir.join("slean"))
            .env("LEAN_PATH", dir)
            .env("SLEAN_PROOF_CACHE", dir.join("proofs"))
            .env("SLEAN_TUNE", "proof-cache-min-ms=0")
            .env("SLEAN_LOG", log);
        let o = lean.arg("Cached.lean").output();
        let o = o.map_err(|e| format!("lean: {e}"))?;
        let text = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
        let code = o.status.code().unwrap_or(-1);
        Ok((code, text(&o.stdout), text(&o.stderr)))
    };
    for way in [1, 2, 1] {
        slean_test_env::store_over(&module, &versions[way - 1]);
        std::thread::sleep(Duration::from_millis(100));
        let told = slean_olean::file::open(&module).map_err(|e| at(&module, e))?;
        let told = told.told() == slean_olean::file::Told::All;
        let want = lean_with(w, dir, false, &["Cached.lean"])?;
        if want.0 != 0 || !want.1.contains(&format!("way{way}")) {
            return Err(format!(
                "stock Lean, way {way}: exit {}\n{}",
                want.0, want.1
            ));
        }
        for hit in [false, true] {
            let (code, out, log) = cached("proof-cache")?;
            if (code, &out) != (want.0, &want.1) {
                return Err(format!(
                    "a proof from the cache, way {way}: exit {code}\n{out}"
                ));
            }
            if log.contains("proof-cache hit four") != (hit && told) {
                return Err(format!(
                    "way {way}, in {}: the proof is in the cache or isn't:\n{log}",
                    dir.display()
                ));
            }
        }
    }
    Ok(())
}

fn stored_in(w: &Workspace, dir: &Path) -> Result<(), String> {
    let run = |slean, args: &[&str]| lean_with(w, dir, slean, args);
    let mut versions = Vec::new();
    for n in [1, 2] {
        let beside = format!("Beside{n}");
        compiled(w, dir, &beside, &format!("def foo : Nat := {n}\n"))?;
        let module = format!("import {beside}\ntheorem foo_is : foo = {n} := rfl\n");
        versions.push(compiled(w, dir, "X", &module)?);
    }
    if versions[0].len() != versions[1].len() {
        return Err("X's two versions have different sizes".into());
    }
    versions.push(root_moved(&versions[1]));
    let size = versions[2].len();
    versions[..2].iter_mut().for_each(|v| pad(v, size));
    let stored = w.dir.join("slean/Stored.lean");
    std::fs::write(&stored, STORED).map_err(|e| at(&stored, e))?;
    let x = dir.join("X.olean");
    let mut map = mapped(&x, &versions[0])?;
    let identity = || slean_base::file::FileId::at(&x, true);
    let first = identity();
    // (long enough for the file to be recorded as valid)
    std::thread::sleep(Duration::from_millis(3300));
    let mut repl = Repl::start_with(w, &[("LEAN_PATH", &dir.display().to_string())])?;
    for version in [1, 1, 2, 2, 1, 2, 3, 1, 3] {
        map.copy_from_slice(&versions[version - 1]);
        let n = version.min(2);
        // (at once: the `repl` still has the version before)
        let said = repl.ask_after_a_store(w, dir, "Stored.lean")?;
        let foo_is = format!("theorem foo_is : foo = {n}");
        if !said.contains(&foo_is) || proves_false(&said) {
            return Err(format!("version {n}, in a repl: {said}"));
        }
        let want = run(false, &["Stored.lean"])?;
        if want.0 == 0 || want.1.contains("[sorryAx]") != want.1.contains("False.proved") {
            return Err(format!(
                "stock Lean, version {n}: exit {}\n{}",
                want.0, want.1
            ));
        }
        let got = run(true, &["Stored.lean"])?;
        if got != want {
            return Err(format!(
                "version {n}: exit {}\n{}\nnot\n{}",
                got.0, got.1, want.1
            ));
        }
    }
    if shm_dates_nothing(dir) && identity() != first {
        return Err("the file has another identity: this tests nothing".into());
    }
    let (header, step) = (slean_olean::header::HEADER_SIZE, 40);
    map[header..].fill(0x12);
    let said = repl.ask_after_a_store(w, dir, "Stored.lean")?;
    if said.contains("theorem foo_is") || proves_false(&said) {
        return Err(format!("damaged all over, in a repl: {said}"));
    }
    map.copy_from_slice(&versions[0]);
    let said = repl.ask_after_a_store(w, dir, "Stored.lean")?;
    if !said.contains("theorem foo_is : foo = 1") || proves_false(&said) {
        return Err(format!("version 1 after a damaged one, in a repl: {said}"));
    }
    for word in (header..versions[1].len() - 8).step_by(step) {
        for damage in [0u64, 0x1212_1212_1212_1212] {
            let mut bad = versions[1].clone();
            bad[word..word + 8].copy_from_slice(&damage.to_le_bytes());
            map.copy_from_slice(&bad);
            let (code, out) = run(true, &["Stored.lean"])?;
            if proves_false(&out) {
                return Err(format!("damaged at {word}: exit {code}\n{out}"));
            }
        }
    }
    Ok(())
}

/// A region file's parts: its header, and from format 3 on the size of its data; the data, which begins with the root's
/// address; and what comes after them.
struct Region {
    head: Vec<u8>,
    data: Vec<u8>,
    rest: Vec<u8>,
}

impl Region {
    fn of(file: &[u8]) -> Region {
        let header = slean_olean::header::HEADER_SIZE;
        let (head, data) = match file[5] {
            2 => file.split_at(header),
            _ => file.split_at(header + 8),
        };
        let size = match head.len() > header {
            true => word(head, header) as usize,
            false => data.len(),
        };
        let (data, rest) = data.split_at(size);
        let [head, data, rest] = [head, data, rest].map(<[u8]>::to_vec);
        Region { head, data, rest }
    }

    /// The address of the data's byte `at`.
    fn address(&self, at: usize) -> u64 {
        let base = word(&self.head, slean_olean::header::HEADER_SIZE - 8);
        base + (self.head.len() + at) as u64
    }

    fn file(mut self) -> Vec<u8> {
        let size = (self.data.len() as u64).to_le_bytes();
        if let Some(said) = self.head.get_mut(slean_olean::header::HEADER_SIZE..) {
            said.copy_from_slice(&size[..said.len()]);
        }
        [self.head, self.data, self.rest].concat()
    }
}

/// The number in the eight bytes of `bytes` from `at` on.
fn word(bytes: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap())
}

/// The region file `file` with its root object, the last one there is, once more after it, and the root's address
/// that one's.
fn root_moved(file: &[u8]) -> Vec<u8> {
    let mut region = Region::of(file);
    let root = (word(&region.data, 0) - region.address(0)) as usize;
    let moved = region.address(region.data.len()).to_le_bytes();
    region.data.extend_from_within(root..);
    region.data[..8].copy_from_slice(&moved);
    region.file()
}

/// Makes the region file `file` one of `size` bytes, with one more object at the end of its data: a string.
fn pad(file: &mut Vec<u8>, size: usize) {
    let more = size - file.len();
    let text = more - 32;
    let mut region = Region::of(file);
    region.data.extend_from_slice(&[0, 0, 0, 0, 1, 0, 0, 249]);
    for n in [text, text, text - 1] {
        region.data.extend_from_slice(&(n as u64).to_le_bytes());
    }
    region.data.resize(region.data.len() + text - 1, b'a');
    region.data.push(0);
    *file = region.file();
}

/// Whether [`STORED`]'s proof of `False` was accepted, by what was printed.
fn proves_false(out: &str) -> bool {
    out.contains("does not depend on any axioms")
}

/// Whether the file system of `dir` is known to leave a file's times as they are when a program goes on
/// storing into it through a mapping: tmpfs.
fn shm_dates_nothing(dir: &Path) -> bool {
    cfg!(target_os = "linux") && dir.starts_with("/dev/shm")
}

/// What [`exact_after_a_rebuild`] runs, given the module's directory, that of Lean's own modules, and `first` or
/// `next`: the first process makes the module, imports it and builds it again, and both then ask `exact?`.
const EXACT: &str = r#"import Lean
open Lean Meta
def p (n : Nat) (t : Expr) : Expr := mkApp (mkConst (.mkSimple s!"P{n}")) t
def ax (n : Name) (t : Expr) : ConstantInfo :=
  .axiomInfo { name := n, levelParams := [], type := t, isUnsafe := false }
/-- A module whose lemma says `P1 n` in version 1, and `P2 n` in version 2. -/
def data (v : Nat) : ModuleData :=
  let prop := .forallE `n (mkConst ``Nat) (mkSort 0) .default
  let says := .forallE `n (mkConst ``Nat) (p v (.bvar 0)) .default
  let cs := #[ax `P1 prop, ax `P2 prop, ax `rebuiltLemma says]
  { isModule := false, imports := #[{ module := `Init }], constNames := cs.map (·.name), constants := cs
    extraConstNames := #[], entries := #[] }
unsafe def main (args : List String) : IO Unit := do
  let dir : System.FilePath := args[0]!
  let file := dir / "Rebuilt.olean"
  searchPathRef.set [dir, args[1]!]
  let first := args[2]! == "first"
  if first then saveModuleDataParts `Rebuilt #[(file, data 1)]
  enableInitializersExecution
  let env ← importModules #[{ module := `Init }, { module := `Rebuilt }] {} (leakEnv := true) (loadExts := true)
  if first then
    saveModuleDataParts `Rebuilt #[(dir / "new", data 2)]
    IO.FS.rename (dir / "new") file
  for v in [1, 2] do
    let find : MetaM String := do
      let goal ← mkFreshExprMVar (p v (mkNatLit 7))
      if (← Lean.Meta.LibrarySearch.librarySearch goal.mvarId!).isSome then return "nothing"
      return toString (← ppExpr (← instantiateMVars goal))
    let (found, _) ← find.toIO { fileName := "", fileMap := default, maxHeartbeats := 0 } { env }
    IO.println s!"P{v} 7: {found}"
"#;

/// A process imports a module, another version replaces its file, and only then the process runs its first
/// `exact?`: over the version it imported. The next process has the new version's lemma. Both as stock Lean's.
fn exact_after_a_rebuild(w: &Workspace) -> Result<(), String> {
    for process in ["first", "next"] {
        let mut said = Vec::new();
        for (root, slean) in [("stock", false), ("slean", true)] {
            let dir = w.dir.join(root).join("exact");
            std::fs::create_dir_all(&dir).map_err(|e| at(&dir, e))?;
            std::fs::write(dir.join("Exact.lean"), EXACT).map_err(|e| at(&dir, e))?;
            let toolchain = if slean { &w.toolchain } else { &w.stock };
            let lib = toolchain.join("lib/lean").display().to_string();
            let o = w
                .command(slean, "lean")
                .current_dir(&dir)
                .args(["--run", "Exact.lean", ".", &lib, process])
                .output()
                .map_err(|e| format!("lean: {e}"))?;
            let text = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
            said.push((o.status.code(), text(&o.stdout) + &text(&o.stderr)));
        }
        if said[0].0 != Some(0) || said[0] != said[1] {
            return Err(format!(
                "the {process} process: {:?}\nstock Lean: {:?}",
                said[1], said[0]
            ));
        }
    }
    Ok(())
}

/// A function named as one of Lean's, in a module whose importers do not import Lean's: in one
/// `repl`, the commands that import Lean's run Lean's native code, the others the module's own.
fn same_name(w: &Workspace) -> Result<(), String> {
    let theirs = "import Lean\n#eval Lean.Json.compress (Lean.Json.num 3)\n";
    let own = "def Lean.Json.compress (n : Nat) : String := s!\"own {n}\"\n";
    let own_eval = "import Stale.Own\n#eval Lean.Json.compress 3\n";
    for root in ["slean", "stock"] {
        for (p, text) in [
            ("Stale/Own.lean", own),
            ("Theirs.lean", theirs),
            ("Own.lean", own_eval),
        ] {
            let p = w.dir.join(root).join(p);
            std::fs::write(&p, text).map_err(|e| format!("{}: {e}", p.display()))?;
        }
    }
    w.build(1)?;
    let mut repl = Repl::start(w)?;
    for f in ["Theirs.lean", "Theirs.lean", "Own.lean", "Theirs.lean"] {
        let (code, want) = w.run(false, "lean", &[f])?;
        let got = repl.ask(w, f)?;
        if code != 0 || got.trim() != want.trim() {
            return Err(format!(
                "{f}: {got}\nstock Lean: exit {code}, printed\n{want}"
            ));
        }
    }
    Ok(())
}

/// A file closed, and opened again after each build, in one `lean --server`.
fn editor(w: &Workspace) -> Result<(), String> {
    w.build(1)?;
    let root = w.dir.join("slean");
    let bin = w.toolchain.join("bin");
    let mut lsp = Lsp::start(&bin.join("lean"), &[], &root, &w.env(&w.toolchain), None)?;
    let timeout = Duration::from_secs(120);
    let r = (|| {
        lsp.initialize(&root, timeout)?;
        for s in 1..=3 {
            if s > 1 {
                w.build(s)?;
            }
            let want = w.expected(s)?;
            let (evals, proofs) = w.files();
            let opened = [evals, evals, proofs].concat();
            for (version, file) in (1..).zip(opened) {
                let p = root.join(file);
                let text = std::fs::read_to_string(&p).map_err(|e| e.to_string())?;
                let uri = format!("file://{}", p.display());
                let since = Instant::now();
                lsp.notify(
                    "textDocument/didOpen",
                    json!({ "textDocument": {
                        "uri": uri, "languageId": "lean4", "version": version, "text": text
                    } }),
                )?;
                let (_, diagnostics) = lsp.processed(&uri, version, since, timeout)?;
                lsp.notify(
                    "textDocument/didClose",
                    json!({ "textDocument": { "uri": uri } }),
                )?;
                let said = diagnostics.to_string();
                let right = if evals.contains(&file) {
                    said.contains(&format!("\"{want}\"")) || said.contains(&format!("\"{want}\\n"))
                } else {
                    said.contains(REJECTED) == (s > 1)
                };
                if !right {
                    return Err(format!("g adds {s}, {file} opened: {said}\nnot {want}"));
                }
            }
        }
        Ok(())
    })();
    lsp.stop();
    r
}
