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
use crate::util::{Args, reference_sysroot, repo_root};
use serde_json::json;
use std::io::{BufRead as _, BufReader, Write as _};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::time::{Duration, Instant};

pub const USAGE: &str = "  stale-code-check [--slean BIN] [--only TEXT]
      After an edit of a module, no process runs code compiled from its old version (spec 015
      FR73). Loops compiled just in time call a function and read a constant of a module two imports
      below theirs, and call one of the module between that calls the function; the function and the
      constant are edited twice, the workspace built each time, and each run after must print
      what stock Lean's `lean` prints and reject, as it does, a `native_decide` proof of the old
      value, from which the new definition proves `False`: runs of `lean`, commands of one `repl`,
      and a file reopened in one `lean --server`; with plain modules, and with `module` files, where
      the edit is of bodies that no importer sees; the modules built as `.slean` files, and as
      `.olean` ones (`SLEAN_PACK=0`). Then many versions of the module, one after the other, through
      one `repl`; and in one `repl`, a function named as one of Lean's that its importers do not
      import, after commands that ran Lean's. Then a `repl` and a `lean --server` that loaded the
      package's ahead-of-time library and stay open while it is linked again after each edit: what
      imports the modules then runs them as they are built, and what imported them before the edit
      runs what it imported. --only runs the cases whose name holds TEXT. BIN is a slean toolchain's
      lean (default target/slean-toolchain/bin/lean).
";

/// The loop's iterations: past the just-in-time compiler's thresholds.
const N: usize = 200_000;

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["slean", "only"])?;
    let only = args.value("only").unwrap_or_default();
    let toolchain = match args.value("slean") {
        Some(lean) => std::fs::canonicalize(lean)
            .map_err(|e| format!("{lean}: {e}"))?
            .ancestors()
            .nth(2)
            .ok_or("--slean: not a toolchain's bin/lean")?
            .to_path_buf(),
        None => repo_root().join("target/slean-toolchain"),
    };
    let stock = reference_sysroot()?;
    let scratch = repo_root().join("target/stale-code-check");
    let _ = std::fs::remove_dir_all(&scratch);
    let mut failures = Vec::new();
    let cases = [
        ("lean", runs as Case),
        ("repl", repl as Case),
        ("editor", editor as Case),
        ("repl with the package's library", repl_with_library as Case),
        (
            "editor with the package's library",
            editor_with_library as Case,
        ),
        ("many versions", versions as Case),
        (
            "another module's function of the same name",
            same_name as Case,
        ),
    ];
    let kinds = [(false, true), (true, true), (false, false), (true, false)];
    for (k, (modules, packs)) in kinds.into_iter().enumerate() {
        for (c, (name, case)) in cases.into_iter().enumerate() {
            let what = format!(
                "{name}, {} built as {}",
                if modules { "module files" } else { "files" },
                if packs { ".slean" } else { ".olean" }
            );
            if !what.contains(only) {
                continue;
            }
            // A socket's path holds at most 107 bytes.
            let runtime =
                std::env::temp_dir().join(format!("slean-stale-{}-{k}{c}", std::process::id()));
            std::fs::create_dir_all(&runtime).map_err(|e| format!("{}: {e}", runtime.display()))?;
            let w = Workspace {
                dir: scratch.join(format!("{k}{c}")),
                runtime,
                modules,
                packs,
                toolchain: toolchain.clone(),
                stock: stock.clone(),
            };
            let r = w.write_all().and_then(|()| case(&w));
            let _ = std::fs::remove_dir_all(&w.runtime);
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
    /// Its processes' runtime directory (`XDG_RUNTIME_DIR`).
    runtime: PathBuf,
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
            ("XDG_RUNTIME_DIR", self.runtime.display().to_string()),
            (
                "XDG_CACHE_HOME",
                self.dir.join("cache").display().to_string(),
            ),
            ("SLEAN_CDN", "0".to_string()),
            ("SLEAN_LAKE_SHARE", "0".to_string()),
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

/// The package's ahead-of-time library (spec 015 FR8), held as it is: `lake` starts no update of it
/// while its lock is ours (spec 015 FR37).
struct Library<'a> {
    w: &'a Workspace,
    lock: std::fs::File,
}

impl Library<'_> {
    fn hold(w: &Workspace) -> Result<Library<'_>, String> {
        let dir = w.dir.join("slean/.lake/build/slean");
        std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        let lock = std::fs::File::create(dir.join("aot.lock")).map_err(|e| e.to_string())?;
        lock.lock().map_err(|e| e.to_string())?;
        Ok(Library { w, lock })
    }

    /// Links it for the modules as they are built.
    fn link(&self) -> Result<(), String> {
        self.lock.unlock().map_err(|e| e.to_string())?;
        let r = (self.w).run(true, "lean", &["build", "--aot-update", "0", "-d", "."])?;
        self.lock.lock().map_err(|e| e.to_string())?;
        match r {
            (0, _) => Ok(()),
            (code, out) => Err(format!("the library's link: exit {code}\n{out}")),
        }
    }

    /// The file the processes given [`Library::env`] say in which libraries they loaded.
    fn log(&self) -> PathBuf {
        self.w.dir.join("aot.log")
    }

    fn env(&self) -> (String, String) {
        ("SLEAN_LOG".into(), format!("aot={}", self.log().display()))
    }

    /// An error unless a process loaded it.
    fn loaded(&self) -> Result<(), String> {
        let log = std::fs::read_to_string(self.log()).unwrap_or_default();
        if log.contains("slean: loaded ") {
            Ok(())
        } else {
            Err(format!("no process loaded the package's library\n{log}"))
        }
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
}

impl Repl {
    fn start(w: &Workspace, env: &[(String, String)]) -> Result<Repl, String> {
        let mut child = w
            .command(true, "repl")
            .envs(env.iter().cloned())
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|e| format!("repl: {e}"))?;
        let input = child.stdin.take().ok_or("no input")?;
        let output = BufReader::new(child.stdout.take().ok_or("no output")?);
        Ok(Repl {
            child,
            input,
            output,
        })
    }

    /// The messages of the text of `file`, of slean's copy, as a command (which cannot start with
    /// `module`).
    fn ask(&mut self, w: &Workspace, file: &str) -> Result<String, String> {
        let p = w.dir.join("slean").join(file);
        let cmd = std::fs::read_to_string(&p).map_err(|e| format!("{}: {e}", p.display()))?;
        self.command(&json!({ "cmd": cmd })).map(|(said, _)| said)
    }

    /// The messages of the command `cmd`, and the environment it leaves.
    fn command(&mut self, cmd: &serde_json::Value) -> Result<(String, u64), String> {
        write!(self.input, "{cmd}\n\n")
            .and_then(|()| self.input.flush())
            .map_err(|e| format!("repl: {e}"))?;
        // An answer ends with an empty line.
        let mut answer = String::new();
        loop {
            let mut line = String::new();
            let n = self.output.read_line(&mut line);
            if n.map_err(|e| e.to_string())? == 0 {
                return Err(format!("{cmd}: the repl ended: {answer}"));
            }
            if line.trim().is_empty() && !answer.is_empty() {
                break;
            }
            answer.push_str(line.trim_end());
        }
        let v: serde_json::Value =
            serde_json::from_str(&answer).map_err(|e| format!("{e}: {answer}"))?;
        let messages = v["messages"].as_array().into_iter().flatten();
        let said = messages
            .filter_map(|m| m["data"].as_str())
            .map(|m| format!("{m}\n"))
            .collect();
        Ok((said, v["env"].as_u64().unwrap_or(0)))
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
    let mut repl = Repl::start(w, &[])?;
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

/// Commands of one `repl` that loaded the package's library, before and after the library is linked
/// again for each edit: a command that imports the modules runs them as they are built, and one in an
/// environment of an earlier command runs what that one imported, functions it had not run included.
fn repl_with_library(w: &Workspace) -> Result<(), String> {
    let library = Library::hold(w)?;
    w.build(1)?;
    library.link()?;
    let mut repl = Repl::start(w, &[library.env()])?;
    // The environments of the first command after each build.
    let mut envs: Vec<(usize, u64)> = Vec::new();
    for s in 1..=4 {
        if s > 1 {
            w.build(s)?;
        }
        for linked in [false, true] {
            if linked {
                library.link()?;
            }
            let at = format!(
                "g adds {s}, the library {}",
                if linked { "linked" } else { "old" }
            );
            let text = format!("import Stale.X\n#eval (h {N} 0, hc {N} 0, hn {N} 0)\n");
            let (said, env) = repl.command(&json!({ "cmd": text }))?;
            if said.trim() != values(s) {
                return Err(format!("{at}: {said}\nnot {}", values(s)));
            }
            library.loaded()?;
            envs.push((s, env));
            for &(then, env) in &envs {
                let text =
                    format!("#eval (h {N} 0, hc {N} 0, hn {N} 0)\n#eval (gn {then}, g {then})\n");
                let (said, _) = repl.command(&json!({ "cmd": text, "env": env }))?;
                let want = format!("{}\n({1}, {1})", values(then), 2 * then);
                if said.trim() != want {
                    return Err(format!("{at}, where it added {then}: {said}\nnot {want}"));
                }
                // The value of each version, claimed of this one.
                for claimed in 1..=s {
                    let text = format!("example : h {N} 0 = {} := by native_decide\n", claimed * N);
                    let (said, _) = repl.command(&json!({ "cmd": text, "env": env }))?;
                    if said.contains(REJECTED) != (claimed != then) {
                        return Err(format!(
                            "{at}, where it added {then}, `h {N} 0 = {}`: {said}",
                            claimed * N
                        ));
                    }
                }
            }
        }
    }
    Ok(())
}

/// Many versions of a module, one after the other, through one `repl`: no version's code is taken
/// for a later one's, whose objects could be where an earlier one's were.
fn versions(w: &Workspace) -> Result<(), String> {
    w.lake_build(true)?;
    let mut repl = Repl::start(w, &[])?;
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
    let mut repl = Repl::start(w, &[])?;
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

/// One `lean --server` whose file workers load the package's library, before and after the library is
/// linked again for each edit: a file opened then runs the modules as they are built, and one left
/// open since before the edit, which first runs them now, what it imported.
fn editor_with_library(w: &Workspace) -> Result<(), String> {
    let library = Library::hold(w)?;
    w.build(1)?;
    library.link()?;
    let root = w.dir.join("slean");
    let bin = w.toolchain.join("bin");
    // Its workers find no Lake (`LAKE`), and import what the search path has, as `lean` does: when
    // Lake names the modules' files, no library loads.
    let no_lake = ("LAKE".to_string(), "/no/lake".to_string());
    let env = [w.env(&w.toolchain), vec![library.env(), no_lake]].concat();
    let mut lsp = Lsp::start(&bin.join("lean"), &[], &root, &env, None)?;
    let timeout = Duration::from_secs(120);
    let r = (|| {
        lsp.initialize(&root, timeout)?;
        // The diagnostics of `text` in the file `file`, opened or (`version` > 1) changed to it.
        let mut show = |file: &str, version: u64, text: &str| -> Result<String, String> {
            let uri = format!("file://{}", root.join(file).display());
            let since = Instant::now();
            if version == 1 {
                lsp.notify(
                    "textDocument/didOpen",
                    json!({ "textDocument": {
                        "uri": uri, "languageId": "lean4", "version": version, "text": text
                    } }),
                )?;
            } else {
                lsp.notify(
                    "textDocument/didChange",
                    json!({
                        "textDocument": { "uri": uri, "version": version },
                        "contentChanges": [{ "text": text }]
                    }),
                )?;
            }
            let (_, diagnostics) = lsp.processed(&uri, version, since, timeout)?;
            Ok(diagnostics.to_string())
        };
        let eval = format!("import Stale.X\n#eval (h {N} 0, hc {N} 0, hn {N} 0)\n");
        let proof = |s: usize| format!("example : h {N} 0 = {} := by native_decide\n", s * N);
        for s in 1..=3 {
            if s > 1 {
                w.build(s)?;
            }
            // Left open until after the next edit: it only imports, for now.
            for then in ["old", "linked"] {
                if then == "linked" {
                    library.link()?;
                }
                show(&format!("Idle{s}{then}.lean"), 1, "import Stale.X\n")?;
                let said = show(
                    &format!("Now{s}{then}.lean"),
                    1,
                    &format!("{eval}{}", proof(1)),
                )?;
                if !said.contains(&values(s)) || said.contains(REJECTED) != (s > 1) {
                    return Err(format!("g adds {s}, the library {then}: {said}"));
                }
                library.loaded()?;
                if s > 1 {
                    // What was open before this edit still has the last one's modules.
                    let file = format!("Idle{}{then}.lean", s - 1);
                    let said = show(&file, 2, &format!("{eval}{}", proof(s)))?;
                    if !said.contains(&values(s - 1)) || !said.contains(REJECTED) {
                        return Err(format!(
                            "g adds {s}, the library {then}, in a file open since it added {}: {said}",
                            s - 1
                        ));
                    }
                }
            }
        }
        Ok(())
    })();
    lsp.stop();
    r
}
