//! Rebuild scenarios (spec 040 FR93): a small Lake workspace built, edited, and built again, several
//! times in a row, by stock Lean and by slean, everything a user can see of it compared after
//! every build. Reusing what an earlier build or run made is only right when nothing it was made
//! from changed; a wrong reuse gives an old value, an old program or a missing error, and shows in
//! no test that builds once.
//!
//! A scenario is one text file (`tests/lean/adversarial/modules_lake/*.scenario`): a description, then
//! markers at the start of a line:
//!
//! - `--! file PATH`: the lines up to the next marker are PATH's text (before the first step, a file
//!   of the workspace; in a step, the file's new text);
//! - `--! edit PATH: OLD ==> NEW`: OLD, which occurs exactly once in PATH, becomes NEW (`\n` is a line
//!   break);
//! - `--! delete PATH`;
//! - `--! step TITLE`: a step begins; its edits are made together, then everything is built and
//!   looked at again (a step without edits builds again what it built);
//! - `--! keep-times`: the step's edits leave the files' modification times as they were;
//! - `--! fails`: the step's build fails (before the first step: the first one's); stock Lean's
//!   must, and no other step's may, so that a scenario tests what it says;
//! - `--! root DIR`: the directory of the workspace built (default: the scenario's own), for a
//!   workspace that requires a package beside it; in a step, the workspace built from that step
//!   on, for two checkouts that share a cache;
//! - `--! clean`: the step deletes the workspace's `.lake` before it builds;
//! - `--! probe`: the lines up to the next marker are Lean commands run after every build.
//!
//! After every build, a scenario looks at the build's messages and exit code; at the program's
//! output (`main`, when the workspace has a `Main.lean`); and at the workspace's modules through the
//! *probe*, a file importing them all that prints every constant they hold, with its type and
//! value, and runs the scenario's own commands: by `lake env lean`, twice (slean's second run is
//! served by its session server), in the REPL (slean's; its messages are held to stock `lean`'s),
//! and in the editor (one language server for the whole scenario, and per workspace, the probe
//! opened again after each build). Every module's files are compared too, as spec 040 FR58 compares them.

use crate::corpus::{Ctx, Item, ItemResult, Mode, Status};
use crate::hash::KeyBuilder;
use crate::process::{self, Exit, Spec, Usage};
use crate::toolchain;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::Duration;

/// How long one command of a scenario may take.
const STEP_TIMEOUT: Duration = Duration::from_secs(120);

/// Bump when a run records something else, so that no cached result of the old way is reused.
const VERSION: u64 = 2;

/// The two sides' directories: names of one length, so that a path written into a module file can be
/// rewritten to the other side's.
const STOCK: &str = "stock";
const SLEAN: &str = "slean";

/// This process's own directory (two oracles may run one scenario at once), a name of one length for
/// every process, for the same reason.
fn process_directory() -> String {
    format!("{:010}", std::process::id())
}

/// The threads each side's builds get: one slean worker then runs all of a scenario's modules.
const THREADS: &str = "4";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Scenario {
    /// The workspace's files before the first step.
    pub files: BTreeMap<String, String>,
    /// The commands run after every build.
    pub probe: String,
    /// The directory of the workspace built first, relative to the scenario's.
    pub root: String,
    /// Whether the first build fails.
    pub fails: bool,
    pub steps: Vec<Step>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Step {
    pub title: String,
    /// The new text of each file the step writes.
    pub writes: BTreeMap<String, String>,
    pub deletes: Vec<String>,
    /// The workspace built from this step on, when it changes.
    pub root: Option<String>,
    /// Whether the workspace's `.lake` is deleted first.
    pub clean: bool,
    pub keep_times: bool,
    /// Whether the step's build fails.
    pub fails: bool,
}

/// The lakefile of a workspace that brings none: a library of every module under `Adv`, and the
/// executable `main` when there is a `Main.lean`.
fn lakefile(files: &BTreeMap<String, String>, root: &str) -> String {
    let exe = files.contains_key(&at_root(root, "Main.lean"));
    let targets = if exe { "\"Adv\", \"main\"" } else { "\"Adv\"" };
    let mut s = format!(
        "name = \"adversarial\"\ndefaultTargets = [{targets}]\n\n[[lean_lib]]\nname = \"Adv\"\nglobs = [\"Adv.+\"]\n"
    );
    if exe {
        s.push_str("\n[[lean_exe]]\nname = \"main\"\nroot = \"Main\"\n");
    }
    s
}

fn at_root(root: &str, path: &str) -> String {
    if root.is_empty() {
        path.to_string()
    } else {
        format!("{root}/{path}")
    }
}

/// Parses a scenario; an edit whose old text is not in its file exactly once is an error, and so is
/// a scenario without steps.
pub fn parse(text: &str) -> Result<Scenario, String> {
    let mut s = Scenario {
        files: BTreeMap::new(),
        probe: String::new(),
        root: String::new(),
        fails: false,
        steps: vec![],
    };
    // The files' texts as the steps so far leave them.
    let mut now: BTreeMap<String, String> = BTreeMap::new();
    enum Into {
        Nowhere,
        File(String),
        Probe,
    }
    let mut into = Into::Nowhere;
    let mut body = String::new();
    let mut described = false;
    fn close(
        into: &mut Into,
        body: &mut String,
        s: &mut Scenario,
        now: &mut BTreeMap<String, String>,
    ) {
        let text = std::mem::take(body);
        match std::mem::replace(into, Into::Nowhere) {
            Into::Nowhere => {}
            Into::Probe => s.probe = text,
            Into::File(path) => {
                now.insert(path.clone(), text.clone());
                match s.steps.last_mut() {
                    Some(step) => step.writes.insert(path, text),
                    None => s.files.insert(path, text),
                };
            }
        }
    }
    for line in text.split_inclusive('\n') {
        let Some(marker) = line.trim_end().strip_prefix("--! ") else {
            match into {
                Into::Nowhere if s.files.is_empty() && s.steps.is_empty() => {
                    described |= !line.trim().is_empty();
                }
                Into::Nowhere if line.trim().is_empty() => {}
                Into::Nowhere => return Err(format!("text outside a file: {}", line.trim_end())),
                _ => body.push_str(line),
            }
            continue;
        };
        close(&mut into, &mut body, &mut s, &mut now);
        let (word, rest) = marker.split_once(' ').unwrap_or((marker, ""));
        let step = |s: &mut Scenario| -> Result<usize, String> {
            s.steps
                .len()
                .checked_sub(1)
                .ok_or(format!("`{marker}` before the first step"))
        };
        match word {
            "file" if !rest.is_empty() => into = Into::File(rest.to_string()),
            "probe" => into = Into::Probe,
            "root" => match s.steps.last_mut() {
                Some(step) => step.root = Some(rest.to_string()),
                None => s.root = rest.to_string(),
            },
            "clean" => {
                let i = step(&mut s)?;
                s.steps[i].clean = true;
            }
            "step" => s.steps.push(Step {
                title: rest.to_string(),
                ..Step::default()
            }),
            "fails" => match s.steps.last_mut() {
                Some(step) => step.fails = true,
                None => s.fails = true,
            },
            "keep-times" => {
                let i = step(&mut s)?;
                s.steps[i].keep_times = true;
            }
            "delete" => {
                let i = step(&mut s)?;
                if now.remove(rest).is_none() {
                    return Err(format!("`{marker}`: there is no such file"));
                }
                s.steps[i].writes.remove(rest);
                s.steps[i].deletes.push(rest.to_string());
            }
            "edit" => {
                let i = step(&mut s)?;
                let (path, change) = rest
                    .split_once(": ")
                    .ok_or(format!("`{marker}`: expected `PATH: OLD ==> NEW`"))?;
                let (old, new) = change
                    .split_once(" ==> ")
                    .ok_or(format!("`{marker}`: expected `PATH: OLD ==> NEW`"))?;
                let (old, new) = (old.replace("\\n", "\n"), new.replace("\\n", "\n"));
                let text = now
                    .get(path)
                    .ok_or(format!("`{marker}`: there is no such file"))?;
                if text.matches(&old).count() != 1 {
                    return Err(format!(
                        "`{marker}`: the old text occurs {} times",
                        text.matches(&old).count()
                    ));
                }
                let text = text.replacen(&old, &new, 1);
                now.insert(path.to_string(), text.clone());
                s.steps[i].writes.insert(path.to_string(), text);
            }
            _ => return Err(format!("unknown marker `{marker}`")),
        }
    }
    close(&mut into, &mut body, &mut s, &mut now);
    if !described {
        return Err("a scenario begins with what it is about".into());
    }
    if s.files.is_empty() || s.steps.is_empty() {
        return Err("a scenario has files and steps".into());
    }
    Ok(s)
}

/// What the probe prints of every module of the workspace: each constant's kind, name, universe
/// parameters, type and value, as the module stores them.
const DUMP: &str = r#"
open Lean in
run_cmd do
  let env ← getEnv
  for (name, data) in env.header.moduleNames.zip env.header.moduleData do
    if [`Init, `Std, `Lean, `Lake].contains name.getRoot then continue
    let mut lines := #[m!"module {name}, imports {data.imports.map (·.module)}"]
    let mut sorted := data.constants.map fun c => (toString c.name, c)
    sorted := sorted.qsort fun a b => a.1 < b.1
    for (_, c) in sorted do
      let c := (env.find? c.name).getD c
      let kind := match c with
        | .axiomInfo _ => "axiom" | .defnInfo d => s!"def ({repr d.hints}, {repr d.safety})" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
        | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"
      let value := match c.value? (allowOpaque := true) with | some v => s!" := {v}" | none => ""
      lines := lines.push m!"{kind} {c.name}.{c.levelParams} : {toString c.type}{value}"
    logInfo (.joinSep lines.toList "\n")
"#;

/// The probe after a step: a file importing every module of the workspace, `DUMP`, and the
/// scenario's own commands.
fn probe(files: &BTreeMap<String, String>, root: &str, commands: &str) -> String {
    let mut s = String::from("import Lean\n");
    let prefix = at_root(root, "Adv/");
    for path in files.keys() {
        if path.starts_with(&prefix)
            && let Some(m) = path.strip_suffix(".lean")
        {
            s.push_str(&format!(
                "import {}\n",
                m[prefix.len() - "Adv/".len()..].replace('/', ".")
            ));
        }
    }
    s.push_str(DUMP);
    s.push_str(commands);
    s
}

/// What one side shows after a build.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Seen {
    /// Exit code and messages of each thing looked at, by its name: `build`, `program`, `lean`,
    /// `lean again`, `repl`, `editor`.
    pub views: BTreeMap<String, String>,
    /// The files of every module, by name: the hash of what each holds.
    pub files: BTreeMap<String, String>,
    /// Whether a limit cut something short: such a run is not kept.
    #[serde(default)]
    pub limited: bool,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct RebuildRun {
    /// One per build: the first, then each step's.
    pub steps: Vec<Seen>,
    pub usage: Usage,
}

/// How slean's side holds modules.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    /// `.slean` files, slean's default.
    Pack,
    /// `.olean` files, as stock Lean's (`SLEAN_PACK=0`).
    Olean,
}

impl Form {
    pub fn name(self) -> &'static str {
        match self {
            Form::Pack => ".slean",
            Form::Olean => ".olean",
        }
    }
}

#[derive(Clone, Debug)]
pub struct RebuildTask {
    pub file: PathBuf,
    pub form: Form,
}

/// One side of a scenario: its `bin`, and how a command of its runs.
struct Side<'a> {
    ctx: &'a Ctx,
    bin: PathBuf,
    slean: bool,
    form: Form,
    /// The scenario's copy, its caches, and its session servers' directory.
    dir: PathBuf,
    cache: PathBuf,
    runtime: PathBuf,
    logs: PathBuf,
}

/// Ends the session servers a side's runs started, however the side ends.
impl Drop for Side<'_> {
    fn drop(&mut self) {
        #[cfg(target_os = "linux")]
        crate::tree::end(&self.runtime.join("slean"), &Default::default());
        let _ = std::fs::remove_dir_all(&self.runtime);
    }
}

impl Side<'_> {
    /// `program args` in the workspace `root`, with this side's environment.
    fn spec(&self, root: &Path, program: PathBuf, args: &[&str]) -> Spec {
        let mut path = std::ffi::OsString::from(&self.bin);
        if let Some(p) = std::env::var_os("PATH") {
            path.push(":");
            path.push(p);
        }
        let spec = toolchain::clean_env(Spec::new(program, root))
            .args(args)
            .env("PATH", path)
            .timeout(STEP_TIMEOUT);
        let spec = match (&self.ctx.slean, self.slean) {
            (Some(sl), true) => {
                let form: &[(&str, &str)] = match self.form {
                    Form::Pack => &[],
                    Form::Olean => &[("SLEAN_PACK", "0")],
                };
                // A user's defaults: the caches the oracle turns off elsewhere are what is tested.
                sl.apply_with(spec, form)
                    .env_remove("SLEAN_PROOF_CACHE")
                    .env_remove("SLEAN_LAKE_SHARE")
                    .env("SLEAN_CDN", "0")
            }
            _ => spec,
        };
        spec.env("XDG_CACHE_HOME", &self.cache)
            .env("XDG_RUNTIME_DIR", &self.runtime)
            .env("LEAN_NUM_THREADS", THREADS)
    }

    /// A command's exit and output, the side's paths removed.
    fn run(&self, what: &str, spec: &Spec) -> Result<(Exit, String), String> {
        let log = self.logs.join(format!("{what}.log"));
        let o = process::run(spec, &log)?;
        let text =
            String::from_utf8_lossy(&std::fs::read(&log).map_err(|e| e.to_string())?).into_owned();
        Ok((o.exit, self.without_paths(&text)))
    }

    fn without_paths(&self, text: &str) -> String {
        let toolchain = self.bin.parent().unwrap_or(&self.bin);
        text.replace(&*self.dir.to_string_lossy(), "<dir>")
            .replace(&*toolchain.to_string_lossy(), "<toolchain>")
    }

    /// Everything looked at after a build of the workspace `root`.
    fn look(
        &self,
        n: usize,
        files: &BTreeMap<String, String>,
        root: &str,
        commands: &str,
        editors: &mut BTreeMap<String, Editor>,
    ) -> Result<Seen, String> {
        let at = if root.is_empty() {
            self.dir.clone()
        } else {
            self.dir.join(root)
        };
        let mut seen = Seen::default();
        let mut see = |name: &str, exit: Option<Exit>, text: String| {
            let text = match exit {
                Some(e) => format!("{e}\n{text}"),
                None => text,
            };
            seen.limited |= exit.is_some_and(|e| e.limit());
            seen.views.insert(name.to_string(), text);
        };
        let (exit, out) = self.run(
            &format!("{n}-build"),
            &self.spec(&at, self.bin.join("lake"), &["build"]),
        )?;
        see("build", Some(exit), build_messages(&out));
        if exit != Exit::Code(0) {
            return Ok(seen);
        }
        if files.contains_key(&at_root(root, "Main.lean")) {
            let exe = at.join(".lake/build/bin/main");
            let (exit, out) = self.run(&format!("{n}-main"), &self.spec(&at, exe, &[]))?;
            see("program", Some(exit), out);
        }
        let text = probe(files, root, commands);
        std::fs::write(at.join("Probe.lean"), &text).map_err(|e| e.to_string())?;
        let lake = self.bin.join("lake");
        let lean = self.spec(&at, lake.clone(), &["env", "lean", "--json", "Probe.lean"]);
        let (exit, out) = self.run(&format!("{n}-lean"), &lean)?;
        see("lean", Some(exit), json_messages(&out));
        if self.slean {
            let (exit, out) = self.run(&format!("{n}-lean-again"), &lean)?;
            see("lean again", Some(exit), json_messages(&out));
            let request = at.join("repl.in");
            std::fs::write(
                &request,
                format!("{}\n\n", serde_json::json!({ "cmd": text })),
            )
            .map_err(|e| e.to_string())?;
            let mut repl = self.spec(&at, lake, &["env", "lean", "repl"]);
            repl.stdin = Some(request);
            let (exit, out) = self.run(&format!("{n}-repl"), &repl)?;
            let out = repl_messages(&out);
            see("repl", (exit != Exit::Code(0)).then_some(exit), out);
        }
        if !editors.contains_key(root) {
            let server = Editor::start(&self.spec(&at, self.bin.join("lake"), &["serve"]))?;
            editors.insert(root.to_string(), server);
        }
        let editor = editors.get_mut(root).ok_or("no editor")?;
        let shown = editor.open(&at.join("Probe.lean"), &text)?;
        see("editor", None, self.without_paths(&shown));
        // A module's files name their own directory (a linter's log, for one): each side's are read
        // as if every run built in one place.
        let own = self.dir.to_string_lossy().into_owned();
        let theirs = own
            .replace(
                &format!("/{}/", process_directory()),
                &format!("/{:010}/", 0),
            )
            .replace(&format!("/{SLEAN}/"), &format!("/{STOCK}/"));
        seen.files = crate::corpus::collect_artifacts(
            &at.join(".lake/build/lib/lean"),
            std::time::UNIX_EPOCH,
            "",
            Some((own.as_bytes(), theirs.as_bytes())),
        );
        Ok(seen)
    }
}

/// A build's messages: Lake's output without the lines of its jobs (which modules a build runs,
/// and in which order, is slean's choice: DIFFERENCES.md, "`lake build` keeps an importer that read
/// nothing an edit changed") and the commands of those that failed (`trace: .> … lean …`: each
/// side's own files and variables), its lines sorted, as jobs end in any order.
fn build_messages(out: &str) -> String {
    let mut lines: Vec<&str> = out
        .lines()
        .filter(|l| {
            !["✔ [", "⚠ [", "✖ [", "ℹ ["]
                .iter()
                .any(|g| l.starts_with(g))
        })
        .filter(|l| !l.starts_with("Build completed successfully") && !l.starts_with("trace: .> "))
        .collect();
    lines.sort_unstable();
    lines.join("\n")
}

/// The messages of `lean --json`, one `severity: text` each; lines that are no message as they are.
fn json_messages(out: &str) -> String {
    let mut s = String::new();
    for line in out.lines() {
        match serde_json::from_str::<serde_json::Value>(line) {
            Ok(m) if m.get("data").is_some() => {
                let field = |k: &str| m[k].as_str().unwrap_or_default().trim_end().to_string();
                s.push_str(&format!("{}: {}\n", field("severity"), field("data")));
            }
            _ => s.push_str(&format!("{line}\n")),
        }
    }
    s
}

/// The messages of a REPL's answer, as [`json_messages`] writes them; an answer without any (an
/// error of the REPL's own) as it is.
fn repl_messages(out: &str) -> String {
    let answer = serde_json::from_str::<serde_json::Value>(out.trim());
    let Some(messages) = answer
        .ok()
        .and_then(|a| a.get("messages").and_then(|m| m.as_array().cloned()))
    else {
        return out.to_string();
    };
    let mut s = String::new();
    for m in messages {
        let field = |k: &str| m[k].as_str().unwrap_or_default().trim_end().to_string();
        let severity = match field("severity").as_str() {
            "info" => "information".to_string(),
            other => other.to_string(),
        };
        s.push_str(&format!("{severity}: {}\n", field("data")));
    }
    s
}

/// A language server and what it published.
struct Editor {
    child: std::process::Child,
    to: std::process::ChildStdin,
    from: std::sync::mpsc::Receiver<serde_json::Value>,
    version: i64,
    next_id: i64,
}

impl Drop for Editor {
    fn drop(&mut self) {
        let _ = self.send(serde_json::json!({ "id": 0, "method": "shutdown", "params": null }));
        let _ = self.answer(0, Duration::from_secs(5));
        let _ = self.send(serde_json::json!({ "method": "exit" }));
        process::end_piped(&mut self.child, Duration::from_secs(5));
    }
}

impl Editor {
    fn start(spec: &Spec) -> Result<Editor, String> {
        let mut child = process::spawn_piped(spec)?;
        let to = child.stdin.take().ok_or("the server has no input")?;
        let out = child.stdout.take().ok_or("the server has no output")?;
        let (tx, from) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let mut out = std::io::BufReader::new(out);
            while let Some(m) = read_message(&mut out) {
                if tx.send(m).is_err() {
                    return;
                }
            }
        });
        let mut e = Editor {
            child,
            to,
            from,
            version: 0,
            next_id: 1,
        };
        e.request("initialize", serde_json::json!({ "capabilities": {} }))?;
        e.send(serde_json::json!({ "method": "initialized", "params": {} }))?;
        Ok(e)
    }

    fn send(&mut self, mut m: serde_json::Value) -> Result<(), String> {
        use std::io::Write;
        m["jsonrpc"] = "2.0".into();
        let text = m.to_string();
        write!(self.to, "Content-Length: {}\r\n\r\n{text}", text.len())
            .and_then(|()| self.to.flush())
            .map_err(|e| format!("the language server: {e}"))
    }

    /// Reads until the answer to request `id`; what the server published on the way, by method.
    fn answer(&mut self, id: i64, limit: Duration) -> Result<Vec<serde_json::Value>, String> {
        let until = std::time::Instant::now() + limit;
        let mut on_the_way = vec![];
        loop {
            let left = until.saturating_duration_since(std::time::Instant::now());
            let m = self
                .from
                .recv_timeout(left)
                .map_err(|e| format!("the language server did not answer: {e}"))?;
            if m.get("method").is_none() && m["id"] == id {
                on_the_way.push(m);
                return Ok(on_the_way);
            }
            // A request of the server's (a capability to register) is granted.
            if let (Some(_), Some(id)) = (m.get("method"), m.get("id")) {
                self.send(serde_json::json!({ "id": id, "result": null }))?;
            } else {
                on_the_way.push(m);
            }
        }
    }

    fn request(
        &mut self,
        method: &str,
        params: serde_json::Value,
    ) -> Result<Vec<serde_json::Value>, String> {
        let id = self.next_id;
        self.next_id += 1;
        self.send(serde_json::json!({ "id": id, "method": method, "params": params }))?;
        self.answer(id, STEP_TIMEOUT)
    }

    /// Opens `file` (closing it first when it was open): the messages the server publishes for it.
    fn open(&mut self, file: &Path, text: &str) -> Result<String, String> {
        let uri = format!("file://{}", file.display());
        if self.version > 0 {
            self.send(serde_json::json!({
                "method": "textDocument/didClose",
                "params": { "textDocument": { "uri": uri } },
            }))?;
        }
        self.version += 1;
        self.send(serde_json::json!({
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": { "uri": uri, "languageId": "lean4", "version": self.version, "text": text },
                "dependencyBuildMode": "once",
            },
        }))?;
        let seen = self.request(
            "textDocument/waitForDiagnostics",
            serde_json::json!({ "uri": uri, "version": self.version }),
        )?;
        let last = seen.iter().rfind(|m| {
            m["method"] == "textDocument/publishDiagnostics"
                && m["params"]["uri"] == uri.as_str()
                && m["params"]["version"] == self.version
        });
        let Some(last) = last else {
            return Ok(format!(
                "nothing published: {}",
                seen.last().cloned().unwrap_or_default()
            ));
        };
        let mut s = String::new();
        for d in last["params"]["diagnostics"]
            .as_array()
            .into_iter()
            .flatten()
        {
            let severity = match d["severity"].as_i64() {
                Some(1) => "error",
                Some(2) => "warning",
                _ => "information",
            };
            let text = d["message"].as_str().unwrap_or_default().trim_end();
            s.push_str(&format!("{severity}: {text}\n"));
        }
        Ok(s)
    }
}

/// One message of the language server protocol; `None` at the stream's end.
fn read_message(r: &mut impl std::io::BufRead) -> Option<serde_json::Value> {
    let mut len = 0usize;
    loop {
        let mut line = String::new();
        if r.read_line(&mut line).ok()? == 0 {
            return None;
        }
        let line = line.trim_end();
        if line.is_empty() {
            break;
        }
        if let Some(n) = line.strip_prefix("Content-Length: ") {
            len = n.parse().ok()?;
        }
    }
    let mut body = vec![0; len];
    r.read_exact(&mut body).ok()?;
    serde_json::from_slice(&body).ok()
}

/// Runs a scenario on one side.
fn run_side(
    ctx: &Ctx,
    item: &Item,
    t: &RebuildTask,
    scenario: &Scenario,
    slean: bool,
    fresh: bool,
) -> Result<RebuildRun, String> {
    let (bin, side_id) = crate::corpus::cmd_side(ctx, slean)?;
    let mut k = KeyBuilder::new("rebuilds");
    k.u64(VERSION)
        .hash(side_id)
        .hash(ctx.file_hash(&t.file)?)
        .str(t.form.name());
    let key = k.finish().hex();
    let ns = if slean {
        "slean-rebuilds"
    } else {
        "reference-rebuilds"
    };
    if !fresh && let Some(r) = ctx.cache.get::<RebuildRun>(ns, &key) {
        return Ok(r);
    }
    let started = std::time::Instant::now();
    let safe: String = item
        .id
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect();
    let top = ctx
        .work
        .join("runs")
        .join("rebuilds")
        .join(process_directory())
        .join(if slean { SLEAN } else { STOCK })
        .join(&safe);
    crate::fetch::remove_tree(&top)?;
    let dir = top.join("w");
    let logs = ctx.logs.join(ns).join(&safe);
    // A socket's path holds at most 107 bytes.
    static N: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let runtime = std::env::temp_dir().join(format!("slean-rb-{}-{n}", std::process::id()));
    for d in [&dir, &logs, &runtime, &top.join("cache")] {
        std::fs::create_dir_all(d).map_err(|e| format!("{}: {e}", d.display()))?;
    }
    let dir = dir.canonicalize().map_err(|e| e.to_string())?;
    let side = Side {
        ctx,
        bin,
        slean,
        form: t.form,
        dir,
        cache: top.join("cache"),
        runtime,
        logs,
    };
    let write = |path: &str, text: &str, keep: bool| -> Result<(), String> {
        let p = side.dir.join(path);
        if let Some(parent) = p.parent() {
            std::fs::create_dir_all(parent).map_err(|e| e.to_string())?;
        }
        let before = std::fs::metadata(&p).and_then(|m| m.modified());
        std::fs::write(&p, text).map_err(|e| format!("{}: {e}", p.display()))?;
        if keep && let Ok(t) = before {
            std::fs::File::options()
                .write(true)
                .open(&p)
                .and_then(|f| f.set_modified(t))
                .map_err(|e| format!("{}: {e}", p.display()))?;
        }
        Ok(())
    };
    // The lakefile of a workspace without one of its own, written when it changes.
    let sync = |files: &BTreeMap<String, String>, root: &str| -> Result<(), String> {
        if ["lakefile.toml", "lakefile.lean"]
            .iter()
            .any(|f| files.contains_key(&at_root(root, f)))
        {
            return Ok(());
        }
        let path = at_root(root, "lakefile.toml");
        let text = lakefile(files, root);
        if std::fs::read_to_string(side.dir.join(&path))
            .ok()
            .as_deref()
            != Some(text.as_str())
        {
            write(&path, &text, false)?;
        }
        Ok(())
    };
    let mut files = scenario.files.clone();
    for (path, text) in &files {
        write(path, text, false)?;
    }
    let mut root = scenario.root.clone();
    let mut editors = BTreeMap::new();
    sync(&files, &root)?;
    let mut steps = vec![side.look(0, &files, &root, &scenario.probe, &mut editors)?];
    for (i, step) in scenario.steps.iter().enumerate() {
        for path in &step.deletes {
            files.remove(path);
            let p = side.dir.join(path);
            std::fs::remove_file(&p).map_err(|e| format!("{}: {e}", p.display()))?;
        }
        for (path, text) in &step.writes {
            files.insert(path.clone(), text.clone());
            write(path, text, step.keep_times)?;
        }
        if let Some(r) = &step.root {
            root = r.clone();
        }
        if step.clean {
            crate::fetch::remove_tree(&side.dir.join(at_root(&root, ".lake")))?;
        }
        sync(&files, &root)?;
        steps.push(side.look(i + 1, &files, &root, &scenario.probe, &mut editors)?);
    }
    drop(editors);
    drop(side);
    let _ = crate::fetch::remove_tree(&top);
    let run = RebuildRun {
        steps,
        usage: Usage::wall(started.elapsed()),
    };
    if !run.steps.iter().any(|s| s.limited) {
        ctx.cache.put(ns, &key, &run)?;
    }
    Ok(run)
}

/// Where slean's `run` shows something else than stock Lean's `reference`, step by step; `store`
/// keeps the module files whose bytes differ, to compare what they hold.
fn differences(
    scenario: &Scenario,
    reference: &RebuildRun,
    run: &RebuildRun,
    store: &Path,
) -> Vec<String> {
    let mut out = vec![];
    for (n, (r, s)) in reference.steps.iter().zip(&run.steps).enumerate() {
        let title = match n {
            0 => "the first build".to_string(),
            _ => format!("step {n} ({})", scenario.steps[n - 1].title),
        };
        for (view, text) in &s.views {
            // slean's second `lean` run and its REPL are held to stock Lean's one run.
            let (of, theirs) = match view.as_str() {
                "lean again" => ("lean", r.views.get("lean")),
                "repl" => ("lean", r.views.get("lean")),
                v => (v, r.views.get(v)),
            };
            let theirs = theirs.cloned().unwrap_or_default();
            // A REPL's answer has no exit code.
            let theirs = match view.as_str() {
                "repl" => theirs.split_once('\n').map_or("", |(_, t)| t).to_string(),
                _ => theirs,
            };
            if !crate::normalize::same_output(text, &theirs) {
                out.push(format!(
                    "{title}: {view}{} (- reference, + slean):\n{}",
                    if of == view {
                        ""
                    } else {
                        " against stock `lean`"
                    },
                    crate::normalize::line_diff(&theirs, text, 12)
                ));
            }
        }
        for view in r.views.keys().filter(|v| !s.views.contains_key(*v)) {
            out.push(format!("{title}: slean has no {view}"));
        }
        for d in crate::corpus::artifact_differences_in(&r.files, &s.files, store) {
            out.push(format!("{title}: {d}"));
        }
    }
    out
}

pub fn check(ctx: &Ctx, item: &Item, t: &RebuildTask) -> Result<ItemResult, String> {
    let text =
        std::fs::read_to_string(&t.file).map_err(|e| format!("{}: {e}", t.file.display()))?;
    let scenario = parse(&text).map_err(|e| format!("{}: {e}", t.file.display()))?;
    let mut reference = run_side(ctx, item, t, &scenario, false, false)?;
    // The scenario itself: stock Lean's builds fail where it says so, and only there.
    let says = std::iter::once(scenario.fails).chain(scenario.steps.iter().map(|s| s.fails));
    for (n, (seen, fails)) in reference.steps.iter().zip(says).enumerate() {
        let build = seen.views.get("build").cloned().unwrap_or_default();
        if build.starts_with("exit code 0\n") == fails {
            return Err(format!(
                "the scenario is wrong: build {n} of stock Lean's {}: {build}",
                if fails {
                    "succeeds, against its `--! fails`"
                } else {
                    "fails"
                }
            ));
        }
    }
    let mut res = ItemResult {
        id: item.id.clone(),
        mode: Mode::Elab,
        status: Status::NotRun,
        detail: String::new(),
        decline_reason: None,
        reference_ok: Some(true),
        reference_detail: String::new(),
        reference_verdict: None,
        reference_usage: Some(reference.usage),
        slean_usage: None,
    };
    if ctx.slean.is_none() {
        return Ok(res);
    }
    let mut run = run_side(ctx, item, t, &scenario, true, false)?;
    let store = ctx.work.join("olean-store");
    let mut diffs = differences(&scenario, &reference, &run, &store);
    // spec 040 FR58: a side ran before its files were kept: both run again, once.
    if diffs
        .iter()
        .any(|d| d.ends_with(crate::corpus::NOT_COMPARED))
    {
        reference = run_side(ctx, item, t, &scenario, false, true)?;
        run = run_side(ctx, item, t, &scenario, true, true)?;
        diffs = differences(&scenario, &reference, &run, &store);
    }
    res.slean_usage = Some(run.usage);
    res.status = if diffs.is_empty() {
        Status::Pass
    } else {
        res.detail = format!(
            "{} difference(s) in {} builds:\n{}",
            diffs.len(),
            run.steps.len(),
            diffs
                .iter()
                .take(20)
                .cloned()
                .collect::<Vec<_>>()
                .join("\n")
        );
        Status::Fail
    };
    Ok(res)
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: &str = "What it is about.\n\n--! file Adv/A.lean\ndef a := 10\n\n--! file Main.lean\nimport Adv.A\n--! probe\n#eval a\n\
        --! step a := 20\n--! edit Adv/A.lean: := 10 ==> := 20\\ndef b := 1\n--! step again\n--! step gone\n--! fails\n--! keep-times\n\
        --! delete Main.lean\n--! file Adv/B.lean\nimport Adv.A\n--! root two\n--! clean\n";

    /// spec 040 FR93: a scenario's files, edits (the old text exactly once), deletions and steps.
    #[test]
    fn a_scenario_is_its_files_and_the_texts_its_steps_leave() {
        let s = parse(TEXT).unwrap();
        assert_eq!(s.files["Adv/A.lean"], "def a := 10\n\n");
        assert_eq!(s.probe, "#eval a\n");
        assert_eq!(s.steps.len(), 3);
        assert_eq!(
            s.steps[0].writes["Adv/A.lean"],
            "def a := 20\ndef b := 1\n\n"
        );
        assert_eq!(
            s.steps[1],
            Step {
                title: "again".into(),
                ..Step::default()
            }
        );
        assert!(s.steps[2].keep_times && s.steps[2].fails && s.steps[2].clean && !s.fails);
        assert_eq!(
            (s.root.as_str(), s.steps[2].root.as_deref()),
            ("", Some("two"))
        );
        assert_eq!(s.steps[2].deletes, ["Main.lean"]);
        assert_eq!(s.steps[2].writes["Adv/B.lean"], "import Adv.A\n");
        for bad in [
            TEXT.replace(":= 10 ==>", ":= 11 ==>"),
            TEXT.replace("--! delete Main.lean", "--! delete Nain.lean"),
            TEXT.replace("What it is about.", ""),
            TEXT.replace("--! step again", "--! stop"),
            "About.\n--! file A.lean\n".into(),
        ] {
            assert!(parse(&bad).is_err(), "{bad}");
        }
    }

    /// spec 040 FR93: the messages compared are the build's own, whatever ran and in which order.
    #[test]
    fn a_builds_messages_leave_its_jobs_out() {
        let stock = "ℹ [1/3] Built Adv.A (1.2s)\n⚠ [2/3] Replayed Adv.B\nwarning: Adv/B.lean:1:0: x\nBuild completed successfully (3 jobs).\n";
        assert_eq!(build_messages(stock), "warning: Adv/B.lean:1:0: x");
        assert_eq!(
            build_messages(
                "⚠ [1/2] Replayed Adv.B\ntrace: .> LEAN_PATH=x lean B.lean -o B.slean\nwarning: Adv/B.lean:1:0: x\n"
            ),
            build_messages(stock)
        );
    }

    /// spec 040 FR93: `lean --json`'s messages and the REPL's read the same.
    #[test]
    fn a_repls_messages_read_as_leans() {
        let lean =
            "{\"severity\":\"information\",\"data\":\"5\\n\",\"pos\":{\"line\":1,\"column\":0}}\n";
        let repl =
            "{\"messages\":\n [{\"severity\": \"info\", \"data\": \"5\"}],\n \"env\": 0}\n\n";
        assert_eq!(json_messages(lean), "information: 5\n");
        assert_eq!(repl_messages(repl), json_messages(lean));
    }

    /// spec 040 FR93: a wrong value in one view of one step is one difference, naming both.
    #[test]
    fn a_stale_value_names_its_step_and_view() {
        let s = parse(TEXT).unwrap();
        let seen = |v: &[(&str, &str)]| Seen {
            views: v
                .iter()
                .map(|(k, t)| (k.to_string(), t.to_string()))
                .collect(),
            ..Seen::default()
        };
        let run = |steps| RebuildRun {
            steps,
            usage: Usage::wall(Duration::ZERO),
        };
        let stock = |v| seen(&[("build", "ok"), ("lean", v)]);
        let slean = |v, again| seen(&[("build", "ok"), ("lean", v), ("lean again", again)]);
        let reference = run(vec![stock("exit 0\n10"), stock("exit 0\n20")]);
        let nowhere = Path::new("/nonexistent");
        assert!(
            differences(
                &s,
                &reference,
                &run(vec![
                    slean("exit 0\n10", "exit 0\n10"),
                    slean("exit 0\n20", "exit 0\n20")
                ]),
                nowhere
            )
            .is_empty()
        );
        let d = differences(
            &s,
            &reference,
            &run(vec![
                slean("exit 0\n10", "exit 0\n10"),
                slean("exit 0\n20", "exit 0\n10"),
            ]),
            nowhere,
        );
        assert_eq!(d.len(), 1, "{d:?}");
        assert!(d[0].starts_with("step 1 (a := 20): lean again"), "{}", d[0]);
    }
}
