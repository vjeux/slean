//! `cargo xtask lsp-replay`: editing sessions through the language server (spec 031 FR98,
//! B4's measure): each version of a file is sent to `lean --server`
//! as a whole-text change, and the time until the file worker reports the file processed (its
//! `$/lean/fileProgress` with nothing left) is the edit's latency in an editor. A version's final
//! diagnostics can be compared with a fresh server's.

use crate::edit_replay::{fmt_ms, kinds_arg, session};
use crate::mutant_fuzz::Names;
use crate::util::{Args, repo_root};
use serde_json::{Value, json};
use slean_oracle::turns::{self, median};
use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{Receiver, RecvTimeoutError, channel};
use std::time::{Duration, Instant};

pub const USAGE: &str =
    "  lsp-replay [--slean BIN] [--root DIR] [--lean-path PATH] [--edits N] [--seed S]
               [--same-proof K] [--kinds K,K...] [--timeout SECS] [--arg ARG]... [--env K=V]...
               [--compare] [--hovers] [--messages] [--names] [--reference BIN] [--versions]
               [--rapid MS] [--pause MS] [--maps]
               [--out FILE] <file or dir>...
      Editing sessions through the language server (spec 031 FR98, B4): each file is copied
      into a scratch tree at its path relative to --root, opened in `BIN --server` (no Lake:
      LEAN_PATH, from --lean-path, finds the imports), then sent the versions of
      `cargo xtask edit-replay`'s session (same --edits, --seed, --same-proof and --kinds) as
      whole-text changes, one after the other. Prints, per kind of edit, the median time until
      the file worker reports the file processed. With --compare, each version's final
      diagnostics must equal those of a fresh server opening it (`--reference BIN`'s server,
      e.g. stock Lean's, implies --compare). With --hovers, each version's hovers, definitions, goals and
      expected types at the start of every identifier, and all uses of what's named there, must also equal the
      fresh server's (spec 043 FR12: commands the server spliced from an earlier version answer requests at the new
      text's positions and lines; and what's asked as soon as the file is processed isn't answered from the version before). With --messages, what else an editor shows must equal the fresh server's
      (spec 043 FR24): each message in its panel with all that it holds, the parts that are sent when somebody opens
      them too, so also what a click in it would write; the text's colours, folds and outline; on every line the code
      actions; at every identifier the edits of a rename. With --names (three seconds and more for each version) also
      the goals and the widgets there, the inlay hints, and where each name in a message or a goal leads. The server's
      splices (spec 043 FR12) are counted from its log too. Each --arg goes to the server,
      each --env to its environment. The server's fast reports (spec 031 FR99) are counted from
      its log, and a full run that contradicted one fails the run.
      With --versions, each file (or each `.lean` file of a directory) holds its versions, between
      `-- lsp-edits: next version` lines (tests/lsp-edits), instead of random edits. A line says more of
      its version behind a comma: `spliced`, or `spliced N` with how many commands; `answered fast`; and
      `after N ms`, sent that long after the version before, which isn't waited for, or `N ms behind it`,
      that long after the server said that nothing of the version before is left. A file may start
      with a module they import, from a line `-- lsp-edits: module NAME` to a line
      `-- lsp-edits: first version`: each server's `lean` compiles it first. (With --modules nothing else is
      done: the modules of all files are compiled, by the reference where there is one.) A file with
      `-- min-lean: X.Y.Z (why)` in its first comments is left out for an earlier Lean. A file whose commands
      change what their process keeps (a global reference) says `-- lsp-edits: after the same
      edits`: with --reference, its versions are compared with those of a server given all of them,
      not a fresh one each, and without it not at all.
      With --pause MS, each version is sent MS milliseconds after the one before was processed, as
      somebody who types and pauses (spec 010 FR18: what a worker gives back between edits).
      With --rapid MS, after the initial didOpen finishes processing, intermediate didChange
      versions are sent MS milliseconds apart without waiting for `$/lean/fileProgress` done
      (exercising overlapping edits, cancellations, fast-report races and FR12 splices); only the
      final version is awaited and checked against a fresh server (diagnostics, hovers, definitions,
      zero fast-report contradictions).
      With --maps, each server process's anonymous memory at the end is also shown by kind of
      mapping (/proc's smaps: the C library's heap, anonymous mappings by size, private file
      pages, stacks), the largest first.
      BIN defaults to target/slean-toolchain/bin/lean.
";

/// Lean's `LeanFileProgressKind.fatalError`: a range no worker processes any more.
const FATAL: u64 = 2;

/// What `--hovers` asks at each place, and the request. (The last two look for the command by its range with the white space
/// behind it, the first two in every command's information.)
pub(crate) const ASKED: [(&str, &str); 4] = [
    ("hover", "textDocument/hover"),
    ("definition", "textDocument/definition"),
    ("goal", "$/lean/plainGoal"),
    ("expected type", "$/lean/plainTermGoal"),
];

/// The parts of a message that an answer only names, by a number that the server keeps them under (`WithRpcRef`).
const KEPT: &str = "__rpcref";

/// What `--messages` compares of one version, each with what it is.
type Shown = Vec<(String, Value)>;

/// What a message is called in [`Shown`].
const MESSAGE: &str = "a message";

/// What an editor draws in the whole text, and the request.
const DRAWN: [(&str, &str); 3] = [
    ("the colours", "textDocument/semanticTokens/full"),
    ("the folds", "textDocument/foldingRange"),
    ("the outline", "textDocument/documentSymbol"),
];

/// The address of `path` as an editor gives it: `file:///tmp/my%20package/A.lean`, `file:///c%3A/my%20package/A.lean`.
pub(crate) fn file_uri(path: &Path) -> String {
    uri_of(&path.display().to_string(), cfg!(windows))
}

/// [`file_uri`] of the path `path`, on Windows or elsewhere.
fn uri_of(path: &str, windows: bool) -> String {
    let path = match windows {
        true => format!("/{}", path.strip_prefix(r"\\?\").unwrap_or(path)).replace('\\', "/"),
        false => path.to_string(),
    };
    let mut uri = String::from("file://");
    for (at, byte) in path.bytes().enumerate() {
        match byte {
            // (the drive's)
            b'A'..=b'Z' if windows && at == 1 => uri.push(byte.to_ascii_lowercase().into()),
            b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'/' | b'-' | b'.' | b'_' | b'~' => {
                uri.push(byte.into())
            }
            _ => uri.push_str(&format!("%{byte:02X}")),
        }
    }
    uri
}

/// A place in a text, as the protocol has it: a line, and UTF-16 units in it.
pub(crate) fn position(line: u64, character: u64) -> Value {
    json!({"line": line, "character": character})
}

/// A language server over standard input and output: JSON-RPC messages with `Content-Length`
/// headers, read on a thread.
pub(crate) struct Lsp {
    child: Child,
    stdin: ChildStdin,
    rx: Receiver<Value>,
    next_id: u64,
    /// The address of the toolchain that the server is of.
    toolchain: String,
}

/// Questions that a server was asked, and what it has answered so far.
#[derive(Default)]
struct Asked {
    /// Those without an answer yet, by their numbers: each one's place.
    open: BTreeMap<u64, usize>,
    answers: Vec<Value>,
}

impl Asked {
    /// Takes `said` where it's the answer to one of them.
    fn hear(&mut self, said: &Value) {
        if let Some(k) = said["id"].as_u64().and_then(|id| self.open.remove(&id)) {
            let answer = said.get("result").or(said.get("error"));
            self.answers[k] = answer.cloned().unwrap_or(Value::Null);
        }
    }
}

impl Lsp {
    /// The error of waiting for what doesn't come before the deadline.
    pub(crate) const TIMED_OUT: &str = "timed out";

    pub(crate) fn start(
        bin: &Path,
        args: &[String],
        dir: &Path,
        env: &[(String, String)],
        log: Option<&Path>,
    ) -> Result<Lsp, String> {
        let mut cmd = Command::new(bin);
        cmd.arg("--server").args(args).current_dir(dir);
        // The watchdog runs `$LEAN_WORKER_PATH`, else `$LEAN_SYSROOT/bin/lean`, as its workers: the
        // binary under test, whatever the caller's environment says.
        cmd.env_remove("LEAN_SYSROOT").env("LEAN_WORKER_PATH", bin);
        for (k, v) in env {
            cmd.env(k, v);
        }
        Lsp::over(cmd, log)
    }

    /// The server that `cmd` starts, what it writes to its standard error in `log`.
    pub(crate) fn over(mut cmd: Command, log: Option<&Path>) -> Result<Lsp, String> {
        let log = match log {
            Some(p) => std::fs::File::create(p)
                .map(Stdio::from)
                .map_err(|e| format!("{}: {e}", p.display()))?,
            None => Stdio::null(),
        };
        cmd.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(log);
        let bin = Path::new(cmd.get_program());
        let toolchain = file_uri(bin.ancestors().nth(2).unwrap_or(bin));
        let started = cmd.spawn();
        let mut child = started.map_err(|e| format!("{}: {e}", cmd.get_program().display()))?;
        let stdin = child.stdin.take().ok_or("no stdin")?;
        let stdout = child.stdout.take().ok_or("no stdout")?;
        let (tx, rx) = channel();
        slean_base::thread::spawn(move || {
            let mut r = BufReader::new(stdout);
            loop {
                let mut len = None;
                loop {
                    let mut line = String::new();
                    match r.read_line(&mut line) {
                        Ok(0) | Err(_) => return,
                        Ok(_) => {}
                    }
                    let line = line.trim_end();
                    if line.is_empty() {
                        break;
                    }
                    if let Some(v) = line.strip_prefix("Content-Length:") {
                        len = v.trim().parse::<usize>().ok();
                    }
                }
                let Some(len) = len else { return };
                let mut body = vec![0; len];
                if r.read_exact(&mut body).is_err() {
                    return;
                }
                if let Ok(v) = serde_json::from_slice::<Value>(&body)
                    && tx.send(v).is_err()
                {
                    return;
                }
            }
        });
        Ok(Lsp {
            child,
            stdin,
            rx,
            next_id: 0,
            toolchain,
        })
    }

    pub(crate) fn send(&mut self, v: &Value) -> Result<(), String> {
        let body = v.to_string();
        write!(self.stdin, "Content-Length: {}\r\n\r\n{body}", body.len())
            .and_then(|()| self.stdin.flush())
            .map_err(|e| format!("writing to the server: {e}"))
    }

    pub(crate) fn request(&mut self, method: &str, params: Value) -> Result<u64, String> {
        let id = self.next_id;
        self.next_id += 1;
        self.send(&json!({"jsonrpc": "2.0", "id": id, "method": method, "params": params}))?;
        Ok(id)
    }

    pub(crate) fn notify(&mut self, method: &str, params: Value) -> Result<(), String> {
        self.send(&json!({"jsonrpc": "2.0", "method": method, "params": params}))
    }

    /// The document `uri`'s version `version`: opened with `text` (the first), or changed to it.
    pub(crate) fn send_version(
        &mut self,
        uri: &str,
        version: u64,
        text: &str,
    ) -> Result<(), String> {
        if version == 1 {
            self.notify(
                "textDocument/didOpen",
                json!({
                    "textDocument": {"uri": uri, "languageId": "lean4", "version": version, "text": text},
                    "dependencyBuildMode": "never",
                }),
            )
        } else {
            self.notify(
                "textDocument/didChange",
                json!({
                    "textDocument": {"uri": uri, "version": version},
                    "contentChanges": [{"text": text}],
                }),
            )
        }
    }

    /// The next message before `deadline`, answering the server's own requests on the way.
    pub(crate) fn next(&mut self, deadline: Instant) -> Result<Value, String> {
        loop {
            let left = deadline.saturating_duration_since(Instant::now());
            match self.rx.recv_timeout(left) {
                Ok(v) => {
                    if v.get("method").is_some() && v.get("id").is_some() {
                        let id = v["id"].clone();
                        self.send(&json!({"jsonrpc": "2.0", "id": id, "result": null}))?;
                        continue;
                    }
                    return Ok(v);
                }
                Err(RecvTimeoutError::Timeout) => return Err(Lsp::TIMED_OUT.into()),
                Err(RecvTimeoutError::Disconnected) => return Err("the server exited".into()),
            }
        }
    }

    /// What the server answers to one request, or the error that it answers with.
    pub(crate) fn ask(
        &mut self,
        method: &str,
        params: Value,
        timeout: Duration,
    ) -> Result<Value, String> {
        let id = self.request(method, params)?;
        let deadline = Instant::now() + timeout;
        loop {
            let v = self.next(deadline)?;
            if v["id"] == id {
                return Ok(v
                    .get("result")
                    .or(v.get("error"))
                    .cloned()
                    .unwrap_or_default());
            }
        }
    }

    pub(crate) fn initialize(&mut self, root: &Path, timeout: Duration) -> Result<(), String> {
        self.initialize_as(root, timeout, false)
    }

    /// [`Lsp::initialize`] of a client that shows widgets, as VS Code does, or of one that doesn't: to that the server
    /// sends every message as text alone.
    pub(crate) fn initialize_as(
        &mut self,
        root: &Path,
        timeout: Duration,
        widgets: bool,
    ) -> Result<(), String> {
        let capabilities = match widgets {
            true => json!({"lean": {"silentDiagnosticSupport": true, "rpcWireFormat": "v1"}}),
            false => json!({}),
        };
        let mut params = json!({
            "processId": null,
            "rootUri": file_uri(root),
            "capabilities": capabilities,
        });
        if widgets {
            params["initializationOptions"] = json!({"hasWidgets": true});
        }
        let id = self.request("initialize", params)?;
        let deadline = Instant::now() + timeout;
        loop {
            let v = self.next(deadline)?;
            if v.get("id") == Some(&json!(id)) {
                break;
            }
        }
        self.notify("initialized", json!({}))
    }

    /// What the server says at `positions` (LSP line and character) of `uri`, in order: at each what [`ASKED`] names.
    pub(crate) fn hovers(
        &mut self,
        uri: &str,
        positions: &[(u64, u64)],
        timeout: Duration,
    ) -> Result<Vec<Value>, String> {
        let at = |&(line, character): &(u64, u64)| {
            let position = json!({"line": line, "character": character});
            let params = json!({"textDocument": {"uri": uri}, "position": position});
            ASKED.map(|(_, method)| (method, params.clone()))
        };
        self.answers(positions.iter().flat_map(at).collect(), timeout)
    }

    /// The answers to `questions` (a method and its parameters each), in order: a result, or what the server says is wrong.
    pub(crate) fn answers(
        &mut self,
        questions: Vec<(&str, Value)>,
        timeout: Duration,
    ) -> Result<Vec<Value>, String> {
        let mut asked = self.ask_all(questions)?;
        self.answered(&mut asked, Instant::now() + timeout)
    }

    /// Asks `questions`, whose answers come later ([`Self::answered`]).
    fn ask_all(&mut self, questions: Vec<(&str, Value)>) -> Result<Asked, String> {
        let mut asked = Asked {
            answers: vec![Value::Null; questions.len()],
            ..Asked::default()
        };
        for (k, (method, params)) in questions.into_iter().enumerate() {
            asked.open.insert(self.request(method, params)?, k);
        }
        Ok(asked)
    }

    /// Waits for the answers that aren't there yet: all of them, without where the server's toolchain lies.
    fn answered(&mut self, asked: &mut Asked, deadline: Instant) -> Result<Vec<Value>, String> {
        while !asked.open.is_empty() {
            let said = self.next(deadline)?;
            asked.hear(&said);
        }
        let mut answers = std::mem::take(&mut asked.answers);
        for answer in &mut answers {
            in_any_toolchain(answer, &self.toolchain);
        }
        Ok(answers)
    }

    /// Asks for the parts that `v`, the answer to a panel's question, only names ([`KEPT`]), and puts each in its place:
    /// what a trace holds that nobody has opened yet, and, with `names`, where a name in a term leads. The answers to one
    /// round's questions hold the next one's.
    fn whole(
        &mut self,
        v: &mut Value,
        call: &impl Fn(&str, Value) -> (&'static str, Value),
        names: bool,
        timeout: Duration,
    ) -> Result<(), String> {
        for _ in 0..20 {
            let mut kept = Vec::new();
            kept_parts(v, &mut Vec::new(), &mut kept);
            if kept.is_empty() {
                return Ok(());
            }
            let (mut places, mut asked) = (Vec::new(), Vec::new());
            for (at, part) in kept {
                let ask = match at.last() {
                    Some(Step::Key(k)) if k == "lazy" => {
                        call("Lean.Widget.lazyTraceChildrenToInteractive", part)
                    }
                    Some(Step::Key(k)) if k == "info" && names => {
                        let info = json!({"kind": "definition", "info": part});
                        call("Lean.Widget.getGoToLocation", info)
                    }
                    _ => {
                        *place(v, &at) = Value::Null;
                        continue;
                    }
                };
                places.push(at);
                asked.push(ask);
            }
            for (at, answer) in places.iter().zip(self.answers(asked, timeout)?) {
                *place(v, at) = answer;
            }
        }
        Err("a message whose parts have no end".into())
    }

    /// spec 043 FR24: what an editor shows of `uri` at `version`, whose text is `text`, beside what [`ASKED`] names: the
    /// messages in its panel with all that they hold, what it draws in the text, and what a code action or a rename would
    /// write. With `names` also the goals, the widgets and the inlay hints, and where each name in a message or a goal leads.
    fn shown(
        &mut self,
        (uri, version, text): (&str, u64, &str),
        names: bool,
        timeout: Duration,
    ) -> Result<Shown, String> {
        let document = json!({"uri": uri});
        let connect = vec![("$/lean/rpc/connect", document.clone())];
        let session = self.answers(connect, timeout)?.remove(0)["sessionId"].clone();
        let call = |method: &str, params: Value| {
            let at = json!({
                "textDocument": document,
                "position": params.get("position").cloned().unwrap_or(position(0, 0)),
                "sessionId": session,
                "method": method,
                "params": params,
            });
            ("$/lean/rpc/call", at)
        };
        let all = vec![call("Lean.Widget.getInteractiveDiagnostics", json!({}))];
        let mut messages = self.answers(all, timeout)?.remove(0);
        self.whole(&mut messages, &call, names, timeout)?;
        // (by their places: the reporter has them in the order that they were ready in)
        let mut messages = messages.as_array().cloned().ok_or("no messages")?;
        messages.sort_by_key(|m| {
            let r = [&m["fullRange"]["start"], &m["fullRange"]["end"]];
            let place = r.map(|p| ["line", "character"].map(|n| p[n].as_u64()));
            (place, m.to_string())
        });
        let mut out: Shown = Vec::new();
        out.extend(messages.into_iter().map(|m| (MESSAGE.to_string(), m)));
        for (what, method) in DRAWN {
            let answer =
                self.answers(vec![(method, json!({"textDocument": document}))], timeout)?;
            out.extend(answer.into_iter().map(|a| (what.to_string(), a)));
        }
        // (on a whole line, where a suggestion goes by the line alone, and at each word: Lean gives a hole's only where there
        // is one in the range)
        let within = |from: (u64, u64), to: (u64, u64)| {
            let range = json!({"start": position(from.0, from.1), "end": position(to.0, to.1)});
            json!({"textDocument": document, "range": range, "context": {"diagnostics": []}})
        };
        let action = |r: &((u64, u64), (u64, u64))| ("textDocument/codeAction", within(r.0, r.1));
        let lines = text.lines().map(|s| s.encode_utf16().count() as u64);
        let whole = (0..).zip(lines).map(|(l, end)| ((l, 0), (l, end)));
        let words = words(text, |c| c.is_alphabetic() || c == '_');
        let ranges: Vec<_> = whole.chain(words.into_iter().map(|p| (p, p))).collect();
        for some in ranges.chunks(64) {
            let mut actions = self.answers(some.iter().map(action).collect(), timeout)?;
            // (an editor asks for the edit of one that came without, once it's chosen)
            let mut later: Vec<_> = actions
                .iter_mut()
                .filter_map(Value::as_array_mut)
                .flatten()
                .collect();
            later.retain(|a| a["edit"].is_null() && a["data"].is_object());
            let resolve = later
                .iter()
                .map(|a| ("codeAction/resolve", Value::clone(a)));
            let resolved = self.answers(resolve.collect(), timeout)?;
            later.into_iter().zip(resolved).for_each(|(a, r)| *a = r);
            for (((l, from), (_, to)), mut a) in some.iter().zip(actions) {
                without_versions(&mut a);
                let at = format!("the code actions at {}:{from}-{to}", l + 1);
                out.push((at, a));
            }
        }
        // (the watchdog answers a rename, by the references that the worker has sent it for this version by then)
        let sent = json!({"uri": uri, "version": version});
        self.answers(vec![("$/lean/waitForILeans", sent)], timeout)?;
        let places = hover_positions(text);
        let at =
            |&(l, c): &(u64, u64)| json!({"textDocument": document, "position": position(l, c)});
        let rename = |p: &(u64, u64)| {
            let mut params = at(p);
            params["newName"] = json!("renamed");
            ("textDocument/rename", params)
        };
        // (some at a time: of a name of Lean's, an answer has every place in the library, too)
        for some in places.chunks(16) {
            let renames = self.answers(some.iter().map(rename).collect(), timeout)?;
            for ((l, c), mut r) in some.iter().zip(renames) {
                let here = r["changes"][uri].take();
                out.push((format!("the edits of a rename at {}:{c}", l + 1), here));
            }
        }
        if names {
            let goals = |p: &(u64, u64)| call("Lean.Widget.getInteractiveGoals", at(p));
            let goals = self.answers(places.iter().map(goals).collect(), timeout)?;
            let mut goals = Value::Array(goals);
            self.whole(&mut goals, &call, names, timeout)?;
            for ((l, c), g) in places.iter().zip(goals.as_array().into_iter().flatten()) {
                let g = with_ids_by_first_use(g);
                out.push((format!("the goals at {}:{c}", l + 1), g));
            }
            // (what a tactic of a program shows beside them)
            let panel = |p: &(u64, u64)| {
                let (method, mut asked) = call("Lean.Widget.getWidgets", position(p.0, p.1));
                asked["position"] = position(p.0, p.1);
                (method, asked)
            };
            let widgets = self.answers(places.iter().map(panel).collect(), timeout)?;
            let mut widgets = Value::Array(widgets);
            self.whole(&mut widgets, &call, names, timeout)?;
            for ((l, c), w) in places.iter().zip(widgets.as_array().into_iter().flatten()) {
                let w = with_ids_by_first_use(w);
                out.push((format!("the widgets at {}:{c}", l + 1), w));
            }
            // (Lean's server answers the first such request after an edit with the hints from before it, and any other one
            // no sooner than three seconds after the edit)
            let end = (text.lines().count() as u64 + 1, 0);
            let hints = || vec![("textDocument/inlayHint", within((0, 0), end))];
            self.answers(hints(), timeout)?;
            let hints = self.answers(hints(), timeout)?.remove(0);
            out.push(("the inlay hints".into(), hints));
        }
        // (one server's library lies elsewhere than another's)
        for (_, v) in &mut out {
            in_any_toolchain(v, &self.toolchain);
        }
        Ok(out)
    }

    /// Drains server messages (answering any server requests) for `gap` without waiting for
    /// `$/lean/fileProgress` done; fails only if the server exits unexpectedly (`--rapid`).
    pub(crate) fn drain_for(&mut self, gap: Duration) -> Result<(), String> {
        let deadline = Instant::now() + gap;
        loop {
            match self.next(deadline) {
                Ok(_) => {}
                Err(e) if e == Lsp::TIMED_OUT => return Ok(()),
                Err(e) => return Err(e),
            }
        }
    }

    /// Waits until the file worker says that nothing of `uri` at `version` is left to process, and for nothing that comes behind that.
    pub(crate) fn until_nothing_is_left(
        &mut self,
        uri: &str,
        version: u64,
        timeout: Duration,
    ) -> Result<(), String> {
        let deadline = Instant::now() + timeout;
        while !nothing_left(&self.next(deadline)?, uri, version) {}
        Ok(())
    }

    /// Waits until the file worker has reported `uri` at `version` to the end ([`reported`]), and asks `questions` as soon as it says that
    /// nothing is left to process: the answers, too.
    pub(crate) fn processed_and(
        &mut self,
        (uri, version): (&str, u64),
        questions: Vec<(&str, Value)>,
        since: Instant,
        timeout: Duration,
    ) -> Result<(Duration, Value, Vec<Value>), String> {
        let deadline = Instant::now() + timeout;
        let wait = json!({"uri": uri, "version": version});
        let all = self.request("textDocument/waitForDiagnostics", wait)?;
        let (mut questions, mut asked) = (Some(questions), Asked::default());
        let next = || {
            let said = self.next(deadline)?;
            asked.hear(&said);
            if nothing_left(&said, uri, version)
                && let Some(questions) = questions.take()
            {
                asked = self.ask_all(questions)?;
            }
            Ok(said)
        };
        let (took, diagnostics) = reported(next, (uri, version, all), since)?;
        Ok((took, diagnostics, self.answered(&mut asked, deadline)?))
    }

    /// Waits until the file worker has reported `uri` at `version` to the end ([`reported`]).
    pub(crate) fn processed(
        &mut self,
        uri: &str,
        version: u64,
        since: Instant,
        timeout: Duration,
    ) -> Result<(Duration, Value), String> {
        let (took, diagnostics, _) =
            self.processed_and((uri, version), Vec::new(), since, timeout)?;
        Ok((took, diagnostics))
    }

    /// How far the file worker is with `uri` at `version`, by its reports, until it's at the end: when it said first that some of it is
    /// done, when nothing up to the line `line` was left (the end's time without one), and when nothing at all.
    pub(crate) fn progress(
        &mut self,
        (uri, version): (&str, u64),
        line: Option<u64>,
        since: Instant,
        timeout: Duration,
    ) -> Result<Progress, String> {
        let deadline = Instant::now() + timeout;
        let (mut first, mut past) = (None, None);
        loop {
            let v = self.next(deadline)?;
            let p = &v["params"];
            let mine = p["textDocument"]["uri"] == uri
                && p["textDocument"]["version"].as_u64() == Some(version);
            if v["method"] != "$/lean/fileProgress" || !mine {
                continue;
            }
            let left = p["processing"]
                .as_array()
                .ok_or("a report without ranges")?;
            if left.iter().any(|r| r["kind"] == FATAL) {
                return Err(format!("{uri}: its worker crashed"));
            }
            let from = |r: &Value| r["range"]["start"]["line"].as_u64().unwrap_or(0);
            let now = since.elapsed();
            if left.iter().all(|r| from(r) > 0) {
                first.get_or_insert(now);
            }
            if line.is_some_and(|line| left.iter().all(|r| from(r) > line)) {
                past.get_or_insert(now);
            }
            if left.is_empty() {
                return Ok(Progress {
                    first: first.unwrap_or(now),
                    past: past.unwrap_or(now),
                    end: now,
                });
            }
        }
    }

    /// The workers' resident, peak resident and anonymous resident memory in KiB: the server's
    /// children's (anonymous: 0 where there is no /proc).
    pub(crate) fn worker_memory(&self) -> (u64, u64, u64) {
        children_of(self.child.id())
            .iter()
            .fold((0, 0, 0), |(r, p, a), c| {
                (r + c.rss_kib, p + c.peak_kib, a + c.anon_kib)
            })
    }

    /// The peak resident memory of the largest of the server's children, in KiB: what the file that
    /// takes most of it takes, whether each file has a process of its own or they share one.
    pub(crate) fn largest_worker_peak(&self) -> u64 {
        let workers = children_of(self.child.id());
        workers.iter().map(|w| w.peak_kib).max().unwrap_or(0)
    }

    /// The server and every process below it, each with its anonymous memory in KiB, a page
    /// shared among processes counted once (`Pss_Anon` of /proc's `smaps_rollup`), its resident
    /// memory and its command line's first arguments (empty where there is no /proc).
    pub(crate) fn tree_memory(&self) -> Vec<(u64, u64, u64, String, u32)> {
        if !cfg!(target_os = "linux") {
            return Vec::new();
        }
        let procs = proc_table();
        let mut tree = vec![self.child.id()];
        let mut i = 0;
        while i < tree.len() {
            let parent = tree[i];
            tree.extend(procs.iter().filter(|p| p.ppid == parent).map(|p| p.pid));
            i += 1;
        }
        tree.iter()
            .map(|pid| {
                let rollup = std::fs::read_to_string(format!("/proc/{pid}/smaps_rollup"))
                    .unwrap_or_default();
                let kib = |name: &str| {
                    rollup
                        .lines()
                        .find_map(|l| l.strip_prefix(name))
                        .and_then(|v| v.split_whitespace().next())
                        .and_then(|v| v.parse::<u64>().ok())
                        .unwrap_or(0)
                };
                let pss_anon = kib("Pss_Anon:");
                let private = kib("Private_Dirty:");
                let rss = procs
                    .iter()
                    .find(|p| p.pid == *pid)
                    .map_or(0, |p| p.mem.rss_kib);
                let cmdline = std::fs::read(format!("/proc/{pid}/cmdline")).unwrap_or_default();
                let args: Vec<String> = cmdline
                    .split(|&b| b == 0)
                    .skip(1)
                    .take(1)
                    .map(|a| String::from_utf8_lossy(a).into_owned())
                    .collect();
                (pss_anon, private, rss, args.join(" "), *pid)
            })
            .collect()
    }

    /// Whether the server's file workers run without transparent huge pages (spec 042 FR6); `None`
    /// where there is no /proc.
    pub(crate) fn workers_without_thp(&self) -> Option<bool> {
        cfg!(target_os = "linux").then(|| children_of(self.child.id()).iter().all(|w| !w.thp))
    }

    /// The server's file workers: its children.
    pub(crate) fn workers(&self) -> usize {
        children_of(self.child.id()).len()
    }

    /// `shutdown` (its answer awaited), then `exit`: the server's exit status, once it has exited.
    pub(crate) fn shutdown(
        mut self,
        timeout: Duration,
    ) -> Result<std::process::ExitStatus, String> {
        let deadline = Instant::now() + timeout;
        let id = self.request("shutdown", Value::Null)?;
        loop {
            let v = self.next(deadline)?;
            if v.get("id") == Some(&json!(id)) && v.get("method").is_none() {
                break;
            }
        }
        self.notify("exit", Value::Null)?;
        while Instant::now() < deadline {
            if let Ok(Some(status)) = self.child.try_wait() {
                return Ok(status);
            }
            std::thread::sleep(Duration::from_millis(20));
        }
        let _ = self.child.kill();
        let _ = self.child.wait();
        Err("the server did not exit after `exit`".into())
    }

    /// The server's process, whose children have the files.
    pub(crate) fn id(&self) -> u32 {
        self.child.id()
    }

    /// Ends the server's process for the file called `name` at once, as a crash does. (On Linux: it's found by its arguments.)
    pub(crate) fn kill_worker_of(&self, name: &str) -> Result<(), String> {
        let has = |p: &Proc| {
            let args = std::fs::read(format!("/proc/{}/cmdline", p.pid)).unwrap_or_default();
            p.ppid == self.child.id() && String::from_utf8_lossy(&args).contains(name)
        };
        let of = proc_table().into_iter().find(has);
        let pid = of.ok_or(format!("no process has {name}"))?.pid.to_string();
        let killed = Command::new("kill").args(["-9", &pid]).status();
        let killed = killed.map_err(|e| format!("kill: {e}"))?;
        killed
            .success()
            .then_some(())
            .ok_or(format!("kill: {killed}"))
    }

    /// Ends the server at once, as a client that crashed leaves it.
    pub(crate) fn kill(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }

    pub(crate) fn stop(mut self) {
        let _ = self.request("shutdown", Value::Null);
        let _ = self.notify("exit", Value::Null);
        let deadline = Instant::now() + Duration::from_secs(5);
        while Instant::now() < deadline {
            if let Ok(Some(_)) = self.child.try_wait() {
                return;
            }
            std::thread::sleep(Duration::from_millis(20));
        }
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// Whether a server says by `said` that nothing of `uri` at `version` is left to process.
fn nothing_left(said: &Value, uri: &str, version: u64) -> bool {
    let p = &said["params"];
    let of = &p["textDocument"];
    said["method"] == "$/lean/fileProgress"
        && of["uri"] == uri
        && of["version"].as_u64() == Some(version)
        && p["processing"].as_array().is_some_and(Vec::is_empty)
}

/// What [`Lsp::progress`] finds.
pub(crate) struct Progress {
    pub(crate) first: Duration,
    pub(crate) past: Duration,
    pub(crate) end: Duration,
}

/// What a server says of `uri` at `version`, message by message (`next`), up to its answer to `all`, the request
/// `textDocument/waitForDiagnostics`: the time since `since` until it said that nothing is left to process, and the
/// diagnostics that it published last.
///
/// They aren't there yet where nothing is left. What a command does beside its text (a proof's body, the kernel's check)
/// has no place in the file for the progress report to name, and what it finds comes after that report.
fn reported(
    mut next: impl FnMut() -> Result<Value, String>,
    (uri, version, all): (&str, u64, u64),
    since: Instant,
) -> Result<(Duration, Value), String> {
    let mut diagnostics = json!([]);
    let (mut done, mut answered) = (None, false);
    loop {
        if let (Some(took), true) = (done, answered) {
            return Ok((took, diagnostics));
        }
        let v = next()?;
        let p = &v["params"];
        match v["method"].as_str() {
            Some("textDocument/publishDiagnostics") if p["uri"] == uri => {
                if p["version"].as_u64().is_none_or(|w| w == version) {
                    diagnostics = p["diagnostics"].clone();
                }
            }
            Some("$/lean/fileProgress") if p["textDocument"]["uri"] == uri => {
                let left = p["processing"].as_array();
                // (A header that fails is reported in the same words after the file is done, and the answer comes as ever: the
                // diagnostics say what's wrong with it. Where the worker is gone by then, the answer is an error.)
                if done.is_none() && left.is_some_and(|a| a.iter().any(|r| r["kind"] == FATAL)) {
                    return Err(format!("{uri}: its worker crashed"));
                }
                if nothing_left(&v, uri, version) {
                    done.get_or_insert_with(|| since.elapsed());
                }
            }
            None if v["id"] == all => match v.get("error") {
                Some(e) => return Err(format!("{uri}: waitForDiagnostics: {e}")),
                None => answered = true,
            },
            _ => {}
        }
    }
}

/// Whether two answers to a hover or a definition request are the same. A definition's `targetRange` is the
/// whole declaration, or its name alone once the server has read the module's `.ilean`, which it does while
/// it answers already (Lean's too): a link differs by it only when neither side's is the name.
pub(crate) fn same_answer(a: &Value, b: &Value) -> bool {
    let named = |l: &Value| l["targetRange"] == l["targetSelectionRange"];
    let same_link = |(a, b): (&Value, &Value)| {
        let but_the_range = |l: &Value| {
            let mut l = l.clone();
            l["targetRange"].take();
            l
        };
        a == b || (named(a) || named(b)) && but_the_range(a) == but_the_range(b)
    };
    match (a.as_array(), b.as_array()) {
        (Some(x), Some(y)) if a != b => {
            let links = x.iter().chain(y).all(|l| l["targetRange"].is_object());
            links && x.len() == y.len() && x.iter().zip(y).all(same_link)
        }
        _ => a == b,
    }
}

/// A step into a JSON value.
#[derive(Clone, Debug, PartialEq)]
enum Step {
    Key(String),
    Item(usize),
}

/// The part of `v` that `at` leads to.
fn place<'a>(v: &'a mut Value, at: &[Step]) -> &'a mut Value {
    at.iter().fold(v, |v, step| match step {
        Step::Key(k) => &mut v[k.as_str()],
        Step::Item(i) => &mut v[*i],
    })
}

/// The parts of `v` that it only names ([`KEPT`]), each with the way there; `at` leads to `v`.
fn kept_parts(v: &Value, at: &mut Vec<Step>, out: &mut Vec<(Vec<Step>, Value)>) {
    match v {
        Value::Object(o) if o.contains_key(KEPT) => out.push((at.clone(), v.clone())),
        Value::Object(o) => {
            for (k, part) in o {
                at.push(Step::Key(k.clone()));
                kept_parts(part, at, out);
                at.pop();
            }
        }
        Value::Array(a) => {
            for (i, part) in a.iter().enumerate() {
                at.push(Step::Item(i));
                kept_parts(part, at, out);
                at.pop();
            }
        }
        _ => {}
    }
}

/// Leaves out of the addresses in `v` where the toolchain at `toolchain` lies.
fn in_any_toolchain(v: &mut Value, toolchain: &str) {
    match v {
        Value::Object(o) => o.values_mut().for_each(|v| in_any_toolchain(v, toolchain)),
        Value::Array(a) => a.iter_mut().for_each(|v| in_any_toolchain(v, toolchain)),
        Value::String(s) => {
            if let Some(rest) = s.strip_prefix(toolchain) {
                *s = format!("the toolchain's {rest}");
            }
        }
        _ => {}
    }
}

/// A goal's answer with the numbers in the ids of the goal and of its variables by their first use there. A client only hands them back; and
/// what's given back after an edit, by official Lean's server too, has those that it had, not a fresh server's.
fn with_ids_by_first_use(v: &Value) -> Value {
    fn walk(v: &Value, ids: bool, names: &mut Names) -> Value {
        match v {
            Value::Object(o) => {
                let is_id = |k: &str| ["mvarId", "fvarIds"].contains(&k);
                let field = |(k, v): (&String, &Value)| (k.clone(), walk(v, is_id(k), names));
                Value::Object(o.iter().map(field).collect())
            }
            Value::Array(a) => a.iter().map(|v| walk(v, ids, names)).collect(),
            Value::String(s) if ids => Value::String(names.renumber(s)),
            _ => v.clone(),
        }
    }
    walk(v, false, &mut Names::default())
}

/// Leaves out of code actions which version of the text they're for: a fresh server's is its first.
fn without_versions(v: &mut Value) {
    match v {
        Value::Object(o) => {
            o.remove("version");
            o.values_mut().for_each(without_versions);
        }
        Value::Array(a) => a.iter_mut().for_each(without_versions),
        _ => {}
    }
}

/// The places where `a` and `b` differ, the way there from `at` before each.
fn differences(a: &Value, b: &Value, at: &str, out: &mut Vec<String>) {
    match (a, b) {
        (Value::Object(x), Value::Object(y)) if x.keys().eq(y.keys()) => {
            for ((k, x), y) in x.iter().zip(y.values()) {
                differences(x, y, &format!("{at}.{k}"), out);
            }
        }
        (Value::Array(x), Value::Array(y)) if x.len() == y.len() => {
            for (i, (x, y)) in x.iter().zip(y).enumerate() {
                differences(x, y, &format!("{at}[{i}]"), out);
            }
        }
        _ if a == b => {}
        _ => {
            let cut = |v: &Value| v.to_string().chars().take(200).collect::<String>();
            out.push(format!("{at} is {}, fresh {}", cut(a), cut(b)));
        }
    }
}

/// What `a` and `b` show otherwise, the first dozen places of it.
fn shown_otherwise(a: &Shown, b: &Shown) -> Option<String> {
    let messages = |s: &Shown| s.iter().filter(|(what, _)| what == MESSAGE).count();
    if messages(a) != messages(b) {
        return Some(format!("{} messages, {} fresh", messages(a), messages(b)));
    }
    let mut out = Vec::new();
    for ((what, x), (_, y)) in a.iter().zip(b) {
        differences(x, y, what, &mut out);
    }
    let more = out.len().saturating_sub(12);
    out.truncate(12);
    if more > 0 {
        out.push(format!("and {more} more"));
    }
    (!out.is_empty()).then(|| out.join("\n  "))
}

/// Diagnostics in a canonical order (the server publishes them in processing order).
pub(crate) fn sorted(d: &Value) -> Vec<String> {
    let mut v: Vec<String> = d
        .as_array()
        .map(|a| a.iter().map(Value::to_string).collect())
        .unwrap_or_default();
    v.sort();
    v
}

/// The first diagnostics that only one side has, a line each.
fn on_one_side(edited: &[String], fresh: &[String]) -> String {
    let mut out = String::new();
    for (side, a, b) in [("after the edits", edited, fresh), ("fresh", fresh, edited)] {
        for d in a.iter().filter(|d| !b.contains(d)).take(3) {
            let d: String = d.chars().take(600).collect();
            out.push_str(&format!("\n  only {side}: {d}"));
        }
    }
    out
}

/// One version: the edit that made it, its latency and whether its diagnostics matched.
#[derive(serde::Serialize)]
struct Version {
    file: String,
    version: usize,
    kind: &'static str,
    edit: String,
    ms: f64,
    diagnostics: usize,
    mismatch: Option<String>,
    /// What the server logged about the version's fast report (spec 031 FR99).
    fast: Option<String>,
    /// With --hovers: the time until every hover of the version was answered, right after the
    /// file was reported processed (requests in later commands wait for their elaboration, unless
    /// the server spliced them, spec 043 FR12).
    hovers_ms: Option<f64>,
}

/// spec 043 FR12: where `lsp-replay --hovers` asks for hovers in `text`: the start of every
/// identifier (a letter after a character that is no identifier's), as LSP positions (lines, and
/// UTF-16 code units within them), at most 400, evenly spread over a file that has more.
pub(crate) fn hover_positions(text: &str) -> Vec<(u64, u64)> {
    words(text, char::is_alphabetic)
}

/// Where the words of `text` begin whose first letter is one of `first`'s, [`hover_positions`].
fn words(text: &str, first: impl Fn(char) -> bool) -> Vec<(u64, u64)> {
    let ident = |c: char| c.is_alphanumeric() || c == '_' || c == '.' || c == '\'';
    let mut out = Vec::new();
    for (line, l) in text.lines().enumerate() {
        let mut prev: Option<char> = None;
        let mut col = 0u64;
        for c in l.chars() {
            if first(c) && !prev.is_some_and(ident) {
                out.push((line as u64, col));
            }
            prev = Some(c);
            col += c.len_utf16() as u64;
        }
    }
    if out.len() > 400 {
        let n = out.len();
        out = (0..400).map(|k| out[k * n / 400]).collect();
    }
    out
}

/// The questions for all uses in `uri` of what's named at `positions`.
pub(crate) fn uses_of(uri: &str, positions: &[(u64, u64)]) -> Vec<(&'static str, Value)> {
    let of = |&(line, character): &(u64, u64)| {
        let params = json!({
            "textDocument": {"uri": uri},
            "position": {"line": line, "character": character},
            "context": {"includeDeclaration": true},
        });
        ("textDocument/references", params)
    };
    positions.iter().map(of).collect()
}

/// The places in `uri` of each of `answers` ([`uses_of`]), sorted: Lean gives them in the order of its table of modules.
pub(crate) fn places_in(uri: &str, answers: Vec<Value>) -> Vec<Value> {
    let of = |mut answer: Value| {
        if let Some(places) = answer.as_array_mut() {
            places.retain(|place| place["uri"] == uri);
            places.sort_by_key(|place| {
                let ends = ["start", "end"].map(|end| &place["range"][end]);
                ends.map(|end| ["line", "character"].map(|n| end[n].as_u64()))
            });
        }
        answer
    };
    answers.into_iter().map(of).collect()
}

/// What a version's `-- lsp-edits: next version` line says of it.
#[derive(Clone, Default, PartialEq, Debug)]
pub(crate) struct Marks {
    /// spec 043 FR12: `spliced`: the server must take later commands from an earlier version, and as many as a number
    /// behind it says, so that it elaborates no other.
    spliced: Option<Option<u64>>,
    /// `after N ms`: it's sent that long after the version before, which nobody waits for.
    after: Option<Duration>,
    /// `N ms behind it`: it's sent that long after the server said of the version before that nothing is left to process, when it still
    /// collects where that one's names are used.
    behind: Option<Duration>,
}

/// The marks of a scenario file's versions.
pub(crate) fn marks(text: &str) -> Vec<Marks> {
    let mut out = vec![Marks::default()];
    for line in text.lines() {
        if let Some(rest) = line.trim_end().strip_prefix("-- lsp-edits: next version") {
            let mut mark = Marks::default();
            for said in rest.split(", ") {
                let words: Vec<&str> = said.split(' ').collect();
                match words[..] {
                    ["spliced"] => mark.spliced = Some(None),
                    ["spliced", n] => mark.spliced = Some(n.parse().ok()),
                    ["after", n, "ms"] => mark.after = n.parse().ok().map(Duration::from_millis),
                    [n, "ms", "behind", "it"] => {
                        mark.behind = n.parse().ok().map(Duration::from_millis);
                    }
                    _ => {}
                }
            }
            out.push(mark);
        }
    }
    out
}

/// The module a scenario file (tests/lsp-edits) starts with, its name and its text, if any, and the
/// versions that import it: `-- lsp-edits: module NAME`, the module, `-- lsp-edits: first version`. In front of
/// it stand comments alone (`-- min-lean: …`). A module anywhere else is an error: nobody would compile it, and
/// it would be read as a part of a version.
fn split_module(text: &str) -> Result<(Option<(&str, &str)>, &str), String> {
    const MODULE: &str = "-- lsp-edits: module ";
    const FIRST: &str = "-- lsp-edits: first version\n";
    let is_mark = |l: &str| l.starts_with(MODULE) || l.trim_end() == FIRST.trim_end();
    let mut at = text;
    while let Some((l, below)) = at.split_once('\n')
        && !is_mark(l)
        && (l.trim().is_empty() || l.starts_with("--"))
    {
        at = below;
    }
    let Some((name, rest)) = at.strip_prefix(MODULE).and_then(|t| t.split_once('\n')) else {
        return match text.lines().any(is_mark) {
            true => Err("a scenario's module stands in front of everything but comments".into()),
            false => Ok((None, text)),
        };
    };
    let (module, versions) = rest
        .split_once(FIRST)
        .ok_or("a scenario's module ends at `-- lsp-edits: first version`")?;
    if module.lines().chain(versions.lines()).any(is_mark) {
        return Err("a scenario has one module".into());
    }
    Ok((Some((name.trim_end(), module)), versions))
}

/// Compiles a scenario's module with `lean` into `dir`, and puts it first in `env`'s `LEAN_PATH`.
fn compile_module(
    lean: &Path,
    dir: &Path,
    (name, text): (&str, &str),
    env: &mut Vec<(String, String)>,
) -> Result<(), String> {
    std::fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    let file = dir.join(format!("{name}.lean"));
    std::fs::write(&file, text).map_err(|e| e.to_string())?;
    let out = Command::new(lean)
        .arg("-o")
        .arg(dir.join(format!("{name}.olean")))
        .arg(&file)
        .current_dir(dir)
        .envs(env.iter().map(|(k, v)| (k, v)))
        .output()
        .map_err(|e| format!("{}: {e}", lean.display()))?;
    if !out.status.success() {
        let (said, err) = (&out.stdout, &out.stderr);
        let said = [said, err].map(|s| String::from_utf8_lossy(s));
        return Err(format!("{} on {name}: {}", lean.display(), said.concat()));
    }
    let path = match env.iter_mut().find(|(k, _)| k == "LEAN_PATH") {
        Some((_, v)) => v,
        None => {
            env.push(("LEAN_PATH".to_string(), String::new()));
            &mut env.last_mut().expect("just pushed").1
        }
    };
    let rest = std::mem::take(path);
    *path = [dir.display().to_string(), rest]
        .into_iter()
        .filter(|p| !p.is_empty())
        .collect::<Vec<_>>()
        .join(":");
    Ok(())
}

/// The modules that the scenario files `files` start with, each compiled by `lean` in a directory of its own below `dir`: how many, or what's said of
/// those that don't compile. (A file that comes from the branch for another Lean may name what this one hasn't: six rows of a release's full check
/// ended at that, Dec 26, 2026, before they had asked anything.)
fn compile_modules(
    lean: &Path,
    dir: &Path,
    files: &[PathBuf],
    env: &[(String, String)],
) -> Result<usize, String> {
    let one = |file: &PathBuf| -> Result<usize, String> {
        let name = file.file_stem().unwrap_or_default();
        let text = std::fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display()))?;
        let of_file = |e| format!("{}: {e}", file.display());
        let Some(module) = split_module(&text).map_err(of_file)?.0 else {
            return Ok(0);
        };
        compile_module(lean, &dir.join(name), module, &mut env.to_vec()).map_err(of_file)?;
        Ok(1)
    };
    let done = crate::util::par_map(files, 32, one);
    let wrong: Vec<&str> = done
        .iter()
        .filter_map(|r| r.as_ref().err().map(String::as_str))
        .collect();
    match wrong.is_empty() {
        true => Ok(done.iter().flatten().sum()),
        false => Err(format!(
            "lsp-replay: {} of {} files have a module that isn't found or doesn't compile:\n{}",
            wrong.len(),
            files.len(),
            wrong.join("\n")
        )),
    }
}

/// The versions of a scenario file (tests/lsp-edits): the texts between
/// `-- lsp-edits: next version` lines, those marked `answered fast` kept apart.
pub(crate) fn split_versions(text: &str) -> Vec<(&'static str, String, String)> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut kind = "original";
    for line in text.split_inclusive('\n') {
        if let Some(rest) = line.trim_end().strip_prefix("-- lsp-edits: next version") {
            let n = out.len() + 1;
            out.push((kind, format!("version {n}"), std::mem::take(&mut cur)));
            kind = if rest.contains("answered fast") {
                "marked fast"
            } else {
                "version"
            };
            continue;
        }
        cur.push_str(line);
    }
    let n = out.len() + 1;
    out.push((kind, format!("version {n}"), cur));
    out
}

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(
        args,
        &[
            "slean",
            "root",
            "lean-path",
            "edits",
            "seed",
            "same-proof",
            "kinds",
            "timeout",
            "arg",
            "env",
            "out",
            "reference",
            "rapid",
            "pause",
        ],
    )?;
    args.check(&[
        "slean",
        "root",
        "lean-path",
        "edits",
        "seed",
        "same-proof",
        "kinds",
        "timeout",
        "arg",
        "env",
        "out",
        "reference",
        "rapid",
        "pause",
        "compare",
        "hovers",
        "messages",
        "names",
        "versions",
        "modules",
        "maps",
    ])?;
    let num = |name: &str, default: u64| -> Result<u64, String> {
        args.value(name)
            .map(|v| v.parse::<u64>().map_err(|_| format!("--{name}: {v}")))
            .unwrap_or(Ok(default))
    };
    let bin = args
        .value("slean")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo_root().join("target/slean-toolchain/bin/lean"));
    let bin = std::fs::canonicalize(&bin).map_err(|e| format!("{}: {e}", bin.display()))?;
    let cwd = std::env::current_dir().map_err(|e| e.to_string())?;
    let root = args.value("root").map_or(cwd.clone(), |r| cwd.join(r));
    let root = std::fs::canonicalize(&root).map_err(|e| format!("{}: {e}", root.display()))?;
    let edits = num("edits", 8)? as usize;
    let seed = num("seed", 1)?;
    let same_proof = num("same-proof", 0)? as usize;
    let timeout = Duration::from_secs(num("timeout", 600)?);
    let kinds = kinds_arg(args.value("kinds"))?;
    // The fresh servers --compare starts: the binary under test, or --reference (stock Lean).
    let reference = match args.has("reference") {
        true => crate::util::stock_program(args.value("reference"), "lean")?,
        false => bin.clone(),
    };
    let hovers = args.has("hovers");
    let names = args.has("names");
    let messages = names || args.has("messages");
    let compare = hovers || messages || args.has("compare") || args.has("reference");
    let maps = args.has("maps");
    let pause: Option<Duration> = match args.value("pause") {
        Some(v) => Some(Duration::from_millis(
            v.parse::<u64>().map_err(|_| format!("--pause: {v}"))?,
        )),
        None => None,
    };
    let rapid: Option<Duration> = match args.value("rapid") {
        Some(v) => Some(Duration::from_millis(
            v.parse::<u64>().map_err(|_| format!("--rapid: {v}"))?,
        )),
        None => None,
    };
    let server_args: Vec<String> = args
        .flags
        .iter()
        .filter(|(k, _)| k == "arg")
        .filter_map(|(_, v)| v.clone())
        .collect();
    let mut env: Vec<(String, String)> = args
        .value("lean-path")
        .map(|lp| vec![("LEAN_PATH".to_string(), lp.to_string())])
        .unwrap_or_default();
    for (k, v) in &args.flags {
        if k == "env"
            && let Some(v) = v
        {
            let (name, value) = v
                .split_once('=')
                .ok_or(format!("--env {v}: not KEY=VALUE"))?;
            env.push((name.to_string(), value.to_string()));
        }
    }
    let scratch = std::env::temp_dir().join(format!("slean-lsp-replay-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&scratch);
    std::fs::create_dir_all(&scratch).map_err(|e| e.to_string())?;
    let mut versions: Vec<Version> = Vec::new();
    let mut fast_reports = 0usize;
    let mut declined: BTreeMap<String, usize> = BTreeMap::new();
    let mut contradicted: Vec<String> = Vec::new();
    let mut splices = 0usize;
    let mut splice_declined: BTreeMap<String, usize> = BTreeMap::new();
    let versions_mode = args.has("versions");
    // Directories stand for their `.lean` files.
    let mut files: Vec<PathBuf> = Vec::new();
    for p in &args.positional {
        let path = root.join(p);
        if path.is_dir() {
            let mut v: Vec<PathBuf> = std::fs::read_dir(&path)
                .map_err(|e| format!("{}: {e}", path.display()))?
                .filter_map(|e| e.ok().map(|e| e.path()))
                .filter(|p| p.extension().is_some_and(|x| x == "lean"))
                .collect();
            v.sort();
            files.extend(v);
        } else {
            files.push(path);
        }
    }
    if versions_mode {
        let left_out;
        (files, left_out) = slean_oracle::corpora::derived::of_this_lean(files, &root)?;
        left_out.iter().for_each(|l| println!("lsp-replay: {l}"));
        if files.is_empty() {
            return Err("lsp-replay: none of these files runs with this Lean".into());
        }
    }
    if args.has("modules") {
        let n = compile_modules(&reference, &scratch.join("modules"), &files, &env)?;
        println!("lsp-replay: {n} modules of {} files compile", files.len());
        return std::fs::remove_dir_all(&scratch).map_err(|e| e.to_string());
    }
    let mut expected_fast: Vec<String> = Vec::new();
    let mut expected_spliced: Vec<String> = Vec::new();
    for file in &files {
        let file = file.clone();
        let rel = file
            .strip_prefix(&root)
            .map_err(|_| format!("{} is not under --root {}", file.display(), root.display()))?
            .to_path_buf();
        let original =
            std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
        let marks = if versions_mode {
            marks(&original)
        } else {
            Vec::new()
        };
        // The environments of the server under test and of the fresh ones.
        let (mut env, mut fresh_env) = (env.clone(), env.clone());
        let texts = if versions_mode {
            let (module, versions) = split_module(&original)?;
            if let Some(m) = module {
                let dir = scratch.join("modules").join(m.0);
                compile_module(&bin, &dir.join("tested"), m, &mut env)?;
                compile_module(&reference, &dir.join("fresh"), m, &mut fresh_env)?;
            }
            split_versions(versions)
        } else {
            session(&original, &rel, seed, edits, same_proof, &kinds)
        };
        let dest = scratch.join(&rel);
        std::fs::create_dir_all(dest.parent().unwrap()).map_err(|e| e.to_string())?;
        std::fs::write(&dest, &original).map_err(|e| e.to_string())?;
        let uri = format!("file://{}", dest.display());
        eprintln!("lsp-replay: {} ({} versions)", rel.display(), texts.len());
        // The server's own account of its fast reports (spec 031 FR99).
        let log = scratch.join(format!("server-{}.log", versions.len()));
        // Added to the areas an `--env SLEAN_LOG=…` names, not in their place.
        let mut session_env: Vec<(String, String)> = env
            .iter()
            .filter(|(k, _)| k != "SLEAN_LOG")
            .cloned()
            .collect();
        let logs: Vec<&str> = env
            .iter()
            .filter(|(k, _)| k == "SLEAN_LOG")
            .map(|(_, v)| v.as_str())
            .chain(["server-fast", "incr"])
            .collect();
        session_env.push(("SLEAN_LOG".to_string(), logs.join(",")));
        let mut lsp = Lsp::start(&bin, &server_args, &scratch, &session_env, Some(&log))?;
        lsp.initialize_as(&scratch, timeout, messages)?;
        let mut session_versions = Vec::new();
        // How long after a version the next one is sent, where nobody waits for the version.
        let overlap = |k: usize| {
            let overlaps = rapid.filter(|_| rapid_should_overlap(k, texts.len()));
            overlaps.or(marks.get(k + 1).and_then(|next| next.after))
        };
        for (k, (kind, desc, text)) in texts.iter().enumerate() {
            let version = k as u64 + 1;
            let sent = Instant::now();
            lsp.send_version(&uri, version, text)?;
            let behind = marks.get(k + 1).and_then(|next| next.behind);
            if let Some(gap) = overlap(k).or(behind) {
                let left = match behind {
                    Some(_) => lsp.until_nothing_is_left(&uri, version, timeout),
                    None => Ok(()),
                };
                left.and_then(|()| lsp.drain_for(gap))
                    .map_err(|e| format!("{} version {k} ({desc}): {e}", rel.display()))?;
                continue;
            }
            // (spec 043 FR12: who asks at once gets this version's answers)
            let uses = match hovers {
                true => uses_of(&uri, &hover_positions(text)),
                false => Vec::new(),
            };
            let (took, diagnostics, used) = lsp
                .processed_and((&uri, version), uses, sent, timeout)
                .map_err(|e| format!("{} version {k} ({desc}): {e}", rel.display()))?;
            let asked = Instant::now();
            let hovered = if hovers {
                lsp.hovers(&uri, &hover_positions(text), timeout)?
            } else {
                Vec::new()
            };
            let hovers_ms = hovers.then(|| asked.elapsed().as_secs_f64() * 1000.0);
            let shown = match messages {
                true => lsp.shown((&uri, version, text), names, timeout)?,
                false => Shown::new(),
            };
            if let Some(pause) = pause {
                lsp.drain_for(pause)
                    .map_err(|e| format!("{} version {k} ({desc}): {e}", rel.display()))?;
            }
            session_versions.push((
                k,
                *kind,
                desc.clone(),
                took,
                diagnostics,
                (places_in(&uri, used), hovered, hovers_ms),
                shown,
            ));
        }
        let (rss, peak, anon) = lsp.worker_memory();
        let tree = lsp.tree_memory();
        println!(
            "lsp-replay: {}: worker memory at the end {} MiB ({} MiB anonymous), peak {} MiB; \
             the server's processes {} MiB anonymous (proportional)",
            rel.display(),
            rss / 1024,
            anon / 1024,
            peak / 1024,
            tree.iter().map(|t| t.0).sum::<u64>() / 1024
        );
        for (pss_anon, private, rss, args, pid) in &tree {
            println!(
                "lsp-replay:   {} MiB anonymous (proportional), {} MiB private, {} MiB resident: \
                 {args}",
                pss_anon / 1024,
                private / 1024,
                rss / 1024
            );
            if maps {
                for (group, kib) in map_groups(*pid) {
                    println!("lsp-replay:     {} MiB anonymous: {group}", kib / 1024);
                }
            }
        }
        lsp.stop();
        let mut fast_versions: BTreeMap<u64, String> = BTreeMap::new();
        let mut splice_versions: BTreeMap<u64, String> = BTreeMap::new();
        let text = std::fs::read_to_string(&log).unwrap_or_default();
        for line in text.lines() {
            if let Some(rest) = line.strip_prefix("slean server fast: version ") {
                let what = rest.split_once(": ").map_or(rest, |(_, w)| w);
                if let Some((v, _)) = rest.split_once(": ")
                    && let Ok(v) = v.parse::<u64>()
                {
                    fast_versions.entry(v).or_insert_with(|| what.to_string());
                }
                if what.starts_with("fast report") {
                    fast_reports += 1;
                } else if let Some(why) = what.strip_prefix("declined: ") {
                    *declined.entry(why.to_string()).or_default() += 1;
                }
            } else if line.contains("the fast path is off") {
                contradicted.push(format!("{}: {line}", rel.display()));
            } else if let Some(rest) = line.strip_prefix("slean incr: ") {
                // `version N: ` names the document version a decision is for (spec 043 FR12).
                let (version, what) = match rest
                    .strip_prefix("version ")
                    .and_then(|r| r.split_once(": "))
                    .and_then(|(v, w)| Some((v.parse::<u64>().ok()?, w)))
                {
                    Some((v, w)) => (Some(v), w),
                    None => (None, rest),
                };
                let decided = if what.starts_with("spliced ") {
                    splices += 1;
                    true
                } else if let Some(why) = what.strip_prefix("declined: ") {
                    *splice_declined.entry(why.to_string()).or_default() += 1;
                    true
                } else {
                    false
                };
                if decided && let Some(v) = version {
                    splice_versions.entry(v).or_insert_with(|| what.to_string());
                }
            }
        }
        // The reference's server given the same edits, for a file whose commands change what their
        // process keeps: a fresh one's answers are those of a process that kept nothing yet.
        let same_edits = original.contains("\n-- lsp-edits: after the same edits\n");
        let mut edited: Option<Lsp> = None;
        let mut given = 0;
        for (k, kind, desc, took, diagnostics, asked, shown) in session_versions {
            let (used, hovered, hovers_ms) = asked;
            let decision = fast_versions.get(&(k as u64 + 1)).cloned();
            if rapid.is_none()
                && let Some(count) = marks.get(k).and_then(|m| m.spliced)
            {
                let expected = count.map_or("spliced ".to_string(), |n| format!("spliced {n} "));
                let spliced = splice_versions.get(&(k as u64 + 1));
                if !spliced.is_some_and(|w| w.starts_with(&expected)) {
                    expected_spliced.push(format!(
                        "{} version {}, {expected}: {}",
                        rel.display(),
                        k + 1,
                        spliced.map_or("no decision", |w| w.as_str())
                    ));
                }
            }
            if rapid.is_none()
                && kind == "marked fast"
                && !decision
                    .as_deref()
                    .is_some_and(|w| w.starts_with("fast report"))
            {
                expected_fast.push(format!(
                    "{} version {}: {}",
                    rel.display(),
                    k + 1,
                    decision.as_deref().unwrap_or("no decision")
                ));
            }
            let mismatch = if compare && (!same_edits || reference != bin) {
                // A fresh server opening the same text, or the one given the versions before it.
                let mut fresh = match edited.take() {
                    Some(server) => server,
                    None => {
                        let mut server =
                            Lsp::start(&reference, &server_args, &scratch, &fresh_env, None)?;
                        server.initialize_as(&scratch, timeout, messages)?;
                        server
                    }
                };
                let version = if same_edits { k as u64 + 1 } else { 1 };
                if same_edits {
                    // (those that nobody waited for too)
                    for j in std::mem::replace(&mut given, k + 1)..k {
                        fresh.send_version(&uri, j as u64 + 1, &texts[j].2)?;
                        fresh.drain_for(overlap(j).unwrap_or_default())?;
                    }
                }
                fresh.send_version(&uri, version, &texts[k].2)?;
                let (_, cold) = fresh.processed(&uri, version, Instant::now(), timeout)?;
                let positions = hover_positions(&texts[k].2);
                let (cold_uses, cold_hovers) = if hovers {
                    // (Lean's server answers from the version before, or not at all, until its references are there.)
                    let there = json!({"uri": uri, "version": version});
                    fresh.answers(vec![("$/lean/waitForILeans", there)], timeout)?;
                    let uses = fresh.answers(uses_of(&uri, &positions), timeout)?;
                    let hovers = fresh.hovers(&uri, &positions, timeout)?;
                    (places_in(&uri, uses), hovers)
                } else {
                    (Vec::new(), Vec::new())
                };
                let cold_shown = match messages {
                    true => fresh.shown((&uri, version, &texts[k].2), names, timeout)?,
                    false => Shown::new(),
                };
                if same_edits {
                    edited = Some(fresh);
                } else {
                    fresh.stop();
                }
                let hover_diff = hovered
                    .iter()
                    .zip(&cold_hovers)
                    .enumerate()
                    .find(|(_, (a, b))| !same_answer(a, b))
                    .map(|(k, (a, b))| {
                        let (l, c) = positions[k / ASKED.len()];
                        let what = ASKED[k % ASKED.len()].0;
                        format!("the {what} at {}:{} is {a}, fresh {b}", l + 1, c)
                    });
                let of_uses = used.iter().zip(&cold_uses).enumerate();
                let other_uses =
                    of_uses
                        .into_iter()
                        .find(|(_, (a, b))| a != b)
                        .map(|(k, (a, b))| {
                            let (l, c) = positions[k];
                            format!("the uses of the name at {}:{c} are {a}, fresh {b}", l + 1)
                        });
                if sorted(&cold) != sorted(&diagnostics) {
                    Some(format!(
                        "{} diagnostics after the edits, {} fresh{}",
                        diagnostics.as_array().map_or(0, Vec::len),
                        cold.as_array().map_or(0, Vec::len),
                        on_one_side(&sorted(&diagnostics), &sorted(&cold))
                    ))
                } else {
                    let other = other_uses.or(hover_diff);
                    other.or_else(|| shown_otherwise(&shown, &cold_shown))
                }
            } else {
                None
            };
            versions.push(Version {
                file: rel.display().to_string(),
                version: k,
                kind,
                edit: desc,
                ms: took.as_secs_f64() * 1000.0,
                diagnostics: diagnostics.as_array().map_or(0, Vec::len),
                mismatch,
                fast: decision,
                hovers_ms,
            });
        }
        if let Some(server) = edited {
            server.stop();
        }
    }
    if let Some(out) = args.value("out") {
        let mut s = String::new();
        for v in &versions {
            s.push_str(&serde_json::to_string(v).map_err(|e| e.to_string())?);
            s.push('\n');
        }
        std::fs::write(out, s).map_err(|e| format!("{out}: {e}"))?;
    }
    let mismatches: Vec<&Version> = versions.iter().filter(|v| v.mismatch.is_some()).collect();
    for v in &mismatches {
        println!(
            "MISMATCH: {} version {} ({}): {}",
            v.file,
            v.version,
            v.edit,
            v.mismatch.as_deref().unwrap_or("")
        );
    }
    let mut by_kind: BTreeMap<&str, Vec<&Version>> = BTreeMap::new();
    for v in &versions {
        by_kind.entry(v.kind).or_default().push(v);
    }
    println!(
        "| edit | versions | processed ms (median) | worst twentieth ms | max ms | hovers answered ms (median) |"
    );
    println!("|---|---|---|---|---|---|");
    for (kind, vs) in &by_kind {
        let ms: Vec<f64> = vs.iter().map(|v| v.ms).collect();
        let max = ms.iter().cloned().fold(0.0f64, f64::max);
        let worst = worst_twentieth(ms.clone());
        let hov: Vec<f64> = vs.iter().filter_map(|v| v.hovers_ms).collect();
        let hov = if hov.is_empty() {
            "-".to_string()
        } else {
            fmt_ms(median(hov))
        };
        println!(
            "| {kind} | {} | {} | {worst:.0} | {max:.0} | {hov} |",
            vs.len(),
            fmt_ms(median(ms))
        );
    }
    let mut reasons: Vec<(&String, &usize)> = declined.iter().collect();
    reasons.sort_by(|a, b| b.1.cmp(a.1));
    println!(
        "lsp-replay: the server sent {fast_reports} fast reports and declined {} edits{}",
        declined.values().sum::<usize>(),
        reasons
            .iter()
            .take(5)
            .map(|(r, n)| format!("; {n}× {r}"))
            .collect::<String>()
    );
    let mut reasons: Vec<(&String, &usize)> = splice_declined.iter().collect();
    reasons.sort_by(|a, b| b.1.cmp(a.1));
    println!(
        "lsp-replay: the server spliced {splices} edits' later commands and declined {}{}",
        splice_declined.values().sum::<usize>(),
        reasons
            .iter()
            .take(5)
            .map(|(r, n)| format!("; {n}× {r}"))
            .collect::<String>()
    );
    for c in &contradicted {
        println!("CONTRADICTED: {c}");
    }
    for e in &expected_fast {
        println!("EXPECTED FAST (marked answered fast): {e}");
    }
    for e in &expected_spliced {
        println!("EXPECTED SPLICED (marked spliced): {e}");
    }
    println!(
        "lsp-replay: {} files, {} versions, {} mismatches",
        files.len(),
        versions.len(),
        mismatches.len()
    );
    if !mismatches.is_empty() {
        Err("lsp-replay: after edits the server says other things than a fresh one".into())
    } else if !contradicted.is_empty() {
        Err("lsp-replay: a full run contradicted a fast report".into())
    } else if !expected_spliced.is_empty() {
        Err("lsp-replay: a version marked spliced was not".into())
    } else {
        Ok(())
    }
}

/// The time that a twentieth of the versions take or more: the longest of all where there are fewer than twenty.
fn worst_twentieth(mut ms: Vec<f64>) -> f64 {
    ms.sort_by(f64::total_cmp);
    ms.get(ms.len() * 19 / 20).copied().unwrap_or(0.0)
}

/// Under `--rapid`:
/// - On scenarios with `>= 4` versions, `k == 0` (`didOpen`) and `k == 1` (the first `didChange`,
///   which turns on command recording and populates `FAST.kept`) are awaited so `ARMED` and the
///   fast report are live before the rapid burst; all intermediate edits `2..total-1` overlap
///   without waiting for "processed", and the final version `total - 1` is awaited and compared
///   against a fresh server.
/// - On 3-version scenarios, `k == 1` overlaps with `k == 2` so rapid cancellations still run.
fn rapid_should_overlap(k: usize, total: usize) -> bool {
    if total >= 4 {
        k >= 2 && k + 1 < total
    } else {
        k > 0 && k + 1 < total
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 043 FR24: which numbers a goal's ids have is nothing that an editor shows, but which of them are the same is; and a number in its text is.
    #[test]
    fn a_goal_s_ids_count_by_their_first_use() {
        let goal = |[goal, a, b]: [u32; 3], says: &str| {
            let hyp =
                |n: u32| json!({"fvarIds": [format!("_uniq.{n}")], "names": ["a"], "type": says});
            let one = json!({"mvarId": format!("_uniq.{goal}.2"), "hyps": [hyp(a), hyp(b)]});
            with_ids_by_first_use(&json!({"goals": [one]}))
        };
        assert_eq!(goal([7, 3, 4], "?m.5"), goal([90, 11, 12], "?m.5"));
        assert_ne!(goal([7, 3, 4], "?m.5"), goal([7, 3, 3], "?m.5"));
        assert_ne!(goal([7, 3, 4], "?m.5"), goal([7, 3, 4], "?m.6"));
    }

    /// spec 031 FR98: `--maps` shows a process's anonymous memory by kind of mapping, the
    /// largest first, each group at least 1 MiB, adding up to no more than the process's
    /// anonymous resident memory (positive control: a fresh 64 MiB block shows up). The process is
    /// this test alone, run again to hold the block: no other test moves its memory between the reads. (Linux says it in `/proc`.)
    #[cfg(target_os = "linux")]
    #[test]
    fn a_process_s_anonymous_memory_is_grouped_by_kind_of_mapping() {
        use std::io::{BufRead, BufReader, Read};
        use std::process::{Command, Stdio};
        const HOLDER: &str = "XTASK_TEST_HOLDS_A_BLOCK";
        if std::env::var_os(HOLDER).is_some() {
            let block = vec![1u8; 64 << 20];
            println!("\nholding");
            let _ = std::io::stdin().read_to_string(&mut String::new());
            assert_eq!(block.iter().map(|&b| b as usize).sum::<usize>(), 64 << 20);
            return;
        }
        let own = "lsp_replay::tests::a_process_s_anonymous_memory_is_grouped_by_kind_of_mapping";
        let mut holder = Command::new(std::env::current_exe().unwrap())
            .args(["--exact", own, "--nocapture"])
            .env(HOLDER, "1")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut said = BufReader::new(holder.stdout.take().unwrap()).lines();
        assert!(said.any(|l| l.is_ok_and(|l| l == "holding")));
        let groups = super::map_groups(holder.id());
        let status = std::fs::read_to_string(format!("/proc/{}/status", holder.id())).unwrap();
        drop(holder.stdin.take());
        assert_eq!(
            said.map_while(Result::ok)
                .filter(|l| l.contains("1 passed"))
                .count(),
            1
        );
        assert!(holder.wait().unwrap().success());
        let total: u64 = groups.iter().map(|g| g.1).sum();
        let anon: u64 = status
            .lines()
            .find_map(|l| l.strip_prefix("RssAnon:"))
            .and_then(|v| v.split_whitespace().next())
            .and_then(|v| v.parse().ok())
            .unwrap();
        assert!(total >= 64 << 10, "{groups:?}");
        assert!(
            total <= anon + (1 << 10),
            "{total} KiB over {anon} KiB: {groups:?}"
        );
        assert!(groups.windows(2).all(|w| w[0].1 >= w[1].1), "{groups:?}");
        assert!(groups.iter().all(|g| g.1 >= 1024), "{groups:?}");
    }

    /// spec 031 FR99: scenario files (tests/lsp-edits) split into their versions, the marked ones apart.
    #[test]
    fn lsp_replay_splits_scenario_versions() {
        let v = split_versions(
            "a\n-- lsp-edits: next version\nb\n-- lsp-edits: next version, answered fast\nc\n",
        );
        let kinds: Vec<&str> = v.iter().map(|x| x.0).collect();
        let texts: Vec<&str> = v.iter().map(|x| x.2.as_str()).collect();
        assert_eq!(kinds, ["original", "version", "marked fast"]);
        assert_eq!(texts, ["a\n", "b\n", "c\n"]);
        let next = "-- lsp-edits: next version";
        let said = marks(&format!(
            "a\n{next}\nb\n{next}, after 50 ms, spliced 7\nc\n{next}, spliced\nd\n{next}, 5 ms behind it\n"
        ));
        assert_eq!(said[..2], [Marks::default(), Marks::default()]);
        assert_eq!(
            (said[2].spliced, said[2].after),
            (Some(Some(7)), Some(Duration::from_millis(50)))
        );
        assert_eq!((said[3].spliced, said[3].after), (Some(None), None));
        let behind = Some(Duration::from_millis(5));
        assert_eq!((said[4].after, said[4].behind), (None, behind));
        assert_eq!(split_module("a\n"), Ok((None, "a\n")));
        assert_eq!(
            split_module("-- lsp-edits: module M\nm\n-- lsp-edits: first version\na\n"),
            Ok((Some(("M", "m\n")), "a\n"))
        );
        assert!(split_module("-- lsp-edits: module M\nm\n").is_err());
        // What the file says of itself may stand above it (`-- min-lean: …`, as in the other corpora).
        for above in ["-- min-lean: 4.36.0 (why)\n", "\n", "-- a\n\n-- b\n"] {
            let text =
                format!("{above}-- lsp-edits: module M\nm\n-- lsp-edits: first version\na\n");
            assert_eq!(split_module(&text), Ok((Some(("M", "m\n")), "a\n")));
        }
        assert_eq!(split_module("-- b\na\n"), Ok((None, "-- b\na\n")));
        // A module that isn't there is an error, wherever its line is: nobody would compile it.
        for text in [
            "import Lean\n-- lsp-edits: module M\nm\n-- lsp-edits: first version\na\n",
            "import Lean\nm\n-- lsp-edits: first version\na\n",
            "-- lsp-edits: first version\na\n",
            "-- lsp-edits: module M\nm\n-- lsp-edits: module N\nn\n-- lsp-edits: first version\na\n",
            "-- lsp-edits: module M\nm\n-- lsp-edits: first version\na\n-- lsp-edits: module N\nn\n",
        ] {
            assert!(split_module(text).is_err(), "{text}");
        }
    }

    /// spec 040 FR106: `--modules` compiles the module of each file that has one, and names every file whose module fails: one failure hides no other.
    #[cfg(unix)]
    #[test]
    fn every_file_s_module_is_compiled() {
        let dir = std::env::temp_dir().join(format!("slean-lsp-modules-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let file = |name: &str, text: &str| {
            let f = dir.join(name);
            std::fs::write(&f, text).unwrap();
            f
        };
        let with = "-- lsp-edits: module M\nm\n-- lsp-edits: first version\nimport M\n";
        let files = [
            file("one.lean", with),
            file("none.lean", "a\n"),
            file("two.lean", with),
        ];
        let by = |lean: &str| compile_modules(Path::new(lean), &dir.join("out"), &files, &[]);
        assert_eq!(by("true"), Ok(2));
        assert_eq!(
            std::fs::read_to_string(dir.join("out/two/M.lean")).unwrap(),
            "m\n"
        );
        let wrong = by("false").unwrap_err();
        assert!(wrong.contains("2 of 3 files") && wrong.contains("one.lean"));
        assert!(wrong.contains("two.lean") && !wrong.contains("none.lean"));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 035 FR5: a file's address as an editor writes it, on each system.
    #[test]
    fn a_file_has_the_address_that_an_editor_gives_it() {
        assert_eq!(uri_of("/tmp/w/A.lean", false), "file:///tmp/w/A.lean");
        let named = "file:///tmp/my%20package%20%C3%A9/A.lean";
        assert_eq!(uri_of("/tmp/my package é/A.lean", false), named);
        let named = "file:///c%3A/my%20package%20%C3%A9/A.lean";
        assert_eq!(uri_of(r"C:\my package é\A.lean", true), named);
        assert_eq!(uri_of(r"\\?\C:\my package é\A.lean", true), named);
    }

    /// spec 031 FR98: a version's diagnostics are the last ones, also where the file was reported as processed before
    /// them, and none of the version before or of another file.
    #[test]
    fn a_version_is_waited_for_to_its_last_diagnostics() {
        let says = |version: u64, said: &[&str]| {
            json!({"method": "textDocument/publishDiagnostics",
                   "params": {"uri": "a", "version": version, "diagnostics": said}})
        };
        let progress = |version: u64, left: Value| {
            json!({"method": "$/lean/fileProgress",
                   "params": {"textDocument": {"uri": "a", "version": version}, "processing": left}})
        };
        let mut other = says(2, &["another file's"]);
        other["params"]["uri"] = json!("b");
        let said = [
            says(1, &["the version before's"]),
            progress(1, json!([])),
            progress(2, json!([{"kind": 1}])),
            says(2, &[]),
            progress(2, json!([])),
            other,
            says(2, &["the proof's body is wrong"]),
            json!({"id": 7, "result": {}}),
            says(2, &["never read"]),
        ];
        let read = |said: &[Value]| {
            let mut said = said.iter().cloned();
            let next = || said.next().ok_or("nothing more".to_string());
            reported(next, ("a", 2, 7), Instant::now()).map(|(_, diagnostics)| diagnostics)
        };
        assert_eq!(read(&said), Ok(json!(["the proof's body is wrong"])));
        // (the answer alone isn't enough: a worker answers for a version that has no commands yet)
        assert_eq!(read(&said[5..]), Err("nothing more".to_string()));
        let fails = json!({"id": 7, "error": "the worker is gone"});
        let fatal = progress(2, json!([{"kind": FATAL}]));
        assert!(read(&[fails.clone()]).is_err_and(|e| e.contains("is gone")));
        assert!(read(&[fatal.clone()]).is_err_and(|e| e.contains("crashed")));
        // a header that fails, as stock Lean's server reports it (an import that `lake setup-file` can't build)
        let done = [
            says(2, &["`lake setup-file` failed"]),
            progress(2, json!([])),
            fatal,
        ];
        let answer = json!({"id": 7, "result": {}});
        let header = [&done[..], &[answer]].concat();
        assert_eq!(read(&header), Ok(json!(["`lake setup-file` failed"])));
        assert!(read(&[&done[..], &[fails]].concat()).is_err_and(|e| e.contains("is gone")));
    }

    /// spec 031 FR98, spec 043 FR12: a definition is the same place whether the server had read its module's
    /// `.ilean` already or not; another range of the declaration, another place and none are not.
    #[test]
    fn lsp_replay_definitions_compare_but_for_what_the_server_has_read() {
        let link = |line: u64, range: u64, name: u64| {
            let r = |c: u64| json!({"start": {"line": line, "character": 0}, "end": {"line": line, "character": c}});
            json!([{"targetUri": "a", "targetRange": r(range), "targetSelectionRange": r(name)}])
        };
        assert!(same_answer(&link(1, 40, 4), &link(1, 4, 4)));
        assert!(same_answer(&link(1, 4, 4), &link(1, 40, 4)));
        assert!(
            !same_answer(&link(1, 40, 4), &link(1, 50, 4)),
            "two declarations"
        );
        assert!(!same_answer(&link(1, 4, 4), &link(2, 4, 4)), "two places");
        assert!(!same_answer(&link(1, 4, 4), &json!([])), "none");
        assert!(
            !same_answer(&json!({"contents": "x"}), &json!({"contents": "y"})),
            "a hover"
        );
    }

    /// spec 031 FR98: diagnostics compare in any order.
    /// spec 043 FR24: the parts that an answer only names are found wherever they stand in it, and an answer goes where the
    /// part stood.
    #[test]
    fn what_an_answer_only_names_is_found_in_it() {
        let mut v = json!([{"tag": [{"trace": {"children": {"lazy": {"__rpcref": "3"}}}}, {"text": ""}]},
            {"info": {"__rpcref": "7"}, "subexprPos": "/"}]);
        let mut kept = Vec::new();
        kept_parts(&v, &mut Vec::new(), &mut kept);
        let key = |k: &str| Step::Key(k.into());
        let to_the_lazy = vec![
            Step::Item(0),
            key("tag"),
            Step::Item(0),
            key("trace"),
            key("children"),
            key("lazy"),
        ];
        let to_the_info = vec![Step::Item(1), key("info")];
        assert_eq!(
            kept,
            [
                (to_the_lazy.clone(), json!({"__rpcref": "3"})),
                (to_the_info, json!({"__rpcref": "7"}))
            ]
        );
        *place(&mut v, &to_the_lazy) = json!(["opened"]);
        assert_eq!(v[0]["tag"][0]["trace"]["children"]["lazy"][0], "opened");
    }

    /// spec 031 FR98: what one server shows otherwise than another is named with the way there, and where the toolchains lie
    /// is no difference.
    #[test]
    fn each_place_that_differs_is_named() {
        let message = |line: u64, at: &str| {
            let text =
                json!([{"range": {"start": {"line": line}}, "uri": format!("{at}/src/A.lean")}]);
            let mut text = json!({"message": text});
            in_any_toolchain(&mut text, at);
            vec![(MESSAGE.to_string(), text)]
        };
        let one = message(3, "file:///one/toolchain");
        assert_eq!(shown_otherwise(&one, &message(3, "file:///another")), None);
        assert_eq!(
            shown_otherwise(&one, &message(4, "file:///one/toolchain")).as_deref(),
            Some("a message.message[0].range.start.line is 3, fresh 4")
        );
        assert_eq!(
            shown_otherwise(&one, &Vec::new()).as_deref(),
            Some("1 messages, 0 fresh")
        );
    }

    #[test]
    fn lsp_replay_diagnostics_compare_in_any_order() {
        let a = json!([{"message": "x"}, {"message": "y"}]);
        let b = json!([{"message": "y"}, {"message": "x"}]);
        assert_eq!(sorted(&a), sorted(&b));
        assert_ne!(sorted(&a), sorted(&json!([{"message": "x"}])));
        assert!(sorted(&Value::Null).is_empty());
    }

    /// spec 031 FR98: the time that a twentieth of the versions take or more, worked out by hand: the 39th and 40th of 40
    /// are a twentieth, one of 20 is, and of fewer it's the longest.
    #[test]
    fn the_worst_twentieth_of_the_versions() {
        let upto = |n: u32| (1..=n).rev().map(f64::from).collect::<Vec<_>>();
        assert_eq!(worst_twentieth(upto(40)), 39.0);
        assert_eq!(worst_twentieth(upto(20)), 20.0);
        assert_eq!(worst_twentieth(upto(3)), 3.0);
        assert_eq!(worst_twentieth(Vec::new()), 0.0);
    }

    /// spec 031 FR98, FR99, spec 043 FR12: `--rapid` warms up recording (`k <= 1` when `total >= 4`)
    /// so `FAST.kept` and `ARMED` are live before overlapping all intermediate edits, and always
    /// awaits the final version.
    #[test]
    fn lsp_replay_rapid_overlaps_only_intermediate_versions() {
        assert!(!rapid_should_overlap(0, 1));
        assert!(!rapid_should_overlap(0, 2));
        assert!(!rapid_should_overlap(1, 2));
        assert_eq!(
            (0..3)
                .map(|k| rapid_should_overlap(k, 3))
                .collect::<Vec<_>>(),
            [false, true, false]
        );
        assert_eq!(
            (0..6)
                .map(|k| rapid_should_overlap(k, 6))
                .collect::<Vec<_>>(),
            [false, false, true, true, true, false]
        );
    }
}

/// A child process: its resident, peak resident and anonymous resident memory in KiB, and whether
/// it may map transparent huge pages (`THP_enabled` of /proc's status; true where there is none).
pub(crate) struct Worker {
    pub rss_kib: u64,
    pub peak_kib: u64,
    pub anon_kib: u64,
    pub thp: bool,
}

/// The processes below the process `pid` (the language server), with their memory: its children,
/// the file workers.
/// On Linux from /proc (`VmRSS`, `VmHWM`, `RssAnon`; `/proc/PID/task/TID/children` needs a
/// kernel option). Elsewhere (macOS, which has no /proc) from `ps -A -o pid=,ppid=,rss=`, whose
/// resident size is the current one: the peak there is the resident size when asked.
pub(crate) fn children_of(pid: u32) -> Vec<Worker> {
    if cfg!(target_os = "linux") {
        return workers_below(proc_table(), pid);
    }
    let Ok(o) = std::process::Command::new("ps")
        .args(["-A", "-o", "pid=,ppid=,rss="])
        .output()
    else {
        return Vec::new();
    };
    ps_children(&String::from_utf8_lossy(&o.stdout), pid)
}

/// A process as /proc shows it: its id, its parent's, and its memory.
struct Proc {
    pid: u32,
    ppid: u32,
    mem: Worker,
}

/// Every process of /proc.
/// The anonymous memory of process `pid` by kind of mapping (`/proc/PID/smaps`), largest first, in
/// KiB: the C library's heap (`[heap]`), the anonymous mappings grouped by their size (the
/// allocators' segments and arenas), private pages of mapped files, and stacks.
fn map_groups(pid: u32) -> Vec<(String, u64)> {
    let smaps = std::fs::read_to_string(format!("/proc/{pid}/smaps")).unwrap_or_default();
    let mut groups: BTreeMap<String, u64> = BTreeMap::new();
    let mut current = String::new();
    for line in smaps.lines() {
        let mut fields = line.split_whitespace();
        let Some(first) = fields.next() else {
            continue;
        };
        if let Some((lo, hi)) = first.split_once('-')
            && let (Ok(lo), Ok(hi)) = (u64::from_str_radix(lo, 16), u64::from_str_radix(hi, 16))
        {
            let path = fields.nth(4).unwrap_or("");
            let mib = (hi - lo) >> 20;
            current = match path {
                "" => format!(
                    "anonymous mappings of {} MiB",
                    mib.max(1).next_power_of_two()
                ),
                "[heap]" => "the C library's heap ([heap])".to_string(),
                p if p.starts_with("[stack") => "stacks".to_string(),
                p if p.starts_with('[') => p.to_string(),
                _ => "mapped files' private pages".to_string(),
            };
            continue;
        }
        if first == "Anonymous:"
            && let Some(kib) = fields.next().and_then(|v| v.parse::<u64>().ok())
        {
            *groups.entry(current.clone()).or_default() += kib;
        }
    }
    let mut v: Vec<(String, u64)> = groups.into_iter().filter(|(_, k)| *k >= 1024).collect();
    v.sort_by(|a, b| b.1.cmp(&a.1));
    v
}

fn proc_table() -> Vec<Proc> {
    let mut out = Vec::new();
    for e in std::fs::read_dir("/proc").into_iter().flatten().flatten() {
        let Ok(pid) = e.file_name().to_string_lossy().parse::<u32>() else {
            continue;
        };
        let status = std::fs::read_to_string(e.path().join("status")).unwrap_or_default();
        let field = |name: &str| -> u64 {
            status
                .lines()
                .find_map(|l| l.strip_prefix(name))
                .and_then(|v| v.split_whitespace().next())
                .and_then(|v| v.parse().ok())
                .unwrap_or(0)
        };
        out.push(Proc {
            pid,
            ppid: field("PPid:") as u32,
            mem: Worker {
                rss_kib: field("VmRSS:"),
                peak_kib: field("VmHWM:"),
                anon_kib: field("RssAnon:"),
                thp: !status.lines().any(|l| {
                    l.strip_prefix("THP_enabled:")
                        .is_some_and(|v| v.trim() == "0")
                }),
            },
        });
    }
    out
}

/// The processes below `pid` in `procs`: its children, not theirs.
fn workers_below(procs: Vec<Proc>, pid: u32) -> Vec<Worker> {
    procs
        .into_iter()
        .filter(|p| p.ppid == pid)
        .map(|p| p.mem)
        .collect()
}

/// [`children_of`] from `ps -o pid=,ppid=,rss=` lines.
fn ps_children(ps: &str, pid: u32) -> Vec<Worker> {
    ps.lines()
        .filter_map(|l| {
            let mut w = l.split_whitespace().map(|v| v.parse::<u64>().ok());
            let (_child, ppid, rss) = (w.next()??, w.next()??, w.next()??);
            (ppid == u64::from(pid)).then_some(Worker {
                rss_kib: rss,
                peak_kib: rss,
                anon_kib: 0,
                thp: true,
            })
        })
        .collect()
}

#[cfg(test)]
mod children_tests {
    use super::*;

    /// spec 004 FR29: the language server's children, its file workers, are measured; the workers'
    /// own children and another server's are not.
    #[test]
    fn the_file_workers_are_the_server_s_children() {
        let p = |pid, ppid, rss_kib| Proc {
            pid,
            ppid,
            mem: Worker {
                rss_kib,
                peak_kib: rss_kib,
                anon_kib: rss_kib / 2,
                thp: false,
            },
        };
        // The server 10: its workers 11 and 12, and a worker's child 14; 20 is another server.
        let procs = vec![
            p(10, 1, 100),
            p(11, 10, 20),
            p(12, 10, 1500),
            p(14, 11, 7),
            p(20, 1, 300),
        ];
        let w = workers_below(procs, 10);
        assert_eq!(w.iter().map(|w| w.rss_kib).collect::<Vec<_>>(), [20, 1500]);
        assert_eq!(w.iter().map(|w| w.anon_kib).sum::<u64>(), 760);
    }

    /// spec 004 FR29: the file workers are found and measured without /proc (macOS): from `ps`,
    /// the children of the server's pid, their resident size in KiB.
    #[test]
    fn workers_are_found_from_ps_where_there_is_no_proc() {
        let ps = "    1     0  1200\n  4242     1 80000\n  4243  4242 512000\n  4244  4242 1024\n";
        let c = ps_children(ps, 4242);
        assert_eq!(c.len(), 2);
        assert_eq!(c.iter().map(|c| c.rss_kib).sum::<u64>(), 513024);
        assert!(c.iter().all(|c| c.peak_kib == c.rss_kib));
        assert!(ps_children(ps, 9).is_empty());
        // This process's own children, on this platform: one `sleep`, found and then gone.
        let mut sleep = std::process::Command::new("sleep")
            .arg("5")
            .spawn()
            .unwrap();
        let found = children_of(std::process::id()).len();
        let _ = sleep.kill();
        let _ = sleep.wait();
        assert!(found >= 1, "{found}");
    }
}

pub const OPEN_USAGE: &str = "  lsp-open --slean BIN --file FILE [--lean-path PATH] [--env K=V]... [--runs N] [--timeout SECS]
      spec 017 FR48: how long the language server takes to process FILE once opened (didOpen to
      the file progress report's end), by turns by the server without the proof-term cache
      (SLEAN_PROOF_CACHE=0) and with it, N runs each (default 3); the
      diagnostics of the two must be equal. FILE's directory is the server's root; --env sets
      the servers' environment (SLEAN_PROOF_CACHE=DIR, for one).
";

/// `cargo xtask lsp-open` ([`OPEN_USAGE`]).
pub fn open_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let with_values = ["slean", "file", "lean-path", "env", "runs", "timeout"];
    let args = Args::parse(args, &with_values)?;
    args.check(&with_values)
        .map_err(|e| format!("{e}\n{OPEN_USAGE}"))?;
    let bin = PathBuf::from(args.value("slean").ok_or(OPEN_USAGE)?);
    let file = PathBuf::from(args.value("file").ok_or(OPEN_USAGE)?);
    let file = file
        .canonicalize()
        .map_err(|e| format!("{}: {e}", file.display()))?;
    let root = file.parent().ok_or("no directory")?.to_path_buf();
    let runs: usize = args
        .value("runs")
        .map_or(Ok(3), |v| v.parse().map_err(|_| format!("--runs: {v}")))?;
    let timeout = Duration::from_secs(args.value("timeout").map_or(Ok(1800), |v| {
        v.parse().map_err(|_| format!("--timeout: {v}"))
    })?);
    let mut env: Vec<(String, String)> = args
        .value("lean-path")
        .map(|lp| vec![("LEAN_PATH".to_string(), lp.to_string())])
        .unwrap_or_default();
    for (k, v) in &args.flags {
        if k == "env"
            && let Some(v) = v
        {
            let (name, value) = v
                .split_once('=')
                .ok_or(format!("--env {v}: not KEY=VALUE"))?;
            env.push((name.to_string(), value.to_string()));
        }
    }
    let text = std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
    let uri = format!("file://{}", file.display());
    let mut plain_env = env.clone();
    if !env.iter().any(|(k, _)| k == "SLEAN_PROOF_CACHE") {
        env.push(("SLEAN_PROOF_CACHE".to_string(), "1".to_string()));
    }
    plain_env.retain(|(k, _)| k != "SLEAN_PROOF_CACHE");
    plain_env.push(("SLEAN_PROOF_CACHE".to_string(), "0".to_string()));
    let mut times: [Vec<f64>; 2] = [Vec::new(), Vec::new()];
    let mut diags: [Option<Value>; 2] = [None, None];
    let sides = [&plain_env, &env];
    for run in 0..runs {
        for i in turns::order(sides.len(), run) {
            let e = sides[i];
            let mut lsp = Lsp::start(&bin, &[], &root, e, None)?;
            lsp.initialize(&root, timeout)?;
            let since = Instant::now();
            lsp.notify(
                "textDocument/didOpen",
                json!({"textDocument": {"uri": uri, "languageId": "lean4", "version": 1, "text": text}}),
            )?;
            let (took, d) = lsp.processed(&uri, 1, since, timeout)?;
            lsp.stop();
            eprintln!(
                "lsp-open: run {} {}: {:.2} s, {} diagnostics",
                run + 1,
                ["uncached", "served"][i],
                took.as_secs_f64(),
                d.as_array().map_or(0, Vec::len)
            );
            times[i].push(took.as_secs_f64());
            match &diags[i] {
                None => diags[i] = Some(d),
                Some(prev) if *prev != d => {
                    return Err(format!(
                        "run {}: the diagnostics changed between runs",
                        run + 1
                    ));
                }
                Some(_) => {}
            }
        }
    }
    if diags[0] != diags[1] {
        return Err(format!(
            "the diagnostics differ: uncached {}, served {}",
            diags[0].as_ref().map_or(Value::Null, Clone::clone),
            diags[1].as_ref().map_or(Value::Null, Clone::clone)
        ));
    }
    let [a, b] = times.map(|t| median(t).unwrap_or(f64::NAN));
    println!(
        "lsp-open: {}: uncached {a:.2} s, served {b:.2} s (median of {runs}; {:.2}x), diagnostics equal",
        file.display(),
        a / b
    );
    Ok(())
}
