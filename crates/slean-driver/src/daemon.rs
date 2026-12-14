//! `slean daemon`: the warm Lean frontend behind slean-build's resident daemon (INCREMENTAL.md 12,
//! spec 030 FR11-FR17; the socket, routing and cache are slean-build's `daemon` module).
//!
//! The process starts as the `lean` executable does (Lean's runtime and modules initialized, the
//! search path from `LEAN_PATH`, initializers enabled, the task manager), then serves checks: each
//! runs `runFrontend`'s steps (slean-elab's `frontend::run_frontend`) with the previous snapshot of
//! the same file as `old?`, as the language server's file worker does on an edit, so Lean's
//! language processor reuses the header (the imported environment) and every command before the
//! first change; a new file with the same imports starts from another file's snapshot cut to its
//! header (`--incr-header-save` then `--incr-load`, in memory). Snapshots keep full command data
//! (`internal.cmdlineSnapshots` off, as with `--incr-save`), which reuse needs.

use crate::daemon_fast;
use lean_containers::TreeMapExt;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::FilePath;
use lean_types::lean::data::options::Options;
use lean_types::lean::language::lean::types::HeaderParsedSnapshot;
use lean_types::prelude::*;
use serde_json::{Value as Json, json};
use slean_build::daemon::cache::{Cache, FileKey, HeaderKey, Start};
use slean_build::daemon::server::{self, CheckRequest, CheckResult, Engine, ServeConfig};
use slean_build::record::{ConstPart, Recording};
use slean_reuse::fast;
use std::collections::{HashMap, HashSet};
use std::path::PathBuf;
use std::sync::OnceLock;
use std::time::{Duration, Instant};

const USAGE: &str = "usage: slean daemon [--socket <path>] [--idle <seconds>] [--detach]
       slean daemon --status | --stop | --socket-path

Serves `slean <file>.lean` checks from a warm process: imported environments and each file's
command snapshots stay in memory, so an edit re-elaborates only from the first changed command.
Clients use it with SLEAN_DAEMON=1 (or `slean --daemon <file>.lean`) and start it on demand; one
daemon serves one slean binary, environment and import set (at most SLEAN_DAEMON_MAX, default 3,
run at once). It exits after SLEAN_DAEMON_IDLE seconds without a request (default 900).

  --status       print the state of the daemons serving this environment
  --stop         stop them
  --socket-path  print the socket of the daemon for files importing only the prelude";

static CONFIG: OnceLock<ServeConfig> = OnceLock::new();

/// `slean daemon <args>`; returns the exit code.
pub fn main(args: &[String]) -> i32 {
    let mut socket = None;
    let mut idle = ServeConfig::idle_from_env();
    let mut detach = false;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "-h" | "--help" => {
                println!("{USAGE}");
                return 0;
            }
            "--socket" => match it.next() {
                Some(s) => socket = Some(PathBuf::from(s)),
                None => return usage("--socket needs a path"),
            },
            "--idle" => match it.next().and_then(|s| s.parse::<u64>().ok()) {
                Some(s) => idle = std::time::Duration::from_secs(s.max(1)),
                None => return usage("--idle needs a number of seconds"),
            },
            "--detach" => detach = true,
            "--status" | "--stop" | "--socket-path" => return control(a),
            s => return usage(&format!("unknown argument {s}")),
        }
    }
    let socket = match socket {
        Some(s) => s,
        None => match slean_build::daemon::client::ClientContext::from_process()
            .and_then(|c| c.socket())
        {
            Ok(s) => s,
            Err(e) => {
                eprintln!("slean daemon: {e}");
                return 1;
            }
        },
    };
    let _ = CONFIG.set(ServeConfig {
        socket,
        idle,
        detach,
    });
    link_ports();
    // Native code of the packages, as the frontend loads it (spec 015 FR4).
    slean_build::aot::load_from_env();
    slean_olean_abi::externs::set_olean_read_hook(slean_build::aot::note_import);
    let cargs = vec![std::ffi::CString::new("slean").expect("no NUL")];
    lean_obj::lean_main::run_lean_main_with_args(cargs, init, serve_main)
}

fn usage(msg: &str) -> i32 {
    eprintln!("slean daemon: {msg}\n\n{USAGE}");
    2
}

/// `--status`, `--stop`, `--socket-path` for the daemon of this binary and environment.
fn control(what: &str) -> i32 {
    let ctx = match slean_build::daemon::client::ClientContext::from_process() {
        Ok(c) => c,
        Err(e) => {
            eprintln!("slean daemon: {e}");
            return 1;
        }
    };
    if what == "--socket-path" {
        match ctx.socket() {
            Ok(s) => println!("{}", s.display()),
            Err(e) => {
                eprintln!("slean daemon: {e}");
                return 1;
            }
        }
        return 0;
    }
    // Every daemon of this binary and environment: one per import set (spec 030 FR14).
    let sockets = ctx.sockets().unwrap_or_default();
    let mut reached = 0;
    for socket in &sockets {
        let req = if what == "--stop" {
            slean_build::daemon::protocol::Request::Stop
        } else {
            slean_build::daemon::protocol::Request::Status
        };
        if let Ok(v) = slean_build::daemon::client::control(socket, req) {
            println!("{}", serde_json::to_string_pretty(&v).unwrap_or_default());
            reached += 1;
        }
    }
    if reached == 0 {
        eprintln!(
            "slean daemon: no daemon of this binary and environment in {}",
            ctx.dir.display()
        );
        return 1;
    }
    0
}

/// The ports' entry points, as `slean_frontend::lean_main_with` references them: each registers
/// its crate's Rust-to-Rust slots (spec 016 FR26) and keeps its code in the link.
fn link_ports() {
    std::hint::black_box(slean_frontend::interpreter_entry_points());
    std::hint::black_box(slean_frontend::compacted_region_entry_points());
    std::hint::black_box(slean_olean_abi::lean::entry_points());
    std::hint::black_box(slean_frontend::import_image_entry_points());
    std::hint::black_box(slean_frontend::meta_entry_points());
    std::hint::black_box(slean_frontend::kernel_entry_points());
    std::hint::black_box(slean_frontend::legacy_entry_points());
    std::hint::black_box(slean_frontend::do_entry_points());
    std::hint::black_box(slean_frontend::parser_entry_points());
    std::hint::black_box(slean_frontend::tactic_entry_points());
    std::hint::black_box(slean_frontend::meta_match_entry_points());
    std::hint::black_box(slean_frontend::simp_entry_points());
    std::hint::black_box(slean_frontend::compiler_entry_points());
    std::hint::black_box(slean_frontend::server_entry_points());
    std::hint::black_box(slean_frontend::elab_decl_entry_points());
}

/// What `lean_main` does before option processing (src/util/shell.cpp): Lean's runtime and the
/// `Init`, `Std` and `Lean` packages (`lean::initializer`), the search path under
/// `IO.initializing`, initializers enabled. `run_lean_main_with_args` then marks the end of
/// initialization and starts the task manager.
fn init(_builtin: u8) -> Obj {
    lean_obj::lean_main::lean_initialize(false);
    if let Err(e) = slean_data::util::path::init_search_path_internal() {
        return lean_obj::closure::est_out(Err(e.into_obj()));
    }
    slean_data::util::importing_flag::enable_initializers_execution();
    lean_obj::closure::est_out(Ok(Obj::boxed(0)))
}

fn serve_main(_args: Obj) -> Result<Obj, Obj> {
    let cfg = CONFIG.get().expect("set before Lean starts");
    // spec 030 FR18: the fast path needs every command's reads, its tasks' included.
    // Commands elaborate without incremental snapshots, as on the command line, so that their
    // messages come out in its order (spec 030 FR12).
    slean_elab::language::lean::main::set_elab_snapshots(false);
    // The fast path with deferred full runs by default (FR22, spec 006 FR9); `SLEAN_DAEMON_FAST=full`
    // (or `1`) keeps FR18's full runs, `=0` turns the fast path off.
    let fast_mode = std::env::var("SLEAN_DAEMON_FAST").unwrap_or_default();
    let (fast_on, defer) = match fast_mode.as_str() {
        "0" => (false, false),
        "full" | "1" => (true, false),
        _ => (true, true),
    };
    let fast = fast_on && crate::carry_frames_to_tasks();
    if fast {
        slean_build::record::collect_commands(true);
    }
    let mut engine = LeanEngine {
        cache: Cache::new(Cache::<FileSnap>::capacity_from_env()),
        to_free: Vec::new(),
        reported: Vec::new(),
        checks: 0,
        fast,
        fast_off: None,
        defer,
        defer_off: None,
        pending: None,
        fast_stats: FastStats::default(),
        collect_after_reply: None,
    };
    let code = server::serve(cfg, &mut engine);
    Ok(Obj::boxed(code as usize))
}

lean_obj::import! {
    /// `Lean.Internal.getOptionOverrides` (`lean_internal_get_option_overrides`, the stage's
    /// option overrides `shellMain` merges into the command line's).
    fn get_option_overrides(x0: Obj) -> Options = "lean_internal_get_option_overrides";
}

/// A file's snapshot as the daemon keeps it.
struct FileSnap {
    snap: HeaderParsedSnapshot,
    /// The text it processed.
    text: String,
    /// Each command's recording, by the byte position where the command starts, when commands
    /// are collected (spec 030 FR18); a command reused from an earlier run keeps that run's.
    recs: HashMap<u64, Recording>,
    /// A deferred file's later commands (spec 030 FR22): `snap` then covers the text up to them.
    tail: Option<Tail>,
}

/// The later commands of a deferred file (spec 030 FR22): a fast answer's snapshot covers the
/// text up to them, and they keep the snapshots, recordings and messages of an earlier full run.
#[derive(Clone)]
struct Tail {
    /// That run's snapshot, which holds them.
    snap: HeaderParsedSnapshot,
    /// The first of them among its commands.
    first: usize,
    /// Where they start in the current text and in that run's text, and that text.
    start: usize,
    old_start: usize,
    old_len: usize,
    old_text: std::sync::Arc<String>,
    /// The lines their messages move by (every edit since that run).
    line_delta: i64,
    /// The line of that run's text they start on, and whether a command before them ends on it.
    first_line: u64,
    shared_line: bool,
    /// Where the first edit since that run starts (the texts agree before it), and its line.
    dirty_start: usize,
    dirty_line: u64,
    /// Their recordings, by their positions in that run's text.
    recs: std::sync::Arc<HashMap<u64, Recording>>,
    /// The fast answers since that run.
    edits: u64,
}

/// Why a fast check declined (spec 030 FR18), and, when it got as far as elaborating the new text
/// up to the later commands, that snapshot with the new commands' recordings, for the full check
/// to start from.
struct Declined {
    why: String,
    resume: Option<(HeaderParsedSnapshot, Vec<(u64, Recording)>)>,
}

impl From<String> for Declined {
    fn from(why: String) -> Declined {
        Declined { why, resume: None }
    }
}

impl From<&str> for Declined {
    fn from(why: &str) -> Declined {
        why.to_string().into()
    }
}

/// The commands a fast check compares an edit against (spec 030 FR18), with their byte ranges in
/// the file's current text: a full run's, or a deferred file's new commands followed by its
/// tail's (FR22).
struct OldCommands {
    cmds: daemon_fast::Commands,
    spans: Vec<(usize, usize)>,
    /// The index of the tail's first command (the number of commands without a tail).
    tail_first: usize,
}

impl OldCommands {
    fn of(old: &FileSnap) -> Result<OldCommands, String> {
        let oc = daemon_fast::commands(&old.snap).ok_or("no commands")?;
        let Some(t) = &old.tail else {
            let spans = oc.spans(old.text.len());
            let tail_first = oc.cmds.len();
            return Ok(OldCommands {
                cmds: oc,
                spans,
                tail_first,
            });
        };
        // The new commands up to the tail (the snapshot's last command is the end of its input,
        // where the tail starts), then the tail's commands, moved to the current text.
        let mut spans = oc.spans(t.start);
        spans.pop();
        let daemon_fast::Commands {
            header_end,
            header_state,
            mut cmds,
        } = oc;
        cmds.pop();
        let tail_first = cmds.len();
        let tc = daemon_fast::commands(&t.snap).ok_or("no commands in the tail's run")?;
        let tail_spans = tc.spans(t.old_len);
        let delta = t.start as i64 - t.old_start as i64;
        for (k, c) in tc.cmds.into_iter().enumerate().skip(t.first) {
            let (s, e) = tail_spans[k];
            spans.push(((s as i64 + delta) as usize, (e as i64 + delta) as usize));
            cmds.push(c);
        }
        if spans.len() <= tail_first {
            return Err("an empty tail".into());
        }
        Ok(OldCommands {
            cmds: daemon_fast::Commands {
                header_end,
                header_state,
                cmds,
            },
            spans,
            tail_first,
        })
    }

    /// The recording of the command starting at byte `pos` of the current text.
    fn recording<'a>(&self, old: &'a FileSnap, pos: usize) -> Option<&'a Recording> {
        match &old.tail {
            Some(t) if pos >= t.start => t.recs.get(&((pos - t.start + t.old_start) as u64)),
            _ => old.recs.get(&(pos as u64)),
        }
    }
}

/// What a check runs `runFrontend` with.
#[derive(Clone)]
struct Run {
    file_name: String,
    trust_level: u32,
    opts: Options,
    main_module_name: Name,
    json: bool,
    severity_overrides: Obj,
}

impl Run {
    /// `runFrontend`'s processing of `contents`, from `old?`.
    fn process(
        &self,
        contents: &str,
        old_q: LOption<HeaderParsedSnapshot>,
    ) -> HeaderParsedSnapshot {
        let end_pos = lean_types::init::prelude::PosRaw::mk(Nat::small(contents.len()));
        let input_ctx = slean_parser::safe::extension::ext_entries3::mk_input_context(
            LString::new(contents),
            LString::new(&self.file_name),
            true,
            end_pos,
        );
        let ctx = lean_types::lean::language::basic::ProcessingContext::mk(input_ctx);
        let setup = Closure::from_fn_with(
            vec![
                Obj::boxed(self.trust_level as usize),
                self.opts.clone().into_obj(),
                self.main_module_name.clone().into_obj(),
            ],
            3,
            |caps, args| {
                let stx = lean_types::init::prelude::TSyntax::cast_ref(&args[0]);
                lean_obj::closure::est_out(Ok(setup_imports(caps, stx)))
            },
        );
        slean_elab::language::lean::main::process(setup.into_obj(), old_q, &ctx)
    }
}

/// A file's full run started by a fast answer (spec 030 FR18), finished before the next check:
/// its report must be the fast answer, and its snapshot serves the next check.
struct Pending {
    file_key: FileKey,
    header_key: Option<HeaderKey>,
    snap: HeaderParsedSnapshot,
    text: String,
    /// The recordings of the commands up to the edited one.
    recs: HashMap<u64, Recording>,
    answer: String,
    code: i32,
    run: Run,
}

#[derive(Default)]
struct FastStats {
    answered: u64,
    verified: u64,
    mismatches: u64,
    /// Why checks of a changed file did not take the fast path, by reason.
    declined: std::collections::BTreeMap<String, u64>,
    /// spec 030 FR22: fast answers left deferred, deferred files checked in full, the tail
    /// commands their delayed checks compared, and the contradictions they found.
    deferred: u64,
    materialized: u64,
    delayed_checked: u64,
    contradicted: u64,
}

struct LeanEngine {
    cache: Cache<FileSnap>,
    /// Snapshots replaced or dropped by the last check, freed after its reply.
    to_free: Vec<FileSnap>,
    /// The imported module regions whose files the server has (kept alive, so that a
    /// pointer comparison identifies them).
    reported: Vec<LArray<lean_types::lean::compacted_region::CompactedRegion>>,
    checks: u64,
    /// Edits inside one command take the fast path (spec 030 FR18; off with `SLEAN_DAEMON_FAST=0`).
    fast: bool,
    /// Why the fast path was turned off (a fast answer its full run contradicted).
    fast_off: Option<String>,
    /// Fast answers leave their full runs for later (spec 030 FR22; not with
    /// `SLEAN_DAEMON_FAST=full`).
    defer: bool,
    /// Why deferring was turned off (a deferred answer its full run contradicted).
    defer_off: Option<String>,
    pending: Option<Pending>,
    fast_stats: FastStats,
    /// The file whose new commands' recordings are collected after the reply (spec 030 FR18:
    /// a frame settles when its command's tasks are done, which the client need not wait for).
    collect_after_reply: Option<FileKey>,
}

/// Runs a compiled `IO` action (its closure applied to the world), as `shell::run_io` does.
fn run_io(act: &Obj) -> Result<Obj, Obj> {
    lean_obj::closure::decode_est_out(Closure::cast_ref(act).apply1(Obj::boxed(0)))
}

/// The commands collected since the last call (spec 030 FR18), with their recordings once their
/// tasks are done (waiting up to `max_wait` in all); a command whose tasks still run is left
/// out, so that no edit before it takes the fast path.
fn settled_recordings(max_wait: Duration) -> HashMap<u64, Recording> {
    let deadline = Instant::now() + max_wait;
    let mut out = HashMap::new();
    for c in slean_build::record::take_collected() {
        while !c.settled() && Instant::now() < deadline {
            std::thread::sleep(Duration::from_millis(1));
        }
        if c.settled() {
            out.insert(c.pos, c.recording());
        } else {
            UNSETTLED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        }
    }
    out
}

/// How many collected commands never settled (see [`settled_recordings`]).
static UNSETTLED: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

impl LeanEngine {
    /// Finishes the full run a fast answer started: checks that its report is that answer (a
    /// difference turns the fast path off), and keeps its snapshot and recordings.
    fn finish_pending(&mut self) {
        let Some(p) = self.pending.take() else { return };
        let mut report =
            daemon_fast::Report::new(&p.run.opts, p.run.json, &p.run.severity_overrides);
        report.tree(&daemon_fast::header_tree(&p.snap));
        let code = if report.exited || !report.num_errors.is_zero() {
            1
        } else {
            0
        };
        if report.out != p.answer || code != p.code {
            self.fast_stats.mismatches += 1;
            let why = format!(
                "a fast answer for {} differed from its full run",
                p.file_key.file.display()
            );
            // To the daemon's log: this check's client reads the daemon's standard error.
            let note = format!(
                "slean daemon: {why}; fast path off\n--- fast answer (exit {})\n{}--- full run (exit {code})\n{}",
                p.code, p.answer, report.out
            );
            if let Some(cfg) = CONFIG.get() {
                use std::io::Write;
                let log = server::log_path(&cfg.socket);
                if let Ok(mut f) = std::fs::OpenOptions::new()
                    .append(true)
                    .create(true)
                    .open(log)
                {
                    let _ = f.write_all(note.as_bytes());
                }
            }
            self.fast_off = Some(why);
        } else {
            self.fast_stats.verified += 1;
        }
        let mut recs = p.recs;
        recs.extend(settled_recordings(Duration::from_secs(2)));
        if slean_elab::language::lean::main::wait_for_final_cmd_state_q(p.snap.clone())
            .get()
            .is_some()
        {
            let dropped = self.cache.insert(
                p.file_key,
                p.header_key,
                FileSnap {
                    snap: p.snap,
                    text: p.text,
                    recs,
                    tail: None,
                },
            );
            self.to_free.extend(dropped);
        }
    }

    /// The fast path (spec 030 FR18): when the commands an edit replaces have commands after them
    /// and leave everything those commands read as the previous run left it, elaborates the text
    /// up to the end of the new commands alone and reports the later commands' messages from the
    /// previous run, moved by the lines the edit added or removed; the full run continues in the
    /// background. Unless `SLEAN_DAEMON_FAST=full`, the full run waits instead (FR22): the file
    /// keeps the new commands' snapshot with the later commands as its tail, which the next edit
    /// of the same commands reuses again. `Err` says why not.
    fn fast_check(
        &mut self,
        old: &FileSnap,
        new_text: &str,
        run: &Run,
        file_key: &FileKey,
        header_key: &Option<HeaderKey>,
    ) -> Result<CheckResult, Declined> {
        let started = Instant::now();
        if old.tail.is_some() && !self.deferring() {
            return Err("deferring is off".into());
        }
        let e = fast::edit(&old.text, new_text).ok_or("unchanged text")?;
        // The later commands' messages move by the lines the edit added or removed.
        let shift = fast::line_shift(&old.text, new_text, &e);
        let view = OldCommands::of(old)?;
        let (oc, spans) = (&view.cmds, &view.spans);
        // The edit replaces the old commands `i..j`; those from `j` on keep their text.
        let (i, j) = fast::edited_commands(spans, &e).ok_or("no command after the edit")?;
        if old.tail.is_some() && j != view.tail_first {
            return Err("deferred: the edit reaches past the edited commands".into());
        }
        // A deferred file (FR22): the tail's recordings are its run's, while this edit's effects
        // are against the previous version of the edited commands, not that run's. Each deferred
        // answer since checked its own edit's effects against the same recordings, so together they
        // cover everything that changed since that run (a key changed and changed back included):
        // the tail's commands read none of it.
        let last = oc.cmds.len() - 1;
        let recorded = |range: &[(usize, usize)], what: &str| -> Result<Vec<&Recording>, String> {
            range
                .iter()
                .map(|span| {
                    view.recording(old, span.0)
                        .ok_or_else(|| format!("{what} was not recorded"))
                })
                .collect()
        };
        let later = recorded(&spans[j..last], "a later command")?;
        let replaced = recorded(&spans[i..j], "an edited command")?;
        let cut = (spans[j].0 + new_text.len())
            .checked_sub(old.text.len())
            .filter(|&c| c >= spans[i].0 && new_text.is_char_boundary(c))
            .ok_or("no cut")?;
        slean_build::record::take_collected();
        let tsnap = run.process(&new_text[..cut], LOption::some(old.snap.clone()));
        let tc = daemon_fast::commands(&tsnap).ok_or("no commands after the edit")?;
        // The new text up to the cut: the commands before `i` (reused), the new commands
        // `i..i + m`, then the end of the input exactly at the cut.
        let tspans = tc.spans(cut);
        if tc.cmds.len() < i + 1 || tspans.last().map(|s| s.0) != Some(cut) {
            return Err("the edit moved a command boundary".into());
        }
        let m = tc.cmds.len() - 1 - i;
        // A new command that does not parse may run on past the cut in the whole text (an
        // unterminated comment, a construct the cut ends early): the whole check handles it.
        if tc.cmds[i..i + m].iter().any(daemon_fast::parse_logged) {
            return Err("an edited command does not parse".into());
        }
        // The report waits for everything the new commands elaborate; their frames settle then.
        let mut report = daemon_fast::Report::new(&run.opts, run.json, &run.severity_overrides);
        let line_of = |text: &str, at: usize| {
            1 + text.as_bytes()[..at]
                .iter()
                .filter(|&&c| c == b'\n')
                .count() as u64
        };
        // A deferred file's tail (FR22): where the edits since its run start, in its text.
        let dirty = old.tail.as_ref().map(|t| {
            if e.start < t.dirty_start {
                (e.start, line_of(&old.text, e.start))
            } else {
                (t.dirty_start, t.dirty_line)
            }
        });
        match (&old.tail, dirty) {
            (Some(t), Some((_, dirty_line))) => {
                // The tail's messages are in its run's text: they move by every edit since, and
                // one pointing between the first edit and the tail may have moved in place.
                report.shift = t.line_delta + shift;
                // `dirty_line` is a line of the current text and `first_line` one of the tail's run:
                // they agree because the texts are equal before `dirty_start`, which stays before the
                // tail (an edit reaching the tail declined above).
                report.edit_lines = (dirty_line, t.first_line - u64::from(!t.shared_line));
                report.check_lines = true;
                report.min_line = line_of(new_text, cut);
            }
            _ => {
                report.shift = shift;
                report.edit_lines = (line_of(&old.text, e.start), line_of(&old.text, e.old_end));
            }
        }
        let rest = daemon_fast::command_tree(&oc.cmds[j]);
        if !report.spliced(
            &daemon_fast::header_tree(&tsnap),
            (i + m).checked_sub(1),
            &rest,
        ) {
            return Err("unexpected snapshot tree".into());
        }
        if report.ambiguous {
            return Err("a later message points into the edited lines".into());
        }
        let elab_ms = started.elapsed().as_secs_f64() * 1000.0;
        let mut collected = settled_recordings(Duration::from_millis(200));
        let mut new_recs = Vec::new();
        for span in &tspans[i..i + m] {
            let pos = span.0 as u64;
            let r = collected
                .remove(&pos)
                .ok_or("an edited command's new recording did not settle")?;
            new_recs.push((pos, r));
        }
        let old_rec = merged(replaced.iter().copied());
        let new_rec = merged(new_recs.iter().map(|(_, r)| r));
        // What the edit changed against what the later commands read: a decline from here on hands
        // the full check the new text's snapshot up to the later commands, and the new commands'
        // recordings, so that it does not elaborate the new commands again.
        let checked = (|| -> Result<(), String> {
            let effects = daemon_fast::changes(
                &oc.state_before(i),
                &oc.state_before(j),
                &tc.state_before(i + m),
                Some(&old_rec),
                Some(&new_rec),
            )?;
            let changed = &effects.changed;
            if !effects.quot_diff.is_empty() {
                let (taken, hints): (HashSet<_>, Vec<u64>) = match &old.tail {
                    None => (
                        daemon_fast::quot_contexts(&oc.state_after(last))?,
                        oc.cmds[j..last]
                            .iter()
                            .filter_map(|c| daemon_fast::text_hint(&old.text, c))
                            .collect(),
                    ),
                    // A deferred file (FR22): the contexts its new commands took, and those its tail's
                    // commands took in their run (the edits since did not move them); the tail's
                    // commands are in that run's text.
                    Some(t) => {
                        let run_cmds = daemon_fast::commands(&t.snap)
                            .ok_or("no commands in the tail's run")?;
                        let before = daemon_fast::quot_contexts(&run_cmds.state_before(t.first))?;
                        let after = daemon_fast::quot_contexts(
                            &run_cmds.state_after(run_cmds.cmds.len() - 1),
                        )?;
                        let mut taken =
                            daemon_fast::quot_contexts(&oc.state_before(view.tail_first))?;
                        taken.extend(after.difference(&before).cloned());
                        let hints = oc.cmds[j..last]
                            .iter()
                            .filter_map(|c| daemon_fast::text_hint(&t.old_text, c))
                            .collect();
                        (taken, hints)
                    }
                };
                if !fast::quot_contexts_kept(&effects.quot_diff, &taken, &hints) {
                    return Err("a later command's quotation context may move".into());
                }
            }
            for (k, rec) in later.iter().enumerate() {
                if let Some(r) = fast::conflict(&rec.reads, changed) {
                    if std::env::var_os("SLEAN_DAEMON_FAST_DEBUG").is_some() {
                        eprintln!(
                            "slean daemon: the command at byte {} read {r:?}",
                            spans[j + k].0
                        );
                    }
                    return Err(format!(
                        "a later command read {}",
                        fast::read_name(&r, changed)
                    ));
                }
            }
            // A later command that names a declaration whose statement changed (or that came or went)
            // may read it where recordings do not see: a message formatting its signature when printed.
            for (fp, part) in &changed.consts {
                if *part > ConstPart::Interface {
                    continue;
                }
                let Some(name) = changed.names.get(fp) else {
                    continue;
                };
                if spans[j..last]
                    .iter()
                    .any(|&(s, end)| fast::mentions(&old.text[s..end], name))
                {
                    return Err(format!(
                        "a later command names {name}, whose statement changed"
                    ));
                }
            }
            // A later message is printed after its command, with whatever the pretty printer reads then.
            if !report.out[report.splice_at..].is_empty()
                && let Some(name) = changed
                    .exts
                    .keys()
                    .filter_map(|fp| changed.names.get(fp))
                    .find(|n| !daemon_fast::format_neutral(n))
            {
                return Err(format!(
                    "a later message may print differently ({name} changed)"
                ));
            }
            if effects.dedup_changed
                && spans[j..last]
                    .iter()
                    .any(|&(s, end)| old.text[s..end].contains("extraModUses"))
            {
                return Err("a later command may trace extraModUses".into());
            }
            if effects.names_moved
                && daemon_fast::shows_fresh_names(&report.out[report.splice_at..])
            {
                return Err("fresh names moved and a later message shows one".into());
            }
            if shift != 0 && daemon_fast::shows_positions(&report.out[report.splice_at..]) {
                return Err("lines moved and a later message shows a name with a position".into());
            }
            // The reused messages come from the run of `source`: the tail's for a deferred file.
            let source: &str = old.tail.as_ref().map_or(&old.text, |t| &t.old_text);
            if report.shift != 0
                && daemon_fast::shows_line_count(&report.out[report.splice_at..], source)
            {
                return Err("a later message may count the file's lines".into());
            }
            Ok(())
        })();
        if let Err(why) = checked {
            return Err(Declined {
                why,
                resume: Some((tsnap, new_recs)),
            });
        }
        {
            use std::io::Write;
            let mut out = std::io::stdout().lock();
            let _ = out.write_all(report.out.as_bytes());
            let _ = out.flush();
        }
        let code = if report.exited || !report.num_errors.is_zero() {
            1
        } else {
            0
        };
        let start = spans[i].0 as u64;
        let mut recs: HashMap<u64, Recording> = old
            .recs
            .iter()
            .filter(|(pos, _)| **pos < start)
            .map(|(pos, r)| (*pos, r.clone()))
            .collect();
        recs.extend(new_recs);
        let deferred_from = old.tail.as_ref().map(|t| t.edits);
        if self.deferring() {
            // spec 030 FR22: no full run; the later commands stay the earlier run's.
            let tail = match (&old.tail, dirty) {
                (Some(t), Some((dirty_start, dirty_line))) => Tail {
                    start: cut,
                    line_delta: t.line_delta + shift,
                    dirty_start,
                    dirty_line,
                    edits: t.edits + 1,
                    ..t.clone()
                },
                _ => {
                    let at = spans[j].0;
                    Tail {
                        snap: old.snap.clone(),
                        first: j,
                        start: cut,
                        old_start: at,
                        old_len: old.text.len(),
                        old_text: std::sync::Arc::new(old.text.clone()),
                        line_delta: shift,
                        first_line: line_of(&old.text, at),
                        shared_line: at > 0 && old.text.as_bytes()[at - 1] != b'\n',
                        dirty_start: e.start,
                        dirty_line: line_of(&old.text, e.start),
                        recs: std::sync::Arc::new(
                            old.recs
                                .iter()
                                .filter(|(pos, _)| **pos >= at as u64)
                                .map(|(pos, r)| (*pos, r.clone()))
                                .collect(),
                        ),
                        edits: 1,
                    }
                }
            };
            let dropped = self.cache.insert(
                file_key.clone(),
                header_key.clone(),
                FileSnap {
                    snap: tsnap,
                    text: new_text.to_string(),
                    recs,
                    tail: Some(tail),
                },
            );
            self.to_free.extend(dropped);
            self.fast_stats.deferred += 1;
        } else {
            let bg = run.process(new_text, LOption::some(tsnap));
            self.pending = Some(Pending {
                file_key: file_key.clone(),
                header_key: header_key.clone(),
                snap: bg,
                text: new_text.to_string(),
                recs,
                answer: report.out,
                code,
                run: run.clone(),
            });
        }
        self.fast_stats.answered += 1;
        Ok(CheckResult::Exit {
            code,
            stats: json!({
                "start": "fast",
                "edited_commands": [i, j],
                "new_commands": m,
                "later_commands": later.len(),
                "line_shift": shift,
                "deferred_edits": deferred_from,
                "elab_ms": elab_ms,
                "fast_ms": started.elapsed().as_secs_f64() * 1000.0,
            }),
            read: Vec::new(),
        })
    }

    /// Whether fast answers leave their full runs for later (spec 030 FR22).
    fn deferring(&self) -> bool {
        self.defer && self.defer_off.is_none()
    }

    /// spec 030 FR22's delayed check: the full check of a deferred file re-elaborated its tail's
    /// commands before the edit, whose messages must be those the tail kept. A difference turns
    /// deferring off for the daemon's life. Returns how many commands were compared.
    fn delayed_check(
        &mut self,
        p: &FileSnap,
        contents: &str,
        snap: &HeaderParsedSnapshot,
        run: &Run,
    ) -> u64 {
        let Some(t) = &p.tail else { return 0 };
        let Some(e) = fast::edit(&p.text, contents) else {
            return 0;
        };
        let (Some(nc), Some(tc)) = (daemon_fast::commands(snap), daemon_fast::commands(&t.snap))
        else {
            return 0;
        };
        let new_spans = nc.spans(contents.len());
        let tail_spans = tc.spans(t.old_len);
        let delta = t.start as i64 - t.old_start as i64;
        let mut compared = 0;
        let mut why = None;
        // The tail's commands, without the end of the input.
        for k in t.first..tc.cmds.len().saturating_sub(1) {
            let (s, end) = tail_spans[k];
            let (cs, ce) = ((s as i64 + delta) as usize, (end as i64 + delta) as usize);
            // From the edit on, the full check may differ for good (a command ending where the edit
            // starts takes the text it inserts as trailing whitespace).
            if ce >= e.start {
                break;
            }
            let Some(n) = new_spans.iter().position(|sp| sp.0 == cs) else {
                why = Some(format!("no command starts at byte {cs} any more"));
                break;
            };
            if new_spans[n].1 != ce {
                why = Some(format!("the command at byte {cs} parsed differently"));
                break;
            }
            let mut kept = daemon_fast::Report::new(&run.opts, run.json, &run.severity_overrides);
            kept.shift = t.line_delta;
            kept.edit_lines = (t.dirty_line, t.first_line - u64::from(!t.shared_line));
            kept.check_lines = true;
            kept.command(&tc.cmds[k], true);
            if kept.ambiguous {
                continue;
            }
            let mut now = daemon_fast::Report::new(&run.opts, run.json, &run.severity_overrides);
            now.command(&nc.cmds[n], false);
            if kept.out != now.out {
                why = Some(format!(
                    "the command at byte {cs}: kept\n{}--- full run\n{}",
                    kept.out, now.out
                ));
                break;
            }
            compared += 1;
        }
        if let Some(why) = why {
            self.fast_stats.contradicted += 1;
            let note = format!(
                "slean daemon: a deferred answer for {} differed from its full run, {} edits after \
                 its tail's run; deferring off\n{why}\n",
                run.file_name, t.edits
            );
            if let Some(cfg) = CONFIG.get() {
                use std::io::Write;
                let log = server::log_path(&cfg.socket);
                if let Ok(mut f) = std::fs::OpenOptions::new()
                    .append(true)
                    .create(true)
                    .open(log)
                {
                    let _ = f.write_all(note.as_bytes());
                }
            }
            self.defer_off = Some(format!(
                "a deferred answer for {} differed from its full run",
                run.file_name
            ));
        }
        self.fast_stats.delayed_checked += compared;
        compared
    }

    /// The previous run's recordings of the commands before the first change, which Lean reused;
    /// the run's own are collected after the reply.
    fn reused_recordings(&self, text: &str, prev: Option<&FileSnap>) -> HashMap<u64, Recording> {
        let mut recs = HashMap::new();
        if let Some(p) = prev {
            let keep_below = fast::edit(&p.text, text).map_or(u64::MAX, |e| e.start as u64);
            recs.extend(
                p.recs
                    .iter()
                    .filter(|(pos, _)| **pos < keep_below)
                    .map(|(pos, r)| (*pos, r.clone())),
            );
        }
        recs
    }
}

/// A read, for the reasons the fast path gives: its kind and what it read when the edited command
/// changed it.
impl Engine for LeanEngine {
    fn check(&mut self, req: &CheckRequest) -> CheckResult {
        self.finish_pending();
        self.checks += 1;
        let started = Instant::now();
        // Each import (`withImporting`) clears the flag, which a cold process sets once at start
        // (`lean_main`); `runFrontend` restores it the same way after loading a snapshot.
        slean_data::util::importing_flag::enable_initializers_execution();
        // `lean_main`'s option processing, through the shell's own `process`.
        let mut sopts = slean_meta_match::shell::mk_shell_options(Obj::boxed(0));
        for o in &req.args.opts {
            let arg = match &o.arg {
                Some(a) => LOption::some(LString::new(a)),
                None => LOption::none(),
            };
            sopts = match slean_meta_match::shell::process(sopts, o.opt, arg) {
                Ok(s) => s,
                Err(_) => return CheckResult::Unsupported(format!("option -{}", o.opt)),
            };
        }
        // `shellMain`: the stage's overrides win.
        let keep_second = Closure::from_fn_with(Vec::new(), 3, |_, args| args[2].clone());
        let lean_opts = slean_data::data::options::merge_by(
            keep_second.into_obj(),
            sopts.lean_opts().clone(),
            get_option_overrides(Obj::boxed(0)),
        );
        let file_name = req.args.file.clone();
        // The shell reads the file and decodes it lossily; files that are not UTF-8, and errors
        // (with the shell's own message), go cold.
        let Ok(bytes) = std::fs::read(&file_name) else {
            return CheckResult::Unsupported(format!("reading {file_name}"));
        };
        let Ok(text) = String::from_utf8(bytes) else {
            return CheckResult::Unsupported(format!("{file_name} is not UTF-8"));
        };
        // `shellMain`'s quick and dirty `#lang` support.
        let contents = match text.strip_prefix("#lang") {
            Some(rest) => {
                let end_line_pos = rest.find('\n').unwrap_or(rest.len());
                let lang_id = rest[..end_line_pos]
                    .trim_matches(|c: char| c == ' ' || c == '\t' || c == '\r' || c == '\n');
                if lang_id != "lean4" {
                    return CheckResult::Unsupported(format!("#lang {lang_id}"));
                }
                rest[end_line_pos..].to_string()
            }
            None => text,
        };
        let main_module_name = match slean_data::util::path::module_name_of_file_name(
            FilePath::mk(LString::new(&file_name)),
            sopts.root_dir_q().clone(),
        ) {
            Ok(n) => n,
            // Without `-o` or `-c` (never served), the shell names the module `_stdin`.
            Err(_) => Name::str(Name::anonymous(), LString::new("_stdin")),
        };
        // `runFrontend`'s defaults, with the full snapshots that reuse needs.
        let bool_value = || {
            slean_data::lean_globals::lean::data::kv_map::INST_VALUE_BOOL
                .get()
                .clone()
        };
        let opts = slean_data::data::options::option_set_if_not_set(
            ::lean_obj::retype(bool_value()),
            lean_opts,
            ::lean_obj::retype(
                slean_env::lean_globals::lean::core_m::CMDLINE_SNAPSHOTS
                    .get()
                    .clone(),
            ),
            ::lean_obj::retype(lean_types::Boxed::new(false)),
        );
        let opts = slean_data::data::options::option_set_if_not_set(
            ::lean_obj::retype(bool_value()),
            opts,
            ::lean_obj::retype(slean_env::lean_globals::lean::core_m::R_ASYNC.get().clone()),
            ::lean_obj::retype(lean_types::Boxed::new(true)),
        );
        let severity_overrides = sopts.error_on_kinds().iter().fold(
            lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, Obj>::empty(),
            // `MessageSeverity.error`
            |m, k| m.insert(lean_containers::name::quick_cmp, k.clone(), Obj::boxed(2)),
        );
        let run = Run {
            file_name: file_name.clone(),
            trust_level: sopts.trust_level(),
            opts: opts.clone(),
            main_module_name: main_module_name.clone(),
            json: sopts.json_output(),
            severity_overrides: severity_overrides.into_obj(),
        };
        // What the snapshot depends on besides the text: every option but the reporting ones.
        let options_key = req.args.options_key();
        let canonical =
            std::fs::canonicalize(&file_name).unwrap_or_else(|_| req.cwd.join(&file_name));
        let module = lean_calls::init::meta::defs::to_string(main_module_name.clone(), false)
            .as_str()
            .to_string();
        let file_key = FileKey {
            file: canonical,
            module,
            options: options_key.clone(),
        };
        let header_key = HeaderKey::of(&contents, &options_key);
        let mut prev = None;
        // Why the fast path declined this check, for the check's log line (spec 030 FR21).
        let mut declined: Option<String> = None;
        // What a declined fast check elaborated, for the full check to start from.
        let mut resume: Option<(HeaderParsedSnapshot, Vec<(u64, Recording)>)> = None;
        let mut resumed = false;
        let (old_q, origin) = match self.cache.start(&file_key, header_key.as_ref()) {
            Start::Same(e) => {
                let old = e.value;
                if has_parse_messages(&old.snap) {
                    // Only the imports are reused (see `has_parse_messages`).
                    let cut =
                        slean_elab::language::lean::main::truncate_to_header(old.snap.clone());
                    self.to_free.push(old);
                    (LOption::some(cut), "file-header")
                } else {
                    if self.fast && self.fast_off.is_none() && old.text != contents {
                        match self.fast_check(&old, &contents, &run, &file_key, &header_key) {
                            Ok(result) => {
                                self.to_free.push(old);
                                return result;
                            }
                            Err(d) => {
                                declined = Some(d.why.clone());
                                *self.fast_stats.declined.entry(d.why).or_default() += 1;
                                resume = d.resume;
                            }
                        }
                    }
                    let snap = match &resume {
                        Some((tsnap, _)) => tsnap.clone(),
                        None => old.snap.clone(),
                    };
                    resumed = resume.is_some();
                    prev = Some(old);
                    (LOption::some(snap), "file")
                }
            }
            Start::Header(e) => {
                let cut =
                    slean_elab::language::lean::main::truncate_to_header(e.value.snap.clone());
                let snap = slean_elab::frontend::set_main_module(cut, main_module_name.clone());
                (LOption::some(snap), "header")
            }
            Start::Fresh => (LOption::none(), "fresh"),
        };
        if self.fast {
            // Frames of an abandoned fast attempt.
            slean_build::record::take_collected();
        }
        let snap = run.process(&contents, old_q);
        let snaps = slean_elab::language::basic::to_snapshot_tree(
            Value::from_obj(
                slean_elab::language::lean::types::inst_to_snapshot_tree_header_parsed_snapshot(),
            ),
            snap.clone().into_obj(),
        );
        let has_errors = match slean_elab::language::basic::run_and_report(
            snaps,
            &opts,
            sopts.json_output(),
            &run.severity_overrides,
        ) {
            Ok(b) => b,
            Err(e) => {
                // As `lean_main` reports an uncaught `IO` error.
                let msg = lean_calls::init::system::io_error::to_string(e);
                eprintln!("uncaught exception: {}", msg.as_str());
                if let Some(p) = prev {
                    self.to_free.push(p);
                }
                return CheckResult::Exit {
                    code: 1,
                    stats: json!({"start": origin, "error": "report"}),
                    read: Vec::new(),
                };
            }
        };
        let final_state =
            slean_elab::language::lean::main::wait_for_final_cmd_state_q(snap.clone());
        // spec 030 FR22: a deferred file checked in full elaborated its tail's commands before
        // the edit again: they must say what the tail said.
        let mut delayed = None;
        if let Some(p) = prev.as_ref().filter(|p| p.tail.is_some()) {
            self.fast_stats.materialized += 1;
            if final_state.get().is_some() {
                delayed = Some(self.delayed_check(p, &contents, &snap, &run));
            }
        }
        let code = if has_errors || final_state.get().is_none() {
            1
        } else {
            0
        };
        let elab_ms = started.elapsed().as_secs_f64() * 1000.0;
        // Keep the snapshot when its header was processed (a failed header is processed again:
        // its imports may be built by then). The server stamps the module files its imports read
        // (spec 030 FR15); an import set already reported (the same regions, when Lean reused the
        // header) is not listed again.
        let mut read = Vec::new();
        let mut kept = false;
        if let Some(state) = final_state.get() {
            let regions = slean_env::environment::header(state.env())
                .regions()
                .clone();
            if !self
                .reported
                .iter()
                .any(|r| r.as_obj().ptr_eq(regions.as_obj()))
            {
                read = regions
                    .iter()
                    .map(|r| PathBuf::from(r.file_path().to_string().as_str()))
                    .collect();
                self.reported.push(regions);
            }
            let recs = if self.fast {
                self.collect_after_reply = Some(file_key.clone());
                let mut recs = self.reused_recordings(&contents, prev.as_ref());
                // The new commands a declined fast check elaborated, which the full run reused.
                recs.extend(resume.take().into_iter().flat_map(|(_, r)| r));
                recs
            } else {
                HashMap::new()
            };
            let dropped = self.cache.insert(
                file_key,
                header_key,
                FileSnap {
                    snap,
                    text: contents,
                    recs,
                    tail: None,
                },
            );
            self.to_free.extend(dropped);
            kept = true;
        }
        if let Some(p) = prev {
            self.to_free.push(p);
        }
        let module_files = read.len();
        CheckResult::Exit {
            code,
            stats: json!({
                "start": origin,
                "elab_ms": elab_ms,
                "kept": kept,
                "new_module_files": module_files,
                "regions_ms": started.elapsed().as_secs_f64() * 1000.0 - elab_ms,
                "fast_declined": declined,
                "resumed": resumed,
                "delayed_checked": delayed,
            }),
            read,
        }
    }

    fn flush_output(&mut self) {
        for stream in [
            lean_calls::init::system::io::get_stdout(),
            lean_calls::init::system::io::get_stderr(),
        ] {
            use lean_types::init::system::io::StreamApi;
            let _ = run_io(stream.flush());
        }
    }

    fn after_reply(&mut self) {
        self.to_free.clear();
        // A daemon about to leave still checks its last fast answer (spec 030 FR18).
        if self.should_exit().is_some() {
            self.finish_pending();
        }
        if let Some(key) = self.collect_after_reply.take() {
            let recs = settled_recordings(Duration::from_secs(2));
            if let Some(f) = self.cache.get_mut(&key) {
                f.recs.extend(recs);
            }
        }
    }

    /// Lean marks an imported environment persistent (it is never freed), so every import a
    /// process makes stays: past `SLEAN_DAEMON_IMPORTS` imports (default 3), a new process
    /// serves the next check (spec 030 FR17).
    fn should_exit(&self) -> Option<String> {
        let max = std::env::var("SLEAN_DAEMON_IMPORTS")
            .ok()
            .and_then(|v| v.parse::<usize>().ok())
            .unwrap_or(3);
        (self.reported.len() > max).then(|| format!("{} imports", self.reported.len()))
    }

    fn status(&self) -> Json {
        json!({
            "checks": self.checks,
            "snapshots": self.cache.summary().into_iter().map(|(f, m)| {
                json!({"file": f, "module": m})
            }).collect::<Vec<_>>(),
            "fast": {
                "on": self.fast && self.fast_off.is_none(),
                "off_because": self.fast_off,
                "answered": self.fast_stats.answered,
                "verified": self.fast_stats.verified,
                "mismatches": self.fast_stats.mismatches,
                "unsettled_commands": UNSETTLED.load(std::sync::atomic::Ordering::Relaxed),
                "declined": self.fast_stats.declined,
            },
            "deferred": {
                "on": self.deferring(),
                "off_because": self.defer_off,
                "answers": self.fast_stats.deferred,
                "materialized": self.fast_stats.materialized,
                "delayed_checked": self.fast_stats.delayed_checked,
                "contradicted": self.fast_stats.contradicted,
                "files": self.cache.values().filter(|f| f.tail.is_some()).count(),
                "tail_text_bytes": self.cache.values().filter_map(|f| f.tail.as_ref()).map(|t| t.old_len).sum::<usize>(),
            },
        })
    }
}

/// `runFrontend`'s `setup` without a module setup file: the header's own imports.
fn setup_imports(caps: &[Obj], stx: &lean_types::init::prelude::TSyntax) -> Obj {
    use lean_types::lean::language::lean::SetupImportsResult;
    use lean_types::lean::language::lean::types::HeaderProcessedSnapshot;
    let trust_level = caps[0].unbox().unwrap_or(0) as u32;
    let opts = Options::cast_ref(&caps[1]).clone();
    let main_module_name = Name::cast_ref(&caps[2]).clone();
    let result = SetupImportsResult::mk(
        main_module_name,
        LOption::none(),
        slean_elab::import::header_is_module(stx),
        slean_elab::import::header_imports(stx.clone(), true),
        opts,
        trust_level,
        slean_data::data::name_map::basic::mk_name_map(),
        LArray::new(),
    );
    lean_types::init::prelude::Except::<HeaderProcessedSnapshot, SetupImportsResult>::ok(result)
        .into_obj()
}

/// Whether a command of `snap` logged messages while it was parsed (an unterminated comment, a
/// parse error). Lean's language processor reuses a command whose new syntax equals the old one
/// (`Syntax.eqWithInfo`), and a command that failed to parse can have the same syntax after an
/// edit inside it while its parse error moved: the old message, with its old position, would be
/// kept (stock Lean v4.36.0 does the same with `--incr-save`/`--incr-load`). Such a file is
/// processed again from its header (spec 030 FR12).
fn has_parse_messages(snap: &HeaderParsedSnapshot) -> bool {
    use lean_types::lean::language::basic::{DiagnosticsApi, SnapshotApi};
    use lean_types::lean::language::lean::types::{
        CommandParsedSnapshot, CommandParsedSnapshotApi,
    };
    use lean_types::lean::message::MessageLogApi;
    let check = Closure::from_fn_with(Vec::new(), 2, |_, args| {
        let seen = args[0].unbox() == Some(1);
        let cmd = CommandParsedSnapshot::cast_ref(&args[1]);
        let log = cmd.to_snapshot().diagnostics().msg_log();
        let logged = log.reported().view().size != &Nat::small(0)
            || log.unreported().view().size != &Nat::small(0);
        Obj::boxed(usize::from(seen || logged))
    });
    slean_elab::language::lean::main::fold_cmd_snaps_q(
        snap.clone(),
        Obj::boxed(0),
        check.into_obj(),
    )
    .get()
    .is_some_and(|r| r.unbox() == Some(1))
}

/// Several commands' recordings as one, for what an edited range of commands wrote.
fn merged<'a>(recs: impl Iterator<Item = &'a Recording>) -> Recording {
    let mut m = Recording::default();
    for r in recs {
        m.reads.extend(r.reads.iter().cloned());
        m.writes.extend(r.writes.iter().cloned());
        m.added.extend(r.added.iter().cloned());
        m.entries.extend(r.entries.iter().cloned());
        m.opaque.extend(r.opaque.iter().cloned());
        m.key_writes.extend(r.key_writes.iter().cloned());
        m.whole.extend(r.whole.iter().cloned());
    }
    m
}
