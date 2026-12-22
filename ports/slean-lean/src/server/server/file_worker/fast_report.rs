//! spec 031 FR99 (B4-lite): the file worker's fast report. When an
//! edit replaces commands that have commands after them, and those later commands' recorded
//! reads (slean-record, collected with their tasks) see nothing the edited commands changed, the
//! worker publishes the new commands' diagnostics with the later commands' diagnostics from the
//! last version it finished reporting, moved by the lines the edit added or removed, and reports
//! the file processed. The full elaboration of the new version still runs, so that requests in
//! later commands answer from it, unless the processor spliced the later commands from the kept
//! version (spec 043 FR12, armed by [`arm_splice`]: their snapshots moved onto the new text); its
//! final diagnostics are published when it ends, and a difference from the fast report turns the
//! fast path off for the worker's life. The decisions are slean-reuse's.

use crate::reuse::{fast, lean as rl};
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, LString, Nat, Obj, Shared, Value};
use lean_types::Option as LOption;
use lean_types::lean::data::lsp::basic_aux::{Position, PositionApi, Range, RangeApi};
use lean_types::lean::data::lsp::diagnostics::{DiagnosticWith, DiagnosticWithApi};
use lean_types::lean::data::options::Options;
use lean_types::lean::language::basic::SnapshotTree;
use lean_types::lean::language::lean::types::{CommandParsedSnapshot, HeaderParsedSnapshot};
use lean_types::lean::server::file_worker::WorkerContext;
use lean_types::lean::server::file_worker::utils::EditableDocumentCore;
use lean_types::lean::server::utils::DocumentMeta;
use lean_types::lean::widget::interactive_diagnostic::MsgEmbed;
use lean_types::lean::widget::tagged_text::TaggedText;
use lean_types::prelude::*;
use slean_base::sync::{Arc, Mutex};
use slean_record::{CollectedCommand, ConstPart, Recording};
use slean_rt::containers::tree_map::TreeMapExt;
use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

pub(crate) type InteractiveDiagnostic = DiagnosticWith<TaggedText<MsgEmbed>>;

/// The last version whose report ended: its text (and its file map: the spliced commands' info
/// trees move off its text object, spec 043 FR12), its snapshot and its commands' recordings, by the
/// byte position where each starts.
struct Kept {
    /// The document version kept: a report of an earlier version ending later keeps nothing.
    version: u64,
    text: String,
    file_map: Shared<lean_types::lean::data::position::FileMap>,
    snap: Shared<HeaderParsedSnapshot>,
    recs: Arc<HashMap<u64, Recording>>,
    /// The references the reporter sent the watchdog for the version (its `.ilean` data), once
    /// computed: the reporter keeps the version first, so that the next version's decision finds
    /// it at once, and computes them after.
    refs: KeptRefs,
}

/// [`Kept`]'s references, filled in after the version was kept ([`keep_refs`]).
type KeptRefs = Arc<Mutex<Option<Shared<IleanInfo>>>>;

/// A version's references, as the reporter sends them (`$/lean/ileanInfoFinal`).
pub(crate) type IleanInfo = lean_types::lean::data::lsp::internal::LeanIleanInfoParams;

/// A file worker's fast path. Each worker has its own, in its session (spec 044 FR3): the language
/// server's workers are sessions of one session server (spec 044 FR23), and a fast report for one
/// file decided against another file's kept version would publish that file's diagnostics.
#[derive(Default)]
struct Fast {
    /// Whether the worker records every command's reads: from the opening of its file on, so that
    /// the version it opens with is kept and its first change can be fast.
    enabled: AtomicBool,
    /// Why the fast path was turned off for the rest of the worker's life.
    off: Mutex<Option<String>>,
    kept: Mutex<Option<Kept>>,
    /// The latest version's decision: an earlier one still running stops waiting.
    generation: std::sync::atomic::AtomicU64,
}

static FAST: lean_obj::session::SessionLocal<Fast> = lean_obj::session::SessionLocal::new();

fn lock<T>(m: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

/// Starts recording every command's reads, its tasks' included, when the worker opens its file
/// (before the processor elaborates it): every version is recorded and kept, the one it opens
/// with included, so that any change can be fast, the first one too.
pub fn begin() {
    if FAST.with(|f| f.enabled.swap(true, Ordering::Relaxed)) {
        return;
    }
    let (capture, enter, exit, release) = slean_record::task_context_hooks();
    slean_rt::task_context::set_task_context_hooks(slean_rt::task_context::TaskContextHooks {
        capture,
        enter,
        exit,
        release,
    });
    slean_record::collect_commands(true);
    dlog("recording every command's reads from the file's opening on");
}

/// A line to the `server-fast` log (`SLEAN_LOG=server-fast[=<file>]`; stderr by default).
fn dlog(what: &str) {
    slean_base::logln!("server-fast", "slean server fast: {what}");
}

/// Whether the worker's fast path is on: recording since its file opened, and not turned off.
pub fn on() -> bool {
    FAST.with(|f| f.enabled.load(Ordering::Relaxed) && lock(&f.off).is_none())
}

/// Turns the fast path off for the worker's life, saying why on the worker's standard error.
pub fn turn_off(why: String) {
    eprintln!("slean server: {why}; the fast path is off");
    FAST.with(|f| *lock(&f.off) = Some(why));
}

/// The recording collected for `cmd`: its own elaboration's frame, once settled. The frame is
/// matched by the command's syntax itself: a version cancelled midway may have left a frame for
/// the same text at the same position, missing the reads it never made, and another version's
/// elaboration of it read another environment.
fn collected_for(cmd: &CommandParsedSnapshot) -> Option<Recording> {
    crate::reuse::batch::with_stash(|stash| {
        stash
            .iter()
            .find(|c| c.is_for(cmd.stx().as_obj()))
            .filter(|c| c.settled())
            .map(CollectedCommand::recording)
    })
}

/// Whether a command's frame was collected but has not settled yet.
fn collected_unsettled(cmd: &CommandParsedSnapshot) -> bool {
    crate::reuse::batch::with_stash(|stash| {
        stash
            .iter()
            .any(|c| c.is_for(cmd.stx().as_obj()) && !c.settled())
    })
}

/// Keeps the version whose report just ended (`snap` processing the text of `file_map`), with its
/// commands' recordings: collected during its run, kept from the last version for the commands that
/// end before the first difference (the same text after the same text), or, for the commands its
/// run spliced from the last version (spec 043 FR12), those commands' recordings. A command whose
/// frame a task still holds (a kernel check, a linter ending after the report) is waited for, up to
/// 300 ms. Commands without one are left out, and an edit whose decision needs them declines.
pub(crate) fn keep(
    file_map: &lean_types::lean::data::position::FileMap,
    snap: &HeaderParsedSnapshot,
    version: u64,
) {
    use lean_types::lean::data::position::FileMapApi as _;
    let text = file_map.source().as_str();
    let f = FAST.get();
    if !f.enabled.load(Ordering::Relaxed) {
        return;
    }
    let Some(cmds) = rl::commands(snap) else {
        dlog("keep: no commands");
        return;
    };
    let prev = {
        let kept = lock(&f.kept);
        if kept.as_ref().is_some_and(|k| k.version > version) {
            dlog(&format!(
                "keep: version {version} is older than the kept one"
            ));
            return;
        }
        kept.as_ref().map(|k| (k.text.clone(), k.recs.clone()))
    };
    let reused_below = prev
        .as_ref()
        .and_then(|(t, _)| fast::edit(t, text))
        .map_or(0, |e| e.start as u64);
    let spans = cmds.spans(text.len());
    // Each command's recording, and the commands whose frame is collected but still held by a
    // task of theirs (a kernel check, a linter) that ends soon after the report.
    let collect = || {
        let mut recs = HashMap::new();
        let mut unsettled = 0usize;
        for (n, (c, &(start, end))) in cmds.cmds.iter().zip(&spans).enumerate() {
            let pos = start as u64;
            let r = collected_for(c)
                .or_else(|| {
                    prev.as_ref()
                        .filter(|_| end as u64 <= reused_below)
                        .and_then(|(_, recs)| recs.get(&pos).cloned())
                })
                .or_else(|| crate::reuse::batch::spliced_recording(&cmds.cmds, n, pos));
            match r {
                Some(r) => {
                    recs.insert(pos, r);
                }
                None => unsettled += usize::from(collected_unsettled(c)),
            }
        }
        (recs, unsettled)
    };
    let (mut recs, mut unsettled) = collect();
    let deadline = Instant::now() + Duration::from_millis(300);
    while unsettled > 0 && Instant::now() < deadline && !slean_rt::session::interrupted() {
        std::thread::sleep(Duration::from_millis(2));
        (recs, unsettled) = collect();
    }
    let mut kept = lock(&f.kept);
    if slean_rt::session::interrupted() || kept.as_ref().is_some_and(|k| k.version > version) {
        return;
    }
    // The stash keeps what a later version may still claim: the frames of this version's commands
    // that have not settled, and those of commands of versions still running (a later version's
    // edited command, which this keep must not take from its decision). It drops this version's
    // settled frames (their recordings are kept) and every frame no snapshot holds the syntax of
    // any more (a cancelled version's).
    crate::reuse::batch::with_stash(|stash| {
        stash.retain(|c| {
            !c.orphaned()
                && !(c.settled() && cmds.cmds.iter().any(|cmd| c.is_for(cmd.stx().as_obj())))
        })
    });
    dlog(&format!(
        "kept a version of {} commands, {} recorded",
        cmds.cmds.len(),
        recs.len()
    ));
    *kept = Some(Kept {
        version,
        text: text.to_string(),
        file_map: Shared::new(file_map.clone()),
        snap: Shared::new(snap.clone()),
        recs: Arc::new(recs),
        refs: Arc::new(Mutex::new(None)),
    });
}

/// The references the reporter computed for the version it just kept (`snap`'s), for the fast
/// report of the next version, which moves them.
pub(crate) fn keep_refs(snap: &HeaderParsedSnapshot, refs: &IleanInfo) {
    let f = FAST.get();
    let kept = lock(&f.kept);
    if let Some(k) = kept.as_ref()
        && k.snap.get().as_obj().ptr_eq(snap.as_obj())
    {
        *lock(&k.refs) = Some(Shared::new(refs.clone()));
    }
}

/// spec 043 FR12: arms the cut-off of the new version whose text `new_file_map` holds against the
/// kept version, before the processor elaborates it, when the fast path is on and a version is
/// kept: when the later commands read nothing the edited ones changed, the processor takes them
/// from the kept version, moved onto the new text, instead of elaborating them again.
pub(crate) fn arm_splice(new_file_map: &lean_types::lean::data::position::FileMap, version: u64) {
    if !on() {
        return;
    }
    let f = FAST.get();
    let kept = lock(&f.kept);
    let Some(k) = kept.as_ref() else {
        return;
    };
    crate::reuse::batch::arm_kept(
        k.snap.get(),
        k.file_map.get(),
        k.recs.clone(),
        new_file_map,
        version,
    );
}

/// A fast decision's result.
pub(crate) enum Outcome {
    /// The later commands' diagnostics from the kept version, moved; where those commands start
    /// in the new text.
    Splice {
        later: Shared<LArray<InteractiveDiagnostic>>,
        cut: usize,
        /// The line of `cut`: the new commands' diagnostics are those above it (a later command
        /// the reporter already reported must not show twice).
        cut_line: u64,
        /// Where the edited commands start (the same byte, line and UTF-16 character in both
        /// texts), and the line where the later commands started in the kept text.
        edited_from: usize,
        edited_at: (u64, u64),
        old_cut_line: u64,
        /// The lines the edit added (removed, when negative).
        shift: i64,
    },
    Declined(String),
}

/// A version's fast decision, made on a task of its own.
pub(crate) struct Pending {
    slot: Arc<Mutex<Option<Outcome>>>,
    _task: Shared<lean_types::lean::server::server_task::ServerTask<Obj>>,
    /// The kept version's references, which the fast report moves.
    refs: KeptRefs,
    /// When the decision started, and how long it took (once made).
    started: Instant,
    decided_in: Arc<Mutex<Option<Duration>>>,
}

impl Pending {
    /// The decision once made (taken: `None` after it).
    pub(crate) fn take(&self) -> Option<Outcome> {
        self.slot.lock().unwrap_or_else(|e| e.into_inner()).take()
    }

    fn task(&self) -> lean_types::Task<Obj> {
        use lean_types::lean::server::server_task::ServerTaskApi;
        self._task.get().task().clone()
    }
}

/// Starts the fast decision for a new version (`new_snap` processing `new_text`) against the
/// kept version, if the fast path is on and a version was kept.
pub(crate) fn start(
    new_text: &str,
    new_snap: &HeaderParsedSnapshot,
    opts: &Options,
) -> Option<Pending> {
    if !on() {
        return None;
    }
    let (old_text, old_snap, old_recs, old_refs) = {
        let f = FAST.get();
        let kept = lock(&f.kept);
        let Some(k) = kept.as_ref() else {
            dlog("no version kept yet");
            return None;
        };
        // Versions that never report to the end leave their frames in the stash: keep the latest.
        let cap = (4 * k.recs.len()).max(2000);
        crate::reuse::batch::with_stash(|stash| {
            if stash.len() > cap {
                let extra = stash.len() - cap;
                stash.drain(..extra);
            }
        });
        (
            k.text.clone(),
            k.snap.clone(),
            k.recs.clone(),
            k.refs.clone(),
        )
    };
    let slot = Arc::new(Mutex::new(None));
    let out = slot.clone();
    let generation = FAST.get().generation.fetch_add(1, Ordering::Relaxed) + 1;
    let started = Instant::now();
    let decided_in = Arc::new(Mutex::new(None));
    let decided_out = decided_in.clone();
    let new_text = new_text.to_string();
    let new_snap = Shared::new(new_snap.clone());
    let opts = Shared::new(opts.clone());
    let act = crate::server::support::closure_fn(1, move |_| {
        let outcome = decide(
            &old_text,
            old_snap.get(),
            &old_recs,
            &new_text,
            new_snap.get(),
            opts.get(),
            generation,
        )
        .unwrap_or_else(Outcome::Declined);
        *decided_out.lock().unwrap_or_else(|e| e.into_inner()) = Some(started.elapsed());
        *out.lock().unwrap_or_else(|e| e.into_inner()) = Some(outcome);
        Obj::boxed(0)
    });
    let task = crate::server::server::server_task::base_io_as_task(act.into_obj());
    Some(Pending {
        slot,
        _task: Shared::new(task),
        refs: old_refs,
        started,
        decided_in,
    })
}

/// The recordings of several commands as one.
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

fn line_of(text: &str, at: usize) -> u64 {
    text.as_bytes()[..at]
        .iter()
        .filter(|&&c| c == b'\n')
        .count() as u64
}

/// The decision (spec 031 FR99's, on the worker's two versions): `Splice` when the edit's later
/// commands may keep the kept version's diagnostics, else why not.
fn decide(
    old_text: &str,
    old_snap: &HeaderParsedSnapshot,
    old_recs: &HashMap<u64, Recording>,
    new_text: &str,
    new_snap: &HeaderParsedSnapshot,
    opts: &Options,
    generation: u64,
) -> Result<Outcome, String> {
    let e = fast::edit(old_text, new_text).ok_or("unchanged text")?;
    let shift = fast::line_shift(old_text, new_text, &e);
    let oc = rl::commands(old_snap).ok_or("no commands")?;
    let spans = oc.spans(old_text.len());
    let (i, j) = fast::edited_commands(&spans, &e).ok_or("no command after the edit")?;
    let last = oc.cmds.len() - 1;
    if j >= last {
        return Err("no command after the edit".into());
    }
    let recorded = |range: &[(usize, usize)], what: &str| -> Result<Vec<&Recording>, String> {
        range
            .iter()
            .map(|s| {
                old_recs
                    .get(&(s.0 as u64))
                    .ok_or_else(|| format!("{what} was not recorded"))
            })
            .collect()
    };
    let later = recorded(&spans[j..last], "a later command")?;
    let replaced = recorded(&spans[i..j], "an edited command")?;
    let cut = (spans[j].0 + new_text.len())
        .checked_sub(old_text.len())
        .filter(|&c| c >= spans[i].0 && new_text.is_char_boundary(c))
        .ok_or("no cut")?;
    // The later commands' diagnostics move by whole lines only.
    let line_start = |t: &str, at: usize| at == 0 || t.as_bytes()[at - 1] == b'\n';
    if !line_start(old_text, spans[j].0) || !line_start(new_text, cut) {
        return Err("a later command shares a line with the edit".into());
    }
    // The new version's commands before the first later one: each is parsed once the one before
    // it elaborated, so this waits for the edited commands only, not for the later commands (nor
    // for the splice that may give them, spec 043 FR12).
    let nc = rl::commands_to(new_snap, cut).ok_or("no commands after the edit")?;
    let nspans = nc.spans(new_text.len());
    let k = nc.cmds.len();
    let ends_at_cut = match nc.cmds.last() {
        Some(c) => rl::byte_pos(c.parser_state().pos()) == cut,
        None => nc.header_end == cut,
    };
    if k < i || !ends_at_cut {
        return Err("the edit moved a command boundary".into());
    }
    if nc.cmds[i..k].iter().any(rl::parse_logged) {
        return Err("an edited command does not parse".into());
    }
    // The new commands elaborated, and their frames settled (their tasks done).
    for c in i..k {
        let _ = nc.state_after(c);
    }
    let deadline = Instant::now() + Duration::from_secs(2);
    let mut new_recs = Vec::new();
    // the decision runs in a task of the worker's session, whose collected commands it reads
    for (c, &(_start, _)) in nc.cmds[i..k].iter().zip(&nspans[i..k]) {
        let r = loop {
            if let Some(r) = collected_for(c) {
                break r;
            }
            if Instant::now() > deadline {
                return Err("an edited command's new recording did not settle".into());
            }
            // A newer version's decision started, or the client went away: no one waits for this
            // one.
            if FAST.get().generation.load(Ordering::Relaxed) != generation
                || slean_rt::session::interrupted()
            {
                return Err("a newer version superseded it".into());
            }
            std::thread::sleep(Duration::from_millis(2));
        };
        new_recs.push(r);
    }
    let old_rec = merged(replaced.iter().copied());
    let new_rec = merged(new_recs.iter());
    let effects = rl::changes(
        &oc.state_before(i),
        &oc.state_before(j),
        &nc.state_before(k),
        Some(&old_rec),
        Some(&new_rec),
    )?;
    let changed = &effects.changed;
    if !effects.quot_diff.is_empty() {
        let taken = rl::quot_contexts(&oc.state_after(last))?;
        let hints: Vec<u64> = oc.cmds[j..last]
            .iter()
            .filter_map(|c| rl::text_hint(old_text, c))
            .collect();
        if !fast::quot_contexts_kept(&effects.quot_diff, &taken, &hints) {
            return Err("a later command's quotation context may move".into());
        }
    }
    for rec in &later {
        if let Some(r) = fast::conflict(&rec.reads, changed) {
            return Err(format!(
                "a later command read {}",
                fast::read_name(&r, changed)
            ));
        }
    }
    for (fp, part) in &changed.consts {
        if *part > ConstPart::Interface {
            continue;
        }
        if let Some(name) = changed.names.get(fp)
            && spans[j..last]
                .iter()
                .any(|&(s, end)| fast::mentions(&old_text[s..end], name))
        {
            return Err(format!(
                "a later command names {name}, whose statement changed"
            ));
        }
    }
    // The later commands' messages, for what the checks look for in them.
    let overrides = lean_types::lean_std::data::tree_map::basic::TreeMap::<
        lean_types::init::prelude::Name,
        Obj,
    >::empty()
    .into_obj();
    let mut report = rl::Report::new(opts, false, &overrides);
    report.tree(&rl::command_tree(&oc.cmds[j]));
    let later_text = report.out;
    if !later_text.is_empty()
        && let Some(name) = changed
            .exts
            .keys()
            .filter_map(|fp| changed.names.get(fp))
            .find(|n| !rl::format_neutral(n))
    {
        return Err(format!(
            "a later message may print differently ({name} changed)"
        ));
    }
    if effects.dedup_changed
        && spans[j..last]
            .iter()
            .any(|&(s, end)| old_text[s..end].contains("extraModUses"))
    {
        return Err("a later command may trace extraModUses".into());
    }
    if effects.names_moved && rl::shows_fresh_names(&later_text) {
        return Err("fresh names moved and a later message shows one".into());
    }
    if shift != 0 && rl::shows_positions(&later_text) {
        return Err("lines moved and a later message shows a name with a position".into());
    }
    if shift != 0 && rl::shows_line_count(&later_text, old_text) {
        return Err("a later message may count the file's lines".into());
    }
    let mut later_diags = Vec::new();
    moved_diagnostics(
        &rl::command_tree(&oc.cmds[j]),
        line_of(old_text, spans[j].0),
        shift,
        &mut later_diags,
    )?;
    Ok(Outcome::Splice {
        later: Shared::new(LArray::from_vec(later_diags)),
        cut,
        cut_line: line_of(new_text, cut),
        edited_from: spans[i].0,
        edited_at: (line_of(old_text, spans[i].0), {
            let line_start = old_text[..spans[i].0].rfind('\n').map_or(0, |p| p + 1);
            old_text[line_start..spans[i].0].encode_utf16().count() as u64
        }),
        old_cut_line: line_of(old_text, spans[j].0),
        shift,
    })
}

/// Where an info tree's command starts: its first node's syntax position.
fn tree_start(t: &lean_types::lean::elab::info_tree::types::InfoTree) -> Option<usize> {
    use lean_types::lean::elab::info_tree::types::{InfoTree, InfoTreeView};
    let mut t: InfoTree = t.clone();
    loop {
        match t.view() {
            InfoTreeView::Context { t: inner, .. } => t = inner.clone(),
            InfoTreeView::Node { i, .. } => {
                let stx = crate::elab::info_tree::basic::info_stx(i);
                return slean_init::core_data::init::prelude::syntax_get_pos_q(&stx, false)
                    .get()
                    .map(|p| p.byte_idx().to_u64().unwrap_or(0) as usize);
            }
            _ => return None,
        }
    }
}

/// The interactive diagnostics a reported node memorized, if any.
pub(crate) fn memorized(
    diagnostics: &lean_types::lean::language::basic::Diagnostics,
) -> Option<LArray<InteractiveDiagnostic>> {
    use lean_types::lean::language::basic::DiagnosticsApi;
    let type_name =
        crate::lean_globals::lean::server::file_worker::INST_TYPE_NAME_MEMORIZED_INTERACTIVE_DIAGNOSTICS
            .get()
            .clone();
    diagnostics.interactive_diags_ref_q().get().and_then(|r| {
        let v = LeanRef::<LOption<Obj>>::new(r.clone())
            .expect("an IO.Ref")
            .get();
        v.get().and_then(|d| {
            slean_init::system::init::dynamic::get_q_impl(
                d,
                &lean_types::init::dynamic::TypeName::from_obj(type_name.clone().into_obj()),
            )
            .get()
            .cloned()
            // `MemorizedInteractiveDiagnostics` is represented by its `diags` field.
            .map(LArray::from_obj)
        })
    })
}

/// Where a reference of the kept version goes in the new one: kept before the edited commands'
/// lines, dropped in them (the reporter has the new edited commands' own), moved by `shift` lines
/// after them.
#[derive(Clone, Copy)]
struct RefMove {
    /// Where the edited commands start (line, UTF-16 character), and the line where the later
    /// commands started (they start lines of their own).
    edited: (u64, u64),
    old_cut_line: u64,
    shift: i64,
}

impl RefMove {
    /// Whether a reference starting at (`line`, `character`) is kept as it is (`Some(false)`),
    /// moved (`Some(true)`), or was in the edited commands (`None`).
    fn moves(&self, line: u64, character: u64) -> Option<bool> {
        if (line, character) < self.edited {
            Some(false)
        } else if line >= self.old_cut_line {
            Some(true)
        } else {
            None
        }
    }

    fn nat(&self, n: &Nat, moved: bool) -> Nat {
        if moved {
            let l = n.to_u64().unwrap_or(0);
            Nat::from_u64((l as i64 + self.shift).max(0) as u64)
        } else {
            n.clone()
        }
    }

    fn location(
        &self,
        l: &lean_types::lean::data::lsp::internal::Location,
    ) -> Option<lean_types::lean::data::lsp::internal::Location> {
        use lean_types::lean::data::lsp::internal::{Location, LocationApi as _};
        let moved = self.moves(
            l.start_pos_line().to_u64().unwrap_or(0),
            l.start_pos_character().to_u64().unwrap_or(0),
        )?;
        Some(Location::mk(
            self.nat(l.start_pos_line(), moved),
            l.start_pos_character().clone(),
            self.nat(l.end_pos_line(), moved),
            l.end_pos_character().clone(),
            l.parent_decl().clone(),
        ))
    }

    fn decl(
        &self,
        d: &lean_types::lean::data::lsp::internal::DeclInfo,
    ) -> Option<lean_types::lean::data::lsp::internal::DeclInfo> {
        use lean_types::lean::data::lsp::internal::{DeclInfo, DeclInfoApi as _};
        let moved = self.moves(
            d.range_start_pos_line().to_u64().unwrap_or(0),
            d.range_start_pos_character().to_u64().unwrap_or(0),
        )?;
        Some(DeclInfo::mk(
            self.nat(d.range_start_pos_line(), moved),
            d.range_start_pos_character().clone(),
            self.nat(d.range_end_pos_line(), moved),
            d.range_end_pos_character().clone(),
            self.nat(d.selection_range_start_pos_line(), moved),
            d.selection_range_start_pos_character().clone(),
            self.nat(d.selection_range_end_pos_line(), moved),
            d.selection_range_end_pos_character().clone(),
        ))
    }
}

/// spec 031 FR99: the new version's references for the watchdog, which bends go-to answers with
/// them, sent with the fast report: the kept version's moved ([`RefMove`]) and the edited
/// commands' own (`edited`, as the reporter reported them), under `version`.
fn moved_refs(kept: &IleanInfo, edited: &IleanInfo, m: RefMove, version: &Nat) -> IleanInfo {
    use lean_types::lean::data::lsp::internal::{
        LeanIleanInfoParamsApi as _, RefInfo, RefInfoApi as _,
    };
    use slean_rt::containers::tree_map::TreeMapExt as _;
    let cmp_ident = crate::server::server::references::cmp_ref_ident;
    let cmp_str = crate::server::server::watchdog::cmp_str;
    let mut refs = kept.references().foldl(
        lean_types::lean_std::data::tree_map::basic::TreeMap::empty(),
        |acc: lean_types::lean_std::data::tree_map::basic::TreeMap<_, RefInfo>, k, v: &RefInfo| {
            let definition = v.definition_q().get().and_then(|d| m.location(d));
            let usages: Vec<_> = v.usages().iter().filter_map(|u| m.location(u)).collect();
            if definition.is_none() && usages.is_empty() {
                return acc;
            }
            acc.insert(
                cmp_ident,
                k.clone(),
                RefInfo::mk(LOption::from_option(definition), LArray::from_vec(usages)),
            )
        },
    );
    let mut ents = Vec::new();
    edited
        .references()
        .foldl((), |(), k, v: &RefInfo| ents.push((k.clone(), v.clone())));
    for (k, v) in ents {
        let merged = match refs.get(cmp_ident, &k) {
            Some(old) => crate::server::server::references::lsp_ref_info_merge(old.clone(), v),
            None => v,
        };
        refs = refs.insert(cmp_ident, k, merged);
    }
    let mut decls = kept.decls().foldl(
        lean_types::lean_std::data::tree_map::basic::TreeMap::empty(),
        |acc: lean_types::lean_std::data::tree_map::basic::TreeMap<LString, _>, k, d| match m
            .decl(d)
        {
            Some(d) => acc.insert(cmp_str, k.clone(), d),
            None => acc,
        },
    );
    let mut ents = Vec::new();
    edited
        .decls()
        .foldl((), |(), k, d| ents.push((k.clone(), d.clone())));
    for (k, d) in ents {
        decls = decls.insert(cmp_str, k, d);
    }
    IleanInfo::mk(version.clone(), refs, decls)
}

fn moved_position(p: &Position, from_line: u64, by: i64) -> Result<Position, String> {
    let line = p.line().to_u64().unwrap_or(0);
    if line < from_line {
        return Err("a later diagnostic points before the later commands".into());
    }
    let moved = (line as i64 + by).max(0) as u64;
    Ok(p.clone().with_line(Nat::from_u64(moved)))
}

fn moved_range(r: &Range, from_line: u64, by: i64) -> Result<Range, String> {
    Ok(r.clone()
        .with_start(moved_position(r.start(), from_line, by)?)
        .with_end(moved_position(r.end(), from_line, by)?))
}

/// The diagnostics of `t` and the nodes under it (the later commands, in reporting order),
/// moved by `by` lines; those of a node the reporter did not memorize, or pointing before line
/// `from_line`, decline.
fn moved_diagnostics(
    t: &SnapshotTree,
    from_line: u64,
    by: i64,
    out: &mut Vec<InteractiveDiagnostic>,
) -> Result<(), String> {
    use lean_types::lean::language::basic::{DiagnosticsApi, SnapshotApi};
    let diagnostics = t.element().diagnostics();
    if crate::data::vocab::message::has_unreported(diagnostics.msg_log()) {
        let diags = memorized(diagnostics).ok_or("a later command's diagnostics are not known")?;
        for d in diags.iter() {
            let range = moved_range(d.range(), from_line, by)?;
            let full = match d.full_range_q().get() {
                Some(r) => LOption::some(moved_range(r, from_line, by)?),
                None => LOption::none(),
            };
            out.push(d.clone().with_range(range).with_full_range_q(full));
        }
    }
    for c in t.children().iter() {
        moved_diagnostics(c.task().get(), from_line, by, out)?;
    }
    Ok(())
}

fn log(doc: &EditableDocumentCore, what: &str) {
    if slean_base::log("server-fast").is_some() {
        slean_base::logln!(
            "server-fast",
            "slean server fast: version {}: {what}",
            doc.meta().version()
        );
    }
}

/// The document's diagnostics so far: the sticky ones, then those its reporter appended.
fn doc_diagnostics(doc: &EditableDocumentCore) -> Vec<InteractiveDiagnostic> {
    use lean_types::lean::data::persistent_array::PersistentArray;
    use slean_rt::containers::PersistentArrayExt;
    super::utils::atomically(doc.diagnostics_mutex(), |r| {
        let ds = r.get();
        let sticky =
            LeanRef::<PersistentArray<InteractiveDiagnostic>>::new(ds.sticky_diags_ref().clone())
                .expect("an IO.Ref")
                .get();
        let out = sticky.foldl(Vec::new(), |mut acc, d| {
            acc.push(d.clone());
            acc
        });
        ds.diags().foldl(out, |mut acc, d| {
            acc.push(d.clone());
            acc
        })
    })
}

/// The diagnostics as the client receives them, one JSON string each, sorted (the reporter
/// appends a version's diagnostics in the order its tasks finish).
fn json_set(meta: &DocumentMeta, diags: &[DiagnosticWith<LString>]) -> Vec<String> {
    let n = crate::server::server::utils::mk_publish_diagnostics_notification(
        meta.clone(),
        LArray::from_vec(diags.to_vec()),
        LOption::none(),
    );
    let to_json =
        crate::lean_globals::lean::data::lsp::diagnostics::INST_TO_JSON_PUBLISH_DIAGNOSTICS_PARAMS
            .get()
            .clone();
    let j = lean_types::lean::data::json::basic::Json::from_obj(
        lean_obj::closure::Closure::from_obj(to_json.into_obj())
            .apply1(n.param().clone().into_obj()),
    );
    let s = crate::data::data::json::compress(j);
    let v: serde_json::Value = serde_json::from_str(s.as_str()).unwrap_or_default();
    let mut out: Vec<String> = v["diagnostics"]
        .as_array()
        .map(|a| a.iter().map(|d| d.to_string()).collect())
        .unwrap_or_default();
    out.sort();
    out
}

fn plain(diags: Vec<InteractiveDiagnostic>) -> Vec<DiagnosticWith<LString>> {
    diags
        .into_iter()
        .map(crate::server::widget::interactive_diagnostic::interactive_diagnostic_to_diagnostic)
        .collect()
}

/// The reporter's side of a version's fast decision.
pub(crate) struct Reporting {
    pending: Pending,
    outcome: Option<Outcome>,
    /// What the fast report published (see [`json_set`]).
    published: Option<Vec<String>>,
    done: bool,
}

impl Reporting {
    pub(crate) fn new(pending: Pending) -> Self {
        Reporting {
            pending,
            outcome: None,
            published: None,
            done: false,
        }
    }

    /// The decision's task while the reporter waits for it (a reporter waiting for the
    /// elaboration also wakes when the decision is made).
    pub(crate) fn deciding(&self) -> Option<lean_types::Task<Obj>> {
        (!self.done && self.outcome.is_none()).then(|| self.pending.task())
    }

    /// Whether the fast report went out: the reporter then publishes nothing and reports no
    /// progress until the full run ends.
    pub(crate) fn quiet(&self) -> bool {
        self.published.is_some()
    }

    /// Publishes the fast report, with the file processed, once the decision allows it and the
    /// reporter has reported every node before the later commands (no task it waits for starts
    /// before them; `pending_starts` are those tasks' reported starts, `None` for a task reported
    /// without a range).
    /// `trees` are the info trees the reporter reported so far; `true` when the fast report went
    /// out with the version's references (the reporter then sends none until its run ends).
    pub(crate) fn poll(
        &mut self,
        ctx: &WorkerContext,
        doc: &EditableDocumentCore,
        cancel_tk: &lean_types::init::system::cancel_token::CancelToken,
        pending_starts: &[Option<usize>],
        trees: &[lean_types::lean::elab::info_tree::types::InfoTree],
    ) -> bool {
        if self.done {
            return false;
        }
        if self.outcome.is_none() {
            self.outcome = self.pending.take();
        }
        let (later, cut, cut_line, edited_from, mv) = match &self.outcome {
            None => return false,
            Some(Outcome::Declined(why)) => {
                log(doc, &format!("declined: {why}"));
                self.done = true;
                return false;
            }
            Some(Outcome::Splice {
                later,
                cut,
                cut_line,
                edited_from,
                edited_at,
                old_cut_line,
                shift,
            }) => (
                later,
                *cut,
                *cut_line,
                *edited_from,
                RefMove {
                    edited: *edited_at,
                    old_cut_line: *old_cut_line,
                    shift: *shift,
                },
            ),
        };
        if pending_starts.iter().any(|s| s.is_none_or(|s| s < cut)) {
            return false;
        }
        if slean_init::system::init::system::cancel_token::is_set(cancel_tk) {
            return false;
        }
        let mut diags: Vec<InteractiveDiagnostic> = doc_diagnostics(doc)
            .into_iter()
            .filter(|d| {
                d.range()
                    .start()
                    .line()
                    .to_u64()
                    .is_some_and(|l| l < cut_line)
            })
            .collect();
        diags.extend(later.get().iter().cloned());
        let diags = plain(diags);
        let incremental = crate::data::data::lsp::incremental_diagnostic_support(
            ctx.init_params().capabilities(),
        );
        let n = crate::server::server::utils::mk_publish_diagnostics_notification(
            doc.meta().clone(),
            LArray::from_vec(diags.clone()),
            if incremental {
                LOption::some(lean_types::Boxed::new(false))
            } else {
                LOption::none()
            },
        );
        super::send_out(
            ctx,
            super::output_message_of_msg(super::notification_msg(
                &n,
                crate::lean_globals::lean::data::lsp::diagnostics::INST_TO_JSON_PUBLISH_DIAGNOSTICS_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            )),
        );
        // The references go out before the file is reported processed: the watchdog bends a go-to
        // request's answer with them, and still holds the last version's.
        let kept_refs = lock(&self.pending.refs).clone();
        let refs_sent = match kept_refs {
            Some(kept) => {
                let edited: Vec<_> = trees
                    .iter()
                    .filter(|t| tree_start(t).is_some_and(|p| p >= edited_from && p < cut))
                    .cloned()
                    .collect();
                let edited = crate::server::server::file_worker::mk_ilean_info_update_notification(
                    doc.meta().clone(),
                    &LArray::from_vec(edited),
                );
                let refs = moved_refs(kept.get(), edited.param(), mv, doc.meta().version());
                let n = lean_types::lean::data::json_rpc::Notification::mk(
                    LString::new("$/lean/ileanInfoUpdate"),
                    refs,
                );
                super::send_out(
                    ctx,
                    super::output_message_of_msg(super::notification_msg(
                        &n,
                        crate::lean_globals::lean::data::lsp::internal::INST_TO_JSON_LEAN_ILEAN_INFO_PARAMS
                            .get()
                            .clone()
                            .into_obj(),
                    )),
                );
                true
            }
            None => false,
        };
        let done = crate::server::server::utils::mk_file_progress_done_notification(doc.meta());
        super::send_out(
            ctx,
            super::output_message_of_msg(super::notification_msg(
                &done,
                crate::lean_globals::lean::data::lsp::extra::INST_TO_JSON_LEAN_FILE_PROGRESS_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            )),
        );
        self.published = Some(json_set(doc.meta(), &diags));
        self.done = true;
        let decided = self
            .pending
            .decided_in
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .unwrap_or_default();
        log(
            doc,
            &format!(
                "fast report, {} later diagnostics kept ({:.1} ms after the change, decided in {:.1} ms)",
                later.get().len(),
                self.pending.started.elapsed().as_secs_f64() * 1000.0,
                decided.as_secs_f64() * 1000.0,
            ),
        );
        refs_sent
    }

    /// After the full run: the next publish sends every diagnostic (the fast report was not
    /// counted in the document's incremental state), and a difference between the full run's
    /// diagnostics and the fast report's turns the fast path off.
    pub(crate) fn finish(&self, doc: &EditableDocumentCore) {
        let Some(fast) = &self.published else {
            match &self.outcome {
                None => log(doc, "the full run ended before the decision"),
                Some(Outcome::Splice { .. }) => log(
                    doc,
                    "the full run ended before the reporter reached the later commands",
                ),
                Some(Outcome::Declined(_)) => {}
            }
            return;
        };
        super::utils::atomically(doc.diagnostics_mutex(), |r| {
            r.modify(|ds| ds.with_is_incremental(false))
        });
        let full = json_set(doc.meta(), &plain(doc_diagnostics(doc)));
        if &full != fast {
            // The first diagnostics only one side has, to tell the contradiction apart.
            let only = |a: &[String], b: &[String]| -> String {
                a.iter()
                    .filter(|d| !b.contains(d))
                    .take(3)
                    .cloned()
                    .collect::<Vec<_>>()
                    .join(" ")
            };
            turn_off(format!(
                "the fast report of version {} differed from its full run ({} diagnostics, {} in the full run; only in the fast report: {}; only in the full run: {})",
                doc.meta().version(),
                fast.len(),
                full.len(),
                only(fast, &full),
                only(&full, fast),
            ));
        } else {
            log(doc, "the full run confirmed the fast report");
        }
    }
}
