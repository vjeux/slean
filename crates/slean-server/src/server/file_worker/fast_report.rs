//! spec 030 FR24 (B4-lite, INCREMENTAL.md section 12): the file worker's fast report. When an
//! edit replaces commands that have commands after them, and those later commands' recorded
//! reads (slean-record, collected with their tasks) see nothing the edited commands changed, the
//! worker publishes the new commands' diagnostics with the later commands' diagnostics from the
//! last version it finished reporting, moved by the lines the edit added or removed, and reports
//! the file processed. The full elaboration of the new version still runs, so that requests in
//! later commands answer from it; its final diagnostics are published when it ends, and a
//! difference from the fast report turns the fast path off for the worker's life. The decisions
//! are the daemon's (slean-reuse, FR18). On by default (spec 006 FR9); `SLEAN_SERVER_FAST=0`
//! turns it off.

use lean_containers::tree_map::TreeMapExt;
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, LString, Nat, Obj, Shared, Value};
use lean_types::Option as LOption;
use lean_types::lean::data::lsp::basic_aux::{Position, PositionApi, Range, RangeApi};
use lean_types::lean::data::lsp::diagnostics::{DiagnosticWith, DiagnosticWithApi};
use lean_types::lean::data::options::Options;
use lean_types::lean::elab::command::State as CmdState;
use lean_types::lean::language::basic::SnapshotTree;
use lean_types::lean::language::lean::types::{CommandParsedSnapshot, HeaderParsedSnapshot};
use lean_types::lean::server::file_worker::WorkerContext;
use lean_types::lean::server::file_worker::utils::EditableDocumentCore;
use lean_types::lean::server::utils::DocumentMeta;
use lean_types::lean::widget::interactive_diagnostic::MsgEmbed;
use lean_types::lean::widget::tagged_text::TaggedText;
use lean_types::prelude::*;
use slean_record::{CollectedCommand, ConstPart, Recording};
use slean_reuse::{fast, lean as rl};
use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

pub(crate) type InteractiveDiagnostic = DiagnosticWith<TaggedText<MsgEmbed>>;

/// Whether the fast path is wanted (`SLEAN_SERVER_FAST` is not `0`).
static WANTED: AtomicBool = AtomicBool::new(false);

/// Whether the worker records every command's reads: from its first change on, so that a worker
/// that only opens its file (browsing, go-to-definition) pays nothing.
static ENABLED: AtomicBool = AtomicBool::new(false);

/// Why the fast path was turned off for the rest of the worker's life.
static OFF: Mutex<Option<String>> = Mutex::new(None);

/// The last version whose report ended: its text, what the decision reads of its commands, and
/// their recordings, by the byte position where each starts.
struct Kept {
    text: String,
    view: Arc<KeptView>,
    recs: Arc<HashMap<u64, Recording>>,
}

/// What the decision reads of the kept version (spec 030 FR24), without its snapshot tree: the tree,
/// held through the next version's run, doubled an edit's peak memory (the old version's later
/// commands, their info trees and messages, beside the new ones), and the pages that peak took
/// stayed assigned (runtime, Dec 14: about half of lsp-proof-edit's settled RSS growth).
struct KeptView {
    /// Each command's span in the kept text.
    spans: Vec<(usize, usize)>,
    /// The command state before each command, then the one after the last, without their
    /// messages, info trees, traces and snapshot tasks ([`slim`]): what `rl::changes` and
    /// `rl::quot_contexts` read stays.
    states: Vec<Shared<CmdState>>,
    /// Each command's text hint (`rl::text_hint`).
    hints: Vec<Option<u64>>,
    /// Each command's own messages (its subtree without the next command's), as the reporter
    /// prints them.
    texts: Vec<String>,
    /// Each command's own memorized interactive diagnostics, or why they are not known.
    diags: Vec<Result<Shared<LArray<InteractiveDiagnostic>>, String>>,
}

/// `s` without what the decision never reads and the editor's requests take from the document's
/// own snapshots: its messages, info trees, traces and snapshot tasks.
fn slim(s: CmdState) -> CmdState {
    use lean_containers::{PersistentArrayExt as _, PersistentHashMapExt as _};
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::lean::elab::info_tree::types::InfoState;
    use lean_types::lean::util::trace::TraceState;
    s.with_messages(slean_data::vocab::message::closed_terms::message_log_empty())
        .with_info_state(InfoState::mk(
            true,
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
            lean_types::lean::data::persistent_array::PersistentArray::empty(),
        ))
        .with_trace_state(TraceState::mk(
            0,
            lean_types::lean::data::persistent_array::PersistentArray::empty(),
        ))
        .with_snapshot_tasks(LArray::new())
}

/// A command's own subtree: its node and its elaboration, without the next command (the second
/// child of a `CommandParsedSnapshot`'s tree, when there is one).
fn own_tree(t: SnapshotTree) -> SnapshotTree {
    use lean_types::lean::language::basic::SnapshotTreeApi as _;
    let first: Vec<_> = t.children().iter().take(1).cloned().collect();
    t.with_children(LArray::from_vec(first))
}

static KEPT: Mutex<Option<Kept>> = Mutex::new(None);

/// The commands collected and not used yet, with the fingerprint of the syntax each was
/// collected for: a version cancelled by the next one may still end commands, whose frames must
/// not pass for the next version's commands at the same position.
static STASH: Mutex<Vec<CollectedCommand>> = Mutex::new(Vec::new());

/// Whether the fast path is wanted: unless `SLEAN_SERVER_FAST=0`, read at the worker's start.
pub(crate) fn init() {
    WANTED.store(
        !std::env::var("SLEAN_SERVER_FAST").is_ok_and(|v| v == "0"),
        Ordering::Relaxed,
    );
}

/// Starts recording every command's reads, its tasks' included, at the first change (before the
/// processor elaborates it): that version is recorded and kept, so the next change can be fast.
pub(crate) fn begin() {
    if !WANTED.load(Ordering::Relaxed) || ENABLED.swap(true, Ordering::Relaxed) {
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
    dlog("recording every command's reads from the first change on");
}

/// A line on the worker's standard error when `SLEAN_SERVER_FAST_LOG` is set.
fn dlog(what: &str) {
    if std::env::var_os("SLEAN_SERVER_FAST_LOG").is_some() {
        eprintln!("slean server fast: {what}");
    }
}

fn on() -> bool {
    ENABLED.load(Ordering::Relaxed) && OFF.lock().unwrap_or_else(|e| e.into_inner()).is_none()
}

/// Turns the fast path off for the worker's life, saying why on the worker's standard error.
pub(crate) fn turn_off(why: String) {
    eprintln!("slean server: {why}; the fast path is off");
    *OFF.lock().unwrap_or_else(|e| e.into_inner()) = Some(why);
}

/// The recording collected for `cmd` (starting at `pos`): the latest settled frame of a command
/// at that position with that syntax.
fn collected_for(pos: u64, cmd: &CommandParsedSnapshot) -> Option<Recording> {
    let fp = slean_record::syntax_fp_of(cmd.stx().as_obj());
    let mut stash = STASH.lock().unwrap_or_else(|e| e.into_inner());
    stash.extend(slean_record::take_collected());
    stash
        .iter()
        .rev()
        .find(|c| c.pos == pos && c.syntax == fp && c.settled())
        .map(CollectedCommand::recording)
}

/// Keeps the version whose report just ended (`snap` processing `text`), with its commands'
/// recordings: collected during its run, or kept from the last version for the commands that end
/// before the first difference (the same text after the same text). Commands without one are left out, and an edit whose
/// decision needs them declines.
pub(crate) fn keep(text: &str, snap: &HeaderParsedSnapshot, opts: &Options) {
    if !ENABLED.load(Ordering::Relaxed) {
        return;
    }
    let Some(cmds) = rl::commands(snap) else {
        dlog("keep: no commands");
        return;
    };
    let mut kept = KEPT.lock().unwrap_or_else(|e| e.into_inner());
    let reused_below = kept
        .as_ref()
        .and_then(|k| fast::edit(&k.text, text))
        .map_or(0, |e| e.start as u64);
    let mut recs = HashMap::new();
    let spans = cmds.spans(text.len());
    for (c, &(start, end)) in cmds.cmds.iter().zip(&spans) {
        let pos = start as u64;
        let r = collected_for(pos, c).or_else(|| {
            kept.as_ref()
                .filter(|_| end as u64 <= reused_below)
                .and_then(|k| k.recs.get(&pos).cloned())
        });
        if let Some(r) = r {
            recs.insert(pos, r);
        }
    }
    // The stash keeps what a later version may still claim: frames that have not settled.
    STASH
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .retain(|c| !c.settled());
    dlog(&format!(
        "kept a version of {} commands, {} recorded",
        cmds.cmds.len(),
        recs.len()
    ));
    let n = cmds.cmds.len();
    let states = (0..=n)
        .map(|x| {
            let s = if x < n {
                cmds.state_before(x)
            } else {
                cmds.state_after(n - 1)
            };
            Shared::new(slim(s))
        })
        .collect();
    let overrides = lean_types::lean_std::data::tree_map::basic::TreeMap::<
        lean_types::init::prelude::Name,
        Obj,
    >::empty()
    .into_obj();
    let (mut texts, mut diags) = (Vec::with_capacity(n), Vec::with_capacity(n));
    for c in &cmds.cmds {
        let own = own_tree(rl::command_tree(c));
        let mut report = rl::Report::new(opts, false, &overrides);
        report.tree(&own);
        texts.push(report.out);
        let mut ds = Vec::new();
        diags.push(
            moved_diagnostics(&own, 0, 0, &mut ds).map(|()| Shared::new(LArray::from_vec(ds))),
        );
    }
    let view = KeptView {
        hints: cmds.cmds.iter().map(|c| rl::text_hint(text, c)).collect(),
        spans,
        states,
        texts,
        diags,
    };
    *kept = Some(Kept {
        text: text.to_string(),
        view: Arc::new(view),
        recs: Arc::new(recs),
    });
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
    },
    Declined(String),
}

/// A version's fast decision, made on a task of its own.
pub(crate) struct Pending {
    slot: Arc<Mutex<Option<Outcome>>>,
    _task: Shared<lean_types::lean::server::server_task::ServerTask<Obj>>,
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
pub(crate) fn start(new_text: &str, new_snap: &HeaderParsedSnapshot) -> Option<Pending> {
    if !on() {
        return None;
    }
    let (old_text, old_view, old_recs) = {
        let kept = KEPT.lock().unwrap_or_else(|e| e.into_inner());
        let Some(k) = kept.as_ref() else {
            dlog("no version kept yet");
            return None;
        };
        // Versions that never report to the end leave their frames in the stash: keep the latest.
        let cap = (4 * k.recs.len()).max(2000);
        let mut stash = STASH.lock().unwrap_or_else(|e| e.into_inner());
        if stash.len() > cap {
            let extra = stash.len() - cap;
            stash.drain(..extra);
        }
        drop(stash);
        (k.text.clone(), k.view.clone(), k.recs.clone())
    };
    let slot = Arc::new(Mutex::new(None));
    let out = slot.clone();
    let new_text = new_text.to_string();
    let new_snap = Shared::new(new_snap.clone());
    let act = crate::support::closure_fn(1, move |_| {
        let outcome = decide(&old_text, &old_view, &old_recs, &new_text, new_snap.get())
            .unwrap_or_else(Outcome::Declined);
        *out.lock().unwrap_or_else(|e| e.into_inner()) = Some(outcome);
        Obj::boxed(0)
    });
    let task = crate::server::server_task::base_io_as_task(act.into_obj());
    Some(Pending {
        slot,
        _task: Shared::new(task),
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

/// The decision (spec 030 FR18's, on the worker's two versions): `Splice` when the edit's later
/// commands may keep the kept version's diagnostics, else why not.
fn decide(
    old_text: &str,
    old: &KeptView,
    old_recs: &HashMap<u64, Recording>,
    new_text: &str,
    new_snap: &HeaderParsedSnapshot,
) -> Result<Outcome, String> {
    let e = fast::edit(old_text, new_text).ok_or("unchanged text")?;
    let shift = fast::line_shift(old_text, new_text, &e);
    let spans = &old.spans;
    if spans.is_empty() {
        return Err("no commands".into());
    }
    let (i, j) = fast::edited_commands(spans, &e).ok_or("no command after the edit")?;
    let last = spans.len() - 1;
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
    // The new version's commands up to the first later one: each is parsed once the one before
    // it elaborated, so this waits for the edited commands only.
    let nc = rl::commands_to(new_snap, cut).ok_or("no commands after the edit")?;
    let nspans = nc.spans(new_text.len());
    let k = nspans
        .iter()
        .position(|s| s.0 == cut)
        .filter(|&k| k >= i)
        .ok_or("the edit moved a command boundary")?;
    if nc.cmds[i..k].iter().any(rl::parse_logged) {
        return Err("an edited command does not parse".into());
    }
    // The new commands elaborated, and their frames settled (their tasks done).
    for c in i..k {
        let _ = nc.state_after(c);
    }
    let deadline = Instant::now() + Duration::from_secs(2);
    let mut new_recs = Vec::new();
    for (c, &(start, _)) in nc.cmds[i..k].iter().zip(&nspans[i..k]) {
        let r = loop {
            if let Some(r) = collected_for(start as u64, c) {
                break r;
            }
            if Instant::now() > deadline {
                return Err("an edited command's new recording did not settle".into());
            }
            std::thread::sleep(Duration::from_millis(2));
        };
        new_recs.push(r);
    }
    let old_rec = merged(replaced.iter().copied());
    let new_rec = merged(new_recs.iter());
    let effects = rl::changes(
        old.states[i].get(),
        old.states[j].get(),
        &nc.state_before(k),
        Some(&old_rec),
        Some(&new_rec),
    )?;
    let changed = &effects.changed;
    if !effects.quot_diff.is_empty() {
        let taken = rl::quot_contexts(old.states[last + 1].get())?;
        let hints: Vec<u64> = old.hints[j..last].iter().flatten().copied().collect();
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
    let later_text = old.texts[j..].concat();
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
    let from_line = line_of(old_text, spans[j].0);
    for ds in &old.diags[j..] {
        let ds = ds.as_ref().map_err(String::clone)?;
        shifted(ds.get(), from_line, shift, &mut later_diags)?;
    }
    Ok(Outcome::Splice {
        later: Shared::new(LArray::from_vec(later_diags)),
        cut,
        cut_line: line_of(new_text, cut),
    })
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
            lean_calls::init::dynamic::get_q_impl::<Obj>(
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
/// The diagnostics `ds`, moved by `by` lines (each starting on `from_line` or after).
fn shifted(
    ds: &LArray<InteractiveDiagnostic>,
    from_line: u64,
    by: i64,
    out: &mut Vec<InteractiveDiagnostic>,
) -> Result<(), String> {
    for d in ds.iter() {
        let range = moved_range(d.range(), from_line, by)?;
        let full = match d.full_range_q().get() {
            Some(r) => LOption::some(moved_range(r, from_line, by)?),
            None => LOption::none(),
        };
        out.push(d.clone().with_range(range).with_full_range_q(full));
    }
    Ok(())
}

fn moved_diagnostics(
    t: &SnapshotTree,
    from_line: u64,
    by: i64,
    out: &mut Vec<InteractiveDiagnostic>,
) -> Result<(), String> {
    use lean_types::lean::language::basic::{DiagnosticsApi, SnapshotApi};
    let diagnostics = t.element().diagnostics();
    if slean_data::vocab::message::has_unreported(diagnostics.msg_log()) {
        let diags = memorized(diagnostics).ok_or("a later command's diagnostics are not known")?;
        shifted(&diags, from_line, by, out)?;
    }
    for c in t.children().iter() {
        moved_diagnostics(c.task().get(), from_line, by, out)?;
    }
    Ok(())
}

fn log(doc: &EditableDocumentCore, what: &str) {
    if std::env::var_os("SLEAN_SERVER_FAST_LOG").is_some() {
        eprintln!(
            "slean server fast: version {}: {what}",
            doc.meta().version()
        );
    }
}

/// The document's diagnostics so far: the sticky ones, then those its reporter appended.
fn doc_diagnostics(doc: &EditableDocumentCore) -> Vec<InteractiveDiagnostic> {
    use lean_containers::PersistentArrayExt;
    use lean_types::lean::data::persistent_array::PersistentArray;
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
    let n = crate::server::utils::mk_publish_diagnostics_notification(
        meta.clone(),
        LArray::from_vec(diags.to_vec()),
        LOption::none(),
    );
    let to_json =
        slean_data::lean_globals::lean::data::lsp::diagnostics::INST_TO_JSON_PUBLISH_DIAGNOSTICS_PARAMS
            .get()
            .clone();
    let j = lean_types::lean::data::json::basic::Json::from_obj(
        lean_obj::closure::Closure::from_obj(to_json.into_obj())
            .apply1(n.param().clone().into_obj()),
    );
    let s = slean_data::data::json::compress(j);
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
        .map(crate::widget::interactive_diagnostic::interactive_diagnostic_to_diagnostic)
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
    pub(crate) fn poll(
        &mut self,
        ctx: &WorkerContext,
        doc: &EditableDocumentCore,
        cancel_tk: &lean_types::init::system::cancel_token::CancelToken,
        pending_starts: &[Option<usize>],
    ) {
        if self.done {
            return;
        }
        if self.outcome.is_none() {
            self.outcome = self.pending.take();
        }
        let (later, cut, cut_line) = match &self.outcome {
            None => return,
            Some(Outcome::Declined(why)) => {
                log(doc, &format!("declined: {why}"));
                self.done = true;
                return;
            }
            Some(Outcome::Splice {
                later,
                cut,
                cut_line,
            }) => (later, *cut, *cut_line),
        };
        if pending_starts.iter().any(|s| s.is_none_or(|s| s < cut)) {
            return;
        }
        if lean_calls::init::system::cancel_token::is_set(cancel_tk) {
            return;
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
        let incremental =
            slean_data::data::lsp::incremental_diagnostic_support(ctx.init_params().capabilities());
        let n = crate::server::utils::mk_publish_diagnostics_notification(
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
                slean_data::lean_globals::lean::data::lsp::diagnostics::INST_TO_JSON_PUBLISH_DIAGNOSTICS_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            )),
        );
        let done = crate::server::utils::mk_file_progress_done_notification(doc.meta());
        super::send_out(
            ctx,
            super::output_message_of_msg(super::notification_msg(
                &done,
                slean_data::lean_globals::lean::data::lsp::extra::INST_TO_JSON_LEAN_FILE_PROGRESS_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            )),
        );
        self.published = Some(json_set(doc.meta(), &diags));
        self.done = true;
        log(
            doc,
            &format!("fast report, {} later diagnostics kept", later.get().len()),
        );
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
            turn_off(format!(
                "the fast report of version {} differed from its full run ({} diagnostics, {} in the full run)",
                doc.meta().version(),
                fast.len(),
                full.len()
            ));
        } else {
            log(doc, "the full run confirmed the fast report");
        }
    }
}
