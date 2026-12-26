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

use crate::reuse::batch::{Recordings, settle};
use crate::reuse::shift::{Said, Shift, line_of};
use crate::reuse::{fast, lean as rl};
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, LString, Nat, Obj, Shared, Value};
use lean_types::Option as LOption;
use lean_types::lean::data::lsp::basic_aux::{PositionApi as _, Range, RangeApi as _};
use lean_types::lean::data::lsp::diagnostics::{DiagnosticWith, DiagnosticWithApi};
use lean_types::lean::data::options::Options;
use lean_types::lean::elab::info_tree::types::InfoTree;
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
use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

pub(crate) type InteractiveDiagnostic = DiagnosticWith<TaggedText<MsgEmbed>>;

/// The last version whose report ended: its text (and its file map: the spliced commands' info
/// trees move off its text object, spec 043 FR12), its snapshot and its commands' recordings, by the
/// byte position where each starts.
pub(crate) struct Kept {
    /// The document version kept: a report of an earlier version ending later keeps nothing.
    version: u64,
    text: String,
    file_map: Shared<lean_types::lean::data::position::FileMap>,
    snap: Shared<HeaderParsedSnapshot>,
    recs: Arc<Recordings>,
    /// The references the reporter sent the watchdog for the version (its `.ilean` data), once
    /// computed: the reporter keeps the version first, so that the next version's decision finds
    /// it at once, and computes them after.
    refs: Arc<KeptRefs>,
}

/// [`Kept`]'s references, filled in after the version was kept, and a promise that wakes whoever waits for that.
pub(crate) struct KeptRefs {
    refs: Mutex<Option<Shared<IleanInfo>>>,
    there: Shared<lean_types::init::system::promise::Promise<Obj>>,
}

impl KeptRefs {
    fn new() -> KeptRefs {
        KeptRefs {
            refs: Mutex::new(None),
            there: Shared::new(lean_types::externs::init::system::promise::new::<Obj>()),
        }
    }

    /// The references that the reporter computed for the version that it just kept, for the fast report of the next version, which moves them.
    pub(crate) fn fill(&self, refs: &IleanInfo) {
        *lock(&self.refs) = Some(Shared::new(refs.clone()));
        lean_types::externs::init::system::promise::resolve(Obj::boxed(0), self.there.get());
    }
}

/// The version that a new one is compared with, and the edit that made the one of the other. A reporter may keep another
/// version at any moment, and this edit isn't one of that: whoever goes by the edit takes the version from here.
pub(crate) type Against = (Arc<Kept>, fast::Edit);

/// A version's references, as the reporter sends them (`$/lean/ileanInfoFinal`).
pub(crate) type IleanInfo = lean_types::lean::data::lsp::internal::LeanIleanInfoParams;

/// A file worker's fast path. Each worker has its own, its session's where a process runs several
/// (spec 044 FR3): a fast report for one file decided against another file's kept version would
/// publish that file's diagnostics.
#[derive(Default)]
struct Fast {
    /// Whether the worker records every command's reads: from the opening of its file on, so that
    /// the version it opens with is kept and its first change can be fast.
    enabled: AtomicBool,
    /// Why the fast path was turned off for the rest of the worker's life.
    off: Mutex<Option<String>>,
    kept: Mutex<Option<Arc<Kept>>>,
    /// The latest version the worker started, and its text.
    latest: std::sync::atomic::AtomicU64,
    text: Mutex<String>,
    /// The latest version's decision: an earlier one still running stops waiting.
    generation: std::sync::atomic::AtomicU64,
}

static FAST: lean_obj::session::SessionLocal<Fast> = lean_obj::session::SessionLocal::new();

fn lock<T>(m: &Mutex<T>) -> slean_base::sync::MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

/// Starts recording every command's reads, its tasks' included, when the worker opens its file
/// (before the processor elaborates it): every version is recorded and kept, the one it opens
/// with included, so that any change can be fast, the first one too.
pub fn begin() {
    if FAST.with(|f| f.enabled.swap(true, Ordering::Relaxed)) {
        return;
    }
    crate::reuse::batch::install_read_hooks();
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
    slean_base::eprintln!("slean server: {why}; the fast path is off");
    FAST.with(|f| *lock(&f.off) = Some(why));
}

/// The recording collected for `cmd`: its own elaboration's frame, once settled, or, when its run
/// spliced it from an earlier version (spec 043 FR12), that version's. The frame is matched by the
/// command's syntax itself: a version cancelled midway may have left a frame for the same text at
/// the same position, missing the reads it never made, and another version's elaboration of it
/// read another environment.
fn collected_for(cmd: &CommandParsedSnapshot) -> Option<Arc<Recording>> {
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
/// commands' recordings: collected during its run ([`collected_for`]), or the last kept version's
/// for the commands that are that version's own. A command whose frame a task still holds (a kernel
/// check, a linter ending after the report) is waited for, up to 300 ms. Commands without one are
/// left out, and an edit whose decision needs them declines. Gives the place for the version's references, which take a while longer.
pub(crate) fn keep(
    file_map: &lean_types::lean::data::position::FileMap,
    snap: &HeaderParsedSnapshot,
    version: u64,
) -> Option<Arc<KeptRefs>> {
    use lean_types::lean::data::position::FileMapApi as _;
    let text = file_map.source().as_str();
    let f = FAST.get();
    if !f.enabled.load(Ordering::Relaxed) {
        return None;
    }
    let Some(cmds) = rl::commands(snap) else {
        dlog("keep: no commands");
        return None;
    };
    let prev = {
        let kept = lock(&f.kept);
        if kept.as_ref().is_some_and(|k| k.version > version) {
            dlog(&format!(
                "keep: version {version} is older than the kept one"
            ));
            return None;
        }
        kept.as_ref().map(|k| (k.snap.clone(), k.recs.clone()))
    };
    let own = prev.as_ref().and_then(|(snap, _)| rl::commands(snap.get()));
    let own = own.map_or(0, |old| old.begin(cmds.cmds.iter().map(|c| c.stx())));
    let spans = cmds.spans(text.len());
    // Each command's recording, and the commands whose frame is collected but still held by a
    // task of theirs (a kernel check, a linter) that ends soon after the report.
    let collect = || {
        let mut recs = HashMap::new();
        let mut unsettled = 0usize;
        for (k, (c, &(start, _))) in cmds.cmds.iter().zip(&spans).enumerate() {
            let pos = start as u64;
            let r = collected_for(c).or_else(|| {
                prev.as_ref()
                    .filter(|_| k < own)
                    .and_then(|(_, recs)| recs.get(&pos).cloned())
            });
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
        return None;
    }
    // The stash keeps what a later version may still claim: the frames of this version's commands
    // that have not settled, those of commands of versions still running (a later version's edited
    // command), and, while one runs, those of the commands it took from this version: its decision
    // is against an earlier kept version, whose edited commands they are. It drops this version's
    // settled frames otherwise (their recordings are kept) and every frame no snapshot holds the
    // syntax of any more (a cancelled version's).
    let last = f.latest.load(Ordering::Relaxed) <= version;
    crate::reuse::batch::with_stash(|stash| {
        stash.retain(|c| {
            let mine = || cmds.cmds.iter().any(|cmd| c.is_for(cmd.stx().as_obj()));
            !c.orphaned() && !(last && c.settled() && mine())
        })
    });
    dlog(&format!(
        "kept a version of {} commands, {} recorded",
        cmds.cmds.len(),
        recs.len()
    ));
    let refs = Arc::new(KeptRefs::new());
    *kept = Some(Arc::new(Kept {
        version,
        text: text.to_string(),
        file_map: Shared::new(file_map.clone()),
        snap: Shared::new(snap.clone()),
        recs: Arc::new(recs),
        refs: refs.clone(),
    }));
    Some(refs)
}

/// spec 043 FR12: arms the cut-off of the new version whose text `new_file_map` holds against the
/// kept version, before the processor elaborates it, when the fast path is on and a version is
/// kept: when the later commands read nothing the edited ones changed, the processor takes them
/// from the kept version, moved onto the new text, instead of elaborating them again. What it
/// goes by, which the fast decision ([`start`]) does too.
pub(crate) fn arm_splice(
    new_file_map: &lean_types::lean::data::position::FileMap,
    version: u64,
) -> Option<Against> {
    use lean_types::lean::data::position::FileMapApi as _;
    if !on() {
        return None;
    }
    let f = FAST.get();
    f.latest.store(version, Ordering::Relaxed);
    let text = new_file_map.source().as_str();
    let before = std::mem::replace(&mut *lock(&f.text), text.to_string());
    let k = lock(&f.kept).clone()?;
    // The kept version's text again: the version in between, which ended too early to be kept, had another one where it
    // differs from this one. There the processor elaborates anew, since it goes on from that version.
    let undone = || {
        let e = fast::edit(&before, text)?;
        let (start, end) = (e.start, e.new_end);
        Some(fast::Edit {
            start,
            old_end: end,
            new_end: end,
        })
    };
    let edit = fast::edit(&k.text, text).or_else(undone)?;
    crate::reuse::batch::arm_kept(
        k.snap.get(),
        k.file_map.get(),
        k.recs.clone(),
        new_file_map,
        edit,
        version,
    );
    Some((k, edit))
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
        /// Where the edited commands start, the same byte in both texts.
        edited_from: usize,
        /// Where the kept text's lines went.
        shift: Shift,
    },
    Declined(String),
}

/// A version's fast decision, made on a task of its own.
pub(crate) struct Pending {
    slot: Arc<Mutex<Option<Outcome>>>,
    _task: Shared<lean_types::lean::server::server_task::ServerTask<Obj>>,
    /// The kept version's references, which the fast report moves.
    refs: Arc<KeptRefs>,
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

/// Starts the fast decision for a new version (`new_snap` processing `new_text`), if the fast path is on and there is a
/// version to compare it with ([`arm_splice`]).
pub(crate) fn start(
    new_text: &str,
    new_snap: &HeaderParsedSnapshot,
    opts: &Options,
    against: Option<Against>,
) -> Option<Pending> {
    if !on() {
        return None;
    }
    let Some((kept, edit)) = against else {
        dlog("no version to compare with");
        return None;
    };
    // Versions that never report to the end leave their frames in the stash: keep the latest.
    let cap = (4 * kept.recs.len()).max(2000);
    crate::reuse::batch::with_stash(|stash| {
        if stash.len() > cap {
            let extra = stash.len() - cap;
            stash.drain(..extra);
        }
    });
    let refs = kept.refs.clone();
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
            (&kept, edit),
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
        refs,
        started,
        decided_in,
    })
}

/// The decision (spec 031 FR99's, on the worker's two versions): `Splice` when the edit's later
/// commands may keep the kept version's diagnostics, else why not.
fn decide(
    (old, e): (&Kept, fast::Edit),
    new_text: &str,
    new_snap: &HeaderParsedSnapshot,
    opts: &Options,
    generation: u64,
) -> Result<Outcome, String> {
    let old_text = old.text.as_str();
    let oc = rl::commands(old.snap.get()).ok_or("no commands")?;
    let spans = oc.spans(old_text.len());
    let (edited, j) = fast::edited_commands(&spans, &e).ok_or("no command after the edit")?;
    let last = oc.cmds.len() - 1;
    if j >= last {
        return Err("no command after the edit".into());
    }
    let recorded = |range: &[(usize, usize)], what: &str| -> Result<Vec<Arc<Recording>>, String> {
        range
            .iter()
            .map(|s| {
                old.recs
                    .get(&(s.0 as u64))
                    .cloned()
                    .ok_or_else(|| format!("{what} was not recorded"))
            })
            .collect()
    };
    // The end of the input among them: its module linters read what they like.
    let later = recorded(&spans[j..=last], "a later command")?;
    let cut = (spans[j].0 + new_text.len())
        .checked_sub(old_text.len())
        .filter(|&c| c >= spans[edited].0 && new_text.is_char_boundary(c))
        .ok_or("no cut")?;
    // The new version's commands before the first later one: each is parsed once the one before
    // it elaborated, so this waits for the edited commands only, not for the later commands (nor
    // for the splice that may give them, spec 043 FR12).
    let nc = rl::commands_to(new_snap, cut).ok_or("no commands after the edit")?;
    let k = nc.cmds.len();
    let ends_at_cut = match nc.cmds.last() {
        Some(c) => rl::byte_pos(c.parser_state().pos()) == cut,
        None => nc.header_end == cut,
    };
    if k < edited || !ends_at_cut {
        return Err("the edit moved a command boundary".into());
    }
    if !crate::reuse::left::parses_alike([oc.parser_before(j), nc.parser_before(k)]) {
        return Err(rl::PARSED_OTHERWISE.into());
    }
    let i = oc.begin(nc.cmds.iter().map(|c| c.stx())).min(edited);
    let shift = Shift::of(old_text, new_text, &e, spans[i].0, spans[j].0)?;
    if nc.cmds[i..k].iter().any(rl::parse_logged) {
        return Err("an edited command does not parse".into());
    }
    // The new commands elaborated, and their frames settled (their tasks done).
    for c in i..k {
        let _ = nc.state_after(c);
    }
    let stxs: Vec<Obj> = nc.cmds[i..k]
        .iter()
        .map(|c| c.stx().as_obj().clone())
        .collect();
    // A newer version's decision started, or the client went away: no one waits for this one.
    settle(&stxs, Duration::from_secs(2), || {
        FAST.get().generation.load(Ordering::Relaxed) != generation
            || slean_rt::session::interrupted()
    })?;
    let effects = rl::changes(
        &oc.state_before(i),
        &oc.state_before(j),
        &nc.state_before(k),
        shift.moved(old_text.len(), new_text.len()),
    )?;
    let changed = &effects.changed;
    if let Some(name) = &effects.definition {
        return Err(format!(
            "the definition {name} changed, and Lean may have kept what follows from it"
        ));
    }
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
        if let Some(why) = fast::conflict(rec, changed) {
            return Err(format!("a later command {why}"));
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
    // (what's beside the text doesn't go out with this report: an editor asks for that when the full run is done)
    let looked = rl::Looked {
        moved: changed.moved,
        silent: true,
        beside: false,
    };
    let printed = rl::printed(&rl::command_tree(&oc.cmds[j]), opts, looked)?;
    if let Some(why) = fast::conflict(&printed.read, changed) {
        return Err(format!("a later message's printing {why}"));
    }
    let later_text = printed.text;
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
    if effects.names_moved && rl::shows_fresh_names(&later_text) {
        return Err("fresh names moved and a later message shows one".into());
    }
    if printed.names_a_place {
        return Err("lines moved and a later message names a place".into());
    }
    if !shift.is_none() && rl::shows_positions(&later_text) {
        return Err("lines moved and a later message shows a name with a position".into());
    }
    if !shift.is_none() && rl::shows_line_count(&later_text, old_text) {
        return Err("a later message may count the file's lines".into());
    }
    let mut later_diags = Vec::new();
    for k in j..=last {
        // (the last one ends the input: what its linters say is of any command below the edit)
        let from = if k == last { spans[j].0 } else { spans[k].0 };
        if !rl::parsed_from(&oc.cmds[k], old_text, spans[k]) {
            return Err("a later command has a parse error of an earlier text".into());
        }
        let alone = oc.cmds[k].clone().with_next_cmd_snap_q(LOption::none());
        let said = shift.said_by(old_text, (from, spans[k].1));
        moved_diagnostics(&rl::command_tree(&alone), said, &mut later_diags)?;
    }
    Ok(Outcome::Splice {
        later: Shared::new(LArray::from_vec(later_diags)),
        cut,
        cut_line: line_of(new_text, cut),
        edited_from: spans[i].0,
        shift,
    })
}

/// Where an info tree's command starts: its first node's syntax position.
fn tree_start(t: &InfoTree) -> Option<usize> {
    use lean_types::lean::elab::info_tree::types::InfoTreeView;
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

/// spec 031 FR99: the new version's references for the watchdog, which bends go-to answers with
/// them, sent with the fast report: the kept version's moved, those in the edited commands left out, and the edited
/// commands' own (`edited`, as the reporter reported them), under `version`.
fn moved_refs(kept: &IleanInfo, edited: &IleanInfo, shift: Shift, version: &Nat) -> IleanInfo {
    use lean_types::lean::data::lsp::internal::{
        LeanIleanInfoParamsApi as _, RefInfo, RefInfoApi as _,
    };
    use slean_rt::containers::tree_map::TreeMapExt as _;
    let cmp_ident = crate::server::server::references::cmp_ref_ident;
    let cmp_str = crate::server::server::watchdog::cmp_str;
    let mut refs = kept.references().foldl(
        lean_types::lean_std::data::tree_map::basic::TreeMap::empty(),
        |acc: lean_types::lean_std::data::tree_map::basic::TreeMap<_, RefInfo>, k, v: &RefInfo| {
            let definition = v.definition_q().get().and_then(|d| shift.location(d));
            let usages: Vec<_> = v
                .usages()
                .iter()
                .filter_map(|u| shift.location(u))
                .collect();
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
        |acc: lean_types::lean_std::data::tree_map::basic::TreeMap<LString, _>, k, d| match shift
            .decl_info(d)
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

/// The diagnostics of the later command `t`, the nodes under it included, in reporting order, moved as `said` says;
/// those of a node the reporter did not memorize decline, and one outside the command's own lines, above the edit too:
/// a later command's diagnostics are told from the others' by their lines ([`Reporting::poll`]).
fn moved_diagnostics(
    t: &SnapshotTree,
    said: Said,
    out: &mut Vec<InteractiveDiagnostic>,
) -> Result<(), String> {
    use lean_types::lean::language::basic::{DiagnosticsApi, SnapshotApi};
    let diagnostics = t.element().diagnostics();
    if crate::data::vocab::message::has_unreported(diagnostics.msg_log()) {
        let diags = memorized(diagnostics).ok_or("a later command's diagnostics are not known")?;
        let moved = |r: &Range| {
            let why = "a later diagnostic is outside its command's own lines";
            said.own_range(r).ok_or(why)
        };
        for d in diags.iter() {
            let range = moved(d.range())?;
            let full = match d.full_range_q().get() {
                Some(r) => LOption::some(moved(r)?),
                None => LOption::none(),
            };
            out.push(d.clone().with_range(range).with_full_range_q(full));
        }
    }
    for c in t.children().iter() {
        moved_diagnostics(c.task().get(), said, out)?;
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
    use lean_types::lean::data::json::basic::{Json, JsonView};
    let j = Json::from_obj(
        lean_obj::closure::Closure::from_obj(to_json.into_obj())
            .into_apply1(n.param().clone().into_obj()),
    );
    let all = crate::data::data::json::get_obj_val_d(j, &LString::new("diagnostics"));
    let mut out: Vec<String> = match all.view() {
        JsonView::Arr { elems } => {
            let text = |d: &Json| crate::data::data::json::compress(d.clone());
            elems.iter().map(|d| text(d).as_str().to_owned()).collect()
        }
        _ => Vec::new(),
    };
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
    /// Whether the version's references went out ([`Self::send_refs`]).
    refs_sent: bool,
}

impl Reporting {
    pub(crate) fn new(pending: Pending) -> Self {
        Reporting {
            pending,
            outcome: None,
            published: None,
            done: false,
            refs_sent: false,
        }
    }

    /// What the reporter waits for besides the elaboration, which may take long: the decision, or behind a fast report that announced the
    /// version's references the kept version's, which these are made of ([`Self::send_refs`]).
    pub(crate) fn awaits(&self) -> Option<lean_types::Task<Obj>> {
        if !self.done && self.outcome.is_none() {
            return Some(self.pending.task());
        }
        // (`result?`: a promise that nobody keeps any more ends that task, where `result!`'s would hold up whoever let it go)
        let there = || {
            let there = self.pending.refs.there.get();
            lean_types::externs::init::system::promise::result_q(there)
        };
        (self.quiet() && !self.refs_sent).then(|| lean_types::Task::from_obj(there().into_obj()))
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
    /// `trees` are the info trees the reporter reported so far; `true` when the version's references
    /// went out (the reporter then sends none until its run ends).
    pub(crate) fn poll(
        &mut self,
        ctx: &WorkerContext,
        doc: &EditableDocumentCore,
        cancel_tk: &lean_types::init::system::cancel_token::CancelToken,
        pending_starts: &[Option<usize>],
        trees: &[InfoTree],
    ) -> bool {
        if self.done {
            return self.quiet() && !self.refs_sent && self.send_refs(ctx, doc, trees);
        }
        if self.outcome.is_none() {
            self.outcome = self.pending.take();
        }
        let (later, cut, cut_line) = match &self.outcome {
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
                ..
            }) => (later.clone(), *cut, *cut_line),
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
        // The references go out before the file is reported processed: the watchdog bends a go-to request's answer with them, and still
        // holds the last version's. Where these, which are moved, aren't there yet, the new ones are announced, and go out once they are.
        let refs_sent = self.send_refs(ctx, doc, trees);
        if !refs_sent {
            super::report_refs_to_come(ctx, doc);
        }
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

    /// Sends the watchdog the kept version's references, moved, with the edited commands' own, if they are there. Whether they are.
    fn send_refs(
        &mut self,
        ctx: &WorkerContext,
        doc: &EditableDocumentCore,
        trees: &[InfoTree],
    ) -> bool {
        let kept = lock(&self.pending.refs.refs).clone();
        let (
            Some(kept),
            Some(Outcome::Splice {
                cut,
                edited_from,
                shift,
                ..
            }),
        ) = (kept, &self.outcome)
        else {
            return false;
        };
        let is_edited =
            |t: &&InfoTree| tree_start(t).is_some_and(|p| p >= *edited_from && p < *cut);
        let edited: Vec<InfoTree> = trees.iter().filter(is_edited).cloned().collect();
        // (in the place of the pieces that went out before the fast report did)
        let mut n =
            super::mk_ilean_info_whole_notification(doc.meta().clone(), &LArray::from_vec(edited));
        let refs = moved_refs(kept.get(), n.param(), *shift, doc.meta().version());
        n = n.with_param(refs);
        super::send_out(ctx, super::output_message_of_msg(super::ilean_info_msg(&n)));
        self.refs_sent = true;
        true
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
