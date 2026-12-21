//! spec 043: early cut-off of a batch run with `--incr-load` (FR1–FR4). A run that saves a
//! snapshot (`--incr-save`) records every command's reads (spec 031 FR88, the tasks it spawns
//! included) and stores them beside the snapshot, with the text it processed ([`save`]). A run
//! that loads the snapshot ([`arm`]) reuses the commands before the edit (Lean's own reuse) and
//! elaborates the edited commands again; when the first command after them is reached, it
//! decides ([`try_splice`]) whether the later commands read anything the edited commands changed
//! (the language server's decisions, spec 031 FR99, in [`crate::reuse::fast`] and
//! [`crate::reuse::lean`]). When none did, the later commands are not elaborated: their snapshots
//! are the loaded ones, the last one's state the loaded final state patched by what the edited
//! commands changed (FR3).
//!
//! What the first version patches: the bodies of the constants the edited commands added (a
//! proof edited), and their entries in `declRangeExt`. An edit that moves later lines, changes
//! the set of constants, a name generator, an extension other than `declRangeExt` or anything
//! else declines: the later commands are elaborated as Lean elaborates them. `SLEAN_LOG=incr`
//! says what was decided and why.
//!
//! The language server's file worker arms the same cut-off of each new version against the version
//! it last reported ([`arm_kept`], spec 043 FR12): the spliced commands are then moved onto the new
//! text ([`crate::reuse::rebase`]) and each one's state is patched, not only the last one's, since
//! the next version continues from them.

use crate::reuse::{fast, lean as rl};
use lean_obj::session::SessionLocal;
use lean_obj::{Obj, Shared, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::ConstantInfoView;
use lean_types::lean::elab::command::State as CmdState;
use lean_types::lean::environment::EnvExtension;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::language::basic::SnapshotTask;
use lean_types::lean::language::lean::types::{
    CommandParsedSnapshot, CommandResultSnapshot, HeaderParsedSnapshot,
};
use lean_types::prelude::*;
use slean_record::{CollectedCommand, ConstPart, Read, Recording};
use std::collections::{HashMap, HashSet};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering};

/// The recordings file's first bytes: `<snapshot>.rec` holds the text the snapshot's run
/// processed, then each command's recording by the byte where the command starts.
const MAGIC: &[u8; 8] = b"SLINCR01";

fn log(what: &str) {
    slean_base::logln!("incr", "slean incr: {what}");
}

/// spec 043 FR13: the files a run reads through I/O and the processes it spawns are reads of what
/// no recording sees, for a run that sinks its reads of its imports' state too.
pub fn install_effect_hook() {
    static ON: std::sync::Once = std::sync::Once::new();
    ON.call_once(|| slean_rt::observe::set_effect_hook(record_effect));
}

/// Starts recording every command's reads (spec 031 FR88), its tasks' included, before the
/// processor elaborates the first command: a run that saves a snapshot or loads one.
pub fn begin_recording() {
    static ON: AtomicBool = AtomicBool::new(false);
    if ON.swap(true, Ordering::Relaxed) {
        // The hooks stay installed; a run after one that stopped collecting collects again.
        slean_record::collect_commands(true);
        return;
    }
    slean_rt::observe::set_effect_hook(record_effect);
    let (capture, enter, exit, release) = slean_record::task_context_hooks();
    slean_rt::task_context::set_task_context_hooks(slean_rt::task_context::TaskContextHooks {
        capture,
        enter,
        exit,
        release,
    });
    slean_record::collect_commands(true);
}

/// spec 043 FR3: a file or directory the command being elaborated read through I/O (`Some`), or a
/// process it spawned (`None`, which may read anything): a read of the command's recording that
/// its text and imports do not determine ([`external_read`]).
fn record_effect(path: Option<&[u8]>) {
    if !slean_record::recording_enabled() && !slean_record::import_reads::on() {
        return;
    }
    // spec 043 FR13: a file Lake's cut-off keeps by what the run saw of it.
    if let Some(p) = path {
        slean_record::import_reads::record_file(p);
    }
    match path {
        Some(p) => slean_record::record(
            Read::IoFile {
                path: slean_base::hash::murmur64a(p, 0) as slean_record::Fp,
            },
            0,
        ),
        None => slean_record::record(Read::Volatile, 0),
    }
}

/// spec 043 FR1: forgets a previous run's cut-off in this process (a Lake worker runs several
/// modules' `lean` in one, spec 031 FR66): its armed state, its loaded recordings, its stash of
/// collected commands and its minimal snapshots, and stops collecting commands unless `record`
/// (this run saves or loads a snapshot, [`begin_recording`]).
pub fn reset(record: bool) {
    *ARMED.get().lock().unwrap_or_else(|e| e.into_inner()) = None;
    *LOADED.get().lock().unwrap_or_else(|e| e.into_inner()) = None;
    STASH
        .get()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .clear();
    drop(slean_record::take_collected());
    set_minimal_snapshots(false);
    if record {
        begin_recording();
    } else {
        slean_record::collect_commands(false);
    }
}

/// The commands collected and not claimed yet.
static STASH: SessionLocal<Mutex<Vec<CollectedCommand>>> = SessionLocal::new();

/// `f` on the commands collected and not claimed yet, what was collected since added: the stash
/// the cut-off shares with the language server's fast report (spec 031 FR99), which reads the
/// same frames (neither takes a frame out: a frame stays until the fast report keeps a version).
pub fn with_stash<R>(f: impl FnOnce(&mut Vec<CollectedCommand>) -> R) -> R {
    let cell = STASH.get();
    let mut stash = cell.lock().unwrap_or_else(|e| e.into_inner());
    stash.extend(slean_record::take_collected());
    f(&mut stash)
}

/// The recording collected for a command starting at `pos` whose syntax has the fingerprint
/// `syntax`: the latest settled one.
fn collected_for(pos: u64, syntax: slean_record::Fp) -> Option<Recording> {
    let stash_cell = STASH.get();
    let mut stash = stash_cell.lock().unwrap_or_else(|e| e.into_inner());
    stash.extend(slean_record::take_collected());
    stash
        .iter()
        .rev()
        .find(|c| c.pos == pos && c.syntax == syntax && c.settled())
        .map(CollectedCommand::recording)
}

/// The recording of every command of the run, for its snapshot: collected in this run, or for a
/// command this run took from the loaded snapshot (reused before the edit, or spliced after it),
/// the loaded one.
fn recordings(text: &str, snap: &HeaderParsedSnapshot) -> Option<Vec<(u64, Recording)>> {
    let cmds = rl::commands(snap)?;
    let spans = cmds.spans(text.len());
    let armed_cell = ARMED.get();
    let armed = armed_cell.lock().unwrap_or_else(|e| e.into_inner());
    let mut out = Vec::new();
    for (c, &(start, end)) in cmds.cmds.iter().zip(&spans) {
        let pos = start as u64;
        let fp = slean_record::syntax_fp_of(c.stx().as_obj());
        let r = collected_for(pos, fp).or_else(|| {
            let a = armed.as_ref()?;
            // Before the edit: the same text at the same place.
            if end <= a.edit.start {
                return a.recs.get(&pos).cloned();
            }
            // Spliced after it: the loaded command, moved by the edit's bytes.
            if a.spliced && start >= a.cut {
                let old = start + a.old_len - a.new_len;
                return a.recs.get(&(old as u64)).cloned();
            }
            None
        });
        if let Some(r) = r {
            out.push((pos, r));
        }
    }
    Some(out)
}

/// Whether this run may save its snapshot (`--incr-save`): not after splicing later commands.
/// Only the final state is patched (FR3): each spliced command's own state is the loaded run's,
/// with the edited commands' old constants and the old positions, and a later run that reused
/// the commands up to one of them and elaborated from there would end with those. The snapshot
/// already on disk, consistent with its own text, stays for the next run, which computes its edit
/// against that text.
pub fn save_allowed() -> bool {
    let armed_cell = ARMED.get();
    let armed = armed_cell.lock().unwrap_or_else(|e| e.into_inner());
    match armed.as_ref() {
        Some(a) if a.spliced => {
            log("not saving: the spliced commands' own states are the loaded run's");
            false
        }
        _ => true,
    }
}

/// spec 043 FR4: the text the run processed and its commands' recordings, as bytes for the
/// snapshot `--incr-save` writes: they go in its region, beside the snapshot ([`wrap_root`]), not
/// in a file of their own.
pub fn encode(text: &str, snap: &HeaderParsedSnapshot) -> Option<Vec<u8>> {
    let Some(recs) = recordings(text, snap) else {
        log("save: no commands, no recordings");
        return None;
    };
    let mut out = Vec::with_capacity(text.len() + 64 * recs.len());
    out.extend_from_slice(MAGIC);
    out.extend_from_slice(&(text.len() as u64).to_le_bytes());
    out.extend_from_slice(text.as_bytes());
    out.extend_from_slice(&(recs.len() as u64).to_le_bytes());
    for (pos, r) in &recs {
        out.extend_from_slice(&pos.to_le_bytes());
        r.encode(&mut out);
    }
    log(&format!(
        "saved {} recordings with the snapshot",
        recs.len()
    ));
    Some(out)
}

/// The tag of a snapshot region's root that holds the recordings ([`wrap_root`]).
const ROOT_TAG: &str = "slean-incr-recordings-1";

/// The root a snapshot region is saved with: Lean's `IncrSnapshot` `snapshot` and, when there are
/// any, the recordings `bytes` ([`encode`]), as `(snapshot, (ROOT_TAG, bytes))`.
pub fn wrap_root(snapshot: Obj, bytes: Option<Vec<u8>>) -> Obj {
    match bytes {
        None => snapshot,
        Some(b) => lean_types::Prod::<Obj, Obj>::new(
            snapshot,
            lean_types::Prod::<lean_obj::LString, lean_obj::LByteArray>::new(
                lean_obj::LString::new(ROOT_TAG),
                lean_obj::LByteArray::from_slice(&b),
            )
            .into_obj(),
        )
        .into_obj(),
    }
}

/// The `IncrSnapshot` of a snapshot region's root, its recordings kept for [`arm`] when it has
/// any ([`wrap_root`]). An `IncrSnapshot`'s second field is an array of numbers, never a pair
/// whose first field is a string.
pub fn unwrap_root(root: Obj) -> Obj {
    let wrapped = root.ctor().and_then(|c| {
        let [snapshot, tagged] = c.fields() else {
            return None;
        };
        let t = tagged.ctor()?;
        let [tag, bytes] = t.fields() else {
            return None;
        };
        if !tag.is_string() {
            return None;
        }
        let tag = lean_obj::LString::cast_ref(tag);
        (tag.as_str() == ROOT_TAG).then(|| (snapshot.clone(), bytes.clone()))
    });
    match wrapped {
        Some((snapshot, bytes)) => {
            let b = lean_obj::LByteArray::cast_ref(&bytes).as_slice().to_vec();
            *LOADED.get().lock().unwrap_or_else(|e| e.into_inner()) = Some(b);
            snapshot
        }
        None => root,
    }
}

/// spec 043 FR8: whether the commands this run elaborates keep minimal snapshots
/// (`internal.cmdlineSnapshots`) though the loaded snapshot's commands, which keep full ones, say
/// otherwise in their options: a run that loads a snapshot and saves none elaborates as a run
/// without either, whose speed it then has (full snapshots keep every tactic block's own snapshot,
/// info tree and state).
static MINIMAL: SessionLocal<std::sync::atomic::AtomicBool> = SessionLocal::new();

/// Sets [`minimal_snapshots`]: a run that loads a snapshot and saves none.
pub fn set_minimal_snapshots(on: bool) {
    MINIMAL.with(|m| m.store(on, std::sync::atomic::Ordering::Relaxed));
}

/// spec 043 FR8: whether this run's commands keep minimal snapshots whatever their options say
/// ([`set_minimal_snapshots`]).
pub fn minimal_snapshots() -> bool {
    MINIMAL.with(|m| m.load(std::sync::atomic::Ordering::Relaxed))
}

/// The recordings of the snapshot `--incr-load` read ([`unwrap_root`]).
static LOADED: SessionLocal<Mutex<Option<Vec<u8>>>> = SessionLocal::new();

/// The text and the recordings the loaded snapshot holds.
fn load() -> Option<(String, HashMap<u64, Recording>)> {
    let bytes = LOADED
        .get()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .take()?;
    parse(&bytes)
}

/// spec 043 FR3: what one of the loaded snapshot's commands read that its text and imports do not
/// determine, if any: a file or directory read through I/O (`include_str`, a `#eval`'s
/// `IO.FS.readFile`), a process spawned or another volatile read. A run takes no command from such
/// a snapshot, neither through Lean's reuse of the commands before the edit nor through the cut-off
/// after it: Lake rebuilds a module whose `input_file` changed though its text did not, and the
/// command must read the file as it is now. None without recordings (a snapshot slean did not
/// save: stock's `--incr-load`).
pub fn external_read() -> Option<&'static str> {
    let g_cell = LOADED.get();
    let g = g_cell.lock().unwrap_or_else(|e| e.into_inner());
    let (_, recs) = parse(g.as_ref()?)?;
    recs.values().find_map(|r| {
        r.reads.iter().find_map(|(read, _)| match read {
            Read::IoFile { .. } => Some("a command read a file through I/O"),
            Read::Volatile => Some("a command spawned a process or read the clock"),
            _ => None,
        })
    })
}

/// Forgets the loaded snapshot's recordings: the run does not use the snapshot.
pub fn forget_loaded() {
    *LOADED.get().lock().unwrap_or_else(|e| e.into_inner()) = None;
}

/// The text and the recordings of a snapshot's recordings section ([`encode`]).
fn parse(bytes: &[u8]) -> Option<(String, HashMap<u64, Recording>)> {
    let mut input = bytes.strip_prefix(MAGIC.as_slice())?;
    let u64_ = |input: &mut &[u8]| -> Option<u64> {
        let (b, rest) = input.split_first_chunk::<8>()?;
        *input = rest;
        Some(u64::from_le_bytes(*b))
    };
    let n = usize::try_from(u64_(&mut input)?).ok()?;
    let (text, rest) = input.split_at_checked(n)?;
    let text = std::str::from_utf8(text).ok()?.to_string();
    input = rest;
    let mut recs = HashMap::new();
    for _ in 0..u64_(&mut input)? {
        let pos = u64_(&mut input)?;
        recs.insert(pos, Recording::decode(&mut input)?);
    }
    Some((text, recs))
}

/// A run's cut-off, armed by [`arm`] and taken by [`try_splice`].
struct Armed {
    old_text: String,
    new_text: String,
    old_snap: Shared<HeaderParsedSnapshot>,
    recs: std::sync::Arc<HashMap<u64, Recording>>,
    edit: fast::Edit,
    /// The language server's splice ([`arm_kept`]): the texts' objects and the new file map, to
    /// rebase the spliced commands on (FR12).
    lsp: Option<LspTexts>,
    /// The edited commands, `first..after` among the old text's commands.
    first: usize,
    after: usize,
    /// Where the first later command starts in the new text.
    cut: usize,
    old_len: usize,
    new_len: usize,
    /// Whether [`try_splice`] already decided.
    decided: bool,
    /// Whether it spliced the later commands.
    spliced: bool,
    /// Whether the run writes a `.ilean` (`-i`).
    ilean: bool,
    /// The declarations the spliced commands added, when a `.ilean` reads their moved ranges.
    later_decls: HashSet<String>,
    /// The first of the spliced commands, as the run's chain holds it.
    spliced_head: Option<Shared<CommandParsedSnapshot>>,
}

/// What the language server's splice moves the spliced commands with ([`crate::reuse::rebase`]):
/// the old text's object (their whitespace `Substring`s point into it), the new text's and its file
/// map.
struct LspTexts {
    old_text: Shared<lean_obj::LString>,
    new_text: Shared<lean_obj::LString>,
    new_file_map: Shared<lean_types::lean::data::position::FileMap>,
    /// The new text's document version, which the log names (`xtask lsp-replay` reads it).
    version: u64,
}

impl Armed {
    /// What the log lines of the decision begin with: the language server's document version.
    fn label(&self) -> String {
        self.lsp
            .as_ref()
            .map_or(String::new(), |t| format!("version {}: ", t.version))
    }
}

static ARMED: SessionLocal<Mutex<Option<Armed>>> = SessionLocal::new();

/// The language server's last splice (FR12): its first spliced command, the byte shift, and the
/// recordings of the version it spliced from, by the old positions. The file worker keeps a version
/// with these recordings for the spliced commands, which it did not elaborate ([`spliced_recording`]).
struct LastSplice {
    head: Shared<CommandParsedSnapshot>,
    delta: i64,
    recs: std::sync::Arc<HashMap<u64, Recording>>,
}

static LAST_SPLICE: SessionLocal<Mutex<Option<LastSplice>>> = SessionLocal::new();

/// spec 043 FR12: the recording of the command `cmd`, starting at `pos` in the version the file
/// worker keeps, when the language server's last splice gave it back (it, or a command before it
/// in `cmds`, is that splice's first command): the recording of the command it moved, `delta` bytes
/// earlier in the version spliced from.
pub fn spliced_recording(cmds: &[CommandParsedSnapshot], i: usize, pos: u64) -> Option<Recording> {
    let g = LAST_SPLICE.get();
    let last = g.lock().unwrap_or_else(|e| e.into_inner());
    let l = last.as_ref()?;
    let head = l.head.get().as_obj();
    if !cmds[..=i].iter().any(|c| c.as_obj().ptr_eq(head)) {
        return None;
    }
    let old = u64::try_from(pos as i64 - l.delta).ok()?;
    l.recs.get(&old).cloned()
}

/// spec 043 FR12: arms the language server's cut-off of a new version, `new_text` (its file map
/// `new_file_map`), against the version the file worker kept: `old_snap` processing `old_text`
/// (its file map `old_file_map`), with its commands' recordings `recs` by position.
pub fn arm_kept(
    old_snap: &HeaderParsedSnapshot,
    old_file_map: &lean_types::lean::data::position::FileMap,
    recs: std::sync::Arc<HashMap<u64, Recording>>,
    new_file_map: &lean_types::lean::data::position::FileMap,
    version: u64,
) {
    use lean_types::lean::data::position::FileMapApi as _;
    let old_text = old_file_map.source().as_str().to_string();
    let new_text = new_file_map.source().as_str().to_string();
    *ARMED.get().lock().unwrap_or_else(|e| e.into_inner()) = None;
    let Some(e) = fast::edit(&old_text, &new_text) else {
        return;
    };
    let Some(oc) = rl::commands(old_snap) else {
        log("the kept version has no commands");
        return;
    };
    let spans = oc.spans(old_text.len());
    let Some((first, after)) = fast::edited_commands(&spans, &e) else {
        return;
    };
    let Some(cut) = (spans[after].0 + new_text.len()).checked_sub(old_text.len()) else {
        return;
    };
    log(&format!(
        "version {version}: armed (language server): commands {first}..{after} of {} edited, the later ones from byte {cut}",
        oc.cmds.len()
    ));
    *ARMED.get().lock().unwrap_or_else(|e| e.into_inner()) = Some(Armed {
        old_len: old_text.len(),
        new_len: new_text.len(),
        new_text,
        old_text,
        old_snap: Shared::new(old_snap.clone()),
        recs,
        edit: e,
        lsp: Some(LspTexts {
            old_text: Shared::new(old_file_map.source().clone()),
            new_text: Shared::new(new_file_map.source().clone()),
            new_file_map: Shared::new(new_file_map.clone()),
            version,
        }),
        first,
        after,
        cut,
        decided: false,
        spliced: false,
        ilean: false,
        later_decls: HashSet::new(),
        spliced_head: None,
    });
}

/// spec 043 FR1: arms the cut-off of a run that loaded the snapshot `old_snap` to process
/// `new_text`, when the snapshot holds its recordings and the edit has later commands.
pub fn arm(old_snap: &HeaderParsedSnapshot, new_text: &str, ilean: bool) {
    let Some((old_text, recs)) = load() else {
        log("no recordings in the snapshot: no cut-off");
        return;
    };
    let Some(e) = fast::edit(&old_text, new_text) else {
        log("the text is the snapshot's");
        return;
    };
    let Some(oc) = rl::commands(old_snap) else {
        log("the snapshot has no commands");
        return;
    };
    let spans = oc.spans(old_text.len());
    let Some((first, after)) = fast::edited_commands(&spans, &e) else {
        log("no command after the edit");
        return;
    };
    let Some(cut) = (spans[after].0 + new_text.len()).checked_sub(old_text.len()) else {
        log("no cut");
        return;
    };
    log(&format!(
        "armed: commands {first}..{after} of {} edited, the later ones from byte {cut}",
        oc.cmds.len()
    ));
    *ARMED.get().lock().unwrap_or_else(|e| e.into_inner()) = Some(Armed {
        old_len: old_text.len(),
        new_len: new_text.len(),
        new_text: new_text.to_string(),
        old_text,
        old_snap: Shared::new(old_snap.clone()),
        recs: std::sync::Arc::new(recs),
        edit: e,
        lsp: None,
        first,
        after,
        cut,
        decided: false,
        spliced: false,
        ilean,
        later_decls: HashSet::new(),
        spliced_head: None,
    });
}

/// spec 043 FR1: at the start of the command at byte `pos` of the new text `input`, after the
/// edited commands left `cmd_state`, the later commands' snapshots taken from the loaded snapshot
/// (the last one's state patched, FR3) when none of them read what the edited commands changed;
/// `None` to elaborate on.
pub fn try_splice(
    pos: usize,
    cmd_state: &CmdState,
    input: &lean_obj::LString,
    edited: &lean_types::List<lean_types::init::prelude::Syntax>,
) -> Option<CommandParsedSnapshot> {
    // The armed cut-off is taken out for the decision, which may wait for the edited commands'
    // recordings: the language server arms the next version meanwhile without waiting for it.
    let mut a = {
        let armed_cell = ARMED.get();
        let mut armed = armed_cell.lock().unwrap_or_else(|e| e.into_inner());
        let a = armed.as_ref()?;
        if a.decided || pos != a.cut {
            return None;
        }
        // The language server armed the cut-off of the version whose text is this object: a run of
        // an earlier one, which the server goes on processing until it cancels it, splices nothing.
        if let Some(t) = &a.lsp
            && !t.new_text.get().as_obj().ptr_eq(input.as_obj())
        {
            return None;
        }
        armed.take()?
    };
    a.decided = true;
    let r = match splice(&a, cmd_state, edited) {
        Ok((s, later_decls)) => {
            a.spliced = true;
            a.later_decls = later_decls;
            a.spliced_head = Some(Shared::new(s.clone()));
            if a.lsp.is_some() {
                *LAST_SPLICE.get().lock().unwrap_or_else(|e| e.into_inner()) = Some(LastSplice {
                    head: Shared::new(s.clone()),
                    delta: a.new_len as i64 - a.old_len as i64,
                    recs: a.recs.clone(),
                });
            }
            Some(s)
        }
        Err(why) => {
            log(&format!("{}declined: {why}", a.label()));
            None
        }
    };
    // Back in place (a batch run's `.ilean` reads it), unless the next version was armed meanwhile.
    let armed_cell = ARMED.get();
    let mut armed = armed_cell.lock().unwrap_or_else(|e| e.into_inner());
    if armed.is_none() {
        *armed = Some(a);
    }
    r
}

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

/// The decision and the splice ([`try_splice`]).
fn splice(
    a: &Armed,
    new_state: &CmdState,
    edited: &lean_types::List<lean_types::init::prelude::Syntax>,
) -> Result<(CommandParsedSnapshot, HashSet<String>), String> {
    let started = std::time::Instant::now();
    let old_snap = a.old_snap.get();
    let oc = rl::commands(old_snap).ok_or("the snapshot has no commands")?;
    let spans = oc.spans(a.old_len);
    let (i, j) = (a.first, a.after);
    let last = oc.cmds.len() - 1;
    if j > last {
        return Err("no command after the edit".into());
    }
    // The lines the edit adds (removes, when negative): every later line moves by as many, its
    // columns kept, when the later commands start a line (spec 031 FR99's condition).
    let dl = fast::line_shift(&a.old_text, &a.new_text, &a.edit);
    // A `.ilean` reads the later commands' references at their old lines moved by `dl`, their
    // columns kept: so must they start lines of their own whenever their bytes moved.
    if dl != 0 || (a.ilean && a.old_len != a.new_len) {
        let line_start = |t: &str, at: usize| at == 0 || t.as_bytes()[at - 1] == b'\n';
        if !line_start(&a.old_text, spans[j].0) || !line_start(&a.new_text, a.cut) {
            return Err("a later command shares a line with the edit".into());
        }
    }
    let recorded = |range: &[(usize, usize)], what: &str| -> Result<Vec<&Recording>, String> {
        range
            .iter()
            .map(|s| {
                a.recs
                    .get(&(s.0 as u64))
                    .ok_or_else(|| format!("{what} was not recorded"))
            })
            .collect()
    };
    // `recordLints` gives a later command's linter message from a task its elaboration opened (an
    // asynchronous linter's) the position of that task's syntax, read with the new text's file
    // map: the loaded syntax's positions, moved by the edit, would give it another. Only a batch
    // run writing an `.olean` records lints; the language server's spliced syntax is moved.
    if a.lsp.is_none()
        && (a.old_len != a.new_len || dl != 0)
        && has_linter_message(&rl::command_tree(&oc.cmds[j]))
    {
        return Err("a later command has a linter message and the edit moved its text".into());
    }
    // What the later commands' messages show that moved lines would change: a name carrying a
    // position (a `sorry`'s tag, also in the declaration it is in), a line count.
    if dl != 0 {
        use slean_rt::containers::TreeMapExt as _;
        let overrides = lean_types::lean_std::data::tree_map::basic::TreeMap::<
            lean_types::init::prelude::Name,
            Obj,
        >::empty()
        .into_obj();
        let opts = new_state_opts(new_state);
        let mut report = rl::Report::new(&opts, false, &overrides);
        report.tree(&rl::command_tree(&oc.cmds[j]));
        let later_text = report.out;
        // A later command's text holding `sorry` or `admit`, or its message saying a declaration
        // uses one (a macro's expansion, `warn.sorry` aside).
        let later_src = &a.old_text[spans[j].0.min(a.old_text.len())..];
        let has_word = |w: &str| {
            later_src.match_indices(w).any(|(i, _)| {
                let before = later_src[..i].chars().next_back();
                let after = later_src[i + w.len()..].chars().next();
                let ident = |c: Option<char>| c.is_some_and(|c| c.is_alphanumeric() || c == '_');
                !ident(before) && !ident(after)
            })
        };
        if rl::shows_positions(&later_text)
            || later_text.contains("declaration uses `sorry`")
            || later_text.contains("declaration uses 'sorry'")
            || has_word("sorry")
            || has_word("admit")
        {
            return Err("lines moved and a later command shows or holds a sorry".into());
        }
        // Their own positions apart (a short file's line numbers are near its line count).
        if rl::shows_line_count(&strip_positions(&later_text), &a.old_text) {
            return Err("lines moved and a later message may count the file's lines".into());
        }
    }
    let later = recorded(&spans[j..=last], "a later command")?;
    let replaced = recorded(&spans[i..j], "an edited command")?;
    // The new edited commands' recordings, settled once their kernel checks are done: those
    // collected for their syntax (a version the language server cancelled may have left frames of
    // its own commands at the same positions), all of them.
    let _ = new_state.env().checked().get();
    // `edited` holds the commands before the cut, the latest first: those starting at or after the
    // first edited command's start are the edited ones.
    // By fingerprint, with how many edited commands have it (two equal commands need a frame each).
    let mut wanted: HashMap<slean_record::Fp, usize> = HashMap::new();
    for stx in edited.iter() {
        let Some(p) = slean_init::core_data::init::prelude::syntax_get_pos_q(stx, false)
            .get()
            .and_then(|p| p.byte_idx().to_u64())
        else {
            return Err("an edited command has no position".into());
        };
        if (p as usize) < spans[i].0 {
            break;
        }
        if (p as usize) < a.cut {
            *wanted
                .entry(slean_record::syntax_fp_of(stx.as_obj()))
                .or_default() += 1;
        }
    }
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
    let new_rec = loop {
        let stash_cell = STASH.get();
        let mut stash = stash_cell.lock().unwrap_or_else(|e| e.into_inner());
        stash.extend(slean_record::take_collected());
        // The latest frame at each position, for each fingerprint wanted.
        let mut mine: HashMap<(u64, slean_record::Fp), &CollectedCommand> = HashMap::new();
        for c in stash.iter().filter(|c| {
            (c.pos as usize) >= spans[i].0
                && (c.pos as usize) < a.cut
                && wanted.contains_key(&c.syntax)
        }) {
            mine.insert((c.pos, c.syntax), c);
        }
        let complete = wanted
            .iter()
            .all(|(fp, n)| mine.keys().filter(|(_, f)| f == fp).count() == *n);
        if complete && mine.values().all(|c| c.settled()) {
            let recs: Vec<Recording> = mine.values().map(|c| c.recording()).collect();
            break merged(recs.iter());
        }
        drop(stash);
        if std::time::Instant::now() > deadline {
            return Err("an edited command's recording did not settle".into());
        }
        if slean_rt::session::interrupted() {
            return Err("the session was interrupted".into());
        }
        std::thread::sleep(std::time::Duration::from_millis(1));
    };
    let old_rec = merged(replaced.iter().copied());
    let effects = rl::changes(
        &oc.state_before(i),
        &oc.state_before(j),
        new_state,
        Some(&old_rec),
        Some(&new_rec),
    )?;
    // The later commands' states hold the edited commands' `variable` binders and attributes as the
    // earlier version elaborated them: moved ones would reach the next version's commands.
    if rl::scope_syntax_moved(oc.state_before(j).scopes(), new_state.scopes()) {
        return Err("a variable or attribute of the edited commands moved".into());
    }
    let changed = &effects.changed;
    if effects.names_moved {
        return Err("a name generator moved (later auxiliary names would differ)".into());
    }
    let old_final = oc.state_after(last);
    // The quotation contexts the edited commands took instead of the snapshot's: kept apart from
    // every later command's (spec 031 FR99's check), they are patched into the final state.
    if !effects.quot_diff.is_empty() {
        let taken = rl::quot_contexts(&old_final)?;
        let hints: Vec<u64> = oc.cmds[j..last]
            .iter()
            .filter_map(|c| rl::text_hint(&a.old_text, c))
            .collect();
        if !fast::quot_contexts_kept(&effects.quot_diff, &taken, &hints) {
            return Err("a later command's quotation context may move".into());
        }
    }
    if changed.const_set {
        return Err("the set of constants changed".into());
    }
    if let Some((fp, part)) = changed.consts.iter().find(|(_, p)| **p != ConstPart::Body) {
        let name = changed.names.get(fp).cloned().unwrap_or_default();
        return Err(format!("{name}'s {part:?} changed"));
    }
    for rec in &later {
        if rec.is_volatile() {
            return Err("a later command made a volatile read".into());
        }
        if let Some(r) = fast::conflict(&rec.reads, changed) {
            return Err(format!(
                "a later command read {}",
                fast::read_name(&r, changed)
            ));
        }
    }
    // The extensions the patch can apply: `declRangeExt`, by the edited constants' keys.
    let decl_range = decl_range_ext();
    let decl_range_fp = decl_range
        .as_ref()
        .map(|e| slean_record::keyed::ext_fp(&lean_types::compat::env_ext_name(e)));
    for ext in changed.exts.keys() {
        if Some(*ext) != decl_range_fp {
            let name = changed.names.get(ext).cloned().unwrap_or_default();
            return Err(format!("the extension {name} changed"));
        }
    }
    // The constants the edited commands added, the auxiliary ones their proofs' tasks added
    // included (`omega`'s `t._proof_1_1`, which the generations of the main environment do not
    // list): the same names in both runs, or the later commands are not given back.
    let base_gen = oc.state_before(i).env().const_gen().clone();
    let local = |s: &CmdState| crate::env::environment::local_constant_names(s.env());
    let base = local(&oc.state_before(i));
    let added =
        |s: &CmdState| -> std::collections::BTreeMap<String, lean_types::init::prelude::Name> {
            local(s)
                .into_iter()
                .filter(|(k, _)| !base.contains_key(k))
                .collect()
        };
    let (old_added, new_added) = (added(&oc.state_before(j)), added(new_state));
    if old_added.keys().ne(new_added.keys()) {
        return Err(
            "the edited commands' declarations differ (an auxiliary one added or removed)".into(),
        );
    }
    let mut names = rl::added_after(new_state.env(), &base_gen);
    for (k, n) in &new_added {
        if !names.iter().any(|m| name_string(m) == *k) {
            names.push(n.clone());
        }
    }
    // spec 043 FR5, until the kernel tells the theorems it unfolds: a later declaration's check
    // that reduced an edited proof (the old one) could fail with the new.
    for n in &names {
        let c = crate::env::environment::find_q(new_state.env().clone(), n.clone(), true);
        if let Some(c) = c.get()
            && let ConstantInfoView::ThmInfo { val } = c.view()
            && proof_may_reduce(new_state.env(), val.to_constant_val().r#type())
        {
            return Err(format!(
                "{}'s proof is of a proposition whose recursor reduces only on a constructor (a later check may have reduced it)",
                name_string(n)
            ));
        }
    }
    // The patch of a later command's state, the final one's (FR3), and in the language server
    // every spliced command's (FR12): the next version continues from the state of the command
    // before its edit, which must hold the edited constants as they are now.
    let decl_range_idx = {
        let ext = decl_range.clone().ok_or("no declRangeExt")?;
        ext.idx()
            .to_u64()
            .and_then(|i| usize::try_from(i).ok())
            .ok_or("declRangeExt's index")?
    };
    let module_doc_idx = ext_named("_private.Lean.DocString.Extension.0.Lean.moduleDocExt")
        .as_ref()
        .and_then(ext_idx);
    let dedup_idx = if effects.dedup_changed {
        Some(
            ext_named("_private.Lean.ExtraModUses.0.Lean.extraModUses")
                .as_ref()
                .and_then(ext_idx)
                .ok_or("no extraModUses")?,
        )
    } else {
        None
    };
    let (before_i, before_j) = (oc.state_before(i), oc.state_before(j));
    // In the language server, every spliced command's environments get their declaration ranges
    // patched (FR12): the later declarations' ones from prefix maps built once ([`RangeShift`]).
    let range_shift = if a.lsp.is_some() {
        Some(std::cell::RefCell::new(RangeShift::new(
            &before_j,
            &old_final,
            new_state,
            &names,
            decl_range_idx,
            dl,
        )?))
    } else {
        None
    };
    // The edited constants' declaration ranges, as the new run has them (the recordings' key
    // writes do not always tell a moved range: every added name is put in place), and the later
    // commands' ones moved by the edit's lines.
    let ranges = |env: lean_types::lean::environment::LeanEnvironment|
     -> Result<lean_types::lean::environment::LeanEnvironment, String> {
        if let Some(rs) = &range_shift
            && let Some(env) = rs.borrow_mut().patch(&env, decl_range_idx)?
        {
            return Ok(env);
        }
        let mut env = crate::env::environment::replace_map_keys(
            env,
            new_state.env(),
            decl_range_idx,
            &names,
        )?;
        if dl != 0 {
            env = crate::env::environment::map_later_values(
                env,
                before_j.env(),
                decl_range_idx,
                &|v| shift_ranges(v, dl),
            )?;
        }
        Ok(env)
    };
    let patch = |old: &CmdState| -> Result<CmdState, String> {
        let mut env = crate::env::environment::replace_local_constants(
            old.env().clone(),
            new_state.env(),
            &names,
        )?;
        env = ranges(env)?;
        // The later commands' module documentation, moved by the edit's lines.
        if dl != 0 {
            if let Some(idx) = module_doc_idx {
                env = crate::env::environment::map_later_list_entries(
                    env,
                    before_j.env(),
                    idx,
                    &|d| shift_module_doc(d, dl),
                )?;
            }
        }
        // The modules the edited commands now use beyond the imports' own (`extraModUses`), in
        // the place a run without the snapshot gives them.
        if let Some(idx) = dedup_idx {
            env = crate::env::environment::patch_dedup_list(
                env,
                before_i.env(),
                before_j.env(),
                new_state.env(),
                idx,
                &rl::same_obj,
            )?;
        }
        let quot_ctxts = patched_quot_ctxts(&before_j, new_state, old);
        Ok(old.clone().with_env(env).with_used_quot_ctxts(quot_ctxts))
    };
    let final_state = patch(&old_final)?;
    // The later commands' snapshots, the last one's state patched (in the language server each
    // one's, and each moved onto the new text), each linked to the next.
    // An info context's environment in the language server: the edited constants' declaration
    // ranges as the new run has them, and the later declarations' ones moved by the edit's lines,
    // as in the patched states (go-to-definition reads them there).
    let context_env = |env: &lean_types::lean::environment::LeanEnvironment|
     -> Result<lean_types::lean::environment::LeanEnvironment, String> { ranges(env.clone()) };
    let mut rebase = a.lsp.as_ref().map(|t| {
        crate::reuse::rebase::Rebase::new(
            spans[j].0,
            a.new_len as i64 - a.old_len as i64,
            dl,
            t.old_text.get(),
            t.new_text.get(),
            t.new_file_map.get(),
            Box::new(context_env),
        )
    });
    let mut next: Option<CommandParsedSnapshot> = None;
    for idx in (j..=last).rev() {
        let mut c = oc.cmds[idx].clone();
        if let Some(r) = rebase.as_mut() {
            c = r.command(&c)?;
            let state = if idx == last {
                final_state.clone()
            } else {
                patch(&oc.state_after(idx))?
            };
            c = with_cmd_state(c, r.cmd_state(&state)?);
        } else {
            if dl != 0 {
                c = shift_command(c, dl);
            }
            if idx == last {
                c = with_cmd_state(c, final_state.clone());
            }
        }
        if let Some(n) = next.take() {
            c = with_next(c, n);
        }
        next = Some(c);
    }
    // The declarations the later commands added, whose ranges the `.ilean` reads from their
    // commands' own environments ([`ilean_shift`]).
    let later_decls: HashSet<String> = match decl_range.as_ref().and_then(ext_idx) {
        Some(idx) if a.ilean && (a.old_len != a.new_len || dl != 0) => {
            crate::env::environment::later_keys(
                oc.state_after(last).env(),
                oc.state_before(j).env(),
                idx,
            )
            .iter()
            .map(|n| {
                slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
                    .as_str()
                    .to_string()
            })
            .collect()
        }
        _ => HashSet::new(),
    };
    log(&format!(
        "{}spliced {} later commands in {:.1} ms ({} constants patched)",
        a.label(),
        last + 1 - j,
        started.elapsed().as_secs_f64() * 1000.0,
        names.len()
    ));
    Ok((next.ok_or("no later command")?, later_decls))
}

/// spec 043 FR2: for the `.ilean` of a run that spliced later commands whose bytes the edit moved:
/// the byte of the new text where they start, the loaded text, which their info trees' positions
/// are in, the lines they moved by, and the declarations they added.
#[allow(clippy::type_complexity)]
pub fn ilean_shift() -> Option<(CommandParsedSnapshot, String, i64, HashSet<String>, u64)> {
    let armed_cell = ARMED.get();
    let armed = armed_cell.lock().unwrap_or_else(|e| e.into_inner());
    let a = armed.as_ref()?;
    let dl = fast::line_shift(&a.old_text, &a.new_text, &a.edit);
    // Lines can move with no byte moving: two lines joined with as many bytes as the break.
    if !a.spliced || (a.old_len == a.new_len && dl == 0) {
        return None;
    }
    // The loaded text's line where the spliced commands start (0-based, as LSP's).
    let old_cut = a.cut + a.old_len - a.new_len;
    let cut_line = a.old_text.as_bytes()[..old_cut.min(a.old_text.len())]
        .iter()
        .filter(|&&b| b == b'\n')
        .count() as u64;
    Some((
        a.spliced_head.as_ref()?.get().clone(),
        a.old_text.clone(),
        dl,
        a.later_decls.clone(),
        cut_line,
    ))
}

/// The quotation contexts of the final state `old_final`, with those the edited commands took in
/// the snapshot's run (in `old_after`, not in `new_after`) replaced by those they took now.
fn patched_quot_ctxts(
    old_after: &CmdState,
    new_after: &CmdState,
    old_final: &CmdState,
) -> lean_types::lean_std::data::tree_set::basic::TreeSet<Name> {
    use slean_rt::containers::TreeSetExt;
    use slean_rt::containers::name::quick_cmp;
    let (o, n) = (old_after.used_quot_ctxts(), new_after.used_quot_ctxts());
    let mut set = old_final.used_quot_ctxts().clone();
    set = o.foldl(set, |s, k| {
        if n.contains(quick_cmp, k) {
            s
        } else {
            s.erase(quick_cmp, k)
        }
    });
    n.foldl(set, |s, k| {
        if o.contains(quick_cmp, k) {
            s
        } else {
            s.insert(quick_cmp, k.clone())
        }
    })
}

/// spec 043 FR5, until the kernel reports what it unfolds: whether a later declaration's kernel
/// check may unfold a theorem of type `ty`, reducing its proof: `ty` concludes in an inductive
/// proposition whose recursor the kernel reduces only on a constructor, one with a single
/// constructor that has fields, and indices (`Acc`). A structure's recursor reduces by eta (`And`,
/// `Iff`, `WellFounded`), a single constructor's without fields K-like (`Eq`, `HEq`, `True`), and
/// an inductive proposition with several constructors eliminates only into propositions, whose
/// proofs a check never reduces.
fn proof_may_reduce(env: &lean_types::lean::environment::LeanEnvironment, ty: &Expr) -> bool {
    use lean_types::lean::declaration::{ConstructorValApi as _, InductiveValApi as _};
    let mut e = ty.clone();
    loop {
        let next = match e.view() {
            ExprView::ForallE { body, .. } => body.clone(),
            ExprView::Mdata { expr, .. } => expr.clone(),
            _ => break,
        };
        e = next;
    }
    loop {
        let next = match e.view() {
            ExprView::App { r#fn, .. } => r#fn.clone(),
            _ => break,
        };
        e = next;
    }
    let ExprView::Const { decl_name, .. } = e.view() else {
        return false;
    };
    let find = |n: &lean_types::init::prelude::Name| {
        crate::env::environment::find_q(env.clone(), n.clone(), true)
            .get()
            .cloned()
    };
    let Some(ind) = find(decl_name) else {
        return false;
    };
    let ConstantInfoView::InductInfo { val } = ind.view() else {
        return false;
    };
    let ctors: Vec<_> = val.ctors().iter().cloned().collect();
    if ctors.len() != 1 || val.num_indices().to_u64() == Some(0) {
        return false;
    }
    match find(&ctors[0]).as_ref().map(|c| c.view()) {
        Some(ConstantInfoView::CtorInfo { val }) => val.num_fields().to_u64() != Some(0),
        _ => true,
    }
}

/// Report text without each message's `file:line:column: ` (and `-line:column`) prefix.
fn strip_positions(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for line in s.split_inclusive('\n') {
        // `<file>:<line>:<col>[-<line>:<col>]: `: the prefix ends at the first `: ` after two
        // `:`-separated numbers.
        let rest = line
            .match_indices(": ")
            .map(|(i, _)| i)
            .find(|&i| {
                let head = &line[..i];
                let tail = head.rsplit(':').take(2).collect::<Vec<_>>();
                tail.len() == 2
                    && tail.iter().all(|t| {
                        let t = t.split('-').next().unwrap_or("");
                        !t.is_empty() && t.bytes().all(|b| b.is_ascii_digit())
                    })
            })
            .map(|i| &line[i + 2..]);
        out.push_str(rest.unwrap_or(line));
    }
    out
}

/// A name as text.
fn name_string(n: &lean_types::init::prelude::Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
        .as_str()
        .to_string()
}

/// Whether a node of the tree `t` (its children included) holds a linter message.
fn has_linter_message(t: &lean_types::lean::language::basic::SnapshotTree) -> bool {
    use lean_types::lean::language::basic::SnapshotTaskApi as _;
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    let log = t.element().diagnostics().msg_log().clone();
    let msgs = crate::data::vocab::message::reported_plus_unreported(log);
    let linted = msgs.foldl(false, |acc, m| {
        acc || crate::elab::linter::init::tag_entries::is_linter_message(m.data().clone())
    });
    linted
        || t.children()
            .iter()
            .any(|c| has_linter_message(&c.task().get()))
}

/// The options of the edited commands' last scope.
fn new_state_opts(s: &CmdState) -> lean_types::lean::data::options::Options {
    use lean_types::{List, ListApi as _};
    let _ = List::<Obj>::nil;
    match s.scopes().view() {
        lean_types::containers::ListView::Cons { head, .. } => head.opts().clone(),
        lean_types::containers::ListView::Nil => crate::lean_globals::lean::data::options::EMPTY
            .get()
            .clone(),
    }
}

/// An extension's index in the environments' extension arrays.
fn ext_idx(e: &EnvExtension<Obj>) -> Option<usize> {
    e.idx().to_u64().and_then(|i| usize::try_from(i).ok())
}

/// The registered extension named `name`.
fn ext_named(name: &str) -> Option<EnvExtension<Obj>> {
    let exts = lean_obj::LArray::<EnvExtension<Obj>>::from_obj(
        lean_obj::monad::LeanRef::<Obj>::new(
            crate::lean_globals::lean::environment::ENV_EXTENSIONS_REF
                .get()
                .clone(),
        )
        .map(|r| r.get())
        .unwrap_or_else(|| lean_obj::LArray::<Obj>::new().into_obj()),
    );
    exts.iter()
        .find(|e| {
            let n = lean_types::compat::env_ext_name(e);
            slean_init::core_data::init::data::to_string::name::name_to_string(n, true).as_str()
                == name
        })
        .cloned()
}

/// spec 043 FR12: the declaration ranges of a language-server splice's environments (every spliced
/// command's states, and its info contexts'), in each of `declRangeExt`'s two views ([`RangeView`]).
struct RangeShift {
    views: [RangeView; 2],
}

/// One view of [`RangeShift`]: the map of the environment before the later commands, the edited
/// constants' ranges as the new run has them; the later declarations in source order, their ranges
/// moved by the edit's lines; and the maps of the prefixes of them seen so far, each built from the
/// one before it. An environment's map that holds the base's keys and a prefix of the later ones
/// gets that prefix's map: N spliced commands cost N insertions, not N maps of the whole file
/// (500 later commands: 700 ms otherwise).
struct RangeView {
    base_size: usize,
    later: Vec<(lean_types::init::prelude::Name, Obj)>,
    prefixes: Vec<
        lean_types::lean_std::data::tree_map::basic::TreeMap<lean_types::init::prelude::Name, Obj>,
    >,
}

impl RangeShift {
    fn new(
        before: &CmdState,
        old_final: &CmdState,
        new_state: &CmdState,
        names: &[lean_types::init::prelude::Name],
        idx: usize,
        dl: i64,
    ) -> Result<RangeShift, String> {
        use lean_types::lean_std::data::tree_map::basic::TreeMap;
        use slean_rt::containers::TreeMapExt as _;
        type M = TreeMap<lean_types::init::prelude::Name, Obj>;
        let cmp = slean_rt::containers::name::quick_cmp;
        // Each view's map of an environment (`None`: the extension is not there).
        let maps = |env: &lean_types::lean::environment::LeanEnvironment| -> Result<[Option<M>; 2], String> {
            let mut out: [Option<M>; 2] = [None, None];
            crate::env::environment::map_name_map_state(env.clone(), idx, &mut |checked, m| {
                out[checked as usize] = Some(m.clone());
                Ok(None)
            })?;
            Ok(out)
        };
        let (b, f, n) = (
            maps(before.env())?,
            maps(old_final.env())?,
            maps(new_state.env())?,
        );
        let mut views = Vec::new();
        for v in 0..2 {
            let (Some(bm), Some(fm), Some(nm)) = (b[v].clone(), f[v].clone(), n[v].clone()) else {
                return Err("declRangeExt is missing from a view".into());
            };
            let mut base = bm.clone();
            for k in names {
                base = match nm.get(cmp, k) {
                    Some(x) => base.insert(cmp, k.clone(), x.clone()),
                    None => base.erase(cmp, k),
                };
            }
            let mut later: Vec<((u64, u64), lean_types::init::prelude::Name, Obj)> =
                fm.foldl(Vec::new(), |mut acc, k, x| {
                    if !bm.contains(cmp, k) {
                        acc.push((range_start(x), k.clone(), shift_ranges(x, dl)));
                    }
                    acc
                });
            later.sort_by_key(|e| e.0);
            views.push(RangeView {
                base_size: base.size(),
                later: later.into_iter().map(|(_, k, x)| (k, x)).collect(),
                prefixes: vec![base],
            });
        }
        let [p, c]: [RangeView; 2] = views.try_into().map_err(|_| "two views".to_string())?;
        Ok(RangeShift { views: [p, c] })
    }

    /// `env` with its declaration ranges patched from the prefix maps, or `None` when one of its
    /// views holds other keys than the base's and a prefix of the later ones (the caller patches it
    /// in full).
    fn patch(
        &mut self,
        env: &lean_types::lean::environment::LeanEnvironment,
        idx: usize,
    ) -> Result<Option<lean_types::lean::environment::LeanEnvironment>, String> {
        let mut ok = true;
        let views = &mut self.views;
        let env =
            crate::env::environment::map_name_map_state(env.clone(), idx, &mut |checked, m| {
                let r = views[checked as usize].map_for(m);
                ok &= r.is_some();
                Ok(r)
            })?;
        Ok(ok.then_some(env))
    }
}

impl RangeView {
    fn map_for(
        &mut self,
        m: &lean_types::lean_std::data::tree_map::basic::TreeMap<
            lean_types::init::prelude::Name,
            Obj,
        >,
    ) -> Option<
        lean_types::lean_std::data::tree_map::basic::TreeMap<lean_types::init::prelude::Name, Obj>,
    > {
        use slean_rt::containers::TreeMapExt as _;
        let cmp = slean_rt::containers::name::quick_cmp;
        let p = m.size().checked_sub(self.base_size)?;
        if p > self.later.len() || !self.later[..p].iter().all(|(k, _)| m.contains(cmp, k)) {
            return None;
        }
        while self.prefixes.len() <= p {
            let q = self.prefixes.len() - 1;
            let (k, x) = self.later[q].clone();
            let next = self.prefixes[q].clone().insert(cmp, k, x);
            self.prefixes.push(next);
        }
        Some(self.prefixes[p].clone())
    }
}

/// A `DeclarationRanges`' start, as (line, column): the order of the declarations in the text.
fn range_start(v: &Obj) -> (u64, u64) {
    use lean_types::lean::data::declaration_range::{
        DeclarationRangeApi as _, DeclarationRanges, DeclarationRangesApi as _,
    };
    use lean_types::lean::data::position::PositionApi as _;
    let p = DeclarationRanges::cast_ref(v).range().pos();
    (
        p.line().to_u64().unwrap_or(u64::MAX),
        p.column().to_u64().unwrap_or(u64::MAX),
    )
}

/// `p` moved down by `dl` lines.
fn shift_pos(
    p: &lean_types::lean::data::position::Position,
    dl: i64,
) -> lean_types::lean::data::position::Position {
    use lean_types::lean::data::position::PositionApi as _;
    let line = p.line().to_u64().unwrap_or(0) as i64 + dl;
    p.clone()
        .with_line(lean_obj::Nat::from_u64(line.max(0) as u64))
}

/// `DeclarationRanges` moved down by `dl` lines.
fn shift_ranges(v: &Obj, dl: i64) -> Obj {
    use lean_types::lean::data::declaration_range::{
        DeclarationRange, DeclarationRangeApi as _, DeclarationRanges, DeclarationRangesApi as _,
    };
    let r = |d: &DeclarationRange| {
        d.clone()
            .with_pos(shift_pos(d.pos(), dl))
            .with_end_pos(shift_pos(d.end_pos(), dl))
    };
    let v = DeclarationRanges::cast_ref(v);
    let range = r(v.range());
    let sel = r(v.selection_range());
    v.clone()
        .with_range(range)
        .with_selection_range(sel)
        .into_obj()
}

/// A `ModuleDoc` (its text, then its `DeclarationRange`) moved down by `dl` lines.
fn shift_module_doc(d: &Obj, dl: i64) -> Obj {
    use lean_types::lean::data::declaration_range::{DeclarationRange, DeclarationRangeApi as _};
    let Some(c) = d.ctor() else {
        return d.clone();
    };
    let [text, range] = c.fields() else {
        return d.clone();
    };
    let range = DeclarationRange::cast_ref(range);
    let moved = range
        .clone()
        .with_pos(shift_pos(range.pos(), dl))
        .with_end_pos(shift_pos(range.end_pos(), dl));
    lean_obj::Obj::new_ctor(0, [text.clone(), moved.into_obj()], 0).finish()
}

/// A message moved down by `dl` lines.
fn shift_message(
    m: &lean_types::lean::message::BaseMessage<lean_types::lean::message::MessageData>,
    dl: i64,
) -> lean_types::lean::message::BaseMessage<lean_types::lean::message::MessageData> {
    use lean_types::lean::message::BaseMessageApi as _;
    let pos = shift_pos(m.pos(), dl);
    let end = m.end_pos().get().map(|p| shift_pos(p, dl));
    m.clone()
        .with_pos(pos)
        .with_end_pos(LOption::from_option(end))
}

/// A message log moved down by `dl` lines.
pub(crate) fn shift_log(
    log: &lean_types::lean::message::MessageLog,
    dl: i64,
) -> lean_types::lean::message::MessageLog {
    use lean_types::lean::data::persistent_array::PersistentArray;
    use lean_types::lean::message::{BaseMessage, MessageData, MessageLogApi as _};
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    let shift = |a: &PersistentArray<BaseMessage<MessageData>>| {
        a.foldl(PersistentArray::empty(), |acc: PersistentArray<_>, m| {
            acc.push(shift_message(m, dl))
        })
    };
    let reported = shift(log.reported());
    let unreported = shift(log.unreported());
    log.clone()
        .with_reported(reported)
        .with_unreported(unreported)
}

/// A snapshot whose messages moved down by `dl` lines (its interactive diagnostics, a cache of
/// them, dropped).
pub(crate) fn shift_snapshot(
    s: &lean_types::lean::language::basic::Snapshot,
    dl: i64,
) -> lean_types::lean::language::basic::Snapshot {
    use lean_types::lean::language::basic::{DiagnosticsApi as _, SnapshotApi as _};
    let d = s.diagnostics().clone();
    let log = shift_log(d.msg_log(), dl);
    s.clone().with_diagnostics(
        d.with_msg_log(log)
            .with_interactive_diags_ref_q(LOption::none()),
    )
}

/// A snapshot tree whose messages moved down by `dl` lines.
fn shift_tree(
    t: &lean_types::lean::language::basic::SnapshotTree,
    dl: i64,
) -> lean_types::lean::language::basic::SnapshotTree {
    use lean_types::lean::language::basic::{
        SnapshotTaskApi as _, SnapshotTree, SnapshotTreeApi as _,
    };
    let children: Vec<_> = t
        .children()
        .iter()
        .map(|c| {
            let moved = shift_tree(&c.task().get(), dl);
            c.clone().with_task(lean_types::Task::pure(moved))
        })
        .collect();
    SnapshotTree::mk(
        shift_snapshot(t.element(), dl),
        lean_obj::LArray::from_vec(children),
    )
}

/// A later command's snapshots, every message moved down by `dl` lines.
fn shift_command(c: CommandParsedSnapshot, dl: i64) -> CommandParsedSnapshot {
    use lean_types::lean::language::basic::{
        DynamicSnapshot, DynamicSnapshotApi as _, SnapshotLeaf, SnapshotLeafApi as _,
        SnapshotTaskApi as _,
    };
    let c = {
        let s = shift_snapshot(c.to_snapshot(), dl);
        c.with_to_snapshot(s)
    };
    let e = c.elab_snap().clone();
    let e = {
        let s = shift_snapshot(e.to_snapshot(), dl);
        e.with_to_snapshot(s)
    };
    // The elaborator's own snapshots, through their tree: a dynamic snapshot keeps its value and
    // reports the moved tree.
    let es = e.elab_snap().clone();
    let dynv: DynamicSnapshot = es.task().get().clone();
    let tree = lean_types::lean::language::basic::SnapshotTree::from_obj(
        lean_obj::closure::Closure::cast_ref(dynv.to_snapshot_tree_m())
            .apply1(crate::elab::language::basic::default_transform().into_obj()),
    );
    let moved = shift_tree(&tree, dl);
    let tree_fn =
        lean_obj::closure::Closure::from_fn_with(vec![moved.into_obj()], 1, |caps, args| {
            let t = lean_types::lean::language::basic::SnapshotTree::cast_ref(&caps[0]).clone();
            let trans =
                lean_types::lean::language::basic::SnapshotTreeTransform::cast_ref(&args[0]);
            crate::elab::language::basic::tree_transform(t, trans)
        });
    let dynv = DynamicSnapshot::mk(dynv.val().clone(), Value::from_obj(tree_fn.into_obj()));
    let es = es.with_task(lean_types::Task::pure(dynv));
    let rs = e.result_snap().clone();
    let r: CommandResultSnapshot = rs.task().get().clone();
    let r = {
        let s = shift_snapshot(r.to_snapshot(), dl);
        r.with_to_snapshot(s)
    };
    let rs = rs.with_task(lean_types::Task::pure(r));
    let is = e.info_tree_snap().clone();
    let leaf: SnapshotLeaf = is.task().get().clone();
    // A one-field structure: the leaf is its snapshot.
    let leaf = SnapshotLeaf::from_obj(shift_snapshot(leaf.to_snapshot(), dl).into_obj());
    let is = is.with_task(lean_types::Task::pure(leaf));
    let ps = e.report_snap().clone();
    let pt = shift_tree(&ps.task().get(), dl);
    let ps = ps.with_task(lean_types::Task::pure(pt));
    c.with_elab_snap(
        e.with_elab_snap(es)
            .with_result_snap(rs)
            .with_info_tree_snap(is)
            .with_report_snap(ps),
    )
}

/// `declRangeExt`, as an environment extension.
fn decl_range_ext() -> Option<EnvExtension<Obj>> {
    use lean_types::lean::env_extension::{
        MapDeclarationExtension, MapDeclarationExtensionApi as _,
    };
    let ext = crate::lean_globals::lean::declaration_range::DECL_RANGE_EXT
        .get()
        .clone();
    let pext = MapDeclarationExtension::<Obj>::cast_ref(ext.as_obj())
        .to_persistent_env_extension()
        .clone();
    Some(::lean_obj::retype(pext.to_env_extension().clone()))
}

/// `cmd` with its result's command state `s`.
fn with_cmd_state(cmd: CommandParsedSnapshot, s: CmdState) -> CommandParsedSnapshot {
    let elab = cmd.elab_snap().clone();
    let rs = elab.result_snap().clone();
    let r: CommandResultSnapshot = rs.task().get().clone();
    let r = r.with_cmd_state(s);
    let rs = rs.with_task(lean_types::Task::pure(r));
    cmd.with_elab_snap(elab.with_result_snap(rs))
}

/// `cmd` followed by `next`.
fn with_next(cmd: CommandParsedSnapshot, next: CommandParsedSnapshot) -> CommandParsedSnapshot {
    let t: Option<SnapshotTask<CommandParsedSnapshot>> = cmd.next_cmd_snap_q().get().cloned();
    let Some(t) = t else {
        return cmd;
    };
    let t = t.with_task(lean_types::Task::pure(next));
    cmd.with_next_cmd_snap_q(LOption::some(t))
}
