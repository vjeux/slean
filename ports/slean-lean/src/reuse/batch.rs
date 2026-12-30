//! spec 043: early cut-off of a batch run with `--incr-load` (FR1–FR4). A run that saves a
//! snapshot (`--incr-save`) records every command's reads (spec 031 FR88, the tasks it spawns
//! included) and stores them beside the snapshot, with the text it processed ([`save`]). A run
//! that loads the snapshot ([`arm`]) reuses the commands before the edit (Lean's own reuse) and
//! elaborates the edited commands again; when the first command after them is reached, it
//! decides ([`try_splice`]) whether the later commands read anything the edited commands changed
//! (the language server's decisions, spec 031 FR99, in [`crate::reuse::fast`] and
//! [`crate::reuse::lean`]). Those before the first that did are not elaborated: their snapshots
//! are the loaded ones, the state after them the loaded one patched by what the edited commands
//! changed (FR3), and the run elaborates on from there. The end of the input is always
//! elaborated: its linters read the whole file.
//!
//! What the first version patches: the bodies of the constants the edited commands added (a
//! proof edited), and their entries in `declRangeExt`. An edit that moves later lines, changes
//! the set of constants, an extension other than `declRangeExt` or anything
//! else declines: the later commands are elaborated as Lean elaborates them. `SLEAN_LOG=incr`
//! says what was decided and why.
//!
//! The language server's file worker arms the same cut-off of each new version against the version
//! it last reported ([`arm_kept`], spec 043 FR12): the spliced commands are then moved onto the new
//! text ([`crate::reuse::rebase`]) and each one's state is patched, not only the last one's, since
//! the next version continues from them.

use crate::env::extra_mod_uses::noted_between;
use crate::reuse::rebase::Rebase;
use crate::reuse::shift::{LOST, Said, Shift};
use crate::reuse::{fast, lean as rl};
use lean_obj::session::SessionLocal;
use lean_obj::{Nat, Obj, Shared, Value};
use lean_types::Option as LOption;
use lean_types::init::meta_types::NameGenerator;
use lean_types::init::prelude::Name;
use lean_types::lean::elab::command::State as CmdState;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::language::basic::{SnapshotTask, SnapshotTree};
use lean_types::lean::language::lean::LeanProcessingContextApi;
use lean_types::lean::language::lean::types::{
    CommandParsedSnapshot, CommandResultSnapshot, HeaderParsedSnapshot,
};
use lean_types::lean::message::{BaseMessage, MessageData};
use lean_types::prelude::*;
use slean_base::names::{self, NameLit};
use slean_base::sync::Mutex;
use slean_record::{CollectedCommand, Fp, Read, Recording};
use slean_rt::observe::Effect;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

/// The recordings file's first bytes: `<snapshot>.rec` holds the text the snapshot's run
/// processed, then each command's recording by the byte where the command starts.
const MAGIC: &[u8; 8] = b"SLINCR04";

pub(super) fn log(what: &str) {
    slean_base::logln!("incr", "slean incr: {what}");
}

/// The reads slean's ports do not make themselves, from now on: the files a run reads through I/O
/// and the processes it spawns ([`record_effect`]), and what Lean code reads of global references,
/// and of the environment through its tasks and its fields (spec 031 FR88, spec 043 FR19, FR20; FR13:
/// for a run that sinks its reads of its imports' state too). Before the process compiles any code.
pub fn install_read_hooks() {
    static ON: crate::sync::Once = crate::sync::Once::new();
    ON.call_once(|| {
        slean_rt::observe::set_effect_hook(record_effect);
        slean_rt::observe::set_reads_hook(crate::env::raw_fields::read_of_the_file);
        slean_rt::cell_reads::set_hooks(slean_rt::cell_reads::Hooks {
            read: slean_record::cells::read,
            written: slean_record::cells::written,
            shared: slean_record::cells::shared,
            asked: slean_record::cells::asked,
            changed: slean_record::cells::changed,
            lock: slean_record::cells::lock,
        });
        crate::env::environment::record_task_reads();
        crate::env::raw_fields::watch_recording();
        slean_base::numbers::set(slean_base::numbers::Notes {
            from: slean_record::numbers_looked_for,
            shows: slean_record::a_number_shows,
            looked: slean_record::numbers_looked_at,
        });
    });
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
    install_read_hooks();
    let (capture, enter, exit, release) = slean_record::task_context_hooks();
    slean_rt::task_context::set_task_context_hooks(slean_rt::task_context::TaskContextHooks {
        capture,
        enter,
        exit,
        release,
    });
    slean_record::collect_commands(true);
}

/// spec 043 FR3: a file or directory the command being elaborated read through I/O, a process it
/// spawned or anything else it reached outside Lean: a read of the command's recording that its
/// text and imports do not determine, so that it is elaborated again when it stands after the edit.
fn record_effect(e: Effect<'_>) {
    if !slean_record::recording_enabled() {
        return;
    }
    match e {
        Effect::Read(p) => {
            slean_record::record(
                Read::IoFile {
                    path: slean_base::hash::murmur64a(p, 0) as slean_record::Fp,
                },
                0,
            );
        }
        Effect::Spawn => slean_record::record(Read::Volatile, 0),
        // What a run reaches outside its commands (its options' environment variables, the clock
        // its profile reads) is no command's.
        Effect::Other if slean_record::active() => slean_record::record(Read::Volatile, 0),
        Effect::Other => {}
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
fn collected_for(pos: u64, syntax: slean_record::Fp) -> Option<Arc<Recording>> {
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
fn recordings(text: &str, snap: &HeaderParsedSnapshot) -> Option<Vec<(u64, Arc<Recording>)>> {
    let cmds = rl::commands(snap)?;
    let spans = cmds.spans(text.len());
    let armed_cell = ARMED.get();
    let armed = armed_cell.lock().unwrap_or_else(|e| e.into_inner());
    let mut out = Vec::new();
    for (c, &(start, end)) in cmds.cmds.iter().zip(&spans) {
        let pos = start as u64;
        let fp = slean_record::syntax_fp_of(c.stx().as_obj());
        let r = collected_for(pos, fp).or_else(|| {
            // Before the edit: the same text at the same place. (A run that spliced the commands
            // after it saves nothing, [`save_allowed`].)
            let a = armed.as_ref().filter(|a| end <= a.edit.start)?;
            a.recs.get(&pos).cloned()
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
        Some(a) if a.spliced.is_some() => {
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
const ROOT_TAG: &str = "slean-incr-recordings-2";

/// The root a snapshot region is saved with: Lean's `IncrSnapshot` `snapshot` and, when there are
/// any, the recordings `bytes` ([`encode`]), beside it.
pub fn wrap_root(snapshot: Obj, bytes: Option<Vec<u8>>) -> Obj {
    match bytes {
        None => snapshot,
        Some(b) => beside_root(
            snapshot,
            ROOT_TAG,
            lean_obj::LByteArray::from_slice(&b).into_obj(),
        ),
    }
}

/// The `IncrSnapshot` of a snapshot region's root, its recordings kept for [`arm`] when it has
/// any ([`wrap_root`]).
pub fn unwrap_root(root: Obj) -> Obj {
    match split_root(&root, ROOT_TAG) {
        Some((snapshot, bytes)) => {
            let b = lean_obj::LByteArray::cast_ref(&bytes).as_slice().to_vec();
            *LOADED.get().lock().unwrap_or_else(|e| e.into_inner()) = Some(b);
            snapshot
        }
        None => root,
    }
}

/// The root `(root, (tag, more))`: `more` beside a snapshot region's `root`.
pub fn beside_root(root: Obj, tag: &str, more: Obj) -> Obj {
    let more = lean_types::Prod::<lean_obj::LString, Obj>::new(lean_obj::LString::new(tag), more);
    lean_types::Prod::<Obj, Obj>::new(root, more.into_obj()).into_obj()
}

/// The root and what [`beside_root`] put beside it under `tag`; `None` where nothing is. An `IncrSnapshot`'s second field
/// is an array of numbers, never a pair whose first field is a string.
pub fn split_root(root: &Obj, tag: &str) -> Option<(Obj, Obj)> {
    let c = root.ctor()?;
    let [inner, more] = c.fields() else {
        return None;
    };
    let c = more.ctor()?;
    let [its, more] = c.fields() else {
        return None;
    };
    let is = its.is_string() && lean_obj::LString::cast_ref(its).as_str() == tag;
    is.then(|| (inner.clone(), more.clone()))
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
fn load() -> Option<(String, Recordings)> {
    let bytes = LOADED
        .get()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .take()?;
    parse(&bytes)
}

/// The text and the recordings of a snapshot's recordings section ([`encode`]).
fn parse(bytes: &[u8]) -> Option<(String, Recordings)> {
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
        recs.insert(pos, Arc::new(Recording::decode(&mut input)?));
    }
    Some((text, recs))
}

/// A version's commands' recordings, by where each command starts.
pub(crate) type Recordings = HashMap<u64, Arc<Recording>>;

/// A run's cut-off, armed by [`arm`] and taken by [`try_splice`].
struct Armed {
    old_text: String,
    new_text: String,
    old_snap: Shared<HeaderParsedSnapshot>,
    recs: Arc<Recordings>,
    edit: fast::Edit,
    /// The language server's splice ([`arm_kept`]).
    lsp: Option<LspVersion>,
    /// The edited commands, `first..after` among the old text's commands.
    first: usize,
    after: usize,
    /// Where the later commands start in the new text, if the edited ones end where they did: the command `after` and all behind it.
    starts: Vec<usize>,
    old_len: usize,
    new_len: usize,
    /// Whether [`try_splice`] already decided.
    decided: bool,
    /// The later commands it spliced, if it did.
    spliced: Option<SplicedCommands>,
}

impl Armed {
    /// Where the first later command starts in the new text.
    fn cut(&self) -> usize {
        self.starts[0]
    }

    /// The commands up to the later one that starts at `at` in the new text count as edited. Whether there's such a one.
    fn go_on_from(&mut self, at: usize) -> bool {
        let Ok(more) = self.starts.binary_search(&at) else {
            return false;
        };
        self.after += more;
        self.starts.drain(..more);
        true
    }
}

/// Where the commands with the byte ranges `spans` of a text of `old` bytes start in one of `new` bytes, which differs above them. `None`
/// where that's no place.
fn starts_now(spans: &[(usize, usize)], old: usize, new: usize) -> Option<Vec<usize>> {
    let now = |&(start, _): &(usize, usize)| (start + new).checked_sub(old);
    spans.iter().map(now).collect()
}

/// The later commands a splice gave back.
struct SplicedCommands {
    /// The first, as the run's chain holds it.
    head: Shared<CommandParsedSnapshot>,
    /// How many.
    count: usize,
    /// Where their lines went.
    shift: Shift,
    /// The generators of fresh names before the edited commands, and behind them as it was and is now.
    numbers: [Shared<NameGenerator>; 3],
}

/// What [`try_splice`] gives the run: the spliced commands, linked, and what it elaborates the
/// command after them with.
pub struct Splice {
    pub head: CommandParsedSnapshot,
    /// The parser's state and the command state after the spliced commands.
    pub parser_state: lean_types::lean::parser::module::ModuleParserState,
    pub cmd_state: CmdState,
    /// Every command before it, the latest first.
    pub rev_cmds: lean_types::List<lean_types::init::prelude::Syntax>,
}

/// The version of the language server's that a cut-off is armed for: its text, as an object, and its number, which the log
/// names (`xtask lsp-replay` reads it).
struct LspVersion {
    text: Shared<lean_obj::LString>,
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

/// spec 043 FR12: arms the language server's cut-off of a new version, `new_text` (its file map
/// `new_file_map`), against the version the file worker kept: `old_snap` processing `old_text`
/// (its file map `old_file_map`), with its commands' recordings `recs` by position, and `e` the edit between them.
pub fn arm_kept(
    old_snap: &HeaderParsedSnapshot,
    old_file_map: &lean_types::lean::data::position::FileMap,
    recs: Arc<Recordings>,
    new_file_map: &lean_types::lean::data::position::FileMap,
    e: fast::Edit,
    version: u64,
) {
    use lean_types::lean::data::position::FileMapApi as _;
    let old_text = old_file_map.source().as_str().to_string();
    let new_text = new_file_map.source().as_str().to_string();
    *ARMED.get().lock().unwrap_or_else(|e| e.into_inner()) = None;
    let Some(oc) = rl::commands(old_snap) else {
        log("the kept version has no commands");
        return;
    };
    let spans = oc.spans(old_text.len());
    let Some((first, after)) = fast::edited_commands(&spans, &e) else {
        return;
    };
    let Some(starts) = starts_now(&spans[after..], old_text.len(), new_text.len()) else {
        return;
    };
    log(&format!(
        "version {version}: armed (language server): commands {first}..{after} of {} edited, the later ones from byte {}",
        oc.cmds.len(),
        starts[0]
    ));
    *ARMED.get().lock().unwrap_or_else(|e| e.into_inner()) = Some(Armed {
        old_len: old_text.len(),
        new_len: new_text.len(),
        new_text,
        old_text,
        old_snap: Shared::new(old_snap.clone()),
        recs,
        edit: e,
        lsp: Some(LspVersion {
            text: Shared::new(new_file_map.source().clone()),
            version,
        }),
        first,
        after,
        starts,
        decided: false,
        spliced: None,
    });
}

/// spec 043 FR1: arms the cut-off of a run that loaded the snapshot `old_snap` to process
/// `new_text`, when the snapshot holds its recordings and the edit has later commands.
pub fn arm(old_snap: &HeaderParsedSnapshot, new_text: &str) {
    let Some((old_text, recs)) = load() else {
        log("no recordings in the snapshot: no cut-off");
        return;
    };
    crate::env::raw_fields::loaded_a_snapshot();
    // spec 043 FR19: this process has the references as the initializers left them, not as the snapshot's
    // commands did. A later command may have read one as they did (a builtin registry through a port,
    // which tells no one): each is elaborated again, as stock Lean's is.
    if recs.values().any(|r| r.wrote_a_cell()) {
        log("a command of the snapshot wrote a global reference: no cut-off");
        return;
    }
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
    let Some(starts) = starts_now(&spans[after..], old_text.len(), new_text.len()) else {
        log("no cut");
        return;
    };
    log(&format!(
        "armed: commands {first}..{after} of {} edited, the later ones from byte {}",
        oc.cmds.len(),
        starts[0]
    ));
    *ARMED.get().lock().unwrap_or_else(|e| e.into_inner()) = Some(Armed {
        old_len: old_text.len(),
        new_len: new_text.len(),
        new_text: new_text.to_string(),
        old_text,
        old_snap: Shared::new(old_snap.clone()),
        recs: Arc::new(recs),
        edit: e,
        lsp: None,
        first,
        after,
        starts,
        decided: false,
        spliced: None,
    });
}

/// spec 043 FR1: at the start of the command that `parser_state` stands before in the new text, which `ctx` holds, after
/// the edited commands left `cmd_state`, the later commands' snapshots taken from the loaded
/// snapshot (the last one's state patched, FR3) up to the first that read what the edited commands
/// changed, with what the run elaborates on with; `None` to elaborate every later command.
/// `edited` holds the commands before, the latest first; `next` makes the task of the command after
/// the spliced ones, given where it starts.
pub fn try_splice(
    parser_state: &lean_types::lean::parser::module::ModuleParserState,
    cmd_state: &CmdState,
    ctx: &lean_types::lean::language::lean::LeanProcessingContext,
    edited: &lean_types::List<lean_types::init::prelude::Syntax>,
    next: impl FnOnce(&lean_types::init::prelude::PosRaw) -> SnapshotTask<CommandParsedSnapshot>,
) -> Option<Splice> {
    use lean_types::lean::data::position::FileMapApi as _;
    let file_map = ctx.to_processing_context().to_input_context().file_map();
    // The armed cut-off is taken out for the decision, which may wait for the edited commands'
    // recordings: the language server arms the next version meanwhile without waiting for it.
    let mut a = {
        let armed_cell = ARMED.get();
        let mut armed = armed_cell.lock().unwrap_or_else(|e| e.into_inner());
        let a = armed.as_mut()?;
        // The language server armed the cut-off of the version whose text is this object: a run of
        // an earlier one, which the server goes on processing until it cancels it, splices nothing.
        if let Some(t) = &a.lsp
            && !t.text.get().as_obj().ptr_eq(file_map.source().as_obj())
        {
            return None;
        }
        // (Behind a command that doesn't parse the next one starts where the parser gave up. Both versions stand between the same two
        // commands again at the earliest behind that next one, which counts as edited, too.)
        let at = parser_state.pos().byte_idx().to_small()?;
        if a.decided || !a.go_on_from(at) {
            return None;
        }
        armed.take()?
    };
    a.decided = true;
    let r = match splice(&a, parser_state, cmd_state, ctx, edited, next) {
        Ok((s, spliced)) => {
            a.spliced = Some(spliced);
            Some(s)
        }
        // (behind the next command, perhaps)
        Err(why) if why == rl::PARSED_OTHERWISE => {
            a.decided = false;
            None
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

/// Waits until the commands whose syntax is `stxs`, all of which ended, do nothing any more: a task of theirs, a kernel check or a
/// linter, may still run when the next command starts, and write a global reference. `Err` after `wait`, once `superseded`, and at
/// once when one has no recording: a command's frame is collected when it ends, one a splice gave back has the recording it had, and
/// no later wait would give it one.
pub(crate) fn settle(
    stxs: &[Obj],
    wait: std::time::Duration,
    superseded: impl Fn() -> bool,
) -> Result<(), String> {
    let deadline = std::time::Instant::now() + wait;
    loop {
        let settled = with_stash(|stash| {
            let mine: Option<Vec<&CollectedCommand>> = stxs
                .iter()
                .map(|stx| stash.iter().find(|c| c.is_for(stx)))
                .collect();
            let mine = mine.ok_or("an edited command was not recorded")?;
            Ok::<_, String>(mine.iter().all(|c| c.settled()))
        })?;
        if settled {
            return Ok(());
        }
        if std::time::Instant::now() > deadline {
            return Err("an edited command's recording did not settle".into());
        }
        if superseded() {
            return Err("a newer version superseded it".into());
        }
        std::thread::sleep(std::time::Duration::from_millis(1));
    }
}

/// Why the later command whose text is the bytes `at` of the loaded text and whose snapshots are `tree`, its messages
/// printed as `printed`, changes with its place in the file, which the edit moved as `shift` says, so that it
/// must be elaborated again though it read nothing the edit changed.
fn changed_by_its_place(
    a: &Armed,
    shift: Shift,
    tree: &SnapshotTree,
    at: (usize, usize),
    printed: &rl::Printed,
) -> Option<&'static str> {
    let shown = printed.text.as_str();
    // `recordLints` gives a command's linter message from a task its elaboration opened (an
    // asynchronous linter's) the position of that task's syntax, read with the new text's file
    // map: the loaded syntax's positions, moved by the edit, would give it another. Only a batch
    // run writing an `.olean` records lints; the language server's spliced syntax is moved.
    let moved = shift.moved(a.old_len, a.new_len);
    if a.lsp.is_none() && moved.bytes && has_linter_message(tree) {
        return Some("has a linter message and the edit moved its text");
    }
    if printed.names_a_place {
        return Some("has a message with a place in the file and the edit moved its text");
    }
    if shift.is_none() {
        return None;
    }
    if shift.said_by(&a.old_text, at).tree(tree).is_none() {
        return Some("has a message outside its own lines and lines moved");
    }
    // (a name that carries lines: a `sorry`'s tag, also in the declaration it is in)
    if rl::shows_positions(shown) {
        return Some("shows a name with a position and lines moved");
    }
    // Their own positions apart (a short file's line numbers are near its line count).
    if rl::shows_line_count(&strip_positions(shown), &a.old_text) {
        return Some("may show the file's line count and lines moved");
    }
    None
}

/// The decision and the splice ([`try_splice`]).
fn splice(
    a: &Armed,
    parser_state: &lean_types::lean::parser::module::ModuleParserState,
    new_state: &CmdState,
    ctx: &lean_types::lean::language::lean::LeanProcessingContext,
    edited: &lean_types::List<lean_types::init::prelude::Syntax>,
    next: impl FnOnce(&lean_types::init::prelude::PosRaw) -> SnapshotTask<CommandParsedSnapshot>,
) -> Result<(Splice, SplicedCommands), String> {
    use crate::elab::command_linters::before_linters;
    use crate::elab::language::lean::main::{GivenBack, lint_again};
    let started = std::time::Instant::now();
    let file_map = ctx.to_processing_context().to_input_context().file_map();
    let old_snap = a.old_snap.get();
    let oc = rl::commands(old_snap).ok_or("the snapshot has no commands")?;
    let spans = oc.spans(a.old_len);
    // `edited` holds the commands before the cut, the latest first.
    let above: Vec<&lean_types::init::prelude::Syntax> = edited.iter().collect();
    let i = oc.begin(above.into_iter().rev()).min(a.first);
    let j = a.after;
    let last = oc.cmds.len() - 1;
    if j > last {
        return Err("no command after the edit".into());
    }
    // Every later line moves by as many lines as the edit adds, its columns kept.
    let shift = Shift::of(&a.old_text, &a.new_text, &a.edit, spans[i].0, spans[j].0)?;
    if !crate::reuse::left::parses_alike([oc.parser_before(j), parser_state]) {
        return Err(rl::PARSED_OTHERWISE.into());
    }
    // The new edited commands, once they and their kernel checks are done: those whose syntax was
    // collected (a version the language server cancelled may have left frames of its own commands at the same positions), all of them.
    let _ = new_state.env().checked().get();
    // Those of them that start at or after the first edited command's start are the edited ones, each matched to the frame
    // of its own elaboration by its syntax (a version cancelled midway may have left a frame for the same text at the same
    // position, missing the reads it never made).
    let mut wanted: Vec<lean_obj::Obj> = Vec::new();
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
        if (p as usize) < a.cut() {
            wanted.push(stx.as_obj().clone());
        }
    }
    let wait = std::time::Duration::from_secs(5);
    settle(&wanted, wait, slean_rt::session::interrupted)?;
    let mut effects = rl::changes(
        &oc.state_before(i),
        &oc.state_before(j),
        new_state,
        shift.moved(a.old_len, a.new_len),
    )?;
    // The later commands' states hold the edited commands' `variable` binders and attributes as the earlier version elaborated them: one that
    // stands elsewhere now would reach the next version's commands. Those behind the edit go with what's below it.
    let delta = a.new_len as i64 - a.old_len as i64;
    let from = [spans[j].0, a.edit.old_end].into_iter().find(|&from| {
        let as_it_is = Box::new(|env: &LeanEnvironment, _| Ok(env.clone()));
        let mut moved = Rebase::new(from, delta, shift, &a.old_text, file_map, as_it_is);
        let was = moved.scopes(&oc.state_before(j));
        !rl::scope_syntax_moved(was.scopes(), new_state.scopes())
    });
    let from = from.ok_or("a variable or attribute of the edited commands moved")?;
    effects.changed.loaded = a.lsp.is_none();
    effects.changed.given_back = true;
    let changed = &effects.changed;
    // spec 043 FR38: a later command makes the same with other numbers, but for those that say otherwise below.
    let numbers = Numbers::new([&oc.state_before(i), &oc.state_before(j), new_state])
        .ok_or("the edited commands set a name generator back")?;
    // (What a proof made on a branch of its own is in the kernel's environment, and nobody below has it on his: the editor's states get
    // it and lose it. A build writes all that's there into its file, in an order that isn't known here.)
    if effects.own_set || (changed.const_set && a.lsp.is_none()) {
        return Err("the set of constants or their order changed".into());
    }
    if effects.counts_moved {
        return Err("what Lean counts in the environment changed".into());
    }
    if let Some((name, part)) = &effects.beyond_proofs {
        return Err(format!("{name}'s {part:?} changed"));
    }
    // The constants the edited commands added, the auxiliary ones their proofs' tasks added
    // included (`omega`'s `t._proof_1_1`, which the generations of the main environment do not
    // list): the same names in both runs but for what a proof made on its branch, or the later commands are not given back.
    let base_gen = oc.state_before(i).env().const_gen().clone();
    let local = |s: &CmdState| crate::env::environment::local_constant_names(s.env());
    let base = local(&oc.state_before(i));
    let added = |s: &CmdState| -> BTreeMap<names::Name, Name> {
        let local = local(s).into_iter();
        local.filter(|(k, _)| !base.contains_key(k)).collect()
    };
    let (old_added, new_added) = (added(&oc.state_before(j)), added(new_state));
    // (what one of the two runs made alone, a proof on its branch, and which of it somebody below made, too)
    let alone = |of: &BTreeMap<names::Name, Name>, there: &BTreeMap<names::Name, Name>| {
        let alone = of.iter().filter(|(k, _)| !there.contains_key(*k));
        alone.map(|(_, n)| n.clone()).collect::<Vec<_>>()
    };
    let gone = alone(&old_added, &new_added);
    let one_s = [&gone[..], &alone(&new_added, &old_added)].concat();
    if a.lsp.is_none() && !one_s.is_empty() {
        return Err(
            "the edited commands' declarations differ (an auxiliary one added or removed)".into(),
        );
    }
    let below = crate::env::environment::MadeBelow::of(
        oc.state_before(j).env(),
        oc.state_after(last - 1).env(),
        &one_s,
    );
    // The first later command to elaborate again (FR1): one that read what the edited commands
    // changed, or whose reads are not known, or that its new place in the text changes; and the end
    // of the input at the latest, whose module linters are given every command's syntax. A command
    // whose linters alone did is given back, and they run again (FR21).
    let opts = crate::elab::command::options_of(new_state);
    let [ranges_key, uses_key] =
        [rl::RANGES, rl::MOD_USES].map(|n| slean_record::keyed::ext_fp(&lean_types::names::of(n)));
    let uses_before = |at: usize| {
        let idx = index_of(rl::MOD_USES).ok()?;
        let before = oc.state_before(at);
        before.env().checked().get().extensions().get(idx).cloned()
    };
    let is_noted = |at: usize, read: &Read| match *read {
        Read::ExtKey { ext, key } if ext == uses_key => {
            let of = uses_before(j).zip(uses_before(at));
            of.is_some_and(|(edited, here)| noted_between(&edited, &here, key, &effects.uses))
        }
        _ => false,
    };
    let conflict = |at: usize, r: &Recording, again: &HashSet<Read>| match r {
        _ if r.is_volatile() => Some("made a volatile read".into()),
        _ if r.reads.iter().any(|(read, _)| again.contains(read)) => {
            Some("read a global reference that linters before it write again".into())
        }
        _ => fast::conflict_of_part(r, changed, |read| is_noted(at, read)),
    };
    let looked = rl::Looked {
        moved: changed.moved,
        silent: a.lsp.is_some(),
        beside: a.lsp.is_some(),
    };
    let given_back = |at: usize, again: &HashSet<Read>| -> Result<_, String> {
        let rec = a.recs.get(&(spans[at].0 as u64));
        let rec = rec.ok_or("was not recorded")?;
        if let Some(why) = conflict(at, rec, again) {
            return Err(why);
        }
        let linted = rec.linters.as_ref();
        let lint = linted.and_then(|l| conflict(at, &l.rec, again).map(|why| (l, why)));
        // (these look at what it made then, with the numbers that it had, and go on from there)
        if let Some((l, why)) = &lint
            && (l.in_its_cells
                || changed.numbers.fresh && l.rec.shows_a_number()
                || before_linters(&oc.state_after(at), &*l.from).is_none())
        {
            return Err(format!("{why}, its linters did"));
        }
        if !rl::parsed_from(&oc.cmds[at], &a.old_text, spans[at]) {
            return Err("has a parse error of an earlier text".into());
        }
        let alone = oc.cmds[at].clone().with_next_cmd_snap_q(LOption::none());
        let tree = rl::command_tree(&alone);
        let printed = rl::printed(&tree, &opts, looked)?;
        if let Some(why) = fast::conflict(&printed.read, changed) {
            return Err(format!("has a message whose printing {why}"));
        }
        if effects.names_moved && rl::shows_fresh_names(&printed.text) {
            return Err("has a message that shows a fresh name".into());
        }
        match changed_by_its_place(a, shift, &tree, spans[at], &printed) {
            Some(why) => Err(why.into()),
            None => Ok(lint.map(|(l, _)| (rec.clone(), l.rec.global_writes()))),
        }
    };
    // Those whose linters run again, with their recordings, and the references these linters wrote: they
    // will again, and what the commands after them read there is no more what it was.
    let mut lint: HashMap<usize, Arc<Recording>> = HashMap::new();
    let mut again: HashSet<Read> = HashSet::new();
    let (mut until, mut why) = (last, String::new());
    for at in j..last {
        match given_back(at, &again) {
            Ok(None) => {}
            Ok(Some((rec, writes))) => {
                again.extend(writes);
                lint.insert(at, rec);
            }
            Err(e) => {
                (until, why) = (at, e);
                break;
            }
        }
    }
    if until == j {
        return Err(if why.is_empty() {
            "no command between the edit and the end of the input".into()
        } else {
            format!("a later command {why}")
        });
    }
    if !why.is_empty() {
        log(&format!(
            "{}elaborating again from command {until} of {}: it {why}",
            a.label(),
            last + 1
        ));
    }
    let old_final = oc.state_after(until - 1);
    // The quotation contexts the edited commands took instead of the snapshot's: kept apart from
    // every spliced command's (spec 031 FR99's check), they are patched into the final state.
    if !effects.quot_diff.is_empty() {
        let taken = rl::quot_contexts(&old_final)?;
        let hints: Vec<u64> = oc.cmds[j..until]
            .iter()
            .filter_map(|c| rl::text_hint(&a.old_text, c))
            .collect();
        if !fast::quot_contexts_kept(&effects.quot_diff, &taken, &hints) {
            return Err("a later command's quotation context may move".into());
        }
    }
    // The extensions the patch can apply: the declarations' ranges, by their keys, and the modules that the file uses.
    let in_maps = |ext: &Fp| a.lsp.is_some() && effects.maps.iter().any(|(e, ..)| e == ext);
    for ext in changed.exts.keys() {
        if ![ranges_key, uses_key].contains(ext) && !in_maps(ext) {
            let name = changed.names.get(ext).cloned().unwrap_or_default();
            return Err(format!("the extension {name} changed"));
        }
    }
    let mut names = rl::added_after(new_state.env(), &base_gen);
    for n in new_added.values().chain(&gone) {
        if !names.contains(n) {
            names.push(n.clone());
        }
    }
    // (What both runs have alike stays in the later states as it is: `f.congr_simp`, say, which the edited commands had worked out for an
    // `f` above them. It's kept with `f`, and a later command that asked for it as well has it in more places than they left it in.)
    let was = oc.state_before(j);
    names.retain(|n| !crate::env::environment::has_alike([was.env(), new_state.env()], n));
    // The patch of a later command's state, the final one's (FR3), and in the language server
    // every spliced command's (FR12): the next version continues from the state of the command
    // before its edit, which must hold the edited constants as they are now.
    let decl_range_idx = index_of(rl::RANGES)?;
    let module_doc_idx = index_of(rl::MODULE_DOCS)?;
    let dedup_idx = match changed.exts.contains_key(&uses_key) {
        true => Some(index_of(rl::MOD_USES)?),
        false => None,
    };
    let (before_i, before_j) = (oc.state_before(i), oc.state_before(j));
    // In the language server, every spliced command's environments get their declaration ranges
    // patched (FR12): the later declarations' ones from prefix maps built once ([`RangeShift`]).
    let range_shift = if a.lsp.is_some() {
        Some(std::cell::RefCell::new(RangeShift::new(
            &before_j,
            &old_final,
            new_state,
            &effects.ranges,
            decl_range_idx,
            shift,
        )?))
    } else {
        None
    };
    // The declaration ranges that the edited commands changed, as the new run has them, and the later
    // commands' ones moved by the edit's lines.
    let ranges = |env: LeanEnvironment| -> Result<LeanEnvironment, String> {
        if let Some(rs) = &range_shift
            && let Some(env) = rs.borrow_mut().patch(&env, decl_range_idx)?
        {
            return Ok(env);
        }
        let mut env = crate::env::environment::replace_map_keys(
            env,
            new_state.env(),
            decl_range_idx,
            &effects.ranges,
        )?;
        if !shift.is_none() {
            env = moved_entries(|lost| {
                crate::env::environment::map_later_values(
                    env,
                    before_j.env(),
                    decl_range_idx,
                    &|v| shift.declaration_ranges(v).unwrap_or_else(|| lost(v)),
                )
            })?;
        }
        Ok(env)
    };
    let lists = Default::default();
    let patch_all_but_contexts = |env: &LeanEnvironment| -> Result<LeanEnvironment, String> {
        let mut env = crate::env::environment::replace_local_constants(
            env.clone(),
            new_state.env(),
            &names,
            &below,
            &lists,
        )?;
        for (_, idx, names) in &effects.maps {
            env = crate::env::environment::replace_checked_map_keys(
                env,
                new_state.env(),
                *idx,
                names,
                &below,
            )?;
        }
        env = ranges(env)?;
        // The later commands' module documentation, moved by the edit's lines.
        if !shift.is_none() {
            let (idx, before) = (module_doc_idx, before_j.env());
            env = moved_entries(|lost| {
                crate::env::environment::map_later_list_entries(env, before, idx, &|d| {
                    shift.module_doc(d).unwrap_or_else(|| lost(d))
                })
            })?;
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
                &rl::same,
            )?;
        }
        Ok(env)
    };
    let contexts = crate::env::environment::LaterContexts::new(
        before_j.env(),
        new_state.env(),
        &patch_all_but_contexts,
    )?;
    let patch_env =
        |env: &LeanEnvironment| patch_all_but_contexts(env).and_then(|env| contexts.of(env));
    let patch = |old: &CmdState| -> Result<CmdState, String> {
        let quot_ctxts = patched_quot_ctxts(&before_j, new_state, old);
        let env = patch_env(old.env())?;
        let state = old.clone().with_env(env).with_used_quot_ctxts(quot_ctxts);
        numbers
            .behind(state)
            .ok_or_else(|| "a later command set a name generator back".into())
    };
    let final_state = patch(&old_final)?;
    // An info context's environment in the language server: the edited constants' declaration
    // ranges as the new run has them, and the later declarations' ones moved by the edit's lines,
    // as in the patched states (go-to-definition reads them there); all of the patch where the command's
    // linters run again and read what they like of it.
    let context_env = |env: &LeanEnvironment, whole: bool| -> Result<LeanEnvironment, String> {
        match whole {
            true => patch_env(env),
            false => ranges(env.clone()),
        }
    };
    // The move onto the new text: of everything the spliced commands keep in the language server; in
    // a batch run of what it elaborates on with alone (the scopes' syntax after them, and their own,
    // which the module linters are given). Also below an edit that moves nothing: each token has the
    // file's whole text with it.
    let mut rebase = Rebase::new(
        from,
        delta,
        shift,
        &a.old_text,
        file_map,
        Box::new(context_env),
    );
    if a.lsp.is_some() {
        let [_, was, now] = numbers.fresh.each_ref().map(|g| g.get().clone());
        rebase.numbers = Some([was, now]);
    }
    // The spliced commands' snapshots, the last one's state patched (in the language server each
    // one's, and each moved onto the new text), and what the run elaborates on with after them.
    let mut cmds: Vec<CommandParsedSnapshot> = Vec::with_capacity(until - j);
    let mut given = Vec::new();
    let mut rev_cmds = edited.clone();
    let mut parser_state = oc.cmds[until - 1].parser_state().clone();
    let mut cmd_state = final_state.clone();
    let mut before = new_state.clone();
    let mut relint = Vec::new();
    for idx in j..until {
        let mut c = oc.cmds[idx].clone();
        let is_last = idx + 1 == until;
        let r = &mut rebase;
        if a.lsp.is_some() {
            r.whole_envs = lint.contains_key(&idx);
            r.said = shift.said_by(&a.old_text, spans[idx]);
            c = r.command(&c)?;
            let state = if is_last {
                final_state.clone()
            } else {
                patch(&oc.state_after(idx))?
            };
            let state = r.cmd_state(&state)?;
            // The moved command is found by its syntax, as an elaborated one is, by the version's
            // keep and by a later edit's decision.
            let old_pos = spans[idx].0;
            let pos = (old_pos as i64 + delta).max(0) as u64;
            if let Some(rec) = lint.remove(&idx) {
                let from = rec.linters.as_ref().map(|l| l.from.clone());
                let left = from.and_then(|from| before_linters(&state, &*from));
                let left = left.ok_or("a later command's linters cannot run again")?;
                let left = GivenBack {
                    left,
                    rec,
                    state: state.clone(),
                };
                relint.push((cmds.len(), left, pos, before, rev_cmds.clone()));
            } else if let Some(rec) = a.recs.get(&(old_pos as u64)) {
                let stx = c.stx().as_obj();
                given.push(CollectedCommand::given(pos, stx, rec.clone()));
            }
            before = state.clone();
            rev_cmds = lean_types::List::cons(c.stx().clone(), rev_cmds);
            if is_last {
                parser_state = c.parser_state().clone();
                cmd_state = state.clone();
            }
            c = with_cmd_state(c, state);
        } else {
            if is_last {
                parser_state = r.parser_state(&parser_state);
                cmd_state = r.scopes(&cmd_state);
            }
            rev_cmds = lean_types::List::cons(r.syntax(c.stx()), rev_cmds);
            if !shift.is_none() {
                c = shift_command(c, shift.said_by(&a.old_text, spans[idx])).ok_or(LOST)?;
            }
            if is_last {
                c = with_cmd_state(c, final_state.clone());
            }
        }
        cmds.push(c);
    }
    with_stash(|stash| stash.append(&mut given));
    let (count, linted) = (cmds.len(), relint.len());
    for (at, given, pos, before, rev_cmds) in relint {
        let pos = lean_types::init::prelude::PosRaw::mk(lean_obj::Nat::from_u64(pos));
        let (cmd, state) = lint_again(cmds[at].clone(), given, pos, before, rev_cmds, ctx);
        cmds[at] = cmd;
        if at + 1 == count {
            cmd_state = state;
        }
    }
    let mut head = cmds
        .pop()
        .map(|c| c.with_next_cmd_snap_q(LOption::some(next(parser_state.pos()))))
        .ok_or("no later command")?;
    while let Some(c) = cmds.pop() {
        head = with_next(c, head);
    }
    log(&format!(
        "{}spliced {count} later commands in {:.1} ms ({} constants patched, the linters of {linted} run again)",
        a.label(),
        started.elapsed().as_secs_f64() * 1000.0,
        names.len()
    ));
    let spliced = SplicedCommands {
        head: Shared::new(head.clone()),
        count,
        shift,
        numbers: numbers.fresh,
    };
    Ok((
        Splice {
            head,
            parser_state,
            cmd_state,
            rev_cmds,
        },
        spliced,
    ))
}

/// spec 043 FR2: the commands a splice gave back whose bytes the edit moved, for the `.ilean`: their
/// info trees' positions are the loaded text's.
pub struct IleanShift {
    /// The first of them, and how many they are.
    pub head: CommandParsedSnapshot,
    pub count: usize,
    /// The loaded text, and where its lines went.
    pub old_text: String,
    pub shift: Shift,
    /// The generators of fresh names before the edited commands, and behind them as it was and is now.
    pub numbers: [NameGenerator; 3],
}

/// spec 043 FR2: the run's [`IleanShift`], when it spliced commands the edit moved.
pub fn ilean_shift() -> Option<IleanShift> {
    let armed_cell = ARMED.get();
    let armed = armed_cell.lock().unwrap_or_else(|e| e.into_inner());
    let a = armed.as_ref()?;
    let spliced = a.spliced.as_ref()?;
    let shift = spliced.shift;
    let numbers = spliced.numbers.each_ref().map(|g| g.get().clone());
    // Lines can move with no byte moving: two lines joined with as many bytes as the break.
    if a.old_len == a.new_len && shift.is_none() && numbers[1].idx() == numbers[2].idx() {
        return None;
    }
    Some(IleanShift {
        head: spliced.head.get().clone(),
        count: spliced.count,
        old_text: a.old_text.clone(),
        shift,
        numbers,
    })
}

/// spec 043 FR38: how much further on the generators of names are behind the edited commands now than they were: of fresh names, of macro scopes and of auxiliary
/// declarations. The commands below go on from there.
struct Numbers {
    /// The generators of fresh names before the edited commands, and behind them as it was and is now.
    fresh: [Shared<NameGenerator>; 3],
    /// Each generator's number behind the edited commands, as it was and is now.
    all: [[Nat; 2]; 3],
}

impl Numbers {
    /// By the states before the edited commands, and behind them as it was and is now. `None`: a program among these has given a generator other names, or
    /// has set it back.
    fn new(states: [&CmdState; 3]) -> Option<Numbers> {
        let [before, was, now] = states.map(Numbers::of);
        let alike = |[a, b, c]: [&Obj; 3]| rl::same(a, b) && rl::same(a, c);
        let go_on = (0..3).all(|i| before.1[i] <= was.1[i] && before.1[i] <= now.1[i]);
        let named = alike([&before.0, &was.0, &now.0]);
        let all = std::array::from_fn(|i| [was.1[i].clone(), now.1[i].clone()]);
        let fresh = states.map(|s| Shared::new(s.ngen().clone()));
        (named && go_on).then_some(Numbers { fresh, all })
    }

    /// What the names of a state's generators have before their numbers, and these numbers.
    fn of(state: &CmdState) -> (Obj, [Nat; 3]) {
        let (fresh, aux) = (state.ngen(), state.aux_decl_n_gen());
        let named = [
            fresh.name_prefix().as_obj().clone(),
            aux.name_prefix().as_obj().clone(),
            aux.parent_idxs().as_obj().clone(),
        ];
        let numbers = [fresh.idx(), state.next_macro_scope(), aux.idx()];
        (Obj::new_ctor(0, named, 0).finish(), numbers.map(Nat::clone))
    }

    /// `state`, which a command left that's given back, with the generators where they are now behind it. `None`: they were further on behind the edited
    /// commands.
    fn behind(&self, state: CmdState) -> Option<CmdState> {
        let (_, numbers) = Numbers::of(&state);
        let moved = |i: usize| {
            let ([was, now], n) = (&self.all[i], &numbers[i]);
            (n >= was).then(|| n.sub(was).add(now))
        };
        let [fresh, scope, aux] = [moved(0)?, moved(1)?, moved(2)?];
        let fresh = NameGenerator::mk(state.ngen().name_prefix().clone(), fresh);
        let aux = state.aux_decl_n_gen().clone().with_idx(aux);
        Some(
            state
                .with_ngen(fresh)
                .with_next_macro_scope(scope)
                .with_aux_decl_n_gen(aux),
        )
    }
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

/// Whether a node of the tree `t` (its children included) holds a linter message.
fn has_linter_message(t: &SnapshotTree) -> bool {
    any_message(t, &|m| {
        crate::elab::linter::init::is_linter_message(&m.data())
    })
}

/// Whether a message of the tree `t` is one that `is` holds of.
fn any_message(t: &SnapshotTree, is: &dyn Fn(&BaseMessage<MessageData>) -> bool) -> bool {
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    let log = t.element().diagnostics().msg_log().clone();
    let msgs = crate::data::vocab::message::reported_plus_unreported(log);
    msgs.foldl(false, |found, m| found || is(m))
        || t.children()
            .iter()
            .any(|c| any_message(&c.task().get(), is))
}

/// The index of Lean's own extension `name` in the environments' extension arrays.
fn index_of(name: NameLit) -> Result<usize, String> {
    let exts = crate::env::environment::env_extensions();
    exts.iter()
        .find(|e| lean_types::names::is(&lean_types::compat::env_ext_name(*e), name))
        .and_then(|e| e.idx().to_small())
        .ok_or_else(|| format!("no extension {}", names::Name::from(name)))
}

/// spec 043 FR12: the declaration ranges of a language-server splice's environments (every spliced
/// command's states, and its info contexts'), in each of `declRangeExt`'s two views ([`RangeView`]).
struct RangeShift {
    views: [RangeView; 2],
}

/// One view of [`RangeShift`]: how many keys the environment before the later commands had; the later
/// declarations in source order, their ranges moved by the edit's lines; and the maps of the prefixes
/// of them seen so far, each built from the one before it, the first from that environment's map with the
/// ranges that the edit changed as the new run has them. An environment's map that had the keys from before and
/// a prefix of the later ones gets that prefix's map: N spliced commands cost N insertions, not N maps
/// of the whole file (500 later commands: 700 ms otherwise).
struct RangeView {
    size_before: usize,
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
        shift: Shift,
    ) -> Result<RangeShift, String> {
        use lean_types::lean_std::data::tree_map::basic::TreeMap;
        use slean_rt::containers::TreeMapExt as _;
        type M = TreeMap<lean_types::init::prelude::Name, Obj>;
        let cmp = slean_rt::containers::name::quick_cmp;
        // Each view's map of an environment (`None`: the extension is not there).
        let maps = |env: &LeanEnvironment| -> Result<[Option<M>; 2], String> {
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
            type Later = Vec<((u64, u64), lean_types::init::prelude::Name, Obj)>;
            let later = fm.foldl(Some(Later::new()), |acc: Option<Later>, k, x| {
                let mut acc = acc?;
                if !bm.contains(cmp, k) {
                    let moved = match shift.is_none() {
                        true => x.clone(),
                        false => shift.declaration_ranges(x)?,
                    };
                    acc.push((range_start(x), k.clone(), moved));
                }
                Some(acc)
            });
            let mut later = later.ok_or(LOST)?;
            // order: a prefix of these is taken only where a map has the very names in it
            later.sort_by_key(|e| e.0);
            views.push(RangeView {
                size_before: bm.size().to_small().ok_or(LOST)?,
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
        env: &LeanEnvironment,
        idx: usize,
    ) -> Result<Option<LeanEnvironment>, String> {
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
        let p = m.size().to_small()?.checked_sub(self.size_before)?;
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

/// What `f` makes of an environment's entries, handing those that name a place in the edited commands' lines to the
/// function it's given: an error if there was one.
fn moved_entries<T>(
    f: impl FnOnce(&dyn Fn(&Obj) -> Obj) -> Result<T, String>,
) -> Result<T, String> {
    let lost = std::cell::Cell::new(false);
    let out = f(&|entry| {
        lost.set(true);
        entry.clone()
    })?;
    match lost.get() {
        true => Err(LOST.into()),
        false => Ok(out),
    }
}

/// A later command's snapshots, every message moved.
fn shift_command(c: CommandParsedSnapshot, shift: Said) -> Option<CommandParsedSnapshot> {
    use lean_types::lean::language::basic::{
        DynamicSnapshot, DynamicSnapshotApi as _, SnapshotLeaf, SnapshotLeafApi as _,
        SnapshotTaskApi as _,
    };
    let c = {
        let s = shift.snapshot(c.to_snapshot())?;
        c.with_to_snapshot(s)
    };
    let e = c.elab_snap().clone();
    let e = {
        let s = shift.snapshot(e.to_snapshot())?;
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
    let moved = shift.tree(&tree)?;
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
        let s = shift.snapshot(r.to_snapshot())?;
        r.with_to_snapshot(s)
    };
    let rs = rs.with_task(lean_types::Task::pure(r));
    let is = e.info_tree_snap().clone();
    let leaf: SnapshotLeaf = is.task().get().clone();
    // A one-field structure: the leaf is its snapshot.
    let leaf = SnapshotLeaf::from_obj(shift.snapshot(leaf.to_snapshot())?.into_obj());
    let is = is.with_task(lean_types::Task::pure(leaf));
    let ps = e.report_snap().clone();
    let pt = shift.tree(&ps.task().get())?;
    let ps = ps.with_task(lean_types::Task::pure(pt));
    Some(
        c.with_elab_snap(
            e.with_elab_snap(es)
                .with_result_snap(rs)
                .with_info_tree_snap(is)
                .with_report_snap(ps),
        ),
    )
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
