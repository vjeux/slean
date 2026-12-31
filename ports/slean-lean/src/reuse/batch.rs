//! spec 043: what slean's elaborator does for the cut-off of a run after an edit (FR1–FR4, FR12), which is a crate of its own, `slean-reuse`. Here a run's commands are recorded (spec 031 FR88, the
//! tasks they spawn included), and what a run asks of the cut-off is asked: it's named once a process ([`is_done_by`]). Where there's none, nothing is given back. `SLEAN_LOG=incr` says what was
//! decided and why.

use crate::reuse::shift::Shift;
use lean_obj::session::SessionLocal;
use lean_obj::{Obj, Value};
use lean_types::init::meta_types::NameGenerator;
use lean_types::init::prelude::{PosRaw, Syntax};
use lean_types::lean::data::position::FileMap;
use lean_types::lean::elab::command::State as CmdState;
use lean_types::lean::language::basic::SnapshotTask;
use lean_types::lean::language::lean::LeanProcessingContext;
use lean_types::lean::language::lean::types::{CommandParsedSnapshot, HeaderParsedSnapshot};
use lean_types::lean::parser::module::ModuleParserState;
use lean_types::prelude::*;
use slean_base::sync::{Mutex, OnceLock};
use slean_record::{CollectedCommand, Read, Recording};
use slean_rt::observe::Effect;
use std::collections::HashMap;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

/// Makes the task of the command after those that are given back, given where it starts.
pub type Next<'a> = dyn FnMut(&PosRaw) -> SnapshotTask<CommandParsedSnapshot> + 'a;

/// Who decides which of the commands below an edit are given back (`slean-reuse`): its functions, each for the one here of that name.
pub struct CutOff {
    pub reset: fn(),
    pub arm: fn(&HeaderParsedSnapshot, &str),
    pub arm_kept:
        fn(&HeaderParsedSnapshot, [&FileMap; 2], Arc<Recordings>, crate::reuse::fast::Edit, u64),
    pub try_splice: fn(
        &ModuleParserState,
        &CmdState,
        &LeanProcessingContext,
        &lean_types::List<Syntax>,
        &mut Next<'_>,
    ) -> Option<Splice>,
    pub save_allowed: fn() -> bool,
    pub encode: fn(&str, &HeaderParsedSnapshot) -> Option<Vec<u8>>,
    pub ilean_shift: fn() -> Option<IleanShift>,
}

static CUT_OFF: OnceLock<CutOff> = OnceLock::new();

/// Whoever `it` is decides from here on, once a process.
pub fn is_done_by(it: CutOff) {
    let _ = CUT_OFF.set(it);
}

/// spec 043 FR1: arms the cut-off of a run that loaded the snapshot `old_snap` to process `new_text`, when the snapshot holds its recordings and the edit has later commands.
pub(crate) fn arm(old_snap: &HeaderParsedSnapshot, new_text: &str) {
    if let Some(it) = CUT_OFF.get() {
        (it.arm)(old_snap, new_text);
    }
}

/// spec 043 FR12: arms the language server's cut-off of a new version, whose text is the second of `texts`, against the one that the file worker kept: `old_snap` processing the first of them, with
/// its commands' recordings `recs` by position, and `edit` between the two.
pub(crate) fn arm_kept(
    old_snap: &HeaderParsedSnapshot,
    texts: [&FileMap; 2],
    recs: Arc<Recordings>,
    edit: crate::reuse::fast::Edit,
    version: u64,
) {
    if let Some(it) = CUT_OFF.get() {
        (it.arm_kept)(old_snap, texts, recs, edit, version);
    }
}

/// spec 043 FR1: at the start of the command that `parser_state` stands before in the new text, which `ctx` holds, after the edited commands left `cmd_state`, those of the later commands that are
/// given back, with what the run elaborates on with; `None` to elaborate every later command. `edited` holds the commands before, the latest first.
pub(crate) fn try_splice(
    parser_state: &ModuleParserState,
    cmd_state: &CmdState,
    ctx: &LeanProcessingContext,
    edited: &lean_types::List<Syntax>,
    next: &mut Next<'_>,
) -> Option<Splice> {
    (CUT_OFF.get()?.try_splice)(parser_state, cmd_state, ctx, edited, next)
}

/// Whether this run may save its snapshot (`--incr-save`): not where later commands were given back in it.
pub(crate) fn save_allowed() -> bool {
    CUT_OFF.get().is_none_or(|it| (it.save_allowed)())
}

/// spec 043 FR4: the text the run processed and its commands' recordings, as bytes for the snapshot that `--incr-save` writes ([`wrap_root`]).
pub(crate) fn encode(text: &str, snap: &HeaderParsedSnapshot) -> Option<Vec<u8>> {
    (CUT_OFF.get()?.encode)(text, snap)
}

/// spec 043 FR2: the run's [`IleanShift`], when it was given commands back that the edit moved.
pub(crate) fn ilean_shift() -> Option<IleanShift> {
    (CUT_OFF.get()?.ilean_shift)()
}

/// A line to the log `SLEAN_LOG=incr`.
pub fn log(what: &str) {
    slean_base::logln!("incr", "slean incr: {what}");
}

/// The reads slean's ports do not make themselves, from now on: the files a run reads through I/O
/// and the processes it spawns ([`record_effect`]), and what Lean code reads of global references,
/// and of the environment through its tasks and its fields (spec 031 FR88, spec 043 FR19, FR20; FR13:
/// for a run that sinks its reads of its imports' state too). Before the process compiles any code.
pub fn install_read_hooks() {
    static ON: slean_base::sync::Once = slean_base::sync::Once::new();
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
/// modules' `lean` in one, spec 031 FR66): what's armed, its loaded recordings, its stash of
/// collected commands and its minimal snapshots, and stops collecting commands unless `record`
/// (this run saves or loads a snapshot, [`begin_recording`]).
pub fn reset(record: bool) {
    if let Some(it) = CUT_OFF.get() {
        (it.reset)();
    }
    drop(loaded());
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

/// These, for whoever arms the cut-off: nobody else gets them.
pub fn loaded() -> Option<Vec<u8>> {
    LOADED
        .get()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .take()
}

/// A version's commands' recordings, by where each command starts.
pub type Recordings = HashMap<u64, Arc<Recording>>;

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

/// Waits until the commands whose syntax is `stxs`, all of which ended, do nothing any more: a task of theirs, a kernel check or a
/// linter, may still run when the next command starts, and write a global reference. `Err` after `wait`, once `superseded`, and at
/// once when one has no recording: a command's frame is collected when it ends, one a splice gave back has the recording it had, and
/// no later wait would give it one.
pub fn settle(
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
