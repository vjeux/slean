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
use lean_types::lean::elab::command::State as CmdState;
use lean_types::lean::environment::EnvExtension;
use lean_types::lean::language::basic::SnapshotTask;
use lean_types::lean::language::lean::types::{
    CommandParsedSnapshot, CommandResultSnapshot, HeaderParsedSnapshot,
};
use lean_types::prelude::*;
use slean_base::sync::Mutex;
use slean_record::{CollectedCommand, ConstPart, Read, Recording};
use slean_rt::observe::Effect;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

/// The recordings file's first bytes: `<snapshot>.rec` holds the text the snapshot's run
/// processed, then each command's recording by the byte where the command starts.
const MAGIC: &[u8; 8] = b"SLINCR02";

fn log(what: &str) {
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
        slean_rt::cell_reads::set_hooks(slean_rt::cell_reads::Hooks {
            read: slean_record::cells::read,
            written: slean_record::cells::written,
            shared: slean_record::cells::shared,
        });
        crate::env::environment::record_task_reads();
        crate::env::raw_fields::watch_recording();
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
    /// The later commands it spliced, if it did.
    spliced: Option<SplicedCommands>,
    /// Whether the run writes a `.ilean` (`-i`).
    ilean: bool,
}

/// The later commands a splice gave back.
struct SplicedCommands {
    /// The first, as the run's chain holds it.
    head: Shared<CommandParsedSnapshot>,
    /// How many.
    count: usize,
    /// The declarations they added, when a `.ilean` reads their moved ranges.
    decls: HashSet<String>,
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

/// What the language server's splice moves the spliced commands with ([`crate::reuse::rebase`]):
/// the old text's object (their whitespace `Substring`s point into it), the new text's and its file
/// map.
struct LspTexts {
    old_text: Shared<lean_obj::LString>,
    new_text: Shared<lean_obj::LString>,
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

/// spec 043 FR12: arms the language server's cut-off of a new version, `new_text` (its file map
/// `new_file_map`), against the version the file worker kept: `old_snap` processing `old_text`
/// (its file map `old_file_map`), with its commands' recordings `recs` by position.
pub fn arm_kept(
    old_snap: &HeaderParsedSnapshot,
    old_file_map: &lean_types::lean::data::position::FileMap,
    recs: Arc<Recordings>,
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
            version,
        }),
        first,
        after,
        cut,
        decided: false,
        spliced: None,
        ilean: false,
    });
}

/// spec 043 FR1: arms the cut-off of a run that loaded the snapshot `old_snap` to process
/// `new_text`, when the snapshot holds its recordings and the edit has later commands.
pub fn arm(old_snap: &HeaderParsedSnapshot, new_text: &str, ilean: bool) {
    let Some((old_text, recs)) = load() else {
        log("no recordings in the snapshot: no cut-off");
        return;
    };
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
        recs: Arc::new(recs),
        edit: e,
        lsp: None,
        first,
        after,
        cut,
        decided: false,
        spliced: None,
        ilean,
    });
}

/// spec 043 FR1: at the start of the command at byte `pos` of the new text, which `ctx` holds, after
/// the edited commands left `cmd_state`, the later commands' snapshots taken from the loaded
/// snapshot (the last one's state patched, FR3) up to the first that read what the edited commands
/// changed, with what the run elaborates on with; `None` to elaborate every later command.
/// `edited` holds the commands before, the latest first; `next` makes the task of the command after
/// the spliced ones, given where it starts.
pub fn try_splice(
    pos: usize,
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
        let a = armed.as_ref()?;
        if a.decided || pos != a.cut {
            return None;
        }
        // The language server armed the cut-off of the version whose text is this object: a run of
        // an earlier one, which the server goes on processing until it cancels it, splices nothing.
        if let Some(t) = &a.lsp
            && !t.new_text.get().as_obj().ptr_eq(file_map.source().as_obj())
        {
            return None;
        }
        armed.take()?
    };
    a.decided = true;
    let r = match splice(&a, cmd_state, ctx, edited, next) {
        Ok((s, spliced)) => {
            a.spliced = Some(spliced);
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

/// The recordings of several commands as one.
pub(crate) fn merged(recs: &[Arc<Recording>]) -> Recording {
    Recording::of_all(recs.iter().flat_map(|r| r.parts()))
}

/// The recordings of the commands whose syntax is `stxs`, all of which ended, once nothing can
/// record into them any more (a task of theirs, a kernel check or a linter, may still run when the
/// next command starts). `Err` after `wait`, once `superseded`, and at once when one has none: a
/// command's frame is collected when it ends, one a splice gave back has the recording it had, and
/// no later wait would give it one.
pub(crate) fn settled_recordings(
    stxs: &[Obj],
    wait: std::time::Duration,
    superseded: impl Fn() -> bool,
) -> Result<Vec<Arc<Recording>>, String> {
    let deadline = std::time::Instant::now() + wait;
    loop {
        let settled = with_stash(|stash| {
            let mine: Option<Vec<&CollectedCommand>> = stxs
                .iter()
                .map(|stx| stash.iter().find(|c| c.is_for(stx)))
                .collect();
            let mine = mine.ok_or("an edited command was not recorded")?;
            Ok::<_, String>(
                mine.iter()
                    .all(|c| c.settled())
                    .then(|| mine.iter().map(|c| c.recording()).collect()),
            )
        })?;
        if let Some(recs) = settled {
            return Ok(recs);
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

/// Why the later command whose text is `text` and whose snapshots are `tree`, its messages printed
/// as `shown`, changes with its place in the file, which the edit moved by `dl` lines, so that it
/// must be elaborated again though it read nothing the edit changed.
fn changed_by_its_place(
    a: &Armed,
    dl: i64,
    tree: &lean_types::lean::language::basic::SnapshotTree,
    text: &str,
    shown: &str,
) -> Option<&'static str> {
    // `recordLints` gives a command's linter message from a task its elaboration opened (an
    // asynchronous linter's) the position of that task's syntax, read with the new text's file
    // map: the loaded syntax's positions, moved by the edit, would give it another. Only a batch
    // run writing an `.olean` records lints; the language server's spliced syntax is moved.
    if a.lsp.is_none() && (a.old_len != a.new_len || dl != 0) && has_linter_message(tree) {
        return Some("has a linter message and the edit moved its text");
    }
    if dl == 0 {
        return None;
    }
    // What its messages show that moved lines would change: a name carrying a position (a
    // `sorry`'s tag, also in the declaration it is in), a line count. Its text holding `sorry` or `admit`, or its message saying a declaration uses one (a macro's
    // expansion, `warn.sorry` aside) too.
    let has_word = |w: &str| {
        text.match_indices(w).any(|(i, _)| {
            let before = text[..i].chars().next_back();
            let after = text[i + w.len()..].chars().next();
            let ident = |c: Option<char>| c.is_some_and(|c| c.is_alphanumeric() || c == '_');
            !ident(before) && !ident(after)
        })
    };
    if rl::shows_positions(shown)
        || shown.contains("declaration uses `sorry`")
        || shown.contains("declaration uses 'sorry'")
        || has_word("sorry")
        || has_word("admit")
    {
        return Some("shows or holds a sorry and lines moved");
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
    let replaced: Vec<Arc<Recording>> = spans[i..j]
        .iter()
        .map(|s| a.recs.get(&(s.0 as u64)).cloned())
        .collect::<Option<_>>()
        .ok_or("an edited command was not recorded")?;
    // The new edited commands' recordings, settled once their kernel checks are done: those
    // collected for their syntax (a version the language server cancelled may have left frames of
    // its own commands at the same positions), all of them.
    let _ = new_state.env().checked().get();
    // `edited` holds the commands before the cut, the latest first: those starting at or after the
    // first edited command's start are the edited ones, each matched to the frame of its own
    // elaboration by its syntax (a version cancelled midway may have left a frame for the same text
    // at the same position, missing the reads it never made).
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
        if (p as usize) < a.cut {
            wanted.push(stx.as_obj().clone());
        }
    }
    let new_recs = settled_recordings(
        &wanted,
        std::time::Duration::from_secs(5),
        slean_rt::session::interrupted,
    )?;
    let old_rec = merged(&replaced);
    let new_rec = merged(&new_recs);
    let mut effects = rl::changes(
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
    effects.changed.loaded = a.lsp.is_none();
    let changed = &effects.changed;
    if effects.names_moved {
        return Err("a name generator moved (later auxiliary names would differ)".into());
    }
    if changed.const_set {
        return Err("the set of constants changed".into());
    }
    if let Some((fp, part)) = changed.consts.iter().find(|(_, p)| **p != ConstPart::Body) {
        let name = changed.names.get(fp).cloned().unwrap_or_default();
        return Err(format!("{name}'s {part:?} changed"));
    }
    // The first later command to elaborate again (FR1): one that read what the edited commands
    // changed, or whose reads are not known, or that its new place in the text changes; and the end
    // of the input at the latest, whose module linters are given every command's syntax. A command
    // whose linters alone did is given back, and they run again (FR21).
    let opts = new_state_opts(new_state);
    let conflict = |r: &Recording, again: &HashSet<Read>| match r {
        _ if r.is_volatile() => Some("made a volatile read".into()),
        _ if r.reads.iter().any(|(read, _)| again.contains(read)) => {
            Some("read a global reference that linters before it write again".into())
        }
        _ => fast::conflict_of_part(r, changed),
    };
    let given_back = |at: usize, again: &HashSet<Read>| -> Result<_, String> {
        let rec = a.recs.get(&(spans[at].0 as u64));
        let rec = rec.ok_or("was not recorded")?;
        if let Some(why) = conflict(rec, again) {
            return Err(why);
        }
        let linted = rec.linters.as_ref();
        let lint = linted.and_then(|l| conflict(&l.rec, again).map(|why| (l, why)));
        if let Some((l, why)) = &lint
            && (l.in_its_cells || before_linters(&oc.state_after(at), &*l.from).is_none())
        {
            return Err(format!("{why}, its linters did"));
        }
        let alone = oc.cmds[at].clone().with_next_cmd_snap_q(LOption::none());
        let tree = rl::command_tree(&alone);
        let (shown, printing) = rl::printed(&tree, &opts)?;
        if let Some(why) = fast::conflict(&printing, changed) {
            return Err(format!("has a message whose printing {why}"));
        }
        let text = &a.old_text[spans[at].0..spans[at].1];
        match changed_by_its_place(a, dl, &tree, text, &shown) {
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
    let patch_env = |env: &lean_types::lean::environment::LeanEnvironment|
     -> Result<lean_types::lean::environment::LeanEnvironment, String> {
        let mut env = crate::env::environment::replace_local_constants(
            env.clone(),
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
        Ok(env)
    };
    let patch = |old: &CmdState| -> Result<CmdState, String> {
        let quot_ctxts = patched_quot_ctxts(&before_j, new_state, old);
        let env = patch_env(old.env())?;
        Ok(old.clone().with_env(env).with_used_quot_ctxts(quot_ctxts))
    };
    let final_state = patch(&old_final)?;
    // An info context's environment in the language server: the edited constants' declaration
    // ranges as the new run has them, and the later declarations' ones moved by the edit's lines,
    // as in the patched states (go-to-definition reads them there); all of the patch where the command's
    // linters run again and read what they like of it.
    let context_env = |env: &lean_types::lean::environment::LeanEnvironment,
                       whole: bool|
     -> Result<lean_types::lean::environment::LeanEnvironment, String> {
        match whole {
            true => patch_env(env),
            false => ranges(env.clone()),
        }
    };
    let delta = a.new_len as i64 - a.old_len as i64;
    // The move onto the new text: of everything the spliced commands keep in the language server; in
    // a batch run whose edit moved their text, of what it elaborates on with alone (the scopes'
    // syntax after them, and their own, which the module linters are given).
    let texts = match &a.lsp {
        Some(t) => Some((t.old_text.get().clone(), t.new_text.get().clone())),
        None if delta != 0 || dl != 0 => {
            use lean_types::lean::data::position::FileMapApi as _;
            let old = oc.cmds[j..until]
                .iter()
                .find_map(|c| crate::reuse::rebase::text_of(c.stx()))
                .ok_or("the later commands' syntax holds no text")?;
            Some((old, file_map.source().clone()))
        }
        None => None,
    };
    let mut rebase = texts.map(|(old_text, new_text)| {
        crate::reuse::rebase::Rebase::new(
            spans[j].0,
            delta,
            dl,
            &old_text,
            &new_text,
            file_map,
            Box::new(context_env),
        )
    });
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
        match rebase.as_mut() {
            Some(r) if a.lsp.is_some() => {
                r.whole_envs = lint.contains_key(&idx);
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
                    relint.push((cmds.len(), left, rec, pos, before, rev_cmds.clone()));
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
            }
            moved => {
                let stx = match moved {
                    Some(r) => {
                        if is_last {
                            parser_state = r.parser_state(&parser_state);
                            cmd_state = r.scopes(&cmd_state);
                        }
                        r.syntax(c.stx())
                    }
                    None => c.stx().clone(),
                };
                rev_cmds = lean_types::List::cons(stx, rev_cmds);
                if dl != 0 {
                    c = shift_command(c, dl);
                }
                if is_last {
                    c = with_cmd_state(c, final_state.clone());
                }
            }
        }
        cmds.push(c);
    }
    with_stash(|stash| stash.append(&mut given));
    let (count, linted) = (cmds.len(), relint.len());
    for (at, left, rec, pos, before, rev_cmds) in relint {
        let pos = lean_types::init::prelude::PosRaw::mk(lean_obj::Nat::from_u64(pos));
        let given = GivenBack { left, rec: &rec };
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
    // The declarations the spliced commands added, whose ranges the `.ilean` reads from their
    // commands' own environments ([`ilean_shift`]).
    let decls: HashSet<String> = match decl_range.as_ref().and_then(ext_idx) {
        Some(idx) if a.ilean && (delta != 0 || dl != 0) => {
            crate::env::environment::later_keys(old_final.env(), oc.state_before(j).env(), idx)
                .iter()
                .map(name_string)
                .collect()
        }
        _ => HashSet::new(),
    };
    log(&format!(
        "{}spliced {count} later commands in {:.1} ms ({} constants patched, the linters of {linted} run again)",
        a.label(),
        started.elapsed().as_secs_f64() * 1000.0,
        names.len()
    ));
    let spliced = SplicedCommands {
        head: Shared::new(head.clone()),
        count,
        decls,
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
    /// The loaded text, the line where they start in it (0-based, as LSP's) and the lines they moved
    /// by.
    pub old_text: String,
    pub cut_line: u64,
    pub dl: i64,
    /// The declarations they added.
    pub decls: HashSet<String>,
}

/// spec 043 FR2: the run's [`IleanShift`], when it spliced commands the edit moved.
pub fn ilean_shift() -> Option<IleanShift> {
    let armed_cell = ARMED.get();
    let armed = armed_cell.lock().unwrap_or_else(|e| e.into_inner());
    let a = armed.as_ref()?;
    let spliced = a.spliced.as_ref()?;
    let dl = fast::line_shift(&a.old_text, &a.new_text, &a.edit);
    // Lines can move with no byte moving: two lines joined with as many bytes as the break.
    if a.old_len == a.new_len && dl == 0 {
        return None;
    }
    let old_cut = a.cut + a.old_len - a.new_len;
    let cut_line = a.old_text.as_bytes()[..old_cut.min(a.old_text.len())]
        .iter()
        .filter(|&&b| b == b'\n')
        .count() as u64;
    Some(IleanShift {
        head: spliced.head.get().clone(),
        count: spliced.count,
        old_text: a.old_text.clone(),
        cut_line,
        dl,
        decls: spliced.decls.clone(),
    })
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
