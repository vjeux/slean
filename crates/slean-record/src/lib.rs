//! Read recording (INCREMENTAL.md, sections 2 and 3): every query runs in a frame, every read of
//! shared state made while a frame is current is recorded with a fingerprint of what it saw, and
//! a cached result is valid when every recorded read still has its recorded fingerprint
//! (a verifying trace).
//!
//! Recording is per thread: a frame is current on the thread that runs its query, and runtime
//! tasks install their spawning frame (or a frame of their own) with [`with_frame`]. When no frame
//! is current, [`record`] is one thread-local load and a branch.

use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::{Arc, Mutex};

/// A 128-bit fingerprint (BLAKE3-128 for anything persisted or shared; see INCREMENTAL.md 6).
pub type Fp = u128;

/// BLAKE3-128 of `bytes`: the first 16 bytes of the BLAKE3 hash, little-endian.
pub fn fp_bytes(bytes: &[u8]) -> Fp {
    let h = blake3::hash(bytes);
    u128::from_le_bytes(h.as_bytes()[..16].try_into().unwrap())
}

/// The fingerprint recorded for something that does not exist (a negative lookup).
pub const ABSENT: Fp = 0;

/// Which part of a constant a read looked at.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(u8)]
pub enum ConstPart {
    Exists = 0,
    Kind = 1,
    Interface = 2,
    Body = 3,
}

/// What a read looked at. Keys are content fingerprints (of names, key sequences, paths), never
/// process-local ids, so that a recording can be validated in another process or machine.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Read {
    /// A constant, by name.
    Const { name: Fp, part: ConstPart },
    /// Iteration over a set of constants (`scope` fingerprints which set: imported, local, a prefix).
    ConstSet { scope: Fp },
    /// A whole environment extension's state.
    Ext { ext: Fp },
    /// One key of an extension with keyed access.
    ExtKey { ext: Fp, key: Fp },
    /// One step of a discrimination-tree lookup: the child `key` of the node at `path`.
    Index { index: Fp, path: Fp, key: Fp },
    /// A wildcard step that visits every child of the node at `path`.
    IndexAll { index: Fp, path: Fp },
    /// An option, by name.
    Option { name: Fp },
    /// A constant realized on demand (`realizeConst`).
    Realized { for_const: Fp, name: Fp },
    /// A lookup in a cache that outlives a command (hit or miss).
    TcCache { key: Fp },
    /// The source text outside the command's own text.
    Source,
    /// The command's absolute position.
    Position,
    /// The fresh-name counter at the command start.
    FreshIdBase,
    /// A file read through I/O.
    IoFile { path: Fp },
    /// An environment variable.
    IoEnv { name: Fp },
    /// A global mutable reference written by another frame.
    Global { ref_id: u64 },
    /// Time, randomness, processes, network: never matches, so the result is never reused.
    Volatile,
}

/// The reads of one query, in the order they happened, deduplicated by key (the first
/// fingerprint wins, as in Lean's `recordExtGenAccess`), without the reads of state the query
/// wrote itself.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Recording {
    pub reads: Vec<(Read, Fp)>,
    /// The state the query wrote, in the order of the first write to each.
    pub writes: Vec<Read>,
}

impl Recording {
    /// Whether the recording forbids reuse.
    pub fn is_volatile(&self) -> bool {
        self.reads.iter().any(|(r, _)| *r == Read::Volatile)
    }

    /// Validates the recording against the current state: the first read whose fingerprint
    /// differs, if any. Reads are checked in order, so the check stops early, and a read is
    /// only evaluated if every read before it matched (later reads may only make sense then).
    pub fn first_mismatch(&self, source: &dyn ReadSource) -> Option<(Read, Fp, Option<Fp>)> {
        for &(r, fp) in &self.reads {
            if r == Read::Volatile {
                return Some((r, fp, None));
            }
            let now = source.fingerprint(&r);
            if now != Some(fp) {
                return Some((r, fp, now));
            }
        }
        None
    }

    pub fn is_valid(&self, source: &dyn ReadSource) -> bool {
        self.first_mismatch(source).is_none()
    }
}

/// Whoever owns the data answers reads during validation (the frontend for local state,
/// slean-db for imported state, the kernel for check results). `None` means the read cannot be
/// evaluated, which never matches.
pub trait ReadSource {
    fn fingerprint(&self, read: &Read) -> Option<Fp>;
}

struct FrameState {
    reads: Vec<(Read, Fp)>,
    seen: HashMap<Read, ()>,
    written: HashMap<Read, ()>,
    writes: Vec<Read>,
}

/// A recording frame. Cloning shares the frame, also across threads (for tasks spawned inside
/// the query, which the runtime makes current on their worker thread).
#[derive(Clone)]
pub struct Frame(Arc<Mutex<FrameState>>);

thread_local! {
    static CURRENT: RefCell<Vec<Frame>> = const { RefCell::new(Vec::new()) };
}

impl Frame {
    fn new() -> Frame {
        Frame(Arc::new(Mutex::new(FrameState {
            reads: Vec::new(),
            seen: HashMap::new(),
            written: HashMap::new(),
            writes: Vec::new(),
        })))
    }

    fn into_recording(self) -> Recording {
        let st = self.0.lock().unwrap();
        Recording {
            reads: st.reads.clone(),
            writes: st.writes.clone(),
        }
    }
}

/// Whether a frame is current on this thread: callers check it before computing a read's key
/// and fingerprint, so that recording costs one thread-local load and a branch when it is off.
#[inline]
pub fn active() -> bool {
    CURRENT.with(|c| !c.borrow().is_empty())
}

/// Runs `f` in a new frame and returns its result with what it read. Frames nest: the reads of
/// an inner query belong to the inner frame only; the outer query records the inner query's
/// result instead (as a read of that query's output, by the engine).
pub fn recording<T>(f: impl FnOnce() -> T) -> (T, Recording) {
    let frame = Frame::new();
    let r = with_frame(frame.clone(), f);
    (r, frame.into_recording())
}

/// Makes `frame` current on this thread while `f` runs (for runtime tasks).
pub fn with_frame<T>(frame: Frame, f: impl FnOnce() -> T) -> T {
    RECORDING.store(true, std::sync::atomic::Ordering::Relaxed);
    CURRENT.with(|c| c.borrow_mut().push(frame));
    struct Pop;
    impl Drop for Pop {
        fn drop(&mut self) {
            CURRENT.with(|c| {
                c.borrow_mut().pop();
            });
        }
    }
    let _pop = Pop;
    f()
}

/// The frame current on this thread, if any (for runtime tasks to inherit).
pub fn current_frame() -> Option<Frame> {
    CURRENT.with(|c| c.borrow().last().cloned())
}

/// Opens a frame on this thread without a closure, for hooks that see a query's start and end as
/// two calls (`slean_hook_command_begin` and `_end`). Pair with [`pop_frame`].
pub fn push_frame() {
    RECORDING.store(true, std::sync::atomic::Ordering::Relaxed);
    CURRENT.with(|c| c.borrow_mut().push(Frame::new()));
}

/// Closes the innermost frame opened by [`push_frame`] and returns its reads.
pub fn pop_frame() -> Option<Recording> {
    CURRENT
        .with(|c| c.borrow_mut().pop())
        .map(Frame::into_recording)
}

/// The fingerprints of the constants added so far by the file being elaborated, by name
/// fingerprint: what a read of a local constant saw (INCREMENTAL.md 11). Imported constants are
/// not here: they cannot change while a file elaborates, and the file's dependency on its imports
/// is its module-level trace.
static LOCALS: Mutex<Option<HashMap<Fp, Fp>>> = Mutex::new(None);

/// Sets the fingerprint of the local constant `name` (the output fingerprint of the command that
/// added it), called by the command driver as commands add constants.
pub fn set_local(name: Fp, fp: Fp) {
    LOCALS
        .lock()
        .unwrap()
        .get_or_insert_with(HashMap::new)
        .insert(name, fp);
}

/// The fingerprint of the local constant `name`, if the file added it.
pub fn local(name: Fp) -> Option<Fp> {
    LOCALS
        .lock()
        .unwrap()
        .as_ref()
        .and_then(|m| m.get(&name).copied())
}

/// Forgets the local constants (a new file).
pub fn clear_locals() {
    *LOCALS.lock().unwrap() = None;
}

/// Whether any frame was ever made current in this process: writes bump extension versions
/// only then (a write on a thread without a frame still invalidates readers in other frames).
static RECORDING: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Whether this process records (see [`RECORDING`]); one relaxed load.
#[inline]
pub fn recording_enabled() -> bool {
    RECORDING.load(std::sync::atomic::Ordering::Relaxed)
}

/// The current version of each environment extension's state, by the extension's name
/// fingerprint: 0 until the file writes it, then a hash of the extension and the count of its
/// writes (deterministic for a sequential elaboration).
static EXT_VERSIONS: Mutex<Option<HashMap<Fp, (Fp, u64)>>> = Mutex::new(None);

fn ext_version(ext: Fp) -> Fp {
    EXT_VERSIONS
        .lock()
        .unwrap()
        .as_ref()
        .and_then(|m| m.get(&ext))
        .map_or(0, |v| v.0)
}

/// Records a read of the extension `ext`'s state (INCREMENTAL.md 11) in the current frame.
pub fn record_ext(ext: Fp) {
    if active() {
        record(Read::Ext { ext }, ext_version(ext));
    }
}

/// A write of the extension `ext`'s state: its version changes, and the current frame's own
/// later reads of it are not dependencies.
pub fn write_ext(ext: Fp) {
    if !recording_enabled() {
        return;
    }
    {
        let mut g = EXT_VERSIONS.lock().unwrap();
        let e = g
            .get_or_insert_with(HashMap::new)
            .entry(ext)
            .or_insert((0, 0));
        e.1 += 1;
        let mut b = Vec::with_capacity(24);
        b.extend_from_slice(&ext.to_le_bytes());
        b.extend_from_slice(&e.1.to_le_bytes());
        e.0 = fp_bytes(&b);
    }
    if active() {
        wrote(Read::Ext { ext });
    }
}

/// Forgets the extension versions (a new file).
pub fn clear_exts() {
    *EXT_VERSIONS.lock().unwrap() = None;
}

/// Records a read of the local constant `name` (`part` of it) in the current frame: the seen
/// fingerprint is [`local`]'s, or 0 for a name the file has not added (an absent constant).
pub fn record_local(name: Fp, part: ConstPart) {
    if !active() {
        return;
    }
    record(Read::Const { name, part }, local(name).unwrap_or(0));
}

/// Whether recording `read` now would do nothing (no frame, or the frame already read or wrote
/// it), so that a hook can skip computing its fingerprint.
pub fn is_recorded(read: &Read) -> bool {
    CURRENT.with(|c| {
        c.borrow().last().is_none_or(|f| {
            let st = f.0.lock().unwrap();
            st.seen.contains_key(read) || st.written.contains_key(read)
        })
    })
}

/// Records a read in the current frame; a no-op when no frame is current. Reads of state the
/// frame wrote itself, and repeated reads of the same key, are not recorded.
#[inline]
pub fn record(read: Read, fp: Fp) {
    CURRENT.with(|c| {
        let c = c.borrow();
        let Some(frame) = c.last() else { return };
        let mut st = frame.0.lock().unwrap();
        if st.written.contains_key(&read) || st.seen.contains_key(&read) {
            return;
        }
        st.seen.insert(read, ());
        st.reads.push((read, fp));
    });
}

/// Records that the current frame wrote the state a read of `read` would see: later reads of it
/// in the same frame were served by the frame itself and are not dependencies.
pub fn wrote(read: Read) {
    CURRENT.with(|c| {
        let c = c.borrow();
        if let Some(frame) = c.last() {
            let mut st = frame.0.lock().unwrap();
            if st.written.insert(read, ()).is_none() {
                st.writes.push(read);
            }
        }
    });
}

/// One cached result: what its query read, and the fingerprint of its output.
#[derive(Clone, Debug)]
pub struct Entry<O> {
    pub recording: Recording,
    pub output: O,
}

/// An in-memory action cache with verifying traces: each query key maps to a few entries (for
/// different environments: two branches, two import orders), and a lookup returns the first
/// entry whose reads all still hold. The persistent and shared store (section 8) has the same
/// shape on disk.
pub struct ActionCache<K, O> {
    entries: HashMap<K, Vec<Entry<O>>>,
    pub max_entries_per_key: usize,
}

impl<K: std::hash::Hash + Eq + Clone, O: Clone> Default for ActionCache<K, O> {
    fn default() -> Self {
        ActionCache {
            entries: HashMap::new(),
            max_entries_per_key: 4,
        }
    }
}

/// How a cached query was answered.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    Hit,
    Miss,
}

impl<K: std::hash::Hash + Eq + Clone, O: Clone> ActionCache<K, O> {
    pub fn lookup(&self, key: &K, source: &dyn ReadSource) -> Option<&Entry<O>> {
        self.entries
            .get(key)?
            .iter()
            .find(|e| e.recording.is_valid(source))
    }

    /// Answers `key` from the cache if a valid entry exists, else runs `compute` in a frame and
    /// stores its result (unless it read something volatile). The most recently used entry
    /// moves first.
    pub fn query(
        &mut self,
        key: K,
        source: &dyn ReadSource,
        compute: impl FnOnce() -> O,
    ) -> (O, Outcome) {
        if let Some(list) = self.entries.get_mut(&key)
            && let Some(i) = list.iter().position(|e| e.recording.is_valid(source))
        {
            let e = list.remove(i);
            let out = e.output.clone();
            list.insert(0, e);
            return (out, Outcome::Hit);
        }
        let (out, recording) = recording(compute);
        if !recording.is_volatile() {
            let list = self.entries.entry(key).or_default();
            list.insert(
                0,
                Entry {
                    recording,
                    output: out.clone(),
                },
            );
            list.truncate(self.max_entries_per_key);
        }
        (out, Outcome::Miss)
    }

    pub fn len(&self) -> usize {
        self.entries.values().map(Vec::len).sum()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

// ---- The command frames of lean-patches/0070 ---------------------------------------------------

/// Where command recordings are logged (`SLEAN_RECORD_LOG`, one JSON line per command), which
/// also turns recording on; `None` (the default) makes the command hooks identities.
fn record_log() -> Option<&'static Mutex<std::fs::File>> {
    static LOG: std::sync::OnceLock<Option<Mutex<std::fs::File>>> = std::sync::OnceLock::new();
    LOG.get_or_init(|| {
        let path = std::env::var_os("SLEAN_RECORD_LOG")?;
        let f = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)
            .ok()?;
        Some(Mutex::new(f))
    })
    .as_ref()
}

/// Debugging names for fingerprints (`SLEAN_RECORD_NAMES=1`): the text of each name whose
/// fingerprint was computed, shown next to its reads in `SLEAN_RECORD_LOG`.
static HINTS: Mutex<Option<HashMap<Fp, String>>> = Mutex::new(None);

/// Whether names are kept for the log (`SLEAN_RECORD_NAMES=1`).
pub fn hints_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("SLEAN_RECORD_NAMES").is_some_and(|v| v == "1"))
}

/// Keeps `text` as the name of the fingerprint `fp` (when [`hints_enabled`]).
pub fn hint(fp: Fp, text: String) {
    HINTS
        .lock()
        .unwrap()
        .get_or_insert_with(HashMap::new)
        .insert(fp, text);
}

fn hint_of(read: &Read) -> Option<String> {
    let key = match read {
        Read::Const { name, .. } => *name,
        Read::Ext { ext } => *ext,
        _ => return None,
    };
    HINTS.lock().unwrap().as_ref()?.get(&key).cloned()
}

/// One logged command: its byte position, its reads (with what they saw) and its writes.
fn log_line(pos: usize, syntax: Fp, rec: &Recording) -> String {
    let reads: Vec<String> = rec
        .reads
        .iter()
        .map(|(r, fp)| {
            let name = hint_of(r)
                .map(|h| format!(",\"{}\"", h.replace(['"', '\\'], "'")))
                .unwrap_or_default();
            format!(
                "[\"{}\",\"{fp:032x}\"{name}]",
                format!("{r:?}").replace('"', "'")
            )
        })
        .collect();
    let writes: Vec<String> = rec
        .writes
        .iter()
        .map(|w| format!("\"{}\"", format!("{w:?}").replace('"', "'")))
        .collect();
    format!(
        "{{\"pos\":{pos},\"syntax\":\"{syntax:032x}\",\"reads\":[{}],\"writes\":[{}]}}\n",
        reads.join(","),
        writes.join(",")
    )
}

/// A Lean `Nat` argument's value when it is a scalar (`lean_box`), else 0.
fn unbox_nat(o: *mut std::ffi::c_void) -> usize {
    let v = o as usize;
    if v & 1 == 1 { v >> 1 } else { 0 }
}

/// A fingerprint of a command's `Syntax` without its source positions (`SourceInfo` is
/// skipped), so a command can be matched across edits that move it. Reads Lean's object layout
/// (lean.h, v4.36): an 8-byte header (`m_rc`, `m_cs_sz`, `m_other` = field count, `m_tag`), then
/// the fields; `Syntax` is `missing` (scalar), `node info kind args` (1), `atom info val` (2),
/// `ident info rawVal val preresolved` (3); a `Name` caches its hash after its two fields;
/// arrays (tag 246) hold their size at 8 and elements from 24; strings (249) their byte size at
/// 8 and bytes from 32.
///
/// # Safety
/// `stx` must be a valid `Lean.Syntax`.
pub unsafe fn syntax_fp(stx: *mut std::ffi::c_void) -> Fp {
    unsafe fn tag(o: *const u8) -> u8 {
        unsafe { *o.add(7) }
    }
    unsafe fn field(o: *const u8, i: usize) -> *const u8 {
        unsafe { *(o.add(8 + 8 * i) as *const *const u8) }
    }
    unsafe fn name_hash(n: *const u8) -> u64 {
        if (n as usize) & 1 == 1 {
            1723
        } else {
            unsafe { *(n.add(8 + 16) as *const u64) }
        }
    }
    unsafe fn string(s: *const u8) -> &'static [u8] {
        unsafe {
            let size = *(s.add(8) as *const usize);
            std::slice::from_raw_parts(s.add(32), size.saturating_sub(1))
        }
    }
    unsafe fn walk(o: *const u8, out: &mut Vec<u8>) {
        unsafe {
            if (o as usize) & 1 == 1 {
                out.push(0);
                return;
            }
            let t = tag(o);
            out.push(t);
            match t {
                1 => {
                    out.extend_from_slice(&name_hash(field(o, 1)).to_le_bytes());
                    let args = field(o, 2);
                    let n = *(args.add(8) as *const usize);
                    out.extend_from_slice(&(n as u64).to_le_bytes());
                    for i in 0..n {
                        walk(*(args.add(24 + 8 * i) as *const *const u8), out);
                    }
                }
                2 => {
                    let s = string(field(o, 1));
                    out.extend_from_slice(&(s.len() as u64).to_le_bytes());
                    out.extend_from_slice(s);
                }
                3 => out.extend_from_slice(&name_hash(field(o, 2)).to_le_bytes()),
                _ => {}
            }
        }
    }
    let mut out = Vec::new();
    unsafe { walk(stx as *const u8, &mut out) };
    fp_bytes(&out)
}

thread_local! {
    /// The syntax fingerprints of the commands whose frames are open on this thread.
    static COMMANDS: RefCell<Vec<Fp>> = const { RefCell::new(Vec::new()) };
}

/// lean-patches/0070's `sleanRecordCommandBegin (pos : @& Nat) (stx : Syntax) : Syntax`: a
/// command starts (a new frame when recording); the identity on `stx`.
///
/// # Safety
/// Called by Lean's compiled `doElab`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn slean_record_command_begin(
    _pos: *mut std::ffi::c_void,
    stx: *mut std::ffi::c_void,
) -> *mut std::ffi::c_void {
    if record_log().is_some() {
        COMMANDS.with(|c| c.borrow_mut().push(unsafe { syntax_fp(stx) }));
        push_frame();
    }
    stx
}

/// lean-patches/0070's `sleanRecordCommandEnd (pos : @& Nat) (s : Command.State)`: the command
/// ended (its frame's recording is logged); the identity on `s`.
///
/// # Safety
/// Called by Lean's compiled `doElab`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn slean_record_command_end(
    pos: *mut std::ffi::c_void,
    s: *mut std::ffi::c_void,
) -> *mut std::ffi::c_void {
    if let Some(log) = record_log()
        && let Some(rec) = pop_frame()
    {
        use std::io::Write;
        let syntax = COMMANDS.with(|c| c.borrow_mut().pop()).unwrap_or(0);
        let _ = log
            .lock()
            .unwrap()
            .write_all(log_line(unbox_nat(pos), syntax, &rec).as_bytes());
    }
    s
}

/// The command hooks, referenced from binaries so the linker keeps them.
pub fn entry_points() -> [*const (); 2] {
    [
        slean_record_command_begin as *const (),
        slean_record_command_end as *const (),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::RefCell;
    use std::collections::HashMap;

    /// A toy environment: constants with interface and body fingerprints, read through a
    /// recording accessor as the frontend's choke points will.
    #[derive(Default)]
    struct Env {
        consts: RefCell<HashMap<Fp, (Fp, Fp)>>,
    }

    impl Env {
        fn find(&self, name: Fp, part: ConstPart) -> Option<Fp> {
            let r = self.consts.borrow().get(&name).map(|&(i, b)| match part {
                ConstPart::Body => b,
                _ => i,
            });
            record(Read::Const { name, part }, r.unwrap_or(ABSENT));
            r
        }

        fn add(&self, name: Fp, iface: Fp, body: Fp) {
            self.consts.borrow_mut().insert(name, (iface, body));
            wrote(Read::Const {
                name,
                part: ConstPart::Interface,
            });
            wrote(Read::Const {
                name,
                part: ConstPart::Body,
            });
            wrote(Read::Const {
                name,
                part: ConstPart::Exists,
            });
        }
    }

    impl ReadSource for Env {
        fn fingerprint(&self, read: &Read) -> Option<Fp> {
            match *read {
                Read::Const { name, part } => Some(
                    self.consts
                        .borrow()
                        .get(&name)
                        .map(|&(i, b)| if part == ConstPart::Body { b } else { i })
                        .unwrap_or(ABSENT),
                ),
                _ => None,
            }
        }
    }

    #[test]
    fn records_in_order_without_duplicates_or_own_writes() {
        let env = Env::default();
        env.add(1, 10, 100);
        let ((), rec) = recording(|| {
            env.find(1, ConstPart::Interface);
            env.find(2, ConstPart::Interface); // absent
            env.find(1, ConstPart::Interface); // repeated
            env.add(3, 30, 300);
            env.find(3, ConstPart::Interface); // written by this frame
            env.find(1, ConstPart::Body);
        });
        assert_eq!(
            rec.reads,
            vec![
                (
                    Read::Const {
                        name: 1,
                        part: ConstPart::Interface
                    },
                    10
                ),
                (
                    Read::Const {
                        name: 2,
                        part: ConstPart::Interface
                    },
                    ABSENT
                ),
                (
                    Read::Const {
                        name: 1,
                        part: ConstPart::Body
                    },
                    100
                ),
            ]
        );
        // Outside a frame nothing is recorded.
        env.find(1, ConstPart::Interface);
    }

    #[test]
    fn extension_reads_see_versions_and_own_writes_are_not_reads() {
        clear_exts();
        let ((), first) = recording(|| {
            record_ext(5);
            write_ext(5);
            record_ext(5); // written by this frame: not a dependency
        });
        assert_eq!(first.reads, vec![(Read::Ext { ext: 5 }, 0)]);
        let ((), second) = recording(|| record_ext(5));
        let v = second.reads[0].1;
        assert_ne!(v, 0);
        write_ext(5);
        let ((), third) = recording(|| record_ext(5));
        assert_ne!(third.reads[0].1, v);
        clear_exts();
    }

    #[test]
    fn local_constants_are_read_with_their_fingerprints() {
        clear_locals();
        set_local(7, 70);
        let ((), rec) = recording(|| {
            record_local(7, ConstPart::Body);
            record_local(8, ConstPart::Exists);
        });
        let part = |p| Read::Const { name: 7, part: p };
        assert_eq!(
            rec.reads,
            vec![
                (part(ConstPart::Body), 70),
                (
                    Read::Const {
                        name: 8,
                        part: ConstPart::Exists
                    },
                    0
                )
            ]
        );
        // Outside a frame nothing is recorded.
        record_local(7, ConstPart::Body);
        clear_locals();
        assert_eq!(local(7), None);
    }

    #[test]
    fn active_only_inside_a_frame() {
        assert!(!active());
        let ((), _) = recording(|| {
            assert!(active());
            let (inner, _) = recording(active);
            assert!(inner);
            assert!(active());
        });
        assert!(!active());
    }

    #[test]
    fn verifying_traces_cut_off_on_unread_changes() {
        let env = Env::default();
        env.add(1, 10, 100);
        env.add(2, 20, 200);
        let mut cache: ActionCache<&str, Fp> = ActionCache::default();
        let mut runs = 0;
        let mut q = |env: &Env, cache: &mut ActionCache<&str, Fp>| {
            cache.query("decl", env, || {
                runs += 1;
                env.find(1, ConstPart::Interface).unwrap()
                    + env.find(5, ConstPart::Exists).unwrap_or(0)
            })
        };
        assert_eq!(q(&env, &mut cache), (10, Outcome::Miss));
        assert_eq!(q(&env, &mut cache), (10, Outcome::Hit));
        // A proof (body) edit of a read constant, and any edit of an unread one: still valid.
        env.add(1, 10, 101);
        env.add(2, 21, 201);
        assert_eq!(q(&env, &mut cache), (10, Outcome::Hit));
        // A negative lookup that now succeeds invalidates.
        env.add(5, 50, 500);
        assert_eq!(q(&env, &mut cache), (60, Outcome::Miss));
        // An interface edit invalidates; going back reuses the older entry.
        env.add(1, 11, 100);
        assert_eq!(q(&env, &mut cache), (61, Outcome::Miss));
        env.add(1, 10, 100);
        assert_eq!(q(&env, &mut cache), (60, Outcome::Hit));
        assert_eq!(runs, 3);
    }

    #[test]
    fn volatile_results_are_not_cached() {
        let env = Env::default();
        let mut cache: ActionCache<u8, u8> = ActionCache::default();
        let (_, o) = cache.query(0, &env, || {
            record(Read::Volatile, 0);
            1
        });
        assert_eq!(o, Outcome::Miss);
        assert!(cache.is_empty());
    }

    #[test]
    fn tasks_record_into_the_spawning_frame() {
        let ((), rec) = recording(|| {
            record(Read::Option { name: 1 }, 7);
            let frame = current_frame().expect("inside a frame");
            std::thread::spawn(move || with_frame(frame, || record(Read::Option { name: 2 }, 8)))
                .join()
                .unwrap();
        });
        assert_eq!(
            rec.reads,
            vec![(Read::Option { name: 1 }, 7), (Read::Option { name: 2 }, 8)]
        );
    }

    #[test]
    fn nested_frames_record_separately() {
        let env = Env::default();
        env.add(1, 10, 100);
        env.add(2, 20, 200);
        let ((), outer) = recording(|| {
            env.find(1, ConstPart::Interface);
            let ((), inner) = recording(|| {
                env.find(2, ConstPart::Interface);
            });
            assert_eq!(inner.reads.len(), 1);
        });
        assert_eq!(outer.reads.len(), 1);
    }
}
