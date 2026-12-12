//! The recorders behind the read hooks of `lean-patches/` (INCREMENTAL.md, sections 3 and 11).
//!
//! The patched Lean calls `slean_hook_*` C functions at its choke points: constant lookups,
//! extension reads and writes, and the start and end of each command. Each hook is the identity
//! on its last argument unless a recorder table was registered (`slean_hooks_register`, added by
//! the patch to `src/runtime/object.cpp`); this crate's recorders record each read in the current
//! frame (`slean_build::record`). slean's own build registers them with [`register`]. With the
//! patched reference `lean` (`cargo xtask lean-build --patches lean-patches/`), this library can
//! be preloaded (`LD_PRELOAD`) to record what every command of a file reads: `SLEAN_HOOKS_LOG`
//! names a file that receives one JSON line per command.
//!
//! SAFETY.md tier 1 by nature: this is an LD_PRELOAD recorder injected into the patched
//! reference Lean, reading its objects through raw pointers; every `unsafe` block carries a
//! `SAFETY:` comment, and no crate of slean's own binaries depends on it.
//!
//! Object layouts follow Lean v4.36.0's `src/include/lean/lean.h`; the constructor layouts of
//! `Name`, `Option`, `ConstantInfo` and `Expr` follow `src/Init/Prelude.lean`,
//! `src/Lean/Declaration.lean` and `src/Lean/Expr.lean`.
//!
//! The value fingerprints are a prototype: Lean's own 32-bit structural hashes of a constant's
//! type and value (`Expr.hash`), enough to see what changed between two runs, not the 128-bit
//! content fingerprints of section 6.

use slean_build::record::{self, ConstPart, Fp, Read};
use std::cell::RefCell;
use std::collections::HashMap;
use std::io::Write;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};

/// `lean_object`: the header of every heap object.
#[repr(C)]
pub struct LeanObject {
    rc: i32,
    cs_sz: u16,
    other: u8,
    tag: u8,
}

type Obj = *mut LeanObject;

fn is_scalar(o: Obj) -> bool {
    (o as usize) & 1 == 1
}

fn unbox(o: Obj) -> usize {
    (o as usize) >> 1
}

/// # Safety
/// `o` is a heap object.
unsafe fn tag(o: Obj) -> u8 {
    // SAFETY: `o` is a heap object (the caller's contract), whose header holds the tag.
    unsafe { (*o).tag }
}

/// Field `i` of a constructor object (`lean_ctor_get`).
///
/// # Safety
/// `o` is a constructor object with more than `i` object fields.
unsafe fn field(o: Obj, i: usize) -> Obj {
    // SAFETY: the fields follow the 8-byte header, and `o` has more than `i` (the contract).
    unsafe { *(o as *const Obj).add(1 + i) }
}

/// The 8-byte scalar at byte offset `off` of a constructor's scalar area (`lean_ctor_get_uint64`).
///
/// # Safety
/// `o` is a constructor object with such a scalar.
unsafe fn scalar_u64(o: Obj, off: usize) -> u64 {
    // SAFETY: the scalar area follows the object fields (`other` of them), and `o` has an
    // 8-byte scalar at `off` there (the contract); it may be unaligned.
    unsafe {
        let num_objs = (*o).other as usize;
        std::ptr::read_unaligned((o as *const u8).add(8 + 8 * num_objs + off) as *const u64)
    }
}

/// A `String` object's text.
///
/// # Safety
/// `o` is a string object.
unsafe fn string<'a>(o: Obj) -> &'a str {
    // SAFETY: `o` is a string object (the contract): its size (with the NUL) at offset 8, its
    // UTF-8 bytes at 32, as lean.h lays them out; Lean strings are valid UTF-8.
    unsafe {
        let size = *((o as *const u8).add(8) as *const usize);
        let data = (o as *const u8).add(32);
        std::str::from_utf8_unchecked(std::slice::from_raw_parts(data, size.saturating_sub(1)))
    }
}

/// `Name.toString` without escaping: components joined by dots.
///
/// # Safety
/// `o` is a `Name`.
unsafe fn name_string(mut o: Obj) -> String {
    let mut parts = Vec::new();
    // SAFETY: `o` is a `Name` (the contract): `str` (tag 1) and `num` (tag 2) constructors with
    // the prefix as field 0 and a string or a number as field 1, down to `anonymous` (a scalar).
    unsafe {
        while !is_scalar(o) {
            match tag(o) {
                1 => parts.push(string(field(o, 1)).to_string()),
                2 => {
                    let n = field(o, 1);
                    parts.push(if is_scalar(n) {
                        unbox(n).to_string()
                    } else {
                        "<big>".to_string()
                    });
                }
                _ => break,
            }
            o = field(o, 0);
        }
    }
    parts.reverse();
    parts.join(".")
}

/// `Expr.hash`: the low 32 bits of the cached `Expr.data`, the first scalar of every `Expr`
/// constructor.
///
/// # Safety
/// `e` is an `Expr`.
unsafe fn expr_hash(e: Obj) -> u64 {
    // SAFETY: `e` is an `Expr` (the contract), whose constructors all start their scalars with
    // the 8-byte `Expr.data`.
    unsafe { scalar_u64(e, 0) & 0xffff_ffff }
}

/// The kinds of `ConstantInfo`, in constructor order.
const KINDS: [&str; 8] = [
    "axiom", "defn", "thm", "opaque", "quot", "induct", "ctor", "rec",
];

/// A constant's kind, and fingerprints of its interface (kind and type) and of its value.
///
/// # Safety
/// `ci` is a `ConstantInfo`.
unsafe fn const_info_fps(ci: Obj) -> (u8, Fp, Fp) {
    // SAFETY: `ci` is a `ConstantInfo` (the contract): each constructor's field 0 is its `*Val`,
    // whose field 0 is the `ConstantVal` (name, level parameters, type).
    unsafe {
        let kind = tag(ci);
        let val = field(ci, 0);
        let cval = field(val, 0);
        let ty = expr_hash(field(cval, 2));
        let iface = ((kind as u128) << 64) | ty as u128;
        // `DefinitionVal`, `TheoremVal` and `OpaqueVal` have their value right after
        // `toConstantVal`.
        let value = match kind {
            1..=3 => expr_hash(field(val, 1)) as u128,
            _ => 0,
        };
        (kind, iface, (iface << 32) ^ value)
    }
}

/// What the log shows for a key: the constant or extension, and the kind of read.
#[derive(Clone)]
struct KeyInfo {
    what: &'static str,
    name: String,
    kind: Option<u8>,
}

thread_local! {
    static KEYS: RefCell<HashMap<Read, KeyInfo>> = RefCell::new(HashMap::new());
}

/// Reads made while no command frame was current, per hook (coverage of the frames).
static UNFRAMED: AtomicU64 = AtomicU64::new(0);

static LOG: Mutex<Option<std::fs::File>> = Mutex::new(None);

fn in_frame() -> bool {
    let yes = record::current_frame().is_some();
    if !yes {
        UNFRAMED.fetch_add(1, Ordering::Relaxed);
    }
    yes
}

fn note(read: Read, info: impl FnOnce() -> KeyInfo) {
    KEYS.with(|k| {
        k.borrow_mut().entry(read).or_insert_with(info);
    });
}

fn name_key(n: Obj) -> (Fp, String) {
    // SAFETY: the hooks receive a borrowed `Name`.
    let s = unsafe { name_string(n) };
    (record::fp_bytes(s.as_bytes()), s)
}

/// Records a constant lookup that returned `r : Option ConstantInfo` (`find?` and friends).
/// `what` names the hook; `full` says whether the caller got the value (`find?`) or only the
/// signature (`findConstVal?`).
///
/// # Safety
/// `n` is a `Name` and `r` an `Option ConstantInfo`, or an `Option ConstantVal` when `!full`.
unsafe fn record_const(what: &'static str, n: Obj, r: Obj, full: bool) {
    if !in_frame() {
        return;
    }
    let (key, name) = name_key(n);
    if is_scalar(r) {
        let read = Read::Const {
            name: key,
            part: ConstPart::Exists,
        };
        note(read, || KeyInfo {
            what,
            name,
            kind: None,
        });
        record::record(read, record::ABSENT);
        return;
    }
    // SAFETY: `r` is `some x`.
    let x = unsafe { field(r, 0) };
    if !full {
        // `ConstantVal`: name, level parameters, type.
        // SAFETY: `x` is the `ConstantVal` `findConstVal?` returned; field 2 is its type.
        let ty = unsafe { expr_hash(field(x, 2)) } as u128;
        let read = Read::Const {
            name: key,
            part: ConstPart::Interface,
        };
        note(read, || KeyInfo {
            what,
            name,
            kind: None,
        });
        record::record(read, ty);
        return;
    }
    // SAFETY: with `full`, `x` is the `ConstantInfo` `find?` returned.
    let (kind, iface, body) = unsafe { const_info_fps(x) };
    // Definitions' values are read by unfolding; theorems' proofs are irrelevant (section 3).
    let (part, fp) = match kind {
        1 | 3 => (ConstPart::Body, body),
        _ => (ConstPart::Interface, iface),
    };
    let read = Read::Const { name: key, part };
    note(read, || KeyInfo {
        what,
        name,
        kind: Some(kind),
    });
    record::record(read, fp);
}

/// `Environment.find?`.
///
/// # Safety
/// Called by Lean with a borrowed `Name` and an owned `Option ConstantInfo`, which it returns.
pub unsafe extern "C" fn rec_const_info(n: Obj, r: Obj) -> Obj {
    // SAFETY: Lean passes a valid `Name` and `Option ConstantInfo` (the contract).
    unsafe { record_const("info", n, r, true) };
    r
}

/// `Environment.findConstVal?`.
///
/// # Safety
/// Called by Lean with a borrowed `Name` and an owned `Option ConstantVal`, which it returns.
pub unsafe extern "C" fn rec_const_val(n: Obj, r: Obj) -> Obj {
    // SAFETY: Lean passes a valid `Name` and `Option ConstantVal` (the contract).
    unsafe { record_const("val", n, r, false) };
    r
}

/// `Environment.findAsync?`: an `AsyncConstantInfo` gives access to the whole constant, so it is
/// recorded like `find?`, from its kind (`AsyncConstantInfo.kind`) and signature.
///
/// # Safety
/// Called by Lean with a borrowed `Name` and an owned `Option AsyncConstantInfo`, which it
/// returns.
pub unsafe extern "C" fn rec_const_async(n: Obj, r: Obj) -> Obj {
    if !in_frame() {
        return r;
    }
    let (key, name) = name_key(n);
    // `AsyncConstantInfo`: name, kind, sig (a `Task ConstantVal`), constInfo (a task); reading the
    // tasks would block, so the prototype records existence only.
    let read = Read::Const {
        name: key,
        part: ConstPart::Exists,
    };
    note(read, || KeyInfo {
        what: "async",
        name,
        kind: None,
    });
    record::record(read, if is_scalar(r) { record::ABSENT } else { 1 });
    r
}

/// `Environment.contains`.
///
/// # Safety
/// Called by Lean with a borrowed `Name`.
pub unsafe extern "C" fn rec_const_exists(n: Obj, r: u8) -> u8 {
    if !in_frame() {
        return r;
    }
    let (key, name) = name_key(n);
    let read = Read::Const {
        name: key,
        part: ConstPart::Exists,
    };
    note(read, || KeyInfo {
        what: "exists",
        name,
        kind: None,
    });
    record::record(read, if r == 0 { record::ABSENT } else { 1 });
    r
}

/// Each extension's version: a fingerprint of the commands that wrote it so far in this file
/// (their input fingerprints, in order), starting from the extension's index. Commands that read
/// an extension record its version, which is comparable between two runs of the same file: it
/// changes exactly when an earlier writer's inputs changed. (Writes are attributed when their
/// command ends, so reads see the version at the command's start; the command's own writes are
/// excluded from its reads.)
static EXT_VERSIONS: Mutex<Option<HashMap<usize, Fp>>> = Mutex::new(None);

/// Versioning by content, for persistent extensions (`sleanHookExtEntries`): after each command,
/// a fingerprint of each one's entries for this module, by extension name, and of the inputs of
/// the commands that wrote the extension without changing its entries (a write of the state
/// that is not an entry). Extensions whose entries cannot be fingerprinted (closures, size) are
/// versioned by their writers.
#[derive(Default)]
struct Content {
    /// Extension name → fingerprint of its entries after the last command.
    entries: HashMap<String, Fp>,
    /// Extension name → fingerprint of the inputs of commands that wrote it without adding
    /// entries.
    side: HashMap<String, Fp>,
    /// Extension index → name, from the reads and writes seen.
    names: HashMap<usize, String>,
    /// The extensions the last command wrote, with its input fingerprint.
    written: Vec<(usize, Fp)>,
}

static CONTENT: Mutex<Option<Content>> = Mutex::new(None);

/// The current command's extension writes, by kind (see `rec_command_end`).
#[derive(Default)]
struct WriteKinds {
    /// Writes that activated a namespace's scoped entries: (extension index, token of the
    /// namespace).
    activated: Vec<(usize, Fp)>,
    /// Extensions written otherwise.
    other: std::collections::HashSet<usize>,
}

thread_local! {
    static WRITE_KINDS: RefCell<WriteKinds> = RefCell::new(WriteKinds::default());
    /// Set by `sleanHookScopedActivate` for the extension write that follows.
    static ACTIVATING: std::cell::Cell<Option<Fp>> = const { std::cell::Cell::new(None) };
}

/// `ScopedEnvExtension.activateScoped`: the next extension write activates namespace `ns`.
///
/// # Safety
/// Called by Lean with a borrowed `Name` and an owned `Environment`, which it returns.
pub unsafe extern "C" fn rec_scoped_activate(ns: Obj, env: Obj) -> Obj {
    // SAFETY: a borrowed `Name`.
    let ns = unsafe { name_string(ns) };
    ACTIVATING.with(|a| a.set(Some(record::fp_bytes(format!("activate {ns}").as_bytes()))));
    env
}

fn ext_version(i: usize) -> Fp {
    {
        let c = CONTENT.lock().unwrap();
        if let Some(c) = c.as_ref()
            && let Some(name) = c.names.get(&i)
            && let Some(fp) = c.entries.get(name)
        {
            let mut h = blake3::Hasher::new();
            h.update(b"content");
            h.update(&fp.to_le_bytes());
            h.update(&c.side.get(name).copied().unwrap_or(0).to_le_bytes());
            return u128::from_le_bytes(h.finalize().as_bytes()[..16].try_into().unwrap());
        }
    }
    let mut v = EXT_VERSIONS.lock().unwrap();
    *v.get_or_insert_with(HashMap::new)
        .entry(i)
        .or_insert_with(|| record::fp_bytes(format!("ext {i}").as_bytes()))
}

fn learn_ext_name(i: usize, name: Obj) {
    let mut c = CONTENT.lock().unwrap();
    let c = c.get_or_insert_with(Content::default);
    c.names.entry(i).or_insert_with(|| {
        // SAFETY: a borrowed `Name`.
        unsafe { name_string(name) }
    });
}

/// After a command: every persistent extension's entries for this module, as an
/// `Array (Name × Array EnvExtensionEntry)`.
///
/// # Safety
/// Called by Lean with a borrowed array and an owned `Command.State`, which it returns.
pub unsafe extern "C" fn rec_ext_entries(entries: Obj, s: Obj) -> Obj {
    let mut fps: Vec<(String, Option<Fp>)> = Vec::new();
    // SAFETY: an `Array (Name × Array EnvExtensionEntry)`.
    unsafe {
        let n = *((entries as *const u8).add(8) as *const usize);
        let data = (entries as *const u8).add(24) as *const Obj;
        for i in 0..n {
            let pair = *data.add(i);
            let name = name_string(field(pair, 0));
            let mut h = blake3::Hasher::new();
            let mut budget = 1 << 22;
            let fp = hash_value(&mut h, field(pair, 1), &mut budget)
                .map(|()| u128::from_le_bytes(h.finalize().as_bytes()[..16].try_into().unwrap()));
            fps.push((name, fp));
        }
    }
    let mut c = CONTENT.lock().unwrap();
    let c = c.get_or_insert_with(Content::default);
    let written = std::mem::take(&mut c.written);
    let trace = std::env::var("SLEAN_HOOKS_TRACE_CONTENT").ok();
    for (name, fp) in fps {
        if trace.as_deref() == Some(name.as_str()) {
            eprintln!(
                "slean-hooks: content of {name}: {}",
                fp.map_or("not fingerprinted".to_string(), hex)
            );
        }
        match fp {
            Some(fp) => {
                let old = c.entries.insert(name.clone(), fp);
                // A write that left the entries alone changed the state some other way: readers
                // depend on that writer. (SLEAN_HOOKS_NO_SIDE=1 drops this, to measure it.)
                if old == Some(fp) && std::env::var_os("SLEAN_HOOKS_NO_SIDE").is_none() {
                    for &(i, input) in &written {
                        if c.names.get(&i) == Some(&name) {
                            if std::env::var_os("SLEAN_HOOKS_TRACE_SIDE").is_some() {
                                eprintln!(
                                    "slean-hooks: {name} written without new entries by command {}",
                                    hex(input)
                                );
                            }
                            let side = c.side.get(&name).copied().unwrap_or(0);
                            let mut h = blake3::Hasher::new();
                            h.update(&side.to_le_bytes());
                            h.update(&input.to_le_bytes());
                            let new = u128::from_le_bytes(
                                h.finalize().as_bytes()[..16].try_into().unwrap(),
                            );
                            c.side.insert(name.clone(), new);
                        }
                    }
                }
            }
            None => {
                c.entries.remove(&name);
            }
        }
    }
    s
}

fn ext_index(idx: Obj) -> usize {
    if is_scalar(idx) {
        unbox(idx)
    } else {
        usize::MAX
    }
}

/// `EnvExtension.getState`: the extension with index `idx` (a `Nat`) and name `name` has state
/// `s`. Inside a keyed read of the same extension, the keyed read covers it.
///
/// # Safety
/// Called by Lean with a borrowed `Nat`, a borrowed `Name` and an owned state, which it returns.
pub unsafe extern "C" fn rec_ext_read(idx: Obj, name: Obj, s: Obj) -> Obj {
    if STRUCTURAL.with(|d| d.get()) > 0 || !in_frame() {
        return s;
    }
    let i = ext_index(idx);
    learn_ext_name(i, name);
    let covered = KEYED.with(|k| {
        let mut k = k.borrow_mut();
        for entry in k.iter_mut().rev() {
            // SAFETY: both are borrowed `Name`s, alive during the keyed read.
            if (entry.ext == name as usize
                || unsafe { name_string(name) == name_string(entry.ext as Obj) })
                // Another extension with the same name is not covered.
                && entry.idx.is_none_or(|j| j == i)
            {
                entry.idx = Some(i);
                return true;
            }
        }
        false
    });
    if covered {
        return s;
    }
    if let Some(trace) = std::env::var_os("SLEAN_HOOKS_TRACE_EXT")
        // SAFETY: Lean passes the extension's `Name` (the contract).
        && unsafe { name_string(name) } == trace.to_string_lossy()
    {
        // Who reads this extension whole: the native stack names the Lean functions.
        eprintln!(
            "slean-hooks: whole read of {}\n{}",
            trace.to_string_lossy(),
            std::backtrace::Backtrace::force_capture()
        );
    }
    let read = Read::Ext { ext: i as Fp };
    note(read, || KeyInfo {
        what: "ext",
        // SAFETY: a borrowed `Name`.
        name: unsafe { name_string(name) },
        kind: None,
    });
    record::record(read, ext_version(i));
    s
}

/// A keyed read in progress: the `Name` object of the extension it reads (borrowed from the
/// caller for the read's duration), and the extension's index once a whole-state read inside it
/// showed it.
struct Keyed {
    ext: usize,
    idx: Option<usize>,
}

thread_local! {
    static KEYED: RefCell<Vec<Keyed>> = const { RefCell::new(Vec::new()) };
    /// Nesting depth of structural bookkeeping (a scope's push and pop), during which extension
    /// reads and writes are not recorded: they leave what the extensions contain unchanged.
    static STRUCTURAL: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Start of structural bookkeeping (`ScopedEnvExtension.pushScope` and `popScope`).
///
/// # Safety
/// Called by Lean with an owned `Environment`, which it returns.
pub unsafe extern "C" fn rec_structural_begin(env: Obj) -> Obj {
    STRUCTURAL.with(|d| d.set(d.get() + 1));
    env
}

/// End of structural bookkeeping.
///
/// # Safety
/// Called by Lean with an owned `Environment`, which it returns.
pub unsafe extern "C" fn rec_structural_end(env: Obj) -> Obj {
    STRUCTURAL.with(|d| d.set(d.get().saturating_sub(1)));
    env
}

/// Reads made by linters, which run in their own frame: they only produce messages, so they
/// are a separate query and not inputs of the command.
static LINT_READS: AtomicU64 = AtomicU64::new(0);

/// Keyed reads left open at the end of a command (an exception skipped their end hook).
static UNBALANCED: AtomicU64 = AtomicU64::new(0);

/// The linters of a command start: their reads go to a frame of their own.
///
/// # Safety
/// Called by Lean with an owned `Command.State`, which it returns.
pub unsafe extern "C" fn rec_lint_begin(s: Obj) -> Obj {
    if record::current_frame().is_some() {
        record::push_frame();
        LINT_DEPTH.with(|d| d.set(d.get() + 1));
    }
    s
}

/// The linters of a command ended.
///
/// # Safety
/// Called by Lean with an owned `Command.State`, which it returns.
pub unsafe extern "C" fn rec_lint_end(s: Obj) -> Obj {
    if LINT_DEPTH.with(|d| d.get()) > 0 {
        LINT_DEPTH.with(|d| d.set(d.get() - 1));
        if let Some(rec) = record::pop_frame() {
            LINT_READS.fetch_add(rec.reads.len() as u64, Ordering::Relaxed);
        }
    }
    s
}

thread_local! {
    static LINT_DEPTH: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The start of a keyed read of the extension named `ext`.
///
/// # Safety
/// Called by Lean with a borrowed `Name` and an owned `Environment`, which it returns.
pub unsafe extern "C" fn rec_keyed_begin(ext: Obj, env: Obj) -> Obj {
    KEYED.with(|k| {
        k.borrow_mut().push(Keyed {
            ext: ext as usize,
            idx: None,
        })
    });
    env
}

/// Feeds a structural fingerprint of a plain-data Lean object graph to `h`: constructors with
/// their scalars, arrays, scalar arrays and strings. `None` for anything else (closures, thunks,
/// tasks, references, big numbers), or past `budget` objects.
///
/// # Safety
/// `o` is a Lean object.
unsafe fn hash_value(h: &mut blake3::Hasher, o: Obj, budget: &mut usize) -> Option<()> {
    if is_scalar(o) {
        h.update(b"s");
        h.update(&(unbox(o) as u64).to_le_bytes());
        return Some(());
    }
    if *budget == 0 {
        return None;
    }
    *budget -= 1;
    // SAFETY: `o` is a heap Lean object (the contract; scalars returned above): its tag says
    // its kind, and each arm reads only what lean.h lays out for that kind.
    unsafe {
        let t = tag(o);
        match t {
            0..=243 => {
                let n = (*o).other as usize;
                let size = (*o).cs_sz as usize;
                h.update(&[b'c', t, n as u8]);
                for i in 0..n {
                    hash_value(h, field(o, i), budget)?;
                }
                let scalars = size.checked_sub(8 + 8 * n)?;
                let p = (o as *const u8).add(8 + 8 * n);
                h.update(std::slice::from_raw_parts(p, scalars));
            }
            246 => {
                let n = *((o as *const u8).add(8) as *const usize);
                h.update(b"A");
                h.update(&(n as u64).to_le_bytes());
                let data = (o as *const u8).add(24) as *const Obj;
                for i in 0..n {
                    hash_value(h, *data.add(i), budget)?;
                }
            }
            248 => {
                let n = *((o as *const u8).add(8) as *const usize);
                let elem = ((*o).other & 0x7f) as usize;
                h.update(b"S");
                h.update(std::slice::from_raw_parts(
                    (o as *const u8).add(24),
                    n * elem,
                ));
            }
            249 => {
                let s = string(o);
                h.update(b"t");
                h.update(&(s.len() as u64).to_le_bytes());
                h.update(s.as_bytes());
            }
            _ => return None,
        }
    }
    Some(())
}

/// The fingerprint of a keyed read's result, by its `kind` (see `sleanHookKeyedEnd`).
///
/// # Safety
/// `r` has the shape `kind` says.
unsafe fn keyed_fp(kind: u8, r: Obj) -> Option<Fp> {
    let mut h = blake3::Hasher::new();
    // SAFETY: `r` has the shape `kind` says (the contract), which each arm reads.
    unsafe {
        match kind {
            0 => {
                // A `List (AttributeEntry γ)`: the declarations, in order (their values are
                // closures, functions of the declarations).
                let mut l = r;
                while !is_scalar(l) {
                    let entry = field(l, 0);
                    h.update(name_string(field(field(entry, 0), 1)).as_bytes());
                    h.update(b"\0");
                    l = field(l, 1);
                }
            }
            1 => {
                let mut budget = 1 << 20;
                hash_value(&mut h, r, &mut budget)?;
            }
            _ => {
                h.update(&[unbox(r) as u8]);
            }
        }
    }
    Some(u128::from_le_bytes(
        h.finalize().as_bytes()[..16].try_into().unwrap(),
    ))
}

/// The end of the keyed read of the extension named `ext` at `key`, which found `r`.
///
/// # Safety
/// Called by Lean with two borrowed `Name`s and an owned result of shape `kind`, which it
/// returns.
pub unsafe extern "C" fn rec_keyed_end(ext: Obj, key: Obj, kind: u8, r: Obj) -> Obj {
    let Some(entry) = KEYED.with(|k| k.borrow_mut().pop()) else {
        return r;
    };
    if !in_frame() {
        return r;
    }
    // SAFETY: borrowed `Name`s.
    let (ext_name, key_name) = unsafe { (name_string(ext), name_string(key)) };
    let key_fp = record::fp_bytes(key_name.as_bytes());
    unsafe { finish_keyed(&entry, ext_name, key_fp, key_name, kind, r) };
    r
}

/// Like [`rec_keyed_end`], for a read keyed by an `Expr`.
///
/// # Safety
/// Called by Lean with a borrowed `Name`, a borrowed `Expr` and an owned result of shape `kind`,
/// which it returns.
pub unsafe extern "C" fn rec_keyed_end_expr(ext: Obj, key: Obj, kind: u8, r: Obj) -> Obj {
    let Some(entry) = KEYED.with(|k| k.borrow_mut().pop()) else {
        return r;
    };
    if !in_frame() {
        return r;
    }
    // SAFETY: a borrowed `Name` and a borrowed `Expr`.
    let ext_name = unsafe { name_string(ext) };
    let mut eh = ExprHasher {
        h: blake3::Hasher::new(),
        ids: HashMap::new(),
        budget: 1 << 20,
    };
    // SAFETY: `key` is the borrowed `Expr` Lean passed (the contract).
    let key_fp = match unsafe { eh.expr(key) } {
        Some(()) => u128::from_le_bytes(eh.h.finalize().as_bytes()[..16].try_into().unwrap()),
        None => {
            // An unhashable key: fall back to the whole extension.
            if let Some(i) = entry.idx {
                record_whole_ext(i, &ext_name);
            }
            return r;
        }
    };
    // SAFETY: `r` is the result Lean passed, of the shape `kind` names (the contract).
    unsafe { finish_keyed(&entry, ext_name, key_fp, hex(key_fp), kind, r) };
    r
}

/// `sleanHookKeyedEndValue`: like [`rec_keyed_end`], for a read keyed by plain data (a cache's
/// key), fingerprinted by its structure.
///
/// # Safety
/// Called by Lean with a borrowed `Name`, a borrowed key, a `UInt8` and an owned result, which it
/// returns.
pub unsafe extern "C" fn rec_keyed_end_value(ext: Obj, key: Obj, kind: u8, r: Obj) -> Obj {
    let Some(entry) = KEYED.with(|k| k.borrow_mut().pop()) else {
        return r;
    };
    if !in_frame() {
        return r;
    }
    // SAFETY: a borrowed `Name`.
    let ext_name = unsafe { name_string(ext) };
    let mut h = blake3::Hasher::new();
    let mut budget = 1 << 20;
    // SAFETY: a borrowed Lean object.
    let key_fp = match unsafe { hash_value(&mut h, key, &mut budget) } {
        Some(()) => u128::from_le_bytes(h.finalize().as_bytes()[..16].try_into().unwrap()),
        None => {
            // An unhashable key: fall back to the whole extension.
            if let Some(i) = entry.idx {
                record_whole_ext(i, &ext_name);
            }
            return r;
        }
    };
    // SAFETY: `r` is the result Lean passed, of the shape `kind` names (the contract).
    unsafe { finish_keyed(&entry, ext_name, key_fp, hex(key_fp), kind, r) };
    r
}

fn record_whole_ext(i: usize, ext_name: &str) {
    let read = Read::Ext { ext: i as Fp };
    note(read, || KeyInfo {
        what: "ext",
        name: ext_name.to_string(),
        kind: None,
    });
    record::record(read, ext_version(i));
}

/// Records the keyed read of `ext_name` at `key_fp` that found `r`, or the whole extension when
/// `r` cannot be fingerprinted.
///
/// # Safety
/// `r` has the shape `kind` says.
unsafe fn finish_keyed(
    entry: &Keyed,
    ext_name: String,
    key_fp: Fp,
    key_label: String,
    kind: u8,
    r: Obj,
) {
    let keyed = Read::ExtKey {
        // Extensions can share a name (all of `mkOrderedDeclSetExt`'s are named after it): the
        // index, when a read inside showed it, tells them apart.
        ext: record::fp_bytes(
            match entry.idx {
                Some(i) => format!("{ext_name}#{i}"),
                None => ext_name.clone(),
            }
            .as_bytes(),
        ),
        key: key_fp,
    };
    if record::is_recorded(&keyed) {
        return;
    }
    // SAFETY: `r` has the shape `kind` says (the contract).
    match unsafe { keyed_fp(kind, r) } {
        Some(fp) => {
            note(keyed, || KeyInfo {
                what: "keyed",
                name: format!("{ext_name} {key_label}"),
                kind: None,
            });
            record::record(keyed, fp);
        }
        None => {
            // Not plain data: fall back to the whole extension, as without the keyed hook.
            if let Some(i) = entry.idx {
                record_whole_ext(i, &ext_name);
            }
        }
    }
}

/// A fingerprint of an `Expr` that does not depend on the identities of its free variables and
/// metavariables (numbered by first appearance), nor on its cached data (whose hash mixes those
/// identities in).
struct ExprHasher {
    h: blake3::Hasher,
    ids: HashMap<String, u64>,
    budget: usize,
}

impl ExprHasher {
    fn id(&mut self, name: String) {
        let n = self.ids.len() as u64;
        let i = *self.ids.entry(name).or_insert(n);
        self.h.update(&i.to_le_bytes());
    }

    fn name(&mut self, n: Obj) {
        // SAFETY: callers pass `Name` fields.
        let s = unsafe { name_string(n) };
        self.h.update(&(s.len() as u64).to_le_bytes());
        self.h.update(s.as_bytes());
    }

    fn nat(&mut self, n: Obj) -> Option<()> {
        if !is_scalar(n) {
            return None;
        }
        self.h.update(&(unbox(n) as u64).to_le_bytes());
        Some(())
    }

    /// # Safety
    /// `l` is a `Level`.
    unsafe fn level(&mut self, l: Obj) -> Option<()> {
        if is_scalar(l) {
            self.h.update(b"z");
            return Some(());
        }
        // SAFETY: `l` is a heap `Level` (the contract): `succ` has one field, `max`/`imax` two,
        // `param`/`mvar` a name, as each arm reads.
        unsafe {
            match tag(l) {
                0 => {
                    self.h.update(b"z");
                }
                1 => {
                    self.h.update(b"S");
                    self.level(field(l, 0))?;
                }
                2 | 3 => {
                    self.h.update(if tag(l) == 2 { b"M" } else { b"I" });
                    self.level(field(l, 0))?;
                    self.level(field(l, 1))?;
                }
                4 => {
                    self.h.update(b"P");
                    self.name(field(l, 0));
                }
                5 => {
                    self.h.update(b"?");
                    self.id(name_string(field(l, 0)));
                }
                _ => return None,
            }
        }
        Some(())
    }

    /// # Safety
    /// `e` is an `Expr`.
    unsafe fn expr(&mut self, e: Obj) -> Option<()> {
        if is_scalar(e) || self.budget == 0 {
            return None;
        }
        self.budget -= 1;
        // SAFETY: `e` is a heap `Expr` (the contract), whose constructor tag says which fields
        // each arm reads.
        unsafe {
            match tag(e) {
                0 => {
                    self.h.update(b"b");
                    self.nat(field(e, 0))?;
                }
                1 | 2 => {
                    self.h.update(if tag(e) == 1 { b"f" } else { b"m" });
                    self.id(name_string(field(e, 0)));
                }
                3 => {
                    self.h.update(b"s");
                    self.level(field(e, 0))?;
                }
                4 => {
                    self.h.update(b"c");
                    self.name(field(e, 0));
                    let mut us = field(e, 1);
                    while !is_scalar(us) {
                        self.level(field(us, 0))?;
                        us = field(us, 1);
                    }
                }
                5 => {
                    self.h.update(b"a");
                    self.expr(field(e, 0))?;
                    self.expr(field(e, 1))?;
                }
                6 | 7 => {
                    self.h.update(if tag(e) == 6 { b"l" } else { b"p" });
                    self.name(field(e, 0));
                    self.expr(field(e, 1))?;
                    self.expr(field(e, 2))?;
                    // `binderInfo`, after the 8-byte `data`.
                    self.h.update(&[(scalar_u64(e, 8) & 0xff) as u8]);
                }
                8 => {
                    self.h.update(b"e");
                    self.name(field(e, 0));
                    self.expr(field(e, 1))?;
                    self.expr(field(e, 2))?;
                    self.expr(field(e, 3))?;
                    self.h.update(&[(scalar_u64(e, 8) & 0xff) as u8]);
                }
                9 => {
                    self.h.update(b"i");
                    let mut budget = 1 << 16;
                    hash_value(&mut self.h, field(e, 0), &mut budget)?;
                }
                10 => {
                    self.h.update(b"d");
                    let mut budget = 1 << 16;
                    hash_value(&mut self.h, field(e, 0), &mut budget)?;
                    self.expr(field(e, 1))?;
                }
                11 => {
                    self.h.update(b"j");
                    self.name(field(e, 0));
                    self.nat(field(e, 1))?;
                    self.expr(field(e, 2))?;
                }
                _ => return None,
            }
        }
        Some(())
    }
}

/// `EnvExtension.setState` / `modifyState` on the extension with index `idx`.
///
/// # Safety
/// Called by Lean with a borrowed `Nat`, a borrowed `Name` and an owned extension array, which
/// it returns.
pub unsafe extern "C" fn rec_ext_write(idx: Obj, name: Obj, exts: Obj) -> Obj {
    if STRUCTURAL.with(|d| d.get()) == 0 && record::current_frame().is_some() {
        let i = ext_index(idx);
        learn_ext_name(i, name);
        if let Some(trace) = std::env::var_os("SLEAN_HOOKS_TRACE_WRITE")
            // SAFETY: Lean passes the extension's `Name` (the contract).
            && unsafe { name_string(name) } == trace.to_string_lossy()
        {
            // Who writes this extension: the native stack names the Lean functions.
            eprintln!(
                "slean-hooks: write of {}\n{}",
                trace.to_string_lossy(),
                std::backtrace::Backtrace::force_capture()
            );
        }
        let read = Read::Ext { ext: i as Fp };
        WRITE_KINDS.with(|w| {
            let mut w = w.borrow_mut();
            match ACTIVATING.with(|a| a.take()) {
                Some(token) => w.activated.push((i, token)),
                None => {
                    w.other.insert(i);
                }
            }
        });
        note(read, || KeyInfo {
            what: "ext",
            // SAFETY: a borrowed `Name`.
            name: unsafe { name_string(name) },
            kind: None,
        });
        record::wrote(read);
    }
    exts
}

/// Feeds a position-independent fingerprint of a `Syntax` tree to `h`: node kinds, atoms and
/// identifiers, without source positions or whitespace.
///
/// # Safety
/// `stx` is a `Syntax`.
unsafe fn hash_syntax(h: &mut blake3::Hasher, stx: Obj) {
    // SAFETY: `stx` is a `Syntax` (the contract): `missing` is a scalar, `node`, `atom` and
    // `ident` carry the fields each arm reads.
    unsafe {
        if is_scalar(stx) {
            h.update(b"m");
            return;
        }
        match tag(stx) {
            1 => {
                h.update(b"n");
                h.update(name_string(field(stx, 1)).as_bytes());
                let args = field(stx, 2);
                let n = *((args as *const u8).add(8) as *const usize);
                h.update(&(n as u64).to_le_bytes());
                let data = (args as *const u8).add(24) as *const Obj;
                for i in 0..n {
                    hash_syntax(h, *data.add(i));
                }
            }
            2 => {
                h.update(b"a");
                let s = string(field(stx, 1));
                h.update(&(s.len() as u64).to_le_bytes());
                h.update(s.as_bytes());
            }
            3 => {
                h.update(b"i");
                let s = name_string(field(stx, 2));
                h.update(&(s.len() as u64).to_le_bytes());
                h.update(s.as_bytes());
            }
            _ => {
                h.update(b"m");
            }
        }
    }
}

fn hex(fp: Fp) -> String {
    format!("{fp:032x}")
}

thread_local! {
    /// The syntax fingerprints of the commands being elaborated on this thread.
    static COMMANDS: RefCell<Vec<Fp>> = const { RefCell::new(Vec::new()) };
}

/// The start of a command at byte position `pos` (a `Nat`): opens its frame.
///
/// # Safety
/// Called by Lean with a borrowed `Nat` and an owned `Syntax`, which it returns.
pub unsafe extern "C" fn rec_command_begin(_pos: Obj, stx: Obj) -> Obj {
    flush_pending();
    WRITE_KINDS.with(|w| *w.borrow_mut() = WriteKinds::default());
    let mut h = blake3::Hasher::new();
    // SAFETY: Lean passes the command's `Syntax` (the contract).
    unsafe { hash_syntax(&mut h, stx) };
    let fp = u128::from_le_bytes(h.finalize().as_bytes()[..16].try_into().unwrap());
    COMMANDS.with(|c| c.borrow_mut().push(fp));
    record::push_frame();
    stx
}

/// The end of the command at byte position `pos`: closes its frame, advances the versions of the
/// extensions it wrote, and logs what it read.
///
/// # Safety
/// Called by Lean with a borrowed `Nat` and an owned `Command.State`, which it returns.
pub unsafe extern "C" fn rec_command_end(pos: Obj, s: Obj) -> Obj {
    let Some(rec) = record::pop_frame() else {
        return s;
    };
    // A keyed read that an exception interrupted never reached its end hook; it must not keep
    // covering reads in later commands.
    KEYED.with(|k| {
        let mut k = k.borrow_mut();
        if !k.is_empty() {
            UNBALANCED.fetch_add(k.len() as u64, Ordering::Relaxed);
            k.clear();
        }
    });
    let syntax = COMMANDS.with(|c| c.borrow_mut().pop()).unwrap_or(0);
    // The command's input fingerprint: its syntax and everything it read, in order.
    let mut h = blake3::Hasher::new();
    h.update(&syntax.to_le_bytes());
    for (read, fp) in &rec.reads {
        h.update(format!("{read:?}").as_bytes());
        h.update(&fp.to_le_bytes());
    }
    let input = u128::from_le_bytes(h.finalize().as_bytes()[..16].try_into().unwrap());
    let mut written = Vec::new();
    for w in &rec.writes {
        if let Read::Ext { ext } = *w {
            let i = ext as usize;
            let old = ext_version(i);
            let mut h = blake3::Hasher::new();
            h.update(&old.to_le_bytes());
            h.update(&input.to_le_bytes());
            let new = u128::from_le_bytes(h.finalize().as_bytes()[..16].try_into().unwrap());
            EXT_VERSIONS
                .lock()
                .unwrap()
                .get_or_insert_with(HashMap::new)
                .insert(i, new);
            written.push(i);
        }
    }
    // What each written extension's state now depends on: the namespaces it activated (a
    // function of the namespace and of its entries), and this command's inputs for its other
    // writes.
    let kinds = WRITE_KINDS.with(|w| std::mem::take(&mut *w.borrow_mut()));
    let mut tokens = Vec::new();
    for &i in &written {
        tokens.extend(kinds.activated.iter().filter(|(j, _)| *j == i).copied());
        if kinds.other.contains(&i) {
            tokens.push((i, input));
        }
    }
    CONTENT
        .lock()
        .unwrap()
        .get_or_insert_with(Content::default)
        .written = tokens;
    let pos = if is_scalar(pos) { unbox(pos) } else { 0 };
    let keys = KEYS.with(|k| std::mem::take(&mut *k.borrow_mut()));
    if let Some(line) = log_line(pos, syntax, input, &rec, &written, &keys) {
        // Written once the command's outputs are known (`rec_command_output`), or by the next
        // command.
        flush_pending();
        PENDING.with(|p| *p.borrow_mut() = Some(line));
    }
    s
}

thread_local! {
    /// The log line of the command that just ended, waiting for its outputs.
    static PENDING: RefCell<Option<String>> = const { RefCell::new(None) };
    /// The local constants seen so far, with their fingerprints.
    static CONSTS_SEEN: RefCell<HashMap<String, (Fp, Fp)>> = RefCell::new(HashMap::new());
}

fn write_log(line: &str) {
    let mut log = LOG.lock().unwrap();
    if log.is_none()
        && let Some(path) = std::env::var_os("SLEAN_HOOKS_LOG")
    {
        *log = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)
            .ok();
    }
    if let Some(f) = log.as_mut() {
        let _ = writeln!(f, "{line}");
    }
}

fn flush_pending() {
    if let Some(line) = PENDING.with(|p| p.borrow_mut().take()) {
        write_log(&line);
    }
}

/// The outputs of the command that just ended: `consts`, the local constants so far (a
/// `List (Name × ConstantInfo)`), and `msgs`, its messages (a `List String`). Completes the
/// command's log line with a fingerprint of the constants it added and of its messages.
///
/// # Safety
/// Called by Lean with two borrowed lists and an owned `Command.State`, which it returns.
pub unsafe extern "C" fn rec_command_output(consts: Obj, msgs: Obj, s: Obj) -> Obj {
    let Some(line) = PENDING.with(|p| p.borrow_mut().take()) else {
        return s;
    };
    let mut added: Vec<(String, Fp, Fp)> = Vec::new();
    CONSTS_SEEN.with(|seen| {
        let mut seen = seen.borrow_mut();
        let mut l = consts;
        while !is_scalar(l) {
            // SAFETY: a `List (Name × ConstantInfo)`.
            unsafe {
                let pair = field(l, 0);
                let name = name_string(field(pair, 0));
                if !seen.contains_key(&name) {
                    let (_, iface, body) = const_info_fps(field(pair, 1));
                    seen.insert(name.clone(), (iface, body));
                    added.push((name, iface, body));
                }
                l = field(l, 1);
            }
        }
    });
    added.sort();
    let mut h = blake3::Hasher::new();
    for (n, i, b) in &added {
        h.update(n.as_bytes());
        h.update(&i.to_le_bytes());
        h.update(&b.to_le_bytes());
    }
    let mut m = msgs;
    while !is_scalar(m) {
        // SAFETY: a `List String`.
        unsafe {
            let s = string(field(m, 0));
            h.update(&(s.len() as u64).to_le_bytes());
            h.update(s.as_bytes());
            m = field(m, 1);
        }
    }
    let output = u128::from_le_bytes(h.finalize().as_bytes()[..16].try_into().unwrap());
    let line = format!(
        "{},\"output\":\"{}\",\"added\":{}}}",
        line.strip_suffix('}').unwrap_or(&line),
        hex(output),
        added.len()
    );
    write_log(&line);
    s
}

/// One JSON line: the command's position, syntax and input fingerprints, the reads made outside
/// any frame so far, its reads in order as `[hook, key, part, kind, fingerprint]`, and the
/// extensions it wrote.
fn log_line(
    pos: usize,
    syntax: Fp,
    input: Fp,
    rec: &record::Recording,
    written: &[usize],
    keys: &HashMap<Read, KeyInfo>,
) -> Option<String> {
    std::env::var_os("SLEAN_HOOKS_LOG")?;
    let mut reads = Vec::with_capacity(rec.reads.len());
    for (read, fp) in &rec.reads {
        let Some(info) = keys.get(read) else { continue };
        let part = match read {
            Read::Const { part, .. } => format!("{part:?}"),
            _ => "State".to_string(),
        };
        let kind = info
            .kind
            .map_or("", |k| KINDS.get(k as usize).copied().unwrap_or("?"));
        reads.push(format!(
            "[\"{}\",{},\"{}\",\"{}\",\"{}\"]",
            info.what,
            json_string(&info.name),
            part,
            kind,
            hex(*fp)
        ));
    }
    let written: Vec<String> = written
        .iter()
        .map(|&i| {
            let name = keys
                .get(&Read::Ext { ext: i as Fp })
                .map_or_else(|| i.to_string(), |k| k.name.clone());
            json_string(&name)
        })
        .collect();
    Some(format!(
        "{{\"pos\":{pos},\"syntax\":\"{}\",\"input\":\"{}\",\"unframed\":{},\"lint\":{},\"unbalanced\":{},\"reads\":[{}],\"writes\":[{}]}}",
        hex(syntax),
        hex(input),
        UNFRAMED.load(Ordering::Relaxed),
        LINT_READS.load(Ordering::Relaxed),
        UNBALANCED.load(Ordering::Relaxed),
        reads.join(","),
        written.join(",")
    ))
}

fn json_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

type ObjHook = unsafe extern "C" fn(Obj, Obj) -> Obj;
type ExtHook = unsafe extern "C" fn(Obj, Obj, Obj) -> Obj;

/// `struct slean_hooks` of the patched `src/runtime/object.cpp`: the recorders the hooks call.
#[repr(C)]
pub struct Hooks {
    size: usize,
    const_async: ObjHook,
    const_val: ObjHook,
    const_info: ObjHook,
    const_exists: unsafe extern "C" fn(Obj, u8) -> u8,
    ext_read: ExtHook,
    ext_write: ExtHook,
    command_begin: ObjHook,
    command_end: ObjHook,
    keyed_begin: ObjHook,
    keyed_end: unsafe extern "C" fn(Obj, Obj, u8, Obj) -> Obj,
    structural_begin: unsafe extern "C" fn(Obj) -> Obj,
    structural_end: unsafe extern "C" fn(Obj) -> Obj,
    lint_begin: unsafe extern "C" fn(Obj) -> Obj,
    lint_end: unsafe extern "C" fn(Obj) -> Obj,
    keyed_end_expr: unsafe extern "C" fn(Obj, Obj, u8, Obj) -> Obj,
    command_output: unsafe extern "C" fn(Obj, Obj, Obj) -> Obj,
    ext_entries: ObjHook,
    scoped_activate: ObjHook,
    keyed_end_value: unsafe extern "C" fn(Obj, Obj, u8, Obj) -> Obj,
}

/// The recorders of this crate, in the layout `slean_hooks_register` expects.
pub static HOOKS: Hooks = Hooks {
    size: std::mem::size_of::<Hooks>(),
    const_async: rec_const_async,
    const_val: rec_const_val,
    const_info: rec_const_info,
    const_exists: rec_const_exists,
    ext_read: rec_ext_read,
    ext_write: rec_ext_write,
    command_begin: rec_command_begin,
    command_end: rec_command_end,
    keyed_begin: rec_keyed_begin,
    keyed_end: rec_keyed_end,
    structural_begin: rec_structural_begin,
    structural_end: rec_structural_end,
    lint_begin: rec_lint_begin,
    lint_end: rec_lint_end,
    keyed_end_expr: rec_keyed_end_expr,
    command_output: rec_command_output,
    ext_entries: rec_ext_entries,
    scoped_activate: rec_scoped_activate,
    keyed_end_value: rec_keyed_end_value,
};

unsafe extern "C" {
    fn dlsym(
        handle: *mut std::ffi::c_void,
        symbol: *const std::ffi::c_char,
    ) -> *mut std::ffi::c_void;
}

/// Registers [`HOOKS`] with the patched Lean loaded in this process, if any; returns whether
/// the hooks are now live.
pub fn register() -> bool {
    // SAFETY: `RTLD_DEFAULT` is the null handle on glibc; the symbol, when present, is
    // `bool slean_hooks_register(slean_hooks const *)`.
    unsafe {
        let f = dlsym(std::ptr::null_mut(), c"slean_hooks_register".as_ptr());
        if f.is_null() {
            return false;
        }
        let f: unsafe extern "C" fn(*const Hooks) -> bool = std::mem::transmute(f);
        f(&HOOKS)
    }
}

/// When preloaded into the patched reference `lean` with `SLEAN_HOOKS_LOG` set, registers the
/// recorders before Lean starts.
extern "C" fn preload_init() {
    if std::env::var_os("SLEAN_HOOKS_LOG").is_some() && !register() {
        eprintln!("slean-hooks: this process has no slean_hooks_register (not a patched Lean)");
    }
}

// The loader runs it at load: ELF's `.init_array`, Mach-O's `__mod_init_func` (spec 035 FR7).
#[used]
#[cfg_attr(not(target_vendor = "apple"), unsafe(link_section = ".init_array"))]
#[cfg_attr(
    target_vendor = "apple",
    unsafe(link_section = "__DATA,__mod_init_func")
)]
static PRELOAD_INIT: extern "C" fn() = preload_init;

#[cfg(test)]
mod tests {
    use super::*;

    /// Builds Lean objects by hand, with the layouts of `lean.h`, for the decoders.
    struct Heap(Vec<Box<[u64]>>);

    impl Heap {
        fn alloc(&mut self, words: usize) -> *mut u64 {
            let mut b = vec![0u64; words].into_boxed_slice();
            let p = b.as_mut_ptr();
            self.0.push(b);
            p
        }

        fn ctor(&mut self, tag: u8, objs: &[Obj], scalars: &[u64]) -> Obj {
            let p = self.alloc(1 + objs.len() + scalars.len());
            // SAFETY: `p` points to a fresh zeroed allocation of exactly the header, the object
            // fields and the scalars written here.
            unsafe {
                let h = p as *mut LeanObject;
                (*h).rc = 1;
                (*h).other = objs.len() as u8;
                (*h).tag = tag;
                for (i, o) in objs.iter().enumerate() {
                    *p.add(1 + i) = *o as u64;
                }
                for (i, s) in scalars.iter().enumerate() {
                    *p.add(1 + objs.len() + i) = *s;
                }
            }
            p as Obj
        }

        fn string(&mut self, s: &str) -> Obj {
            let words = 4 + s.len().div_ceil(8) + 1;
            let p = self.alloc(words);
            // SAFETY: `p` points to a fresh zeroed allocation of `words` words: the header, the
            // size, capacity and length words, then the bytes with room for the NUL.
            unsafe {
                let h = p as *mut LeanObject;
                (*h).rc = 1;
                (*h).tag = 249; // LeanString
                *p.add(1) = s.len() as u64 + 1;
                *p.add(2) = s.len() as u64 + 1;
                *p.add(3) = s.chars().count() as u64;
                std::ptr::copy_nonoverlapping(s.as_ptr(), (p.add(4)) as *mut u8, s.len());
            }
            p as Obj
        }

        fn name(&mut self, parts: &[&str]) -> Obj {
            let mut n = 1 as Obj; // `Name.anonymous` is `lean_box(0)`
            for p in parts {
                let s = self.string(p);
                // `Name.str p s`, with the cached hash as its scalar.
                n = self.ctor(1, &[n, s], &[0]);
            }
            n
        }
    }

    #[test]
    fn decodes_names_and_hashes_syntax_without_positions() {
        let mut heap = Heap(Vec::new());
        let n = heap.name(&["Mathlib", "Order", "Basic"]);
        // SAFETY (this test): the heap builds `Name`s and `Syntax` with lean.h's layouts.
        assert_eq!(unsafe { name_string(n) }, "Mathlib.Order.Basic");
        let num = heap.ctor(2, &[n, (7usize << 1 | 1) as Obj], &[0]);
        // SAFETY: as above.
        assert_eq!(unsafe { name_string(num) }, "Mathlib.Order.Basic.7");

        // `Syntax.atom info "theorem"` with two different source infos hashes the same.
        let fp = |heap: &mut Heap, pos: usize| {
            let info = heap.ctor(0, &[(pos << 1 | 1) as Obj], &[]);
            let s = heap.string("theorem");
            let atom = heap.ctor(2, &[info, s], &[]);
            let mut h = blake3::Hasher::new();
            // SAFETY: `atom` is a `Syntax.atom` built with lean.h's layout.
            unsafe { hash_syntax(&mut h, atom) };
            h.finalize()
        };
        let a = fp(&mut heap, 10);
        let b = fp(&mut heap, 2000);
        assert_eq!(a, b);
        let mut h = blake3::Hasher::new();
        // SAFETY: `Syntax.missing` is the scalar `lean_box(0)`.
        unsafe { hash_syntax(&mut h, 1 as Obj) };
        assert_ne!(a, h.finalize());
    }
}
