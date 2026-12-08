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
    unsafe { (*o).tag }
}

/// Field `i` of a constructor object (`lean_ctor_get`).
///
/// # Safety
/// `o` is a constructor object with more than `i` object fields.
unsafe fn field(o: Obj, i: usize) -> Obj {
    unsafe { *(o as *const Obj).add(1 + i) }
}

/// The 8-byte scalar at byte offset `off` of a constructor's scalar area (`lean_ctor_get_uint64`).
///
/// # Safety
/// `o` is a constructor object with such a scalar.
unsafe fn scalar_u64(o: Obj, off: usize) -> u64 {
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
    unsafe { record_const("info", n, r, true) };
    r
}

/// `Environment.findConstVal?`.
///
/// # Safety
/// Called by Lean with a borrowed `Name` and an owned `Option ConstantVal`, which it returns.
pub unsafe extern "C" fn rec_const_val(n: Obj, r: Obj) -> Obj {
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

fn ext_version(i: usize) -> Fp {
    let mut v = EXT_VERSIONS.lock().unwrap();
    *v.get_or_insert_with(HashMap::new)
        .entry(i)
        .or_insert_with(|| record::fp_bytes(format!("ext {i}").as_bytes()))
}

fn ext_index(idx: Obj) -> usize {
    if is_scalar(idx) {
        unbox(idx)
    } else {
        usize::MAX
    }
}

/// `EnvExtension.getState`: the extension with index `idx` (a `Nat`) and name `name` has state
/// `s`.
///
/// # Safety
/// Called by Lean with a borrowed `Nat`, a borrowed `Name` and an owned state, which it returns.
pub unsafe extern "C" fn rec_ext_read(idx: Obj, name: Obj, s: Obj) -> Obj {
    if !in_frame() {
        return s;
    }
    let i = ext_index(idx);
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

/// `EnvExtension.setState` / `modifyState` on the extension with index `idx`.
///
/// # Safety
/// Called by Lean with a borrowed `Nat`, a borrowed `Name` and an owned extension array, which
/// it returns.
pub unsafe extern "C" fn rec_ext_write(idx: Obj, name: Obj, exts: Obj) -> Obj {
    if record::current_frame().is_some() {
        let i = ext_index(idx);
        let read = Read::Ext { ext: i as Fp };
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
    let mut h = blake3::Hasher::new();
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
    let pos = if is_scalar(pos) { unbox(pos) } else { 0 };
    let keys = KEYS.with(|k| std::mem::take(&mut *k.borrow_mut()));
    if let Some(line) = log_line(pos, syntax, input, &rec, &written, &keys) {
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
        "{{\"pos\":{pos},\"syntax\":\"{}\",\"input\":\"{}\",\"unframed\":{},\"reads\":[{}],\"writes\":[{}]}}",
        hex(syntax),
        hex(input),
        UNFRAMED.load(Ordering::Relaxed),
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

#[used]
#[unsafe(link_section = ".init_array")]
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
        assert_eq!(unsafe { name_string(n) }, "Mathlib.Order.Basic");
        let num = heap.ctor(2, &[n, (7usize << 1 | 1) as Obj], &[0]);
        assert_eq!(unsafe { name_string(num) }, "Mathlib.Order.Basic.7");

        // `Syntax.atom info "theorem"` with two different source infos hashes the same.
        let fp = |heap: &mut Heap, pos: usize| {
            let info = heap.ctor(0, &[(pos << 1 | 1) as Obj], &[]);
            let s = heap.string("theorem");
            let atom = heap.ctor(2, &[info, s], &[]);
            let mut h = blake3::Hasher::new();
            unsafe { hash_syntax(&mut h, atom) };
            h.finalize()
        };
        let a = fp(&mut heap, 10);
        let b = fp(&mut heap, 2000);
        assert_eq!(a, b);
        let mut h = blake3::Hasher::new();
        unsafe { hash_syntax(&mut h, 1 as Obj) };
        assert_ne!(a, h.finalize());
    }
}
