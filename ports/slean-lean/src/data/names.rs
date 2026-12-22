//! Names built from literal components: [`name`] for Lean's closed terms (a call site's literal
//! components, which compiled Lean allocates once), [`name_dotted`] for the same given as one
//! dotted literal, [`name_fresh`] for components known only at run time (what compiled Lean
//! builds at each call), and [`name_parts`] for names with numeric components (startup
//! registrations' hygienic names). Every port uses these instead of a local fold (PLAN Phase 1 #5;
//! the cache was slean-core's `rt::names::name`, perf-rt).

use lean_obj::LString;
use lean_types::init::prelude::{Name, NameApi as _, NameView};
use rustc_hash::FxHashMap;
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::mem::ManuallyDrop;

/// The text of the name `n` of a constant of Lean's: its components joined by dots. `None` for a name that
/// is not such a constant's: one with a number, or with a component that holds a `.` itself (`«Nat.add»`,
/// one component, is another constant than `Nat.add`, and any file can declare it).
pub fn lean_constant_text(n: &Name) -> Option<String> {
    let mut parts = Vec::new();
    let mut cur = n.clone();
    loop {
        let next = match cur.view() {
            NameView::Anonymous => break,
            NameView::Str { pre, str } if !str.as_str().contains('.') => {
                parts.push(str.as_str().to_string());
                pre.clone()
            }
            _ => return None,
        };
        cur = next;
    }
    parts.reverse();
    Some(parts.join("."))
}

/// The name with these string components (`a.b.c` is `&["a", "b", "c"]`), built once per thread.
/// Ports use it for Lean's closed terms (syntax kinds, trace classes, options, declarations),
/// which compiled Lean allocates once at start-up: building one at every call cost its
/// allocations, and the heartbeats Lean does not spend.
///
/// A call site's literal `&["a", "b"]` is a constant with a fixed address, so the first lookup
/// is by the slice's address and length, confirmed by comparing the components (a slice built
/// at run time may reuse an address with other strings); only a miss hashes the components.
pub fn name(parts: &[&str]) -> Name {
    let addr = (parts.as_ptr() as usize, parts.len());
    let same =
        |k: &[Box<str>]| k.len() == parts.len() && k.iter().zip(parts).all(|(a, b)| &**a == *b);
    let hit = BY_ADDR.with(|c| {
        c.borrow()
            .get(&addr)
            .and_then(|(k, n)| same(k).then(|| n.clone()))
    });
    if let Some(n) = hit {
        return n;
    }
    let n = name_by_content(parts);
    BY_ADDR.with(|c| {
        let mut c = c.borrow_mut();
        if c.len() < MAX_CACHED {
            let key: Box<[Box<str>]> = parts.iter().map(|s| Box::<str>::from(*s)).collect();
            c.insert(addr, (key, n.clone()));
        }
    });
    n
}

type ByAddr = HashMap<(usize, usize), (Box<[Box<str>]>, Name), AddrHash>;
type ByContent = FxHashMap<u64, Vec<(Box<[Box<str>]>, Name)>>;
type DottedByAddr = HashMap<(usize, usize), (Box<str>, Name), AddrHash>;

thread_local! {
    /// [`name`]'s cache, by the literal's address and length.
    static BY_ADDR: RefCell<ManuallyDrop<ByAddr>> =
        RefCell::new(ManuallyDrop::new(HashMap::with_hasher(AddrHash)));
    /// [`name_by_content`]'s cache, by the components' FxHash: each built name with its
    /// components.
    static CACHE: RefCell<ManuallyDrop<ByContent>> = RefCell::new(ManuallyDrop::new(FxHashMap::default()));
    /// [`name_dotted`]'s cache, by the literal's address and length.
    static DOTTED_BY_ADDR: RefCell<ManuallyDrop<DottedByAddr>> =
        RefCell::new(ManuallyDrop::new(HashMap::with_hasher(AddrHash)));
    /// Whether this thread registered [`release_at_thread_end`].
    static AT_THREAD_END: Cell<bool> = const { Cell::new(false) };
}

/// Has this thread's caches released when it ends its Lean code (spec 010 FR24:
/// `lean_finalize_thread`, a task manager worker's or a dedicated task's thread's end, while the
/// runtime is up), once per thread. They are never dropped otherwise (a thread-exit destructor
/// could run after the runtime is gone): a language server's file worker runs hundreds of
/// dedicated tasks an edit, each on a thread of its own, which kept the names each built.
fn release_at_end() {
    if let Ok(false) = AT_THREAD_END.try_with(|c| c.replace(true)) {
        slean_rt::init::register_thread_finalizer(release_at_thread_end, std::ptr::null_mut());
    }
}

extern "C" fn release_at_thread_end(_: *mut core::ffi::c_void) {
    let by_addr = BY_ADDR.try_with(|c| std::mem::take(&mut **c.borrow_mut()));
    let cache = CACHE.try_with(|c| std::mem::take(&mut **c.borrow_mut()));
    let dotted = DOTTED_BY_ADDR.try_with(|c| std::mem::take(&mut **c.borrow_mut()));
    drop((by_addr, cache, dotted));
    let _ = AT_THREAD_END.try_with(|c| c.set(false));
}

/// A bound on the names a thread keeps in each cache (a caller passing names it reads at run
/// time would otherwise grow them without end); past it, names are built at every call.
const MAX_CACHED: usize = 1 << 16;

/// The address-keyed cache's hasher: the slice's address and length, mixed.
#[derive(Clone, Copy, Default)]
struct AddrHash;

impl std::hash::BuildHasher for AddrHash {
    type Hasher = AddrHasher;
    fn build_hasher(&self) -> AddrHasher {
        AddrHasher(0)
    }
}

struct AddrHasher(u64);

impl std::hash::Hasher for AddrHasher {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.write_u64(u64::from(b));
        }
    }
    fn write_u64(&mut self, x: u64) {
        self.0 = (self.0.rotate_left(5) ^ x).wrapping_mul(0x51_7cc1_b727_220a_95);
    }
    fn write_usize(&mut self, x: usize) {
        self.write_u64(x as u64);
    }
}

/// [`name`]'s second level: by the components' FxHash.
fn name_by_content(parts: &[&str]) -> Name {
    use std::hash::Hasher;
    let mut hasher = rustc_hash::FxHasher::default();
    for p in parts {
        hasher.write(p.as_bytes());
        // a byte no UTF-8 component holds: ["ab", "c"] and ["a", "bc"] differ
        hasher.write_u8(0xff);
    }
    let h = hasher.finish();
    let same =
        |k: &[Box<str>]| k.len() == parts.len() && k.iter().zip(parts).all(|(a, b)| &**a == *b);
    let (hit, full) = CACHE.with(|c| {
        let c = c.borrow();
        let hit = c
            .get(&h)
            .and_then(|v| v.iter().find(|(k, _)| same(k)).map(|(_, n)| n.clone()));
        (hit, c.len() >= MAX_CACHED)
    });
    if let Some(n) = hit {
        return n;
    }
    let build = || {
        let mut n = Name::anonymous();
        for p in parts {
            n = Name::str(n, LString::new(p));
        }
        n
    };
    if full {
        return build();
    }
    // built off the heartbeat count, as a closed term is (`LeanLazy` too); released at the
    // thread's end ([`release_at_end`])
    let hb = slean_leanobj::abi::heartbeats();
    let n = build();
    slean_leanobj::abi::set_heartbeats(hb);
    let key: Box<[Box<str>]> = parts.iter().map(|s| Box::<str>::from(*s)).collect();
    release_at_end();
    CACHE.with(|c| c.borrow_mut().entry(h).or_default().push((key, n.clone())));
    n
}

/// [`name`] for components known only at run time (`&["Lean", "Parser", "Term", kind]`): built at
/// each call, as compiled Lean builds such a name (`Name.mkStr` at run time), so its sharing and
/// allocations stay Lean's.
pub fn name_fresh(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |n, p| Name::str(n, LString::new(p)))
}

/// [`name`] of a dotted literal (`"Lean.Parser.Term.app"`): its components split at dots, the
/// name built once per thread (keyed by the literal's address, then its contents).
pub fn name_dotted(dotted: &str) -> Name {
    let addr = (dotted.as_ptr() as usize, dotted.len());
    let hit = DOTTED_BY_ADDR.with(|c| {
        c.borrow()
            .get(&addr)
            .and_then(|(k, n)| (&**k == dotted).then(|| n.clone()))
    });
    if let Some(n) = hit {
        return n;
    }
    let parts: Vec<&str> = dotted.split('.').collect();
    let n = name_by_content(&parts);
    DOTTED_BY_ADDR.with(|c| {
        let mut c = c.borrow_mut();
        if c.len() < MAX_CACHED {
            c.insert(addr, (Box::from(dotted), n.clone()));
        }
    });
    n
}

/// A component of [`name_parts`]: a string or a number.
#[derive(Clone, Copy, Debug)]
pub enum Part {
    S(&'static str),
    N(u64),
}

/// The name with these components, strings and numbers, built at each call: the hygienic names
/// of startup registrations (`_private.M.0.….initFn._@.M.123._hygCtx._hyg.2`), each used once.
pub fn name_parts(parts: &[Part]) -> Name {
    parts.iter().fold(Name::anonymous(), |n, p| match p {
        Part::S(s) => Name::str(n, LString::new(s)),
        Part::N(k) => Name::num(n, lean_obj::Nat::from_u64(*k)),
    })
}

/// The name Lean prints as `dotted`, a component of digits a number (`_private.M.0.T`), built at
/// each call: the closed constants that hold a declaration's name (`deriving TypeName`'s
/// instances, each computed once by its constant).
pub fn printed_name(dotted: &str) -> Name {
    dotted
        .split('.')
        .fold(Name::anonymous(), |n, c| match c.parse::<u64>() {
            Ok(k) => Name::num(n, lean_obj::Nat::from_u64(k)),
            Err(_) => Name::str(n, LString::new(c)),
        })
}
