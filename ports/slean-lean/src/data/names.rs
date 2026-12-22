//! Names built from literal components: [`name`] for Lean's closed terms (a call site's literal
//! components, which compiled Lean allocates once), [`name_dotted`] for the same given as one
//! dotted literal, [`name_fresh`] for components known only at run time (what compiled Lean
//! builds at each call), and [`name_parts`] for names with numeric components (startup
//! registrations' hygienic names). Every port uses these instead of a local fold (PLAN Phase 1 #5;
//! the cache was slean-core's `rt::names::name`, perf-rt).

use lean_obj::{LString, Persistent};
use lean_types::init::prelude::{Name, NameApi as _, NameView};
use rustc_hash::FxHashMap;
use std::cell::RefCell;
use std::collections::HashMap;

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

/// The name with these string components (`a.b.c` is `&["a", "b", "c"]`), built once a process and
/// persistent, as compiled Lean builds its closed terms.
/// Ports use it for those (syntax kinds, trace classes, options, declarations): building one at every
/// call cost its allocations, and the heartbeats Lean does not spend.
///
/// A call site's literal `&["a", "b"]` is a constant with a fixed address, so the first lookup
/// is by the slice's address and length, in this thread's own table, confirmed by comparing the components
/// (a slice built at run time may reuse an address with other strings); only a miss hashes the components
/// and asks the process's table.
pub fn name(parts: &[&str]) -> Name {
    let addr = (parts.as_ptr() as usize, parts.len());
    if let Some(l) = BY_ADDR.with(|c| c.borrow().get(&addr).copied())
        && l.is(parts)
    {
        return l.name.to_owned();
    }
    let Some(l) = literal(parts) else {
        return name_fresh(parts);
    };
    note(&BY_ADDR, addr, l);
    l.name.to_owned()
}

/// A name given as literal components, for the rest of the process.
struct Literal {
    parts: Box<[Box<str>]>,
    /// The components with dots between them.
    dotted: Box<str>,
    name: Persistent<Name>,
}

impl Literal {
    fn is(&self, parts: &[&str]) -> bool {
        self.parts.len() == parts.len() && self.parts.iter().zip(parts).all(|(a, b)| **a == **b)
    }
}

/// The process's [`Literal`]s, by their components' hash.
static LITERALS: [crate::sync::RwLock<ByContent>; SHARDS] =
    [const { crate::sync::RwLock::new(HashMap::with_hasher(rustc_hash::FxBuildHasher)) }; SHARDS];

type ByContent = FxHashMap<u64, Vec<&'static Literal>>;
type ByAddr = HashMap<(usize, usize), &'static Literal, AddrHash>;

const SHARDS: usize = 64;

/// A bound on the names in a table (a caller passing names it reads at run
/// time would otherwise grow them without end); past it, names are built at every call.
const MAX_CACHED: usize = 1 << 16;

thread_local! {
    /// The literals [`name`] gave on this thread, by the address and length they were asked with.
    static BY_ADDR: RefCell<ByAddr> = const { RefCell::new(HashMap::with_hasher(AddrHash)) };
    /// The same for [`name_dotted`].
    static DOTTED_BY_ADDR: RefCell<ByAddr> = const { RefCell::new(HashMap::with_hasher(AddrHash)) };
}

/// This thread finds `l` at `addr` from now on.
fn note(
    table: &'static std::thread::LocalKey<RefCell<ByAddr>>,
    addr: (usize, usize),
    l: &'static Literal,
) {
    table.with(|c| {
        let mut c = c.borrow_mut();
        if c.len() < MAX_CACHED {
            // spec 044 FR51: the thread's, whatever session it works for now
            slean_rt::alloc::persistent(|| c.insert(addr, l));
        }
    });
}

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

/// The process's [`Literal`] of these components, made when it has none; `None` when its table is full.
fn literal(parts: &[&str]) -> Option<&'static Literal> {
    use std::hash::Hasher;
    let mut hasher = rustc_hash::FxHasher::default();
    for p in parts {
        hasher.write(p.as_bytes());
        // a byte no UTF-8 component holds: ["ab", "c"] and ["a", "bc"] differ
        hasher.write_u8(0xff);
    }
    let h = hasher.finish();
    let shard = &LITERALS[(h >> 32) as usize % SHARDS];
    let find = |m: &ByContent| m.get(&h)?.iter().copied().find(|l| l.is(parts));
    if let Some(l) = find(&shard.read().unwrap_or_else(|e| e.into_inner())) {
        return Some(l);
    }
    let mut m = shard.write().unwrap_or_else(|e| e.into_inner());
    if let Some(l) = find(&m) {
        return Some(l);
    }
    if m.len() >= MAX_CACHED / SHARDS {
        return None;
    }
    // spec 044 FR51: the process's, whatever session asks first
    Some(slean_rt::alloc::persistent(|| {
        let l: &'static Literal = Box::leak(Box::new(Literal {
            parts: parts.iter().map(|s| Box::<str>::from(*s)).collect(),
            dotted: parts.join(".").into(),
            name: lean_obj::statics::build_persistent(|| name_fresh(parts)),
        }));
        m.entry(h).or_default().push(l);
        l
    }))
}

/// [`name`] for components known only at run time (`&["Lean", "Parser", "Term", kind]`): built at
/// each call, as compiled Lean builds such a name (`Name.mkStr` at run time), so its sharing and
/// allocations stay Lean's.
pub fn name_fresh(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |n, p| Name::str(n, LString::new(p)))
}

/// [`name`] of a dotted literal (`"Lean.Parser.Term.app"`): its components split at dots, found by the
/// literal's address, then its contents.
pub fn name_dotted(dotted: &str) -> Name {
    let addr = (dotted.as_ptr() as usize, dotted.len());
    if let Some(l) = DOTTED_BY_ADDR.with(|c| c.borrow().get(&addr).copied())
        && *l.dotted == *dotted
    {
        return l.name.to_owned();
    }
    let parts: Vec<&str> = dotted.split('.').collect();
    let Some(l) = literal(&parts) else {
        return name_fresh(&parts);
    };
    note(&DOTTED_BY_ADDR, addr, l);
    l.name.to_owned()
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
