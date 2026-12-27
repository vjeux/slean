//! Names built from literal components: [`name`] for Lean's closed terms (a call site's literal
//! components, which compiled Lean allocates once), [`of`] for the same given as one text, a [`NameLit`]
//! that is checked when slean is compiled, and [`name_fresh`] for components known only at run time (what compiled Lean
//! builds at each call). Every port uses these instead of a local fold (PLAN Phase 1 #5;
//! the cache was slean-core's `rt::names::name`, perf-rt).

use lean_obj::LString;
use lean_types::init::prelude::{Name, NameApi as _};
use slean_base::hash::table::{FxHashMap, FxHasher};
use slean_base::names::{NameLit, Part};
use std::cell::{Cell, RefCell};
use std::mem::ManuallyDrop;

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

type ByAddr = FxHashMap<(usize, usize), (Box<[Box<str>]>, Name)>;
type ByContent = FxHashMap<u64, Vec<(Box<[Box<str>]>, Name)>>;
type OfLiterals = FxHashMap<(usize, usize), Name>;

thread_local! {
    /// [`name`]'s cache, by the literal's address and length.
    static BY_ADDR: RefCell<ManuallyDrop<ByAddr>> =
        RefCell::new(ManuallyDrop::new(FxHashMap::default()));
    /// [`name_by_content`]'s cache, by the components' FxHash: each built name with its
    /// components.
    static CACHE: RefCell<ManuallyDrop<ByContent>> = RefCell::new(ManuallyDrop::new(FxHashMap::default()));
    /// [`of`]'s names, by their texts' addresses and lengths: those of `'static` texts, which stay.
    static OF_LITERALS: RefCell<ManuallyDrop<OfLiterals>> =
        RefCell::new(ManuallyDrop::new(FxHashMap::default()));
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

/// spec 044 FR58: this thread lets go of its caches now, and each lookup from then on builds what it misses.
pub fn release_thread_names() {
    let by_addr = BY_ADDR.try_with(|c| std::mem::take(&mut **c.borrow_mut()));
    let cache = CACHE.try_with(|c| std::mem::take(&mut **c.borrow_mut()));
    let literals = OF_LITERALS.try_with(|c| std::mem::take(&mut **c.borrow_mut()));
    drop((by_addr, cache, literals));
}

extern "C" fn release_at_thread_end(_: *mut core::ffi::c_void) {
    release_thread_names();
    let _ = AT_THREAD_END.try_with(|c| c.set(false));
}

/// A bound on the names a thread keeps in each cache (a caller passing names it reads at run
/// time would otherwise grow them without end); past it, names are built at every call.
const MAX_CACHED: usize = 1 << 16;

/// What `build` makes, off the heartbeat count, as a closed term is (`LeanLazy` too).
fn off_the_heartbeats(build: impl FnOnce() -> Name) -> Name {
    let before = slean_leanobj::abi::heartbeats();
    let n = build();
    slean_leanobj::abi::set_heartbeats(before);
    n
}

/// [`name`]'s second level: by the components' FxHash.
fn name_by_content(parts: &[&str]) -> Name {
    use std::hash::Hasher;
    let mut hasher = FxHasher::default();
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
    // released at the thread's end ([`release_at_end`])
    let n = off_the_heartbeats(build);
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

/// The name that stands in the source as `lit`, built once per thread ([`lean_name!`](crate::lean_name)).
pub fn of(lit: NameLit) -> Name {
    let text = lit.text();
    let addr = (text.as_ptr() as usize, text.len());
    if let Some(n) = OF_LITERALS.with(|c| c.borrow().get(&addr).cloned()) {
        return n;
    }
    let strings: Option<Vec<&str>> = lit.parts().map(Part::as_str).collect();
    let n = match strings {
        Some(parts) => name_by_content(&parts),
        None => off_the_heartbeats(|| lean_types::names::of(lit)),
    };
    release_at_end();
    OF_LITERALS.with(|c| c.borrow_mut().insert(addr, n.clone()));
    n
}
