//! Rust-to-Rust calls between ports (spec 016 FR26): every port's glue holds a static entry
//! ([`crate::lean_export::ExportEntry`]) with a function of its symbol's slot signature; an
//! `import!` of that symbol looks it up on its first call and calls it directly from then on,
//! without the C entry, its argument marshaling and `EST.Out` result (the C path stays for
//! everything else). A generated module's entries are one static table; its crate's
//! `entry_points()` links the crate's tables into the binary's list ([`link`]: one push per crate,
//! so a binary keeps only the ports it references); a `#[lean_export]` function's entry is in the
//! `slean_exports` link section. The entries are indexed on the first lookup: a process that imports nothing
//! through a slot (`lake --version`) pays nothing more for them. They were registered at startup
//! before, one boxed copy and one locked insertion each, every time a crate's `entry_points()`
//! ran: once the ported crates became one, its 17,000 entries were registered at each of 20
//! callers (342,638 insertions, +190 M instructions in every `lean` and `lake` process;
//! perf-daemon, Dec 16). The slot signature
//! erases views to [`Obj`] (`&Obj` when borrowed) and keeps scalars and monad handles, so
//! importer and exporter agree on it from the C signature alone; a registration whose type
//! differs from the importer's is ignored (`SLEAN_LOG=slots` lists it), and that import keeps
//! the C path.

use crate::lean_export::ExportEntry;
use crate::obj::{Obj, Value};
use std::any::Any;
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::{Mutex, OnceLock};

/// rustc's FxHash, 8 bytes a step: the index's keys are symbol names of 40 to 80 bytes, which std's
/// SipHash-1-3 hashed slowly (runtime's profile, Dec 12). Only the index's construction and an
/// import's first call hash.
#[derive(Default, Clone, Copy)]
pub(crate) struct FxHasher(u64);

impl FxHasher {
    #[inline]
    fn add(&mut self, w: u64) {
        self.0 = (self.0.rotate_left(5) ^ w).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
    }
}

impl Hasher for FxHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let mut words = bytes.chunks_exact(8);
        for w in &mut words {
            self.add(u64::from_le_bytes(w.try_into().unwrap()));
        }
        let rest = words.remainder();
        if !rest.is_empty() {
            let mut w = [0u8; 8];
            w[..rest.len()].copy_from_slice(rest);
            self.add(u64::from_le_bytes(w));
        }
    }
    #[inline]
    fn write_u8(&mut self, i: u8) {
        self.add(u64::from(i));
    }
    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.add(i as u64);
    }
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
}

/// The binary's entries by symbol (each a `'static` reference into its table or link section).
type Index = HashMap<&'static str, &'static (dyn Any + Send + Sync), BuildHasherDefault<FxHasher>>;

/// The linked crates' tables, and the index of the entries (the link section's and the first
/// `indexed` crates'), made on the first lookup and extended by a later one if a crate linked since.
struct Registry {
    tables: Vec<&'static [&'static [ExportEntry]]>,
    indexed: usize,
    index: Option<Index>,
}

static REGISTRY: Mutex<Registry> = Mutex::new(Registry {
    tables: Vec::new(),
    indexed: 0,
    index: None,
});

/// Links a crate's generated tables of entries into the binary's list (its `entry_points()`, at
/// startup, before any import of its symbols runs).
pub fn link(tables: &'static [&'static [ExportEntry]]) {
    REGISTRY
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .tables
        .push(tables);
}

/// Where `SLEAN_LOG=slots` sends each lookup's outcome (spec 007 FR4), if anywhere.
fn log() -> Option<&'static slean_config::LogTarget> {
    static LOG: OnceLock<Option<slean_config::LogTarget>> = OnceLock::new();
    LOG.get_or_init(|| slean_config::log("slots")).as_ref()
}

/// `symbol`'s entry, if any (one function for every signature: spec 021 FR23).
#[inline(never)]
fn lookup_any(symbol: &'static str) -> Option<&'static (dyn Any + Send + Sync)> {
    let mut g = REGISTRY.lock().unwrap_or_else(|e| e.into_inner());
    let r = &mut *g;
    let index = r.index.get_or_insert_with(|| {
        // Sized for every entry up front: the link section holds tens of thousands (every
        // `#[lean_export]`), and growing the table as they go in rehashed it a dozen times at the
        // first lookup of every start.
        let entries = crate::lean_export::entries();
        let mut index = Index::with_capacity_and_hasher(entries.len(), Default::default());
        for e in entries {
            if !e.symbol.is_empty() {
                index.insert(e.symbol, e.slot);
            }
        }
        index
    });
    let new = &r.tables[r.indexed..];
    index.reserve(new.iter().flat_map(|ts| ts.iter()).map(|t| t.len()).sum());
    for e in new.iter().flat_map(|ts| ts.iter()).flat_map(|t| t.iter()) {
        index.insert(e.symbol, e.slot);
    }
    r.indexed = r.tables.len();
    index.get(symbol).copied()
}

/// `SLEAN_LOG=slots`'s line for a lookup: no entry, the Rust entry, or a registration of another
/// signature (`import` names the importer's).
#[inline(never)]
fn log_lookup(symbol: &str, found: Option<bool>, import: &str) {
    if let Some(t) = log() {
        t.write(&match found {
            None => format!("slean: slot {symbol}: no Rust entry\n"),
            Some(true) => format!("slean: slot {symbol}: the Rust entry\n"),
            Some(false) => format!(
                "slean: slot {symbol}: the export's signature is not the import's ({import}); the import keeps the C entry\n"
            ),
        });
    }
}

fn lookup<F: Any + Copy>(symbol: &'static str) -> Option<F> {
    let Some(entry) = lookup_any(symbol) else {
        log_lookup(symbol, None, "");
        return None;
    };
    let f = entry.downcast_ref::<F>().copied();
    log_lookup(symbol, Some(f.is_some()), std::any::type_name::<F>());
    f
}

/// An `import!` site's cached Rust entry of its symbol.
pub struct Slot<F>(OnceLock<Option<F>>);

impl<F: Any + Copy + Send + Sync> Slot<F> {
    #[allow(clippy::new_without_default)]
    pub const fn new() -> Self {
        Slot(OnceLock::new())
    }

    /// The registered Rust entry of `symbol`, if any: looked up on the first call, then one
    /// atomic load.
    #[inline]
    pub fn get(&self, symbol: &'static str) -> Option<F> {
        *self.0.get_or_init(|| lookup(symbol))
    }
}

/// An owned argument or result in its slot form: a view as its [`Obj`], a scalar as itself.
pub trait SlotOwned: Sized {
    type S;
    fn to_slot(self) -> Self::S;
    fn from_slot(s: Self::S) -> Self;
}

impl<T: Value> SlotOwned for T {
    type S = Obj;
    #[inline]
    fn to_slot(self) -> Obj {
        self.into_obj()
    }
    #[inline]
    fn from_slot(s: Obj) -> Self {
        T::from_obj(s)
    }
}

macro_rules! scalar_slot {
    ($($t:ty),*) => {$(
        impl SlotOwned for $t {
            type S = $t;
            #[inline]
            fn to_slot(self) -> $t {
                self
            }
            #[inline]
            fn from_slot(s: $t) -> $t {
                s
            }
        }
    )*};
}

scalar_slot!(
    u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, f32, f64, bool, char
);

/// A result in its slot form: an `EIO` result's value in its slot form and its error as an [`Obj`].
pub trait SlotRet: Sized {
    type S;
    fn from_slot(s: Self::S) -> Self;
}

impl<T: SlotOwned> SlotRet for T {
    type S = T::S;
    #[inline]
    fn from_slot(s: T::S) -> Self {
        T::from_slot(s)
    }
}

impl<T: SlotOwned, E: Value> SlotRet for Result<T, E> {
    type S = Result<T::S, Obj>;
    #[inline]
    fn from_slot(s: Self::S) -> Self {
        s.map(T::from_slot).map_err(E::from_obj)
    }
}

/// A borrowed view in its slot form.
#[inline]
pub fn slot_ref<T: Value>(t: &T) -> &Obj {
    t.as_obj()
}

/// A borrowed slot argument as the view the port takes.
#[inline]
pub fn view_ref<T: Value>(o: &Obj) -> &T {
    T::cast_ref(o)
}
