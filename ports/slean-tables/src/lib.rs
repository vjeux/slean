//! spec 012 FR5: the tables that an import makes of its modules' `simp` lemmas and instances. A file goes on from the table of the running file that's
//! most like it: what both have is one, and it makes only what's different.
//!
//! Such a table is a `DiscrTree`, a tree for each key that a pattern begins with, and maps of names. A node of a tree is what the entries below
//! it say, whenever each of them came, and at a leaf in which order (`proofs/shared-tables`). So a table is right with another file's nodes
//! wherever the two have the same entries below. What each module puts where is known once ([`Known`]); for a file that says which leaves and
//! names are others than in the table that it goes on from, and only the nodes on the way to these are made.
//!
//! What a file gets is the very table that Lean's fold makes, object for object: nobody who reads it can tell.
//!
//! That's for files that run beside each other. One that has nobody beside it makes its tables as Lean does ([`lean_obj::session::has_company`]): what each module puts
//! where takes as long to work out as a file's tables, and it would be for nobody, as a table goes with its file.
//!
//! Nobody has to say how long such a table stays, or how many: the file's session holds it ([`MINE`]), and it goes when the file ends. And the last one of
//! each extension is held by all files that run ([`begins`]): so whoever makes a table finds one to go on from, however short the others' files are. Its
//! nodes are counted objects as any other, and go with the last table that has them. They lead to the entries of their files' own modules, and to keys that
//! are the build's own copies ([`Own`]): to nothing of a module that only another file has.

#![forbid(unsafe_code)]

pub mod copies;
mod kinds;
pub mod parsers;
pub mod simp;
pub mod tree;

pub use kinds::{INSTANCES, SIMP_LEMMAS, same_instance, same_lemma};

use lean_obj::session::SessionLocal;
use lean_obj::{LArray, LString, Nat, Obj, Persistent, Shared, Value};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::expr::{FVarId, Literal, LiteralApi, LiteralView};
use lean_types::lean::meta::discr_tree::types::{DiscrTree, Key, KeyApi, KeyView, Trie};
use lean_types::lean::scoped_env_extension::{Entry, EntryView};
use lean_types::prelude::*;
use slean_base::hash::table::FxHashMap;
use slean_base::slots::Slots;
use slean_base::sync::{Arc, Mutex, MutexGuard, OnceLock, RwLock, RwLockReadGuard};
use slean_rt::containers::key::Key as _;
use slean_rt::containers::phash_map::{self, Change, Turn};
use std::sync::Weak;
use std::sync::atomic::{
    AtomicBool, AtomicU32,
    Ordering::{Acquire, Relaxed, Release},
};

/// Where an entry goes.
#[derive(Default)]
pub struct Place {
    /// Into which of the state's trees, by which keys, as what.
    pub tree: Option<(u8, LArray<Key>, Obj)>,
    /// Into which of the state's maps, by the key's hash, the key and its value.
    pub map: Option<(u8, u64, Obj, Obj)>,
    /// It takes out another entry where that's there ([`Kind::takes_out`]).
    pub may_take_out: bool,
}

/// An extension's state that is some trees and some maps, and how its `addEntry` puts an entry into them.
pub struct Kind {
    pub trees: usize,
    /// How the keys of each of the maps are compared.
    pub maps: &'static [fn(&Obj, &Obj) -> bool],
    /// The hash of a key of the map.
    pub hash: fn(u8, &Obj) -> u64,
    /// Where an entry goes, or none where the state has to be made as Lean makes it.
    pub place: fn(&Obj) -> Option<Place>,
    /// `==` of the trees' values.
    pub same: fn(&Obj, &Obj) -> bool,
    /// Where an entry can take out another one.
    pub takes_out: Option<TakesOut>,
    /// The state of these trees and maps.
    pub state: fn(Vec<DiscrTree<Obj>>, Vec<Obj>) -> Obj,
    pub known: Known,
}

/// How an entry takes out another one: of the maps alone, never of a tree. So a file's trees are shared whether one is taken out or not.
pub struct TakesOut {
    /// Whether this entry does, one of an import whose entries are all in the maps of this state.
    pub does: fn(&Obj, &Obj) -> bool,
    /// The state with the trees of this one, its maps made of these entries, one after the other as Lean's import does.
    pub state: fn(&Obj, &mut dyn Iterator<Item = &Obj>) -> Obj,
}

/// What an import makes of an extension's entries.
pub struct Imported {
    pub state: Obj,
    /// Each with its namespace.
    pub scoped: Vec<(Persistent<Name>, Persistent<Obj>)>,
}

/// Where an entry is: a module, by its number, and which of its entries it is.
#[derive(Clone, Copy)]
struct Use {
    module: u32,
    at: u32,
    /// A leaf's: the value. A name's: the name and its value, two elements.
    object: Persistent<Obj>,
}

/// The entries of all modules for one thing: those of the first module that has it, and all later ones'. Nearly all things are one module's.
struct Uses {
    first: OnceLock<Vec<Use>>,
    several: AtomicBool,
    later: RwLock<Vec<Use>>,
}

/// The entries of all modules that have exactly these keys.
struct Leaf {
    symbol: u32,
    /// Each of them the one that all files' nodes have ([`Own`]).
    keys: Persistent<LArray<Key>>,
    uses: Uses,
}

/// A key of one of the maps.
struct Named {
    map: u8,
    hash: u64,
    key: Persistent<Obj>,
    uses: Uses,
}

/// The first key of a tree's entries.
struct Symbol {
    tree: u8,
    hash: u64,
    key: Persistent<Obj>,
}

/// What a module puts where.
#[derive(Default)]
struct Module {
    leaves: Vec<u32>,
    names: Vec<u32>,
    /// With the last of its entries for each.
    symbols: Vec<(u32, u32, Persistent<Obj>)>,
    entries: u32,
    scoped: Vec<(Persistent<Name>, Persistent<Obj>)>,
    may_take_out: Vec<Persistent<Obj>>,
}

/// What's known of all modules' entries of one kind: facts of built files, so they're as long there as those. A module is read by one thread, and what's
/// there is never another one later, so no file waits for one that reads.
struct Facts {
    modules: Slots<OnceLock<Module>>,
    leaves: Slots<OnceLock<Leaf>>,
    names: Slots<OnceLock<Named>>,
    symbols: Slots<OnceLock<Symbol>>,
    /// The names and the symbols by the first digits of their hash ([`near`]).
    names_near: Near,
    symbols_near: Near,
    /// By the address of its entries' array, which is never freed; none for a module with an entry that can't be shared.
    by_array: RwLock<FxHashMap<usize, Option<u32>>>,
    /// How many there are of each, for the thread that reads a module.
    reading: Mutex<Reading>,
    counts: [AtomicU32; 2],
}

#[derive(Default)]
struct Reading {
    modules: u32,
    leaves: u32,
    leaf_by_hash: FxHashMap<(u32, u64), Vec<u32>>,
    own: Own,
}

/// The build's own copies of the patterns' keys, one for all that are equal, never freed. The nodes that files share have these, so that a file's table
/// leads to nothing of a module that the file doesn't import itself: a program may free that one's file and write over it (spec 003 FR17).
#[derive(Default)]
struct Own {
    /// By their hash.
    keys: FxHashMap<u64, Vec<Persistent<Key>>>,
    names: FxHashMap<u64, Vec<Persistent<Name>>>,
}

impl Own {
    fn key(&mut self, k: &Key, hash: u64) -> Option<Persistent<Key>> {
        let its = self.keys.get(&hash).into_iter().flatten();
        if let Some(own) = its.into_iter().find(|own| own.get().key_eq(k)) {
            return Some(*own);
        }
        let own = match k.view() {
            KeyView::Star => Key::star(),
            KeyView::Other => Key::other(),
            KeyView::Arrow => Key::arrow(),
            KeyView::Const { a0, a1 } => Key::r#const(self.name(a0)?, number(a1)),
            KeyView::Fvar { a0, a1 } => Key::fvar(FVarId::mk(self.name(a0.name())?), number(a1)),
            KeyView::Proj { a0, a1, a2 } => Key::proj(self.name(a0)?, number(a1), number(a2)),
            KeyView::Lit { a0 } => Key::lit(match a0.view() {
                LiteralView::NatVal { val } => Literal::nat_val(number(val)),
                LiteralView::StrVal { val } => {
                    Literal::str_val(LString::from_bytes(val.as_bytes()))
                }
                _ => return None,
            }),
            _ => return None,
        };
        let own = kept(&own)?;
        self.keys.entry(hash).or_default().push(own);
        Some(own)
    }

    fn name(&mut self, n: &Name) -> Option<Name> {
        // (by a loop: a name can have more parts than there's stack)
        let mut parts = vec![n.clone()];
        let mut own = loop {
            let n = parts.last()?;
            let prefix = match n.view() {
                NameView::Anonymous => break Name::anonymous(),
                NameView::Str { pre, .. } | NameView::Num { pre, .. } => pre.clone(),
                _ => return None,
            };
            let known = self.names.get(&n.key_hash()).into_iter().flatten();
            if let Some(own) = known.into_iter().find(|own| own.get() == n) {
                break own.to_owned();
            }
            parts.push(prefix);
        };
        parts.pop();
        for n in parts.iter().rev() {
            let made = match n.view() {
                NameView::Str { str, .. } => Name::str(own, LString::from_bytes(str.as_bytes())),
                NameView::Num { i, .. } => Name::num(own, number(i)),
                _ => return None,
            };
            own = lean_types::names::holding(made, n.key_hash());
            self.names
                .entry(n.key_hash())
                .or_default()
                .push(kept(&own)?);
        }
        Some(own)
    }
}

/// An equal number that shares nothing with `n`. (Equal to Lean: an object where that has one, however few digits it has.)
fn number(n: &Nat) -> Nat {
    match n.parts() {
        Some((below_zero, limbs)) => Nat::object_with(below_zero, limbs),
        None => n.clone(),
    }
}

/// Hashes with their numbers, by the hash's first three digits.
struct Near(Box<[RwLock<Vec<(u64, u32)>>]>);

/// The first three digits of a hash: where a map has more than three keys with the same first two, only keys with the same three share a list.
fn near(hash: u64) -> usize {
    hash as usize & 0x7fff
}

impl Near {
    fn new() -> Near {
        Near((0..0x8000).map(|_| RwLock::default()).collect())
    }

    fn of(&self, hash: u64) -> RwLockReadGuard<'_, Vec<(u64, u32)>> {
        self.0[near(hash)].read().unwrap_or_else(|e| e.into_inner())
    }

    fn add(&self, hash: u64, number: u32) {
        let mut its = self.0[near(hash)]
            .write()
            .unwrap_or_else(|e| e.into_inner());
        its.push((hash, number));
    }
}

/// A file's table.
struct Table {
    /// The modules with entries, by number, in the import's order, and the set of them: a bit each.
    modules: Vec<u32>,
    set: Vec<u64>,
    /// The roots of its trees, and its maps: persistent hash maps, all of them.
    trees: Vec<Shared<Obj>>,
    maps: Vec<Shared<Obj>>,
    last: Lasts,
}

impl Drop for Table {
    /// Its nodes lead to the entries of its file's modules, or of those that a program of the file imported. Once a program has freed any, it may write over
    /// their files: then the table is forgotten, and no count in them is read (spec 003 FR17). (Those that there are at the first such free: after that
    /// files make their tables by themselves, [`Known::store`].)
    fn drop(&mut self) {
        let nodes = (
            std::mem::take(&mut self.trees),
            std::mem::take(&mut self.maps),
        );
        // (a free waits until the release is done)
        slean_base::regions::reading(|| match slean_base::regions::generation() {
            0 => drop(nodes),
            _ => std::mem::forget(nodes),
        });
    }
}

/// The first keys that a file's trees have, by number, and of each the last entry: its turn, and the key.
#[derive(Default)]
struct Lasts(Vec<(u32, Turn, Persistent<Obj>)>);

impl Lasts {
    /// Those of a file with these modules, each with its place.
    fn of<'a>(modules: impl Iterator<Item = (u32, &'a Module)>) -> Lasts {
        let mut all = Vec::new();
        for (place, m) in modules {
            let its = |(s, at, key): &(u32, u32, Persistent<Obj>)| (*s, (place, *at), *key);
            all.extend(m.symbols.iter().map(its));
        }
        // order: by number, and each one's last entry first
        all.sort_unstable_by_key(|(s, turn, _)| (*s, std::cmp::Reverse(*turn)));
        all.dedup_by_key(|(s, ..)| *s);
        Lasts(all)
    }

    fn get(&self, symbol: u32) -> Option<(Turn, Persistent<Obj>)> {
        let at = self.0.binary_search_by_key(&symbol, |(s, ..)| *s).ok()?;
        Some((self.0[at].1, self.0[at].2))
    }
}

/// The tables that somebody holds, by the extension that each is of.
type Running = FxHashMap<u64, Vec<Weak<Table>>>;

struct Store {
    facts: Facts,
    running: Mutex<Running>,
}

/// The tables of a kind that were made last, by the extension that each is of. All files that run hold them together, and they go with the last of these
/// ([`begins`]).
#[derive(Default)]
struct Latest(Mutex<FxHashMap<u64, Arc<Table>>>);

/// What this session's file holds.
#[derive(Default)]
struct Mine {
    /// Its own tables: by kind and extension.
    own: Mutex<FxHashMap<(usize, u64), Arc<Table>>>,
    /// With all others that run, once its import has begun.
    latest: OnceLock<[Arc<Latest>; 2]>,
}

static MINE: SessionLocal<Mine> = SessionLocal::new();

/// spec 012 FR16: the calling thread's file begins an import. From now on until it ends it holds the tables that were made last, together with all others
/// that run. So they're there as long as each file begins before all others have ended.
///
/// (A small file has its own table for a moment alone, between its import and its end. Of a thousand of them hardly one found another one's to go on from,
/// but for the sessions that had ended and that nobody had freed yet.)
pub fn begins() {
    if lean_obj::session::shares_process() {
        let latest = || [&SIMP_LEMMAS, &INSTANCES].map(|kind| kind.known.latest());
        MINE.with(|mine| _ = mine.latest.get_or_init(latest));
    }
}

/// What's known of a [`Kind`]: nothing once the program has freed a region (`Environment.freeRegions`). Its bytes may be others from then on (spec 003
/// FR17).
pub struct Known {
    store: OnceLock<Store>,
    latest: Mutex<Weak<Latest>>,
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

impl Known {
    pub const fn new() -> Known {
        Known {
            store: OnceLock::new(),
            latest: Mutex::new(Weak::new()),
        }
    }

    /// The tables that were made last, for the caller to hold.
    fn latest(&self) -> Arc<Latest> {
        let mut its = lock(&self.latest);
        its.upgrade().unwrap_or_else(|| {
            let new = Arc::default();
            *its = Arc::downgrade(&new);
            new
        })
    }

    fn store(&self) -> Option<&Store> {
        let none_freed = slean_base::regions::generation() == 0;
        none_freed.then(|| {
            self.store.get_or_init(|| Store {
                facts: Facts::new(),
                running: Mutex::default(),
            })
        })
    }
}

fn kept<T: Value>(v: &T) -> Option<Persistent<T>> {
    v.as_obj().mark_persistent();
    Persistent::of(v)
}

impl Uses {
    fn new() -> Uses {
        Uses {
            first: OnceLock::new(),
            several: AtomicBool::new(false),
            later: RwLock::default(),
        }
    }

    /// One more: of the module whose entries are read now, whose others are `mine`.
    fn add(&self, mine: Vec<Use>) {
        if let Err(mine) = self.first.set(mine) {
            let mut later = self.later.write().unwrap_or_else(|e| e.into_inner());
            later.extend(mine);
            self.several.store(true, Release);
        }
    }

    fn several(&self) -> bool {
        self.several.load(Acquire)
    }

    fn each(&self, mut f: impl FnMut(&Use)) {
        self.first.get().into_iter().flatten().for_each(&mut f);
        if self.several() {
            let later = self.later.read().unwrap_or_else(|e| e.into_inner());
            later.iter().for_each(f);
        }
    }
}

impl Facts {
    fn new() -> Facts {
        Facts {
            modules: Slots::new(),
            leaves: Slots::new(),
            names: Slots::new(),
            symbols: Slots::new(),
            names_near: Near::new(),
            symbols_near: Near::new(),
            by_array: RwLock::default(),
            reading: Mutex::default(),
            counts: Default::default(),
        }
    }

    fn get<S>(all: &Slots<OnceLock<S>>, number: u32) -> &S {
        let its = all.get(number).and_then(OnceLock::get);
        its.unwrap_or_else(|| unreachable!("a number that was given"))
    }

    fn module(&self, m: u32) -> &Module {
        Facts::get(&self.modules, m)
    }

    fn leaf(&self, l: u32) -> &Leaf {
        Facts::get(&self.leaves, l)
    }

    fn name(&self, n: u32) -> &Named {
        Facts::get(&self.names, n)
    }

    fn symbol(&self, s: u32) -> &Symbol {
        Facts::get(&self.symbols, s)
    }

    /// The number of the key `k` of the map `map`.
    fn number_of_name(&self, kind: &Kind, map: u8, hash: u64, k: &Obj) -> Option<u32> {
        let its = self.names_near.of(hash);
        let is = |n: &Named| {
            n.map == map && (n.key.get().ptr_eq(k) || (kind.maps[map as usize])(k, n.key.get()))
        };
        let found = its.iter().find(|(h, n)| *h == hash && is(self.name(*n)));
        found.map(|(_, n)| *n)
    }

    /// The number of the first key `k` of the tree `tree`.
    fn number_of_symbol(&self, tree: u8, hash: u64, k: &Key) -> Option<u32> {
        let its = self.symbols_near.of(hash);
        let is = |s: &Symbol| s.tree == tree && Key::cast_ref(s.key.get()).key_eq(k);
        let found = its.iter().find(|(h, s)| *h == hash && is(self.symbol(*s)));
        found.map(|(_, s)| *s)
    }

    fn new_number(&self, of: usize) -> u32 {
        self.counts[of].fetch_add(1, Relaxed)
    }

    /// Reads a module's entries, `None` where one can't be shared. One thread at a time does.
    fn read(
        &self,
        reading: &mut Reading,
        kind: &Kind,
        entries: &LArray<Entry<Obj>>,
    ) -> Option<u32> {
        let module = reading.modules;
        let mut m = Module::default();
        let mut leaves: Vec<(u32, Vec<Use>)> = Vec::new();
        let mut names: Vec<(u32, Vec<Use>)> = Vec::new();
        let mut leaf_at: FxHashMap<u32, usize> = FxHashMap::default();
        let mut name_at: FxHashMap<u32, usize> = FxHashMap::default();
        let mut symbol_at: FxHashMap<u32, usize> = FxHashMap::default();
        let mut keys: Vec<Persistent<Key>> = Vec::new();
        let put =
            |all: &mut Vec<(u32, Vec<Use>)>, at: &mut FxHashMap<u32, usize>, n: u32, u: Use| {
                let i = *at.entry(n).or_insert(all.len());
                if i == all.len() {
                    all.push((n, Vec::new()));
                }
                all[i].1.push(u);
            };
        for (at, e) in entries.iter().enumerate() {
            let e = match e.view() {
                EntryView::Global { a0 } => a0,
                EntryView::Scoped { a0, a1 } => {
                    m.scoped.push((Persistent::of(a0)?, Persistent::of(a1)?));
                    continue;
                }
                _ => return None,
            };
            let at = at as u32;
            let place = (kind.place)(e)?;
            if place.may_take_out {
                m.may_take_out.push(Persistent::of(e)?);
            }
            m.entries += 1;
            if let Some((map, hash, k, v)) = place.map {
                let number = match self.number_of_name(kind, map, hash, &k) {
                    Some(n) => n,
                    None => {
                        let n = self.new_number(0);
                        let key = kept(&k)?;
                        let uses = Uses::new();
                        let named = Named {
                            map,
                            hash,
                            key,
                            uses,
                        };
                        let _new = self.names.slot(n).set(named);
                        self.names_near.add(hash, n);
                        n
                    }
                };
                let object = kept(&LArray::from_vec(vec![k, v]).into_obj())?;
                put(&mut names, &mut name_at, number, Use { module, at, object });
            }
            let Some((tree, path, v)) = place.tree else {
                continue;
            };
            let first = path.get(0)?;
            let hash = first.key_hash();
            let symbol = match self.number_of_symbol(tree, hash, first) {
                Some(s) => s,
                None => {
                    let s = self.new_number(1);
                    let key = Persistent::of(first.as_obj())?;
                    let _new = self.symbols.slot(s).set(Symbol { tree, hash, key });
                    self.symbols_near.add(hash, s);
                    s
                }
            };
            let last = (symbol, at, Persistent::of(first.as_obj())?);
            match symbol_at.get(&symbol) {
                Some(i) => m.symbols[*i] = last,
                None => {
                    symbol_at.insert(symbol, m.symbols.len());
                    m.symbols.push(last);
                }
            }
            // (each key's own copy, and a hash of them all)
            let mut hash = 0u64;
            keys.clear();
            for k in path.iter() {
                let its = k.key_hash();
                hash = (hash.rotate_left(23) ^ its).wrapping_mul(0x9e37_79b9_7f4a_7c15);
                keys.push(reading.own.key(k, its)?);
            }
            let known = reading.leaf_by_hash.entry((symbol, hash)).or_default();
            let same = |l: &&u32| {
                let its = self.leaf(**l).keys.get();
                let same = |(a, b): (&Key, &Persistent<Key>)| a.key_eq(b.get());
                its.len() == keys.len() && its.iter().zip(&keys).all(same)
            };
            let leaf = match known.iter().find(same) {
                Some(l) => *l,
                None => {
                    let l = reading.leaves;
                    reading.leaves += 1;
                    known.push(l);
                    let keys = keys.iter().map(Persistent::to_owned);
                    let (keys, uses) = (kept(&LArray::from_vec(keys.collect()))?, Uses::new());
                    let _new = self.leaves.slot(l).set(Leaf { symbol, keys, uses });
                    l
                }
            };
            let object = Persistent::of(&v)?;
            put(&mut leaves, &mut leaf_at, leaf, Use { module, at, object });
        }
        for (l, uses) in leaves {
            m.leaves.push(l);
            self.leaf(l).uses.add(uses);
        }
        for (n, uses) in names {
            m.names.push(n);
            self.name(n).uses.add(uses);
        }
        reading.modules += 1;
        let _new = self.modules.slot(module).set(m);
        Some(module)
    }
}

/// Where each module stands in a file's order, from 1 on; 0 for those that it doesn't have.
struct Places(Vec<u32>);

impl Places {
    fn of(modules: &[u32], all: usize) -> Places {
        let mut places = vec![0; all];
        modules
            .iter()
            .zip(1..)
            .for_each(|(m, place)| places[*m as usize] = place);
        Places(places)
    }

    /// When the file comes to this entry.
    fn turn(&self, u: &Use) -> Option<Turn> {
        // (a module that was read since has no place here)
        let place = self.0.get(u.module as usize).copied().unwrap_or(0);
        (place > 0).then_some((place, u.at))
    }

    /// The entries of these that the file has, in its order.
    fn those(&self, uses: &Uses) -> Vec<(Turn, Persistent<Obj>)> {
        let mut here = Vec::new();
        uses.each(|u| here.extend(self.turn(u).map(|turn| (turn, u.object))));
        // order: each entry has a turn of its own
        here.sort_unstable_by_key(|(turn, _)| *turn);
        here
    }

    /// The turn of the first of them.
    fn first(&self, uses: &Uses) -> Option<Turn> {
        let mut first: Option<Turn> = None;
        uses.each(|u| {
            let turn = self.turn(u);
            first = match (first, turn) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (a, b) => a.or(b),
            };
        });
        first
    }
}

/// Those of `common` that aren't in the longest list of them that goes up by `was`: with all others in one order in two files, only what
/// these have can stand elsewhere.
fn moved(common: &[u32], was: &Places) -> Vec<u32> {
    let place = |m: u32| was.0[m as usize];
    // the last ones of the best lists of each length, and for each the one before it
    let mut ends: Vec<usize> = Vec::new();
    let mut before: Vec<Option<usize>> = Vec::with_capacity(common.len());
    for (i, m) in common.iter().enumerate() {
        let n = ends.partition_point(|&e| place(common[e]) < place(*m));
        before.push(n.checked_sub(1).map(|n| ends[n]));
        match ends.get_mut(n) {
            Some(e) => *e = i,
            None => ends.push(i),
        }
    }
    let mut stays = vec![false; common.len()];
    let mut at = ends.last().copied();
    while let Some(i) = at {
        stays[i] = true;
        at = before[i];
    }
    let others = common.iter().zip(&stays).filter(|(_, stays)| !**stays);
    others.map(|(m, _)| *m).collect()
}

/// What's another one in a file's table than in that which it goes on from.
#[derive(Default)]
struct Changed {
    leaves: Vec<u32>,
    names: Vec<u32>,
    symbols: Vec<u32>,
}

impl Changed {
    fn sorted(&mut self) {
        // order: only so that each is there once
        self.leaves.sort_unstable();
        self.leaves.dedup();
        self.names.sort_unstable();
        self.names.dedup();
        self.symbols.sort_unstable();
        self.symbols.dedup();
    }
}

impl Table {
    fn empty(kind: &Kind) -> Table {
        let none = |n: usize| {
            (0..n)
                .map(|_| Shared::new(phash_map::empty_map()))
                .collect()
        };
        Table {
            modules: Vec::new(),
            set: Vec::new(),
            trees: none(kind.trees),
            maps: none(kind.maps.len()),
            last: Lasts::default(),
        }
    }

    /// The modules that only one of the two has.
    fn differ<'a>(&'a self, set: &'a [u64]) -> impl Iterator<Item = usize> + 'a {
        let words = set.len().max(self.set.len());
        let word = |s: &[u64], w: usize| s.get(w).copied().unwrap_or(0);
        (0..words).flat_map(move |w| {
            let mut bits = word(set, w) ^ word(&self.set, w);
            std::iter::from_fn(move || {
                let bit = bits.checked_ilog2()?;
                bits &= !(1 << bit);
                Some(w * 64 + bit as usize)
            })
        })
    }
}

/// Whether the key with the number `n` stands before another one of `its`, those that may share a list with it, in one of the two files, and behind it
/// in the other. `turns` says when each of the two files comes to a key that both have.
fn overtaken(
    its: &[(u64, u32)],
    n: u32,
    same: impl Fn(u32) -> bool,
    turns: impl Fn(u32) -> Option<(Turn, Turn)>,
) -> bool {
    let Some((now, was)) = (its.len() > 1).then(|| turns(n)).flatten() else {
        return false;
    };
    let others = its.iter().filter(|(_, m)| *m != n && same(*m));
    others
        .filter_map(|(_, m)| turns(*m))
        .any(|(a, b)| (now < a) != (was < b))
}

/// An import of the modules `new`, from the table `old`.
struct Import<'a> {
    kind: &'a Kind,
    facts: &'a Facts,
    old: &'a Table,
    now: Places,
    was: Places,
    last: &'a Lasts,
}

impl Import<'_> {
    /// What's another one than in the old table. `new` are the import's modules, `differ` those that only one of the two has.
    fn changed(&self, new: &[u32], differ: &[u32]) -> Changed {
        let mut c = Changed::default();
        for m in differ.iter().map(|m| self.facts.module(*m)) {
            c.leaves.extend(&m.leaves);
            c.names.extend(&m.names);
            c.symbols.extend(m.symbols.iter().map(|(s, ..)| s));
        }
        let there = |m: &&u32| self.was.0[**m as usize] > 0;
        let common: Vec<u32> = new.iter().filter(there).copied().collect();
        let moved = moved(&common, &self.was);
        let at_the_top = |maps: &[Shared<Obj>]| {
            let lists = |m: &Shared<Obj>| phash_map::lists_at_the_top(m.get());
            match moved.is_empty() {
                true => Vec::new(),
                false => maps.iter().map(lists).collect::<Vec<_>>(),
            }
        };
        let (names_at_the_top, symbols_at_the_top) =
            (at_the_top(&self.old.maps), at_the_top(&self.old.trees));
        for m in moved.iter().map(|m| self.facts.module(*m)) {
            // Its entries come at another time now than some of other modules. Where nobody else has any for the same, or none
            // that shares a list with it, that's no matter.
            let turned = |uses: &Uses| {
                let order = |p: &Places| {
                    p.those(uses)
                        .into_iter()
                        .map(|(_, o)| o.get().addr())
                        .collect::<Vec<_>>()
                };
                uses.several() && order(&self.now) != order(&self.was)
            };
            let leaf = |l: &&u32| turned(&self.facts.leaf(**l).uses);
            c.leaves.extend(m.leaves.iter().filter(leaf));
            let name = |n: &&u32| {
                let its = self.facts.name(**n);
                let turns = |other: u32| {
                    let uses = &self.facts.name(other).uses;
                    Some((self.now.first(uses)?, self.was.first(uses)?))
                };
                let same_map = |other: u32| self.facts.name(other).map == its.map;
                turned(&its.uses)
                    || names_at_the_top[its.map as usize][its.hash as usize & 0x3ff]
                    || overtaken(&self.facts.names_near.of(its.hash), **n, same_map, turns)
            };
            c.names.extend(m.names.iter().filter(name));
            let symbol = |(s, ..): &&(u32, u32, Persistent<Obj>)| {
                let its = self.facts.symbol(*s);
                let turns = |other: u32| {
                    let turn = |last: &Lasts| last.get(other).map(|(turn, _)| turn);
                    Some((turn(self.last)?, turn(&self.old.last)?))
                };
                let same_tree = |other: u32| self.facts.symbol(other).tree == its.tree;
                symbols_at_the_top[its.tree as usize][its.hash as usize & 0x3ff]
                    || overtaken(&self.facts.symbols_near.of(its.hash), *s, same_tree, turns)
            };
            c.symbols
                .extend(m.symbols.iter().filter(symbol).map(|(s, ..)| s));
        }
        c.symbols
            .extend(c.leaves.iter().map(|l| self.facts.leaf(*l).symbol));
        c.sorted();
        c
    }

    /// The map `map` with these keys as they are now.
    fn map(&self, map: u8, names: &[u32]) -> Shared<Obj> {
        let its = names
            .iter()
            .map(|n| self.facts.name(*n))
            .filter(|n| n.map == map);
        let changes = its.map(|its| {
            // A key that comes again keeps its place, and gets the later key and value.
            let here = self.now.those(&its.uses);
            let pair = here
                .last()
                .map(|(_, o)| LArray::<Obj>::cast_ref(o.get()).clone());
            let of = |i: usize| pair.as_ref().and_then(|p| p.get(i).cloned());
            Change {
                hash: its.hash,
                key: of(0).unwrap_or_else(|| its.key.to_owned()),
                turn: here.first().map_or((0, 0), |(turn, _)| *turn),
                value: of(1),
            }
        });
        let known = |k: &Obj| {
            let hash = (self.kind.hash)(map, k);
            let number = self.facts.number_of_name(self.kind, map, hash, k);
            let turn = number.and_then(|n| self.now.first(&self.facts.name(n).uses));
            (
                hash,
                turn.unwrap_or_else(|| unreachable!("a name of its modules")),
            )
        };
        let old = self.old.maps[map as usize].get();
        let same = self.kind.maps[map as usize];
        Shared::new(phash_map::exchanged(old, changes.collect(), &same, &known))
    }

    /// The tree `tree`, its first keys in a map, with these leaves and first keys as they are now.
    fn tree(&self, tree: u8, c: &Changed) -> Shared<Obj> {
        let old = self.old.trees[tree as usize].get();
        let of = |l: &u32| (self.facts.leaf(*l).symbol, *l);
        let mut leaves: Vec<(u32, u32)> = c.leaves.iter().map(of).collect();
        // order: by the first key's number, as the first keys are
        leaves.sort_unstable();
        let its = c.symbols.iter().map(|s| (*s, self.facts.symbol(*s)));
        let changes = its.filter(|(_, its)| its.tree == tree).map(|(s, its)| {
            let is = |k: &Obj| Key::cast_ref(k).key_eq(Key::cast_ref(its.key.get()));
            let was = phash_map::find_by(old, its.hash, is).map(Trie::<Obj>::cast_ref);
            let from = leaves.partition_point(|(symbol, _)| *symbol < s);
            let to = leaves.partition_point(|(symbol, _)| *symbol <= s);
            let mut changed: Vec<_> = (leaves[from..to].iter())
                .map(|(_, l)| self.leaf(*l))
                .collect();
            let value = match changed.is_empty() {
                true => was.cloned(),
                false => tree::exchanged(was, &mut changed, 1),
            };
            let last = self.last.get(s);
            Change {
                hash: its.hash,
                key: last.map_or_else(|| its.key.to_owned(), |(_, key)| key.to_owned()),
                turn: last.map_or((0, 0), |(turn, _)| turn),
                value: value.map(Value::into_obj),
            }
        });
        let same = |a: &Obj, b: &Obj| Key::cast_ref(a).key_eq(Key::cast_ref(b));
        let known = |k: &Obj| {
            let k = Key::cast_ref(k);
            let hash = k.key_hash();
            let number = self.facts.number_of_symbol(tree, hash, k);
            let last = number.and_then(|s| self.last.get(s));
            let (turn, _) = last.unwrap_or_else(|| unreachable!("a key of its modules"));
            (hash, turn)
        };
        Shared::new(phash_map::exchanged(old, changes.collect(), &same, &known))
    }

    /// The leaf `l` as it is now.
    fn leaf(&self, l: u32) -> tree::Leaf<'_> {
        let leaf = self.facts.leaf(l);
        let here = self.now.those(&leaf.uses);
        let values = here.iter().map(|(_, value)| value.to_owned());
        tree::Leaf {
            keys: leaf.keys.get(),
            values: tree::values_of(&self.kind.same, values),
        }
    }
}

impl Store {
    /// The numbers of an import's modules that have entries, in its order; none where one of them can't be shared.
    fn modules(&self, kind: &Kind, all: &LArray<LArray<Entry<Obj>>>) -> Option<Vec<u32>> {
        // (Most modules have none for most extensions.)
        let all = || all.iter().filter(|m| !m.is_empty());
        let known = |at: usize, its: &FxHashMap<usize, Option<u32>>| its.get(&at).copied();
        let by_array = || {
            self.facts
                .by_array
                .read()
                .unwrap_or_else(|e| e.into_inner())
        };
        let its = by_array();
        let mut mods: Vec<Option<Option<u32>>> =
            all().map(|m| known(m.as_obj().addr(), &its)).collect();
        drop(its);
        for (m, entries) in mods.iter_mut().zip(all()).filter(|(m, _)| m.is_none()) {
            let _never_freed = Persistent::of(entries)?;
            let at = entries.as_obj().addr();
            let mut reading = self.facts.reading.lock().unwrap_or_else(|e| e.into_inner());
            let there = known(at, &by_array());
            // (in the process's own memory: the file that reads a module's entries first isn't the last one to ask)
            let reads = || {
                slean_base::mem::for_the_process(|| {
                    let read = self.facts.read(&mut reading, kind, entries);
                    let mut by_array = self
                        .facts
                        .by_array
                        .write()
                        .unwrap_or_else(|e| e.into_inner());
                    by_array.insert(at, read);
                    read
                })
            };
            *m = Some(there.unwrap_or_else(reads));
        }
        let mods: Vec<u32> = mods.into_iter().flatten().collect::<Option<_>>()?;
        // (two modules of one pack can have one array, where they say the same: here it's one module, that would stand at one place)
        let mut each = mods.clone();
        // order: only to see whether one is there twice
        each.sort_unstable();
        let twice = each.windows(2).any(|w| w[0] == w[1]);
        (!twice).then_some(mods)
    }

    /// The table of a running file of the extension `ext` that's most like one of the modules in `set`: the one with the fewest entries in
    /// modules that only one of the two has.
    fn nearest(&self, ext: u64, set: &[u64], all: usize) -> Option<Arc<Table>> {
        let mut running = lock(&self.running);
        let its = running.entry(ext).or_default();
        its.retain(|t| t.strong_count() > 0);
        let tables: Vec<Arc<Table>> = its.iter().filter_map(Weak::upgrade).collect();
        drop(running);
        let mut best = (all, None);
        for t in tables {
            let mut n = 0;
            let entries = |m: usize| self.facts.module(m as u32).entries as usize;
            let more = t.differ(set).try_for_each(|m| {
                n += entries(m);
                (n < best.0).then_some(())
            });
            if more.is_some() {
                best = (n, Some(t));
            }
        }
        best.1
    }

    /// The table of an import of these modules, from that of the running file that's most like it; and how many lists of entries were made for it.
    fn table(&self, kind: &Kind, ext: u64, modules: Vec<u32>) -> (Table, usize) {
        let facts = &self.facts;
        let most = modules.iter().max().map_or(0, |m| *m as usize + 1);
        let mut set = vec![0u64; most.div_ceil(64)];
        modules
            .iter()
            .for_each(|m| set[*m as usize / 64] |= 1 << (m % 64));
        let placed = modules
            .iter()
            .zip(1..)
            .map(|(m, place)| (place, facts.module(*m)));
        let last = Lasts::of(placed);
        let all = modules.iter().map(|m| facts.module(*m).entries as usize);
        let empty;
        let near = self.nearest(ext, &set, all.sum());
        let old = match &near {
            Some(t) => &**t,
            None => {
                empty = Table::empty(kind);
                &empty
            }
        };
        let numbers = most.max(old.set.len() * 64);
        let import = Import {
            kind,
            facts,
            old,
            now: Places::of(&modules, numbers),
            was: Places::of(&old.modules, numbers),
            last: &last,
        };
        let differ: Vec<u32> = old.differ(&set).map(|m| m as u32).collect();
        let changed = import.changed(&modules, &differ);
        let trees = (0..kind.trees as u8)
            .map(|t| import.tree(t, &changed))
            .collect();
        let maps = (0..kind.maps.len() as u8)
            .map(|m| import.map(m, &changed.names))
            .collect();
        let table = Table {
            trees,
            maps,
            modules,
            set,
            last,
        };
        (table, changed.leaves.len())
    }
}

impl Kind {
    /// What the import step of the extension `ext` with this state makes of its modules' entries: the state, and the entries scoped to a namespace
    /// in their order. None where one of them can't be shared.
    pub fn import(&self, ext: u64, modules: &LArray<LArray<Entry<Obj>>>) -> Option<Imported> {
        // (what's known may be of modules that a program frees meanwhile, spec 003 FR17)
        slean_base::regions::reading(|| {
            let store = self.known.store()?;
            let mods = store.modules(self, modules)?;
            let (table, made) = store.table(self, ext, mods);
            let table = Arc::new(table);
            let of = |m: &u32| store.facts.module(*m);
            let scoped = table
                .modules
                .iter()
                .flat_map(|m| of(m).scoped.iter().copied())
                .collect();
            let trees = table
                .trees
                .iter()
                .map(|t| DiscrTree::mk(Value::from_obj(t.get().clone())));
            let maps = table.maps.iter().map(|m| m.get().clone());
            let mut state = (self.state)(trees.collect(), maps.collect());
            let mut may = table.modules.iter().flat_map(|m| &of(m).may_take_out);
            let taken =
                (self.takes_out.as_ref()).filter(|t| may.any(|e| (t.does)(e.get(), &state)));
            if let Some(takes_out) = taken {
                let all = modules.iter().flat_map(|m| m.iter());
                let mut entries = all.filter_map(|e| match e.view() {
                    EntryView::Global { a0 } => Some(a0),
                    _ => None,
                });
                state = (takes_out.state)(&state, &mut entries);
            }
            slean_base::logln!(
                "env-loader",
                "a table of {} modules with entries: {made} of its lists of entries are another file's no more",
                table.modules.len()
            );
            // (others go on from it as long as somebody holds it: this file, or all that run, until the next one is made)
            let entry = Arc::downgrade(&table);
            lock(&store.running).entry(ext).or_default().push(entry);
            let latest = lock(&self.known.latest).upgrade();
            let before = latest.and_then(|latest| lock(&latest.0).insert(ext, table.clone()));
            // (with none of these locks held: what nobody else has of it is taken apart)
            drop(before);
            let kind = self as *const Kind as usize;
            MINE.with(|mine| lock(&mine.own).insert((kind, ext), table));
            Some(Imported { state, scoped })
        })
    }
}

#[cfg(test)]
mod tests {
    use lean_types::lean::scoped_env_extension::EntryApi;

    use super::kinds::{instances, simp_lemmas};
    use super::*;
    use lean_obj::session::Session;
    use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
    use lean_types::lean::meta::instances::{
        InstanceEntry, InstanceEntryApi, Instances, InstancesApi,
    };
    use lean_types::lean::meta::tactic::simp::simp_theorems::{
        Origin, OriginApi, SimpEntry, SimpEntryApi, SimpTheorem, SimpTheoremApi, SimpTheorems,
        SimpTheoremsApi,
    };
    use slean_base::random::Random;
    use slean_rt::containers::{PersistentHashMapExt as _, PersistentHashSetExt as _};

    /// [`same_instance`] of the instances here, whose value is the constant of their name: a test has no `==` of terms, which Lean's
    /// library defines.
    fn by_name(a: &Obj, b: &Obj) -> bool {
        let [a, b] = [a, b].map(|e| InstanceEntry::cast_ref(e).global_name_q().get().cloned());
        a == b
    }

    fn name(s: &str, n: usize) -> Name {
        Name::num(
            Name::str(Name::anonymous(), lean_obj::LString::new(s)),
            lean_obj::Nat::small(n),
        )
    }

    /// The instance `n` for the symbol `key`, as an import has it: never freed. Its pattern has up to three more keys, drawn from two.
    fn instance(key: usize, n: usize) -> Obj {
        let symbol = |key| Key::r#const(name("s", key), lean_obj::Nat::small(0));
        let more = (0..n % 4).map(|i| symbol(n >> i & 1));
        let keys = LArray::from_vec([symbol(key)].into_iter().chain(more).collect());
        let val = lean_types::lean::expr::Expr::r#const(name("i", n), lean_types::List::nil());
        let some = lean_types::Option::some(name("i", n));
        let kind = lean_types::lean::attributes::AttributeKind::Global;
        let priority = lean_obj::Nat::small(1000);
        InstanceEntry::mk(keys, val, priority, some, LArray::new(), kind).into_obj()
    }

    fn module(entries: Vec<Obj>) -> LArray<Entry<Obj>> {
        let m = LArray::from_vec(entries.into_iter().map(Entry::global).collect());
        m.as_obj().mark_persistent();
        m
    }

    /// What `addInstanceEntry` makes of an import's entries, one after the other.
    fn one_by_one(modules: &LArray<LArray<Entry<Obj>>>) -> Obj {
        use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
        let mut tree = tree::no_entries();
        let mut names = PersistentHashMap::<Name, Obj>::empty();
        for e in modules.iter().flat_map(|m| m.iter()) {
            let EntryView::Global { a0: e } = e.view() else {
                unreachable!()
            };
            let i = InstanceEntry::cast_ref(e);
            tree = tree::insert_key_value_with(&by_name, tree, i.keys(), e.clone());
            names = names.insert(i.global_name_q().get().unwrap().clone(), e.clone());
        }
        let erased = PersistentHashSet::<Name>::empty().into_obj();
        Instances::mk(Value::from_obj(tree.into_obj()), names.into_obj(), erased).into_obj()
    }

    /// Forty modules with up to nine entries for sixty symbols, many of them for the first three.
    fn some_modules(random: &mut Random) -> Vec<LArray<Entry<Obj>>> {
        let entry = |random: &mut Random| {
            let few = random.chance(1, 2);
            let key = random.below(if few { 3 } else { 60 });
            instance(key, random.below(200))
        };
        let of = |random: &mut Random| {
            let n = random.below(10);
            module((0..n).map(|_| entry(random)).collect())
        };
        (0..40).map(|_| of(random)).collect()
    }

    fn drawn(random: &mut Random, all: &[LArray<Entry<Obj>>]) -> LArray<LArray<Entry<Obj>>> {
        let mut left: Vec<_> = all.to_vec();
        let n = random.below(all.len());
        let take = |random: &mut Random, left: &mut Vec<_>| left.remove(random.below(left.len()));
        LArray::from_vec((0..n).map(|_| take(random, &mut left)).collect())
    }

    fn same(a: &Obj, b: &Obj) -> bool {
        let fp = |o: &Obj| lean_obj::graph::Walk::new(1 << 24).fingerprint(o);
        fp(a).is_some() && fp(a) == fp(b)
    }

    /// The table of a file with these modules, and how many of the lists of entries were made for it.
    fn table(kind: &'static Kind, modules: &LArray<LArray<Entry<Obj>>>) -> (Arc<Table>, usize) {
        let store = kind.known.store().unwrap();
        let (table, made) = store.table(kind, 0, store.modules(kind, modules).unwrap());
        let table = Arc::new(table);
        let mut running = store.running.lock().unwrap();
        running.entry(0).or_default().push(Arc::downgrade(&table));
        (table, made)
    }

    fn state(kind: &'static Kind, t: &Table) -> Obj {
        let trees = t
            .trees
            .iter()
            .map(|t| DiscrTree::mk(Value::from_obj(t.get().clone())));
        (kind.state)(
            trees.collect(),
            t.maps.iter().map(|m| m.get().clone()).collect(),
        )
    }

    /// spec 012 FR5: whatever modules a file has, in whatever order, and whatever file it goes on from, its table is the one that putting their
    /// entries in one after the other makes. Files begin and end while others run, up to eight at once, most of them with nearly the modules of
    /// one that runs.
    #[test]
    fn every_file_gets_the_table_that_inserting_one_by_one_makes() {
        static KIND: Kind = instances(by_name);
        let mut random = Random::new(7);
        let all = some_modules(&mut random);
        let mut running: Vec<(Vec<LArray<Entry<Obj>>>, Arc<Table>)> = Vec::new();
        let (mut entries, mut made) = (0, 0);
        for round in 0..3000 {
            let mut modules: Vec<_> = drawn(&mut random, &all).iter().cloned().collect();
            if !running.is_empty() && random.chance(3, 4) {
                modules = running[random.below(running.len())].0.clone();
                for _ in 0..random.below(4) {
                    let at = random.below(modules.len() + 1);
                    match random.below(3) {
                        0 if at < modules.len() => drop(modules.remove(at)),
                        1 if at < modules.len() => {
                            let m = modules.remove(at);
                            modules.insert(random.below(modules.len() + 1), m);
                        }
                        _ => {
                            let m = &all[random.below(all.len())];
                            if !modules.iter().any(|n| n.as_obj().ptr_eq(m.as_obj())) {
                                modules.insert(at, m.clone());
                            }
                        }
                    }
                }
            }
            let list = LArray::from_vec(modules.clone());
            let (t, n) = table(&KIND, &list);
            assert!(same(&state(&KIND, &t), &one_by_one(&list)), "round {round}");
            (entries, made) = (entries + modules.len(), made + n);
            if running.len() == 8 {
                running.swap_remove(random.below(8));
            }
            running.push((modules, t));
        }
        // (and those that ran meanwhile have what they had)
        for (modules, t) in &running {
            let list = LArray::from_vec(modules.clone());
            assert!(same(&state(&KIND, t), &one_by_one(&list)));
        }
        assert!(made < 2 * entries, "{made} lists for {entries} modules");
    }

    /// Numbers whose names begin with few of the possible first three digits of a hash: many of them share a list of a map deeper than its two first
    /// nodes, where only the order of their entries says who stands before whom.
    fn that_share(name_of: impl Fn(usize) -> u64) -> Vec<usize> {
        (0..200_000)
            .filter(|n| near(name_of(*n)) % 0x400 == 5 && near(name_of(*n)) < 0x2000)
            .collect()
    }

    /// spec 012 FR5: the same where the first keys and the names share lists deep down (tactics, Dec 27, 2026: with names drawn from a few hundred
    /// hardly two do).
    #[test]
    fn keys_that_share_a_list_stand_in_the_files_order() {
        static KIND: Kind = instances(by_name);
        let names = that_share(|n| name("i", n).key_hash());
        let symbols = that_share(|n| Key::r#const(name("s", n), Nat::small(0)).key_hash());
        assert!(names.len() > 30 && symbols.len() > 30);
        let mut random = Random::new(11);
        let all: Vec<_> = (0..60)
            .map(|_| {
                let entry = |random: &mut Random| {
                    let (key, n) = (random.below(symbols.len()), random.below(names.len()));
                    instance(symbols[key], names[n])
                };
                let n = 1 + random.below(3);
                module((0..n).map(|_| entry(&mut random)).collect())
            })
            .collect();
        let mut before: Option<(Vec<LArray<Entry<Obj>>>, Arc<Table>)> = None;
        for round in 0..600 {
            // (the modules of the one before in another order, but for a few)
            let mut modules = match &before {
                Some((modules, _)) if round % 20 > 0 => modules.clone(),
                _ => drawn(&mut random, &all).iter().cloned().collect(),
            };
            for _ in 0..2 {
                if !modules.is_empty() {
                    let m = modules.remove(random.below(modules.len()));
                    modules.insert(random.below(modules.len() + 1), m);
                }
            }
            let list = LArray::from_vec(modules.clone());
            let (t, _) = table(&KIND, &list);
            assert!(same(&state(&KIND, &t), &one_by_one(&list)), "round {round}");
            before = Some((modules, t));
        }
    }

    /// The addresses of all objects that `o` leads to.
    fn reached(o: &Obj, all: &mut std::collections::HashSet<usize>) {
        use lean_obj::graph::{Node, node};
        if !o.is_scalar() && all.insert(o.addr()) {
            match node(o) {
                Node::Ctor { fields, .. } | Node::Array(fields) => {
                    fields.iter().for_each(|f| reached(f, all));
                }
                _ => {}
            }
        }
    }

    /// spec 003 FR17: a file's table leads to nothing of a module that it doesn't import, whoever had the same pattern first, and whichever file it
    /// went on from: a program may free that module and write over its file while this one runs.
    #[test]
    fn a_table_leads_to_its_own_modules_alone() {
        static KIND: Kind = instances(by_name);
        // `a` and `c` have the same patterns as `b`, whose objects are others; `a` is read first
        let [a, b, c] =
            [1, 2, 3].map(|m| module((0..12).map(|n| instance(1, 100 * m + n)).collect()));
        let of = |ms: &[&LArray<Entry<Obj>>]| {
            table(
                &KIND,
                &LArray::from_vec(ms.iter().map(|m| (*m).clone()).collect()),
            )
        };
        let (first, _) = of(&[&a, &c]);
        let (both, _) = of(&[&a, &b, &c]);
        let (its, _) = of(&[&b]);
        drop((first, both));
        let mut there = Default::default();
        reached(&state(&KIND, &its), &mut there);
        for foreign in [&a, &c] {
            let mut foreigns = Default::default();
            reached(foreign.as_obj(), &mut foreigns);
            assert_eq!(there.intersection(&foreigns).count(), 0);
        }
        let mut own = Default::default();
        reached(b.as_obj(), &mut own);
        assert!(there.intersection(&own).count() >= 12, "its own entries");
    }

    /// The same by many threads at once, each with a file of its own that goes on from any other's.
    #[test]
    fn many_files_at_once_get_their_tables() {
        static KIND: Kind = instances(by_name);
        let mut random = Random::new(8);
        let all = some_modules(&mut random);
        let imports: Vec<_> = (0..200)
            .map(|_| Shared::new(drawn(&mut random, &all)))
            .collect();
        slean_base::sync::scope(|s| {
            for t in 0..8 {
                let imports = &imports;
                s.spawn(move || {
                    let mut mine = Vec::new();
                    for i in 0..imports.len() {
                        let modules = imports[(i + t * 25) % imports.len()].get();
                        let (made, _) = table(&KIND, modules);
                        assert!(
                            same(&state(&KIND, &made), &one_by_one(modules)),
                            "import {i}"
                        );
                        mine.truncate(2);
                        mine.insert(0, made);
                    }
                });
            }
        });
    }

    /// Two modules of one pack that say the same have one array of entries (alloc-proof, Dec 27, 2026: two of Mathlib's). They'd be one module here, at
    /// one place, so such an import is made as Lean makes it.
    #[test]
    fn two_modules_with_one_array_arent_one() {
        static KIND: Kind = instances(by_name);
        let [a, b] = [1, 2].map(|n| module(vec![instance(n, n), instance(1, 7)]));
        let ab = LArray::from_vec(vec![a.clone(), b.clone()]);
        assert!(table(&KIND, &ab).0.modules.len() == 2);
        let store = KIND.known.store().unwrap();
        let aba = LArray::from_vec(vec![a.clone(), b, a]);
        assert!(store.modules(&KIND, &aba).is_none());
    }

    /// A pattern can have a million keys (a lemma of `Langlands-lib`'s has 957,548, Dec 27, 2026): two such entries that go along together to the end are
    /// put in and taken out on an ordinary thread's stack.
    #[test]
    fn a_pattern_with_a_million_keys() {
        static KIND: Kind = instances(by_name);
        let long = |n: usize| {
            let e = instance(1, n);
            let i = InstanceEntry::cast_ref(&e);
            let star = std::iter::repeat_n(Key::star(), 1_000_000);
            let keys = i.keys().iter().cloned().chain(star);
            let last = Key::r#const(name("s", n), lean_obj::Nat::small(0));
            let keys = LArray::from_vec(keys.chain([last]).collect());
            let (val, p) = (i.val().clone(), i.priority().clone());
            let kind = lean_types::lean::attributes::AttributeKind::Global;
            let named = i.global_name_q().clone();
            InstanceEntry::mk(keys, val, p, named, LArray::new(), kind).into_obj()
        };
        // (the two have the same first key, and only the last one is another)
        let [a, b] = [4, 8].map(|n| module(vec![long(n)]));
        let (both, _) = table(&KIND, &LArray::from_vec(vec![a.clone(), b.clone()]));
        // (a walk by hand: one that calls itself would need as much stack as the pattern is long)
        let chain = |t: &Table, mut key: Vec<Key>| {
            use lean_types::compat::{CompatTrieView as View, discr_trie_view};
            let root = t.trees[0].get();
            let first = key.remove(0);
            let is = |k: &Obj| Key::cast_ref(k).key_eq(&first);
            let mut at = phash_map::find_by(root, first.key_hash(), is).cloned();
            for k in key {
                at = at.and_then(|at| match discr_trie_view(Trie::<Obj>::cast_ref(&at)) {
                    View::Chain { key, child } => key.key_eq(&k).then(|| child.as_obj().clone()),
                    View::Node { children, .. } => {
                        let its = children.iter().find(|c| c.fst().key_eq(&k));
                        its.map(|c| c.snd().as_obj().clone())
                    }
                });
            }
            at.map(|at| match discr_trie_view(Trie::<Obj>::cast_ref(&at)) {
                View::Node { vs, .. } => vs.len(),
                View::Chain { .. } => 0,
            })
        };
        let keys = |m: &LArray<Entry<Obj>>| match m.get(0).unwrap().view() {
            EntryView::Global { a0 } => InstanceEntry::cast_ref(a0)
                .keys()
                .iter()
                .cloned()
                .collect::<Vec<_>>(),
            _ => unreachable!(),
        };
        assert_eq!(
            (chain(&both, keys(&a)), chain(&both, keys(&b))),
            (Some(1), Some(1))
        );
        for (one, other) in [(&a, &b), (&b, &a)] {
            let (t, _) = table(&KIND, &LArray::from_vec(vec![one.clone()]));
            assert_eq!(
                (chain(&t, keys(one)), chain(&t, keys(other))),
                (Some(1), None)
            );
        }
        drop(both);
    }

    /// Nothing of a file's table is left when it's gone: the next one begins from nothing.
    #[test]
    fn a_table_goes_with_its_file() {
        static KIND: Kind = instances(by_name);
        let mut random = Random::new(9);
        let all = some_modules(&mut random);
        let modules = LArray::from_vec(all);
        let (first, made) = table(&KIND, &modules);
        let (again, none) = table(&KIND, &modules);
        assert!(made > 0 && none == 0);
        for (a, b) in first.trees.iter().zip(&again.trees) {
            assert!(a.get().ptr_eq(b.get()));
        }
        drop((first, again));
        assert_eq!(table(&KIND, &modules).1, made);
    }

    /// spec 012 FR5: a lemma `← h` takes out `h`, and `h` takes out `← h`, of the names alone: a file that has both goes on from another one's trees
    /// as any other does.
    #[test]
    fn an_entry_that_takes_out_another_leaves_the_trees() {
        static KIND: Kind = simp_lemmas(|_, _| false);
        let lemma = |key: usize, n: usize, inv: bool| {
            let keys =
                LArray::from_vec(vec![Key::r#const(name("s", key), lean_obj::Nat::small(1))]);
            let proof =
                lean_types::lean::expr::Expr::r#const(name("h", n), lean_types::List::nil());
            let origin = Origin::decl(name("h", n), true, inv);
            let priority = lean_obj::Nat::small(1000);
            let t = SimpTheorem::mk(
                keys,
                LArray::new(),
                proof,
                priority,
                true,
                false,
                origin,
                false,
                false,
            );
            SimpEntry::thm(t).into_obj()
        };
        let [h, h_back, other_back] = [(1, false), (1, true), (2, true)]
            .map(|(n, inv)| module(vec![lemma(n + 2 * usize::from(inv), n, inv)]));
        let mut files = Vec::new();
        let mut made = |ms: &[&LArray<Entry<Obj>>]| {
            let ms = Shared::new(LArray::from_vec(ms.iter().map(|m| (*m).clone()).collect()));
            let file = Session::new();
            let state = file.run(|| KIND.import(0, ms.get()).map(|i| Shared::new(i.state)));
            files.push(file);
            state.unwrap().expect("made of the others'")
        };
        // which names there are, and which were taken out, worked out by hand: the later one of `h` and `← h` stays
        let origins = [(1, false), (1, true), (2, true)]
            .map(|(n, inv)| Origin::decl(name("h", n), true, inv));
        let says = |s: &Shared<Obj>| {
            let s = SimpTheorems::cast_ref(s.get());
            let [names, erased] = [s.lemma_names(), s.erased()]
                .map(PersistentHashSet::<Origin>::cast_ref)
                .map(|all| origins.each_ref().map(|o| all.contains(o)));
            (names, erased)
        };
        let nothing = [false; 3];
        for (file, names, erased) in [
            (vec![&h], [true, false, false], nothing),
            (vec![&h, &other_back], [true, false, true], nothing),
            (
                vec![&h, &h_back],
                [false, true, false],
                [true, false, false],
            ),
            (
                vec![&h_back, &h],
                [true, false, false],
                [false, true, false],
            ),
            (
                vec![&h_back, &other_back, &h],
                [true, false, true],
                [false, true, false],
            ),
        ] {
            let [one, other] = [(); 2].map(|()| made(&file));
            assert_eq!(says(&one), (names, erased));
            assert_eq!(says(&other), (names, erased));
            let trees = |s: &Shared<Obj>| {
                let s = SimpTheorems::cast_ref(s.get());
                [s.pre().as_obj().addr(), s.post().as_obj().addr()]
            };
            assert_eq!(trees(&one), trees(&other), "the two files' trees are one");
        }
    }
}
