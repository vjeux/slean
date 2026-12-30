//! `finalizeImport`'s constant maps in Rust (lean4 `src/Lean/Environment.lean`,
//! `finalizeImport`), built with the exact layout of Lean's `Std.HashMap` so that every fold and
//! lookup over them behaves as over the maps Lean builds:
//! - `Std.HashMap` is represented by its `Raw` (`size`, `buckets`): `DHashMap` and `HashMap` are
//!   structures with one relevant field;
//! - how many buckets `emptyWithCapacity c` has and which one is a key's is slean-base's to say
//!   ([`Buckets`]); none of these maps grows past its capacity, so no resize happens;
//! - a new key is consed at the head of its bucket's `AssocList` (`nil` = `box 0`,
//!   `cons key value tail` = constructor 1);
//! - `insert` of an existing key replaces key and value in place (`AssocList.replace`).
//!
//! The maps are built as those Lean objects directly, each bucket's entries in the order of the import. No entry is looked up in the maps on the way: each one
//! becomes the head of its bucket's list unseen. (A look at the bucket, at the cells there and at their names was nearly all of the time that the maps took:
//! 143 ns an entry where 80 modules import beside each other.) Which names several modules have is known otherwise ([`by_names`], [`by_parts`]), and what
//! two of them define is settled at the end. `proofs/NamesInCommon.lean` has the proof that these are the maps that Lean's inserts make.
//!
//! The constants follow `finalizeImport`'s rule: the first copy of a name stays unless a later
//! one subsumes it (`subsumesInfo`); a copy neither subsumes is an import error.
//!
//! The maps take references on their keys and values only where those are counted objects
//! (spec 017 FR8): a module's data read from a compacted region is persistent (reference count
//! 0, as is everything it reaches), so the reference Lean's `insert` would take is a no-op, and
//! taking it anyway reads the header of every `ConstantInfo`, which faults in nearly every page
//! of every imported `.olean` (`import Mathlib`: peak RSS 7.05 GB with the reads, 4.67 GB
//! without).
//!
//! What a module's file has in place of its names and constants is asked what it is before it's read (spec 003 FR31): the
//! functions here that read a module take an [`Object`], whose views ask. The maps' own arrays and cells are read as such.

use crate::names::{
    Names, Parts, Places, Pos, Which, Whose, is_same, lean_name_eq, name_hash, runs,
};
use lean_obj::obj::Ctor;
use lean_obj::{LArray, LString, Nat, Obj as Object, Value};
use slean_base::buckets::Buckets;
use slean_base::names::Name;
use slean_base::sync::{Arc, LazyLock, Mutex, OnceLock, RwLock};
use slean_rt::alloc::{Pages, lean_inc_heartbeat};
use slean_rt::frame::{Borrowed, FromC as _};
use slean_rt::lean::*;
use std::sync::atomic::{AtomicI32, Ordering};

type Obj = *mut lean_object;

/// The object at `o`, which is asked what it is before it's read.
///
/// # Safety
/// `*o` is a scalar or a live object, which stays alive for `'a`.
unsafe fn object<'a>(o: &'a Obj) -> &'a Object {
    // SAFETY: the function's contract.
    unsafe { lean_obj::ffi::borrow(o) }
}

/// The constructor's object `o` of the type `what`: the process ends where it's something else.
fn ctor<'a>(o: &'a Object, what: &'static str) -> Ctor<'a> {
    o.ctor().unwrap_or_else(|| Object::bad_shape(what, o))
}

/// Deep structural equality of two object graphs (same kinds, tags, scalar bytes, children):
/// `==` on plain data such as levels, literals and metadata maps (constructors, arrays, strings, big numbers).
fn obj_eq(a: &Object, b: &Object) -> bool {
    if a.ptr_eq(b) {
        return true;
    }
    if let (Some(x), Some(y)) = (a.ctor(), b.ctor()) {
        return x.tag() == y.tag()
            && x.scalar_size() == y.scalar_size()
            && (0..x.scalar_size()).all(|i| x.u8(i) == y.u8(i))
            && all_eq(x.fields(), y.fields());
    }
    if a.tag() != b.tag() {
        return false;
    }
    match a.tag() {
        Some(LeanArray) => all_eq(
            LArray::cast_ref(a).as_slice(),
            LArray::cast_ref(b).as_slice(),
        ),
        Some(LeanString) => LString::cast_ref(a).as_bytes() == LString::cast_ref(b).as_bytes(),
        Some(LeanMPZ) => Nat::cast_ref(a) == Nat::cast_ref(b),
        _ => false,
    }
}

/// Whether these are as many objects, each equal to the other's ([`obj_eq`]).
fn all_eq(a: &[Object], b: &[Object]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(a, b)| obj_eq(a, b))
}

/// `Expr.eqv` (`expr_eq_fn<false>`): structural equality ignoring binder names and binder infos.
struct Eqv {
    seen: slean_base::hash::table::FxHashSet<(usize, usize)>,
}

impl Eqv {
    /// Whether two `Expr`s are the same. (They stay alive while `self` keeps their addresses.)
    fn eq(&mut self, a: &Object, b: &Object) -> bool {
        if a.ptr_eq(b) {
            return true;
        }
        let (x, y) = (ctor(a, "Expr"), ctor(b, "Expr"));
        // The low 32 bits of `Expr.data` are the hash, which ignores binder names and infos.
        if x.tag() != y.tag() || x.u64(0) as u32 != y.u64(0) as u32 {
            return false;
        }
        if !self.seen.insert((a.addr(), b.addr())) {
            return true;
        }
        let mut same = |i: usize| self.eq(x.field(i), y.field(i));
        let alike = |i: usize| obj_eq(x.field(i), y.field(i));
        let r = match x.tag() {
            // bvar, fvar, mvar, sort, lit
            0 | 1 | 2 | 3 | 9 => alike(0),
            // const: name, levels
            4 => lean_name_eq(x.field(0), y.field(0)) && alike(1),
            5 => same(0) && same(1),
            // lam, forallE: binder type, body (names and infos ignored)
            6 | 7 => same(1) && same(2),
            // letE: type, value, body, nondep
            8 => same(1) && same(2) && same(3) && x.u8(8) == y.u8(8),
            10 => alike(0) && same(1),
            11 => lean_name_eq(x.field(0), y.field(0)) && alike(1) && same(2),
            _ => false,
        };
        if !r {
            self.seen.remove(&(a.addr(), b.addr()));
        }
        r
    }
}

/// One `Std.HashMap`, built in place as a Lean object.
#[derive(Clone, Copy)]
struct Map {
    /// Where its array of `AssocList`s lies.
    lists: usize,
    buckets: Buckets,
}

impl Map {
    /// The cell of the key `k`, if it has one.
    ///
    /// # Safety
    /// The map is filled, and its keys are scalars or live objects.
    unsafe fn cell(&self, k: &Object) -> Option<Obj> {
        // SAFETY: the function's contract.
        unsafe {
            let mut l = *lean_array_cptr(self.lists as Obj).add(self.buckets.index(name_hash(k)));
            while !lean_is_scalar(l) {
                if is_same(object(&lean_ctor_get(l, 0)), k) {
                    return Some(l);
                }
                l = lean_ctor_get(l, 2);
            }
            None
        }
    }
}

/// What a source's names map to: the constants in the array that lies there, or their module's index (`const2ModIdx`).
#[derive(Clone, Copy)]
enum Vals {
    Array(usize),
    Module,
}

/// Some of a map's entries, in the order of the import: names that lie in one array, and what they map to. (By their addresses, so that several threads
/// read them.)
#[derive(Clone, Copy)]
struct Source {
    names: usize,
    whose: Whose,
    vals: Vals,
    /// How many there are.
    many: usize,
    /// Whether its objects are counted (FR8: the map takes a reference on those only).
    counted: bool,
    /// Its module's index.
    module: usize,
}

impl Source {
    /// The key and value of entry `i`.
    ///
    /// # Safety
    /// The source is live, and `i` below `many`.
    unsafe fn entry(&self, i: usize) -> (Obj, Obj) {
        // SAFETY: the function's contract.
        unsafe {
            let k = lean_array_get_core(self.names as Obj, i);
            let v = match self.vals {
                Vals::Array(values) => lean_array_get_core(values as Obj, i),
                Vals::Module => lean_box(self.module),
            };
            (k, v)
        }
    }

    /// Whether these are names of the module's IR (`extraConstNames`), not its constants'.
    fn is_ir(&self) -> bool {
        matches!(self.whose, Whose::Declarations(_))
    }
}

/// The entries of one map, in the order of the import.
struct Entries<'a> {
    sources: &'a [Source],
    /// Each source's array of names, and how many of them count.
    order: Vec<(Which, usize)>,
    /// The names that are there more than once ([`Names::in_common`]).
    common: Vec<Vec<Pos>>,
}

impl Entries<'_> {
    /// The hashes of the names, one source after the other.
    fn hashes<'a>(&'a self, names: &'a Names) -> impl Iterator<Item = &'a [u32]> {
        let its = self.sources.iter().zip(&self.order);
        its.map(|(s, (which, _))| &names.hashes(*which)[..s.many])
    }

    /// Those whose name an earlier one has, in their order.
    fn later(&self) -> Vec<Pos> {
        let later = self.common.iter().flat_map(|its| &its[1..]);
        let mut later: Vec<Pos> = later.copied().collect();
        // order: a place has one name
        later.sort_unstable();
        later
    }
}

/// spec 015 FR73: a name of a module that `const2ModIdx` gives to an earlier one
/// (`insertIfNew`), so that the environment finds that module's declaration under it, or none: a name the
/// compiler gave a helper, which nothing reserves (`P.word._closed_0`), when another module declares it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Taken {
    /// The module whose name it is, by its index.
    pub module: u32,
    /// The index of the module it is found in.
    pub by: u32,
    /// The name. (A copy: the modules' objects go with their regions.)
    pub name: Name,
}

/// The names taken in the maps an import made ([`Taken`]), by the address of `const2ModIdx`: what
/// the last map made there has, none when it has none. (An address is another map's once the first
/// is freed, and every map an import makes is noted.)
fn taken_in_maps() -> &'static RwLock<slean_base::hash::table::FxHashMap<usize, Arc<[Taken]>>> {
    static T: OnceLock<RwLock<slean_base::hash::table::FxHashMap<usize, Arc<[Taken]>>>> =
        OnceLock::new();
    T.get_or_init(Default::default)
}

/// Notes the names `taken` in the map `const2mod` that an import made ([`taken_in`]).
pub fn note_taken(const2mod: usize, taken: Vec<Taken>) {
    if taken.is_empty() {
        let noted = taken_in_maps().read().unwrap().contains_key(&const2mod);
        if noted {
            taken_in_maps().write().unwrap().remove(&const2mod);
        }
        return;
    }
    slean_base::logln!("env-loader", "{} names are another module's", taken.len());
    taken_in_maps()
        .write()
        .unwrap()
        .insert(const2mod, taken.into());
}

/// spec 015 FR73: the names other modules took in the environment whose `const2ModIdx` is
/// `const2mod` ([`Taken`]), in the order of the modules that have them. (A snapshot has its environment's with it, and
/// notes them as it's read: spec 043 FR25.)
pub fn taken_in(const2mod: usize) -> Option<Arc<[Taken]>> {
    taken_in_maps().read().unwrap().get(&const2mod).cloned()
}

/// The names of `const2ModIdx`'s `entries` that are taken ([`Taken`]), each with the index of the module that has it: of those that are there more than once,
/// all that aren't the first one's module's. A constant two modules define alike is not: a theorem or an axiom ([`subsumes`]), which has no code.
fn taken(entries: &Entries<'_>) -> Vec<(Pos, usize)> {
    let source = |at: &Pos| &entries.sources[at.0];
    let mut all = Vec::new();
    for its in &entries.common {
        let by = source(&its[0]).module;
        let is_there = |at: &Pos| source(at).module == by && !source(at).is_ir();
        let constant_there = its.iter().any(is_there);
        let is_taken = |at: &&Pos| {
            let s = source(at);
            s.module != by && (s.is_ir() || !constant_there)
        };
        all.extend(its.iter().filter(is_taken).map(|at| (*at, by)));
    }
    all
}

/// What's told of the taken names `all`, in the order of the import.
///
/// # Safety
/// The sources are live.
unsafe fn told(sources: &[Source], mut all: Vec<(Pos, usize)>) -> Vec<Taken> {
    // order: a place has one name
    all.sort_unstable();
    let number = |i: usize| u32::try_from(i).expect("below 2^32");
    let of = |((place, i), by): (Pos, usize)| Taken {
        module: number(sources[place].module),
        by: number(by),
        // SAFETY: the function's contract.
        name: unsafe { Borrowed::from_c(sources[place].entry(i).0).name() },
    };
    all.into_iter().map(of).collect()
}

/// The bytes of a map's cell: a constructor of three fields.
const CELL: usize = 32;

/// Room for a map's cells, one behind the other.
#[derive(Clone, Copy)]
struct Cells {
    at: usize,
    left: usize,
    /// The count that each begins with.
    rc: i32,
}

impl Cells {
    /// The next cell: its fields are the caller's to set.
    fn next(&mut self) -> Obj {
        assert!(self.left > 0, "more cells than entries");
        let c = self.at as Obj;
        self.at += CELL;
        self.left -= 1;
        // SAFETY: `CELL` bytes that nobody else has ([`Pages::take`]).
        unsafe {
            lean_set_st_header(c, 1, 3);
            // fits: a cell's size
            (*c).m_cs_sz = CELL as u16;
            (*c).m_rc = self.rc;
        }
        // (as any small object's)
        lean_inc_heartbeat();
        c
    }
}

/// The maps of a session's import, in pages of their own that go all at once: freed one by one, each cell was read again with its name and its
/// constant, which took longer than to make the maps.
///
/// The pages have a reference of their own to each map's array. So nobody ever changes one in place, or a cell: whoever wants to makes a copy, as of
/// anything that others have, too. And once an array has no reference but this one, no map has it, and only who has a cell gets to another one.
struct Together {
    pages: Pages,
    /// The arrays of the maps' lists.
    lists: [usize; 3],
    /// The cells, in pieces of which each has the cells of whole lists: where a piece's first one lies, and how many it has.
    cells: Vec<(usize, usize)>,
}

/// Those that somebody may have still.
static TOGETHER: Mutex<Vec<Together>> = Mutex::new(Vec::new());

/// How many references the object at `o` has, where it's one that threads share.
///
/// # Safety
/// It's live.
unsafe fn references(o: usize) -> i32 {
    // SAFETY: the function's contract. (What the one that let go last did with the object is done.)
    unsafe { -(*(o as *const AtomicI32)).load(Ordering::Acquire) }
}

impl Together {
    /// Whether no map has them any more.
    fn no_map_has_them(&self) -> bool {
        // SAFETY: the pages are there as long as `self`.
        self.lists.iter().all(|a| unsafe { references(*a) } == 1)
    }

    /// Whether nobody has a cell either: each has the one reference that its list has. Of each piece from the last
    /// cell to the first: a cell leads to earlier ones of its piece alone. So whoever has one gets to none that was looked at already.
    fn nobody_has_a_cell(&self) -> bool {
        let of = |(at, n): &(usize, usize)| {
            // SAFETY: as above: `n` cells lie there.
            (0..*n)
                .rev()
                .all(|i| unsafe { references(at + i * CELL) } == 1)
        };
        self.cells.iter().all(of)
    }
}

/// spec 012 FR18: frees the maps of sessions' imports that nobody has any more. A session's end asks for it, once what the session left is freed; and so
/// does an import, for those of a session that imports more than once.
pub fn let_go_of_maps() {
    let all = || TOGETHER.lock().unwrap_or_else(|e| e.into_inner());
    let gone: Vec<Together> = all().extract_if(.., |t| t.no_map_has_them()).collect();
    let mut freed = 0;
    for t in gone {
        match t.nobody_has_a_cell() {
            // SAFETY: nobody has an object there, or gets one (`proofs/MapsTogether.lean`).
            true => unsafe {
                t.pages.free();
                freed += 1;
            },
            // (Lean code has the rest of a list: they're looked at again)
            false => all().push(t),
        }
    }
    if freed > 0 {
        slean_base::logln!("env-loader", "the maps of {freed} imports are gone");
    }
}

/// Who has the maps that [`build_maps`] makes: the count that their own objects begin with.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Life {
    /// An environment that's never freed: 0, as `Runtime.markPersistent` would make them, so that it does not walk them again.
    Kept,
    /// A session's, whose threads share it, and which is freed with the session: -1, as `lean_mark_mt` would make them, so that it does not
    /// walk them again (some 800,000 cells for a module over Mathlib, spec 044 FR55). `with_others`: it's one of files that run beside each other
    /// (slean-rt-core's `session::has_company`), which share the names of their modules as well (spec 012 FR17).
    Shared { with_others: bool },
    /// The calling thread's.
    Own,
}

/// Where the cells of a map come from.
#[derive(Clone, Copy)]
enum Room {
    /// Pages that have room for all of them.
    Pages(Cells),
    /// Each by itself, the calling thread's.
    Own,
}

impl Room {
    /// Where the first one lies, in pages.
    fn at(&self) -> Option<usize> {
        match self {
            Room::Pages(cells) => Some(cells.at),
            Room::Own => None,
        }
    }
}

/// The cell of an entry, in front of `rest`.
///
/// # Safety
/// Its key and value are live; what's `counted` is the calling thread's.
unsafe fn new_cell(room: &mut Room, counted: bool, (k, v): (Obj, Obj), rest: Obj) -> Obj {
    // SAFETY: the function's contract.
    unsafe {
        let c = match room {
            Room::Pages(cells) => cells.next(),
            Room::Own => lean_alloc_ctor(1, 3, 0),
        };
        if counted {
            lean_inc(k);
            lean_inc(v);
            // A marking stops at a persistent cell: what it holds is marked here.
            if matches!(room, Room::Pages(_)) {
                lean_mark_persistent(k);
                lean_mark_persistent(v);
            }
        }
        lean_ctor_set(c, 0, k);
        lean_ctor_set(c, 1, v);
        lean_ctor_set(c, 2, rest);
        c
    }
}

/// How many entries before its own the head of a bucket is fetched: it's anywhere in 8 to 16 MB, and hardly ever in the cache. (Measured with
/// 807,000 constants: on one thread 86 ms without, 61 from 8 to 24 entries ahead, 64 with 32 and 76 with 96; on 40 threads side by side, where
/// memory takes longer, 140 without and the least, about 115, from 16 to 32.)
const AHEAD: usize = 24;

/// The map of these entries, in the array `lists` with as many places as there are `buckets`: each new key goes to the head of its bucket's list, as
/// Lean's inserts put it there one after the other. One that's there already is left out. How many it put in.
///
/// # Safety
/// The sources are live, their arrays are entered in `names`, and nobody else has `lists` or `room`. What's counted is the calling thread's.
unsafe fn fill(
    Map { lists, buckets }: Map,
    entries: &Entries<'_>,
    names: &Names,
    mut room: Room,
) -> usize {
    let mut ahead = entries.hashes(names).flatten().skip(AHEAD);
    let mut later = entries.later().into_iter().peekable();
    let mut size = 0;
    // SAFETY: the function's contract.
    unsafe {
        let heads = lean_array_cptr(lists as Obj);
        std::slice::from_raw_parts_mut(heads, buckets.count()).fill(lean_box(0));
        let sources = entries.sources.iter().zip(entries.hashes(names));
        for (place, (s, hashes)) in sources.enumerate() {
            for (i, hash) in hashes.iter().enumerate() {
                if let Some(soon) = ahead.next() {
                    slean_os::fetch_to_write(heads.add(buckets.of_short(*soon)));
                }
                if later.next_if_eq(&(place, i)).is_some() {
                    continue;
                }
                let head = heads.add(buckets.of_short(*hash));
                *head = new_cell(&mut room, s.counted, s.entry(i), *head);
                size += 1;
            }
        }
    }
    size
}

/// What [`fill_part`] made.
#[derive(Default)]
struct Filled {
    /// How many keys it put into the map of the constants, and into `const2ModIdx`.
    sizes: [usize; 2],
    /// The constants whose name an earlier one has.
    later: Vec<Pos>,
    /// The names of `const2ModIdx` that are taken ([`Taken`]), each with the index of the module that it gives them to.
    taken: Vec<(Pos, usize)>,
}

/// The part `t` of an import's maps, as [`fill`] makes them, of the names in `parts`: from each to its constant, and to its module's index where `modules`
/// is given. (`sources`: each array of names, with the constants that have them.)
///
/// # Safety
/// The sources are live, and nobody else has the part's buckets, or `room`. What's counted is the calling thread's.
unsafe fn fill_part(
    parts: &Parts,
    t: usize,
    sources: &[Source],
    constants: Map,
    modules: Option<Map>,
    mut room: Room,
) -> Filled {
    let mut filled = Filled::default();
    // SAFETY: the function's contract.
    unsafe {
        let heads = |map: Map| lean_array_cptr(map.lists as Obj);
        for map in [Some(constants), modules].into_iter().flatten() {
            for own in parts.buckets(t, map.buckets) {
                std::slice::from_raw_parts_mut(heads(map).add(own.start), own.len())
                    .fill(lean_box(0));
            }
        }
        parts.go_through(t, |(place, i), hash, before| {
            let s = &sources[place];
            let mut add = |map: Map, entry: (Obj, Obj)| {
                let head = heads(map).add(map.buckets.of_short(hash));
                *head = new_cell(&mut room, s.counted, entry, *head);
            };
            let (key, constant) = s.entry(i);
            if !s.is_ir() {
                match before.is_some_and(|b| b.constant) {
                    true => filled.later.push((place, i)),
                    false => {
                        add(constants, (key, constant));
                        filled.sizes[0] += 1;
                    }
                }
            }
            match (before, modules) {
                (_, None) => {}
                (None, Some(modules)) => {
                    add(modules, (key, lean_box(s.module)));
                    filled.sizes[1] += 1;
                }
                (Some(before), Some(_)) => {
                    // (as `taken`: a constant that two modules define alike has no code. A module's constants come before what its IR declares.)
                    let first = &sources[before.first()];
                    if first.module != s.module && (s.is_ir() || first.is_ir()) {
                        filled.taken.push(((place, i), first.module));
                    }
                }
            }
        });
    }
    filled
}

/// Settles, in import order, the entries whose key was already in the map, as `finalizeImport`
/// does: the later copy replaces the first in place (`insert`: key and value) when it subsumes it
/// (`subsumesInfo`, whose `constMap[n]?` reads the map as it stood when the entry came); with
/// `errors` (the private map), a copy neither subsumes is the import's error: its module's index
/// and its name. `later`: those entries; `first`: the first place that has a name.
///
/// # Safety
/// The map was filled from these `sources`, which are live, and is this thread's alone.
unsafe fn resolve(
    m: &Map,
    sources: &[Source],
    later: &[Pos],
    first: impl Fn(&Object) -> Option<Pos>,
    errors: bool,
) -> Result<(), (usize, Obj)> {
    let mut eqv = Eqv {
        seen: Default::default(),
    };
    // SAFETY: the function's contract.
    unsafe {
        for &(place, i) in later {
            let s = &sources[place];
            let (key, val) = s.entry(i);
            let cell = m.cell(object(&key)).expect("the first one's");
            let prev = lean_ctor_get(cell, 1);
            let mut get = |n: &Object| -> Option<Object> {
                let c = m.cell(n)?;
                let had = first(n)? < (place, i);
                had.then(|| object(&lean_ctor_get(c, 1)).clone())
            };
            let (new, old) = (object(&val), object(&prev));
            if subsumes(&mut get, &mut eqv, new, old) {
                let k0 = lean_ctor_get(cell, 0);
                if s.counted {
                    lean_inc(key);
                    lean_inc(val);
                }
                lean_ctor_set(cell, 0, key);
                lean_ctor_set(cell, 1, val);
                // The references the map held on the copy it drops (none on persistent objects).
                lean_dec(k0);
                lean_dec(prev);
            } else if errors && !subsumes(&mut get, &mut eqv, old, new) {
                return Err((s.module, key));
            }
        }
    }
    Ok(())
}

/// The `…Val` that a `ConstantInfo` holds (constructors: axiomInfo 0, defnInfo 1, thmInfo 2, opaqueInfo 3,
/// quotInfo 4, inductInfo 5, ctorInfo 6, recInfo 7), whose first field is the `ConstantVal`.
fn cinfo_val(ci: &Object) -> Ctor<'_> {
    ctor(ctor(ci, "ConstantInfo").field(0), "ConstantInfo's value")
}

/// Its `ConstantVal` {name, levelParams, type}.
fn cinfo_cval(ci: &Object) -> Ctor<'_> {
    ctor(cinfo_val(ci).field(0), "ConstantVal")
}

/// `constMap[n]?`.
type Get<'a> = dyn FnMut(&Object) -> Option<Object> + 'a;

/// `subsumesInfo` (lean4 `src/Lean/Environment.lean`) of two `ConstantInfo`s.
fn subsumes(get: &mut Get<'_>, eqv: &mut Eqv, c1: &Object, c2: &Object) -> bool {
    let (v1, v2) = (cinfo_cval(c1), cinfo_cval(c2));
    // (asked of the rows where they're there: two types that nobody has read aren't made for it, spec 017 FR83)
    let mut same = |a: &Object, b: &Object| slean_pages::same(a, b).unwrap_or_else(|| eqv.eq(a, b));
    if !lean_name_eq(v1.field(0), v2.field(0))
        || !same(v1.field(2), v2.field(2))
        || !obj_eq(v1.field(1), v2.field(1))
    {
        return false;
    }
    // `TheoremVal` {cval, value, all}; `AxiomVal` {cval} + isUnsafe.
    let axiom_unsafe = |c| cinfo_val(c).u8(0) != 0;
    match (c1.tag(), c2.tag()) {
        (Some(2), Some(2)) => obj_eq(cinfo_val(c1).field(2), cinfo_val(c2).field(2)),
        (Some(2), Some(0)) => {
            // `all = [c2.name]`
            let one =
                |all: Ctor<'_>| all.field(1).is_scalar() && lean_name_eq(all.field(0), v2.field(0));
            cinfo_val(c1).field(2).ctor().is_some_and(one) && !axiom_unsafe(c2)
        }
        (Some(0), Some(0)) => {
            axiom_unsafe(c1) == axiom_unsafe(c2) && is_prop_cheap(get, v1.field(2))
        }
        _ => false,
    }
}

/// `subsumesInfo.isPropCheap`: `∀ ..., p args` with `p`'s type `∀ (one binder per arg), Prop`.
fn is_prop_cheap(get: &mut Get<'_>, mut ty: &Object) -> bool {
    fn part(e: &Object, i: usize) -> &Object {
        ctor(e, "Expr").field(i)
    }
    while ty.tag() == Some(7) {
        ty = part(ty, 2);
    }
    let (mut f, mut nargs) = (ty, 0);
    while f.tag() == Some(5) {
        f = part(f, 0);
        nargs += 1;
    }
    if f.tag() != Some(4) {
        return false;
    }
    let Some(decl) = get(part(f, 0)) else {
        return false;
    };
    let mut p = cinfo_cval(&decl).field(2);
    for _ in 0..nargs {
        if p.tag() != Some(7) {
            return false;
        }
        p = part(p, 2);
    }
    // `Sort 0`: a `sort` whose level is `zero`, which is a boxed scalar (`Level.zero` has no
    // fields) or, when built with its data, constructor 0.
    p.tag() == Some(3) && {
        let level = part(p, 0);
        level.unbox().or(level.tag().map(usize::from)) == Some(0)
    }
}

/// Why the maps were not built: Lean's own code reports it (an import error).
#[derive(Debug)]
pub struct AlreadyImported {
    pub module_index: usize,
    pub constant: Obj,
}

/// The maps of `finalizeImport`, as Lean objects.
pub struct ConstMaps {
    pub const2mod: Obj,
    pub private: Obj,
    pub public: Obj,
    /// The names `const2mod` gives to another module than theirs.
    pub taken: Vec<Taken>,
}

impl ConstMaps {
    /// `env.constants.toList` order: the private map folded by consing (its buckets in order,
    /// each list from its head, all reversed).
    pub fn constants_to_list(&self) -> Vec<(Obj, Obj)> {
        // SAFETY: the maps are the live Lean objects `build_maps` made.
        unsafe {
            let buckets = lean_ctor_get(self.private, 1);
            let mut v = Vec::with_capacity(lean_unbox(lean_ctor_get(self.private, 0)));
            for b in 0..lean_array_size(buckets) {
                let mut l = lean_array_get_core(buckets, b);
                while !lean_is_scalar(l) {
                    v.push((lean_ctor_get(l, 0), lean_ctor_get(l, 1)));
                    l = lean_ctor_get(l, 2);
                }
            }
            v.reverse();
            v
        }
    }
}

/// The constants of the data that each of these modules has, in the order of the import: as many of `constNames` as there are `constants`. With them, for
/// how many Lean makes room. `first_parts`: each module's first part, by which it's known at whichever level this is; its data itself where that
/// isn't given.
///
/// # Safety
/// Each is null or a live object.
unsafe fn constants(data: &[Obj], first_parts: &[Obj]) -> (Vec<Source>, usize) {
    let first_part = |(module, d): (usize, &Obj)| {
        let given = first_parts.get(module).filter(|p| !p.is_null());
        (d.addr(), given.unwrap_or(d).addr())
    };
    let data: Vec<(usize, usize)> = data.iter().enumerate().map(first_part).collect();
    let of = |module: usize| {
        let (d, first_part) = data[module];
        let d = d as Obj;
        if d.is_null() {
            return None;
        }
        // SAFETY: the function's contract.
        let its = unsafe { object(&d) };
        let fields = ctor(its, "ModuleData");
        let names = LArray::<Object>::cast_ref(fields.field(1));
        let values = LArray::<Object>::cast_ref(fields.field(2));
        let source = Source {
            names: names.as_obj().addr(),
            whose: Whose::Constants(first_part),
            vals: Vals::Array(values.as_obj().addr()),
            many: names.len().min(values.len()),
            counted: its.rc() != 0,
            module,
        };
        Some((source, values.len()))
    };
    // (on threads: the first one to read a module's data waits for its file, a page here and a page there)
    let all = slean_base::desks::each(data.len(), of);
    let (all, room): (Vec<Source>, Vec<usize>) = all.into_iter().flatten().unzip();
    (all, room.iter().sum())
}

/// The same with the names that each module's IR has besides (`extra_const_names`), behind its `constants`: what `const2ModIdx` has.
///
/// # Safety
/// Each of `extra_const_names` is null or a live object.
unsafe fn with_ir(constants: &[Source], extra_const_names: &[Obj]) -> Vec<Source> {
    let mut all = Vec::with_capacity(2 * constants.len());
    for s in constants {
        all.push(*s);
        let extra = extra_const_names.get(s.module).filter(|x| !x.is_null());
        if let (Some(x), Whose::Constants(module)) = (extra, s.whose) {
            // SAFETY: the function's contract.
            let x = unsafe { object(x) };
            all.push(Source {
                names: x.addr(),
                whose: Whose::Declarations(module),
                vals: Vals::Module,
                many: LArray::<Object>::cast_ref(x).len(),
                counted: x.rc() != 0,
                module: s.module,
            });
        }
    }
    all
}

/// The names of the modules that files which run beside each other import.
static NAMES: LazyLock<Names> = LazyLock::new(Names::default);

/// Where an import's maps are made.
struct Memory {
    /// Pages of their own: for good, closed once the maps are right (spec 003 FR33), or until nobody has one ([`Together`]). None: each object by itself.
    pages: Option<Pages>,
    /// The count that each object begins with.
    rc: i32,
}

impl Memory {
    /// The bytes of a map's array.
    fn array(of: Buckets) -> usize {
        let slots = of.count() * size_of::<Obj>();
        (size_of::<lean_array_object>() + slots).next_multiple_of(CELL)
    }

    /// A map with these buckets, whose lists are still to be set.
    fn map(&mut self, buckets: Buckets) -> Map {
        let n = buckets.count();
        // SAFETY: a new object, or bytes that nobody else has ([`Pages::take`]), as many as it needs.
        let lists = unsafe {
            match &mut self.pages {
                None => lean_alloc_array(n, n),
                Some(pages) => {
                    let lists = pages.take(Memory::array(buckets)) as Obj;
                    lean_set_st_header(lists, LeanArray.into(), 0);
                    (*lean_to_array(lists)).m_size = n;
                    (*lean_to_array(lists)).m_capacity = n;
                    // (the map's reference, and the pages': `Together`)
                    (*lists).m_rc = 2 * self.rc;
                    lists
                }
            }
        };
        Map {
            lists: lists.addr(),
            buckets,
        }
    }

    /// Room for so many cells.
    fn room(&mut self, left: usize) -> Room {
        let rc = self.rc;
        self.pages.as_mut().map_or(Room::Own, |pages| {
            let at = pages.take(left * CELL).addr();
            Room::Pages(Cells { at, left, rc })
        })
    }
}

/// What the maps came to.
struct Made {
    /// How many keys each has.
    sizes: [usize; 3],
    /// Their cells, where these lie in pages ([`Together::cells`]).
    cells: Vec<(usize, usize)>,
    taken: Vec<(Pos, usize)>,
    /// Where two modules define a constant differently: the index of the one that's imported second, and the constant.
    settled: Result<(), (usize, Obj)>,
}

/// How many entries these have.
fn many(sources: &[Source]) -> usize {
    sources.iter().map(|s| s.many).sum()
}

/// The maps of a file that runs beside others and shares its modules with them: by the names that the process has entered ([`Names`]), each map on one thread.
///
/// # Safety
/// As [`build_maps`]'; the maps are new, and nothing is counted. `all`: the `private` constants' sources and the IR's.
unsafe fn by_names(
    private: &[Source],
    all: &[Source],
    public: &[Source],
    maps: [Map; 3],
    memory: &mut Memory,
) -> Made {
    // SAFETY: the function's contract; each thread writes one map's array and the cells that it makes.
    unsafe {
        let [of_all, of_public] = [all, public].map(|sources| entered(&NAMES, sources));
        let its = of_all.iter().zip(all).filter(|(_, s)| !s.is_ir());
        let of_private = its.map(|(order, _)| *order).collect();
        let to_modules = |s: &Source| Source {
            vals: Vals::Module,
            ..*s
        };
        let modules: Vec<Source> = all.iter().map(to_modules).collect();
        let entries = [
            (private, of_private),
            (&modules, of_all),
            (public, of_public),
        ];
        let entries = entries.map(|(sources, order)| Entries {
            common: NAMES.in_common(&order),
            sources,
            order,
        });
        let rooms = entries.each_ref().map(|e| memory.room(many(e.sources)));
        let sizes = slean_base::desks::each(3, |i| fill(maps[i], &entries[i], &NAMES, rooms[i]));
        let resolved = |i: usize, errors| {
            let Entries { sources, order, .. } = &entries[i];
            let places = std::cell::LazyCell::new(|| Places::of(order));
            let first = |n: &Object| NAMES.first(&places, n);
            resolve(&maps[i], sources, &entries[i].later(), first, errors)
        };
        let settled = resolved(0, true);
        // No error from the public map: the private map, its superset, had none.
        let _ = settled.is_ok() && resolved(2, false).is_ok();
        let cells = rooms.iter().zip(&sizes);
        Made {
            sizes: [sizes[0], sizes[1], sizes[2]],
            cells: cells
                .filter_map(|(room, n)| Some((room.at()?, *n)))
                .collect(),
            taken: taken(&entries[1]),
            settled,
        }
    }
}

/// The maps of an import that has nobody to share its modules with: by parts of the maps' buckets, which threads take side by side ([`Parts`]). `all`: the
/// private constants' sources and the IR's.
///
/// # Safety
/// As [`build_maps`]'; the maps are new. What's counted (`any_counted`) is taken by this thread alone.
unsafe fn by_parts(
    all: &[Source],
    public: &[Source],
    maps: [Map; 3],
    memory: &mut Memory,
    any_counted: bool,
) -> Made {
    let names = |sources: &[Source], least: Buckets| {
        let arrays: Vec<Obj> = sources.iter().map(|s| s.names as Obj).collect();
        let its = arrays.iter().zip(sources);
        // SAFETY: the function's contract.
        let its = its.map(|(a, s)| (LArray::cast_ref(unsafe { object(a) }), s.many, !s.is_ir()));
        Parts::of(&its.collect::<Vec<_>>(), least)
    };
    let (of_all, of_public) = (names(all, maps[0].buckets), names(public, maps[2].buckets));
    // Each part, with how many cells it can need: a name of the first ones goes into `const2ModIdx`, too.
    let its = (0..of_all.number()).map(|t| (true, t, of_all.many(t)));
    let its = its.chain((0..of_public.number()).map(|t| (false, t, (0, of_public.many(t).1))));
    let its: Vec<_> = its
        .map(|(is_all, t, (names, constants))| (is_all, t, names + constants))
        .collect();
    let rooms: Vec<Room> = its.iter().map(|(.., cells)| memory.room(*cells)).collect();
    // SAFETY: the function's contract; each thread writes the buckets of its parts and the cells that it makes.
    let fill = |i: usize| unsafe {
        match its[i] {
            (true, t, _) => fill_part(&of_all, t, all, maps[0], Some(maps[1]), rooms[i]),
            (false, t, _) => fill_part(&of_public, t, public, maps[2], None, rooms[i]),
        }
    };
    let runs = runs(its.iter().map(|(.., cells)| *cells));
    let filled: Vec<Filled> = match any_counted {
        true => (0..its.len()).map(fill).collect(),
        false => {
            let run = |r: usize| runs[r].clone().map(fill).collect::<Vec<_>>();
            slean_base::desks::each(runs.len(), run)
                .into_iter()
                .flatten()
                .collect()
        }
    };
    let (mut sizes, mut cells) = ([0; 3], Vec::new());
    let (mut later, mut taken) = ([const { Vec::new() }; 2], Vec::new());
    for (((is_all, ..), room), its) in its.iter().zip(&rooms).zip(filled) {
        let [constants, modules] = its.sizes;
        sizes[if *is_all { 0 } else { 2 }] += constants;
        sizes[1] += modules;
        cells.extend(room.at().map(|at| (at, constants + modules)));
        later[usize::from(!is_all)].extend(its.later);
        taken.extend(its.taken);
    }
    // order: a place has one name
    later.iter_mut().for_each(|its| its.sort_unstable());
    let [later, of_public_later] = later;
    // SAFETY: the function's contract.
    let settled = unsafe {
        let settled = resolve(&maps[0], all, &later, |n| of_all.first(n), true);
        // No error from the public map: the private map, its superset, had none.
        let first = |n: &Object| of_public.first(n);
        let _ =
            settled.is_ok() && resolve(&maps[2], public, &of_public_later, first, false).is_ok();
        settled
    };
    Made {
        sizes,
        cells,
        taken,
        settled,
    }
}

/// Build the maps from the modules' data in import order: `module_data[i]` is module `i`'s
/// `ModuleData` (its `mainModule?`), `extra_const_names[i]` its IR data's `extraConstNames`
/// (`Array Name`, or null), and `public_data[i]`, for an importing `module`, the exported part of
/// an exported module (null otherwise); `first_parts[i]` module `i`'s first part, which every
/// import has the same of, whatever part its data is; `life`: whose the maps are.
///
/// No entry is looked up in the maps: each becomes the head of its bucket's list with no look at what's there. Which names are there more than once a file that
/// runs beside others knows from those that its process has entered, since it shares its modules with them ([`by_names`]). Any other import has nobody to share
/// with: it finds that out for itself on the way, in parts that threads take side by side ([`by_parts`]). What two modules define is settled last, in import
/// order ([`resolve`]). Module data that is not persistent (built in memory) is counted: the map's references are then taken on this thread, whose the maps
/// then are ([`Life::Own`]), since what they hold may be.
///
/// # Safety
/// The objects are live, and stay so while the maps are used (whether they are what the parameters say is asked); Lean's
/// runtime is initialized.
pub unsafe fn build_maps(
    module_data: &[Obj],
    extra_const_names: &[Obj],
    public_data: Option<&[Obj]>,
    first_parts: &[Obj],
    life: Life,
) -> Result<ConstMaps, AlreadyImported> {
    let public_data = public_data.unwrap_or_default();
    // SAFETY: the function's contract.
    let ((private, room), (public, public_room)) = unsafe {
        let private = constants(module_data, first_parts);
        (private, constants(public_data, public_data))
    };
    // SAFETY: as above.
    let all = unsafe { with_ir(&private, extra_const_names) };
    let any_counted = all.iter().chain(&public).any(|s| s.counted);
    let persistent = life == Life::Kept;
    // (SAFETY: every object that such a map holds may be another thread's too: names and constants that are never freed, as nothing is
    // counted, and cells of the maps)
    let together = matches!(life, Life::Shared { .. }) && !any_counted;
    let rc = match life {
        Life::Kept => 0,
        Life::Shared { .. } if together => -1,
        Life::Shared { .. } | Life::Own => 1,
    };
    if together {
        let_go_of_maps();
    }
    let rooms = [room, room + many(&all) - many(&private), public_room];
    let buckets = rooms.map(|n| Buckets::for_capacity(n).expect("the constants fit in memory"));
    let cells = many(&private) + many(&all) + many(&public);
    let bytes = cells * CELL + buckets.map(Memory::array).iter().sum::<usize>();
    let pages = (persistent || together).then(|| Pages::new(bytes));
    let mut memory = Memory { pages, rc };
    let maps = buckets.map(|b| memory.map(b));
    // SAFETY: the function's contract; the maps are new, and this thread's until they are done.
    unsafe {
        // (a name of the process's is read, which the program may free meanwhile with its region)
        let made = match life {
            Life::Shared { with_others: true } if together => slean_base::regions::reading(|| {
                let none_freed = slean_base::regions::generation() == 0;
                none_freed.then(|| by_names(&private, &all, &public, maps, &mut memory))
            }),
            _ => None,
        };
        let made = made.unwrap_or_else(|| by_parts(&all, &public, maps, &mut memory, any_counted));
        if together && let Some(pages) = memory.pages.take() {
            let its = Together {
                pages,
                lists: maps.map(|m| m.lists),
                cells: made.cells,
            };
            TOGETHER.lock().unwrap_or_else(|e| e.into_inner()).push(its);
        }
        // `Raw`: size, buckets.
        let raw = |i: usize| {
            let made_one = || {
                let r = lean_alloc_ctor(0, 2, 0);
                (*r).m_rc = rc;
                lean_ctor_set(r, 0, lean_usize_to_nat(made.sizes[i]));
                lean_ctor_set(r, 1, maps[i].lists as Obj);
                r.addr()
            };
            let r = match persistent {
                true => slean_rt::alloc::persistent(made_one),
                false => made_one(),
            };
            r as Obj
        };
        let its = ConstMaps {
            private: raw(0),
            const2mod: raw(1),
            public: raw(2),
            taken: told(&all, made.taken),
        };
        if let Err((module_index, constant)) = made.settled {
            // A leaked environment's maps are persistent: nothing releases them.
            if !persistent {
                lean_dec(its.private);
                lean_dec(its.const2mod);
                lean_dec(its.public);
            }
            return Err(AlreadyImported {
                module_index,
                constant,
            });
        }
        // spec 003 FR33: which constant a name has is what the kernel goes by.
        if let Some(pages) = memory.pages {
            pages.close();
        }
        Ok(its)
    }
}

/// These sources' arrays of names, entered into `names`, and how many of each count.
///
/// # Safety
/// The sources are live.
unsafe fn entered(names: &Names, sources: &[Source]) -> Vec<(Which, usize)> {
    let arrays: Vec<Obj> = sources.iter().map(|s| s.names as Obj).collect();
    let its = arrays.iter().zip(sources);
    // SAFETY: the function's contract.
    let its = its.map(|(a, s)| (s.whose, LArray::cast_ref(unsafe { object(a) })));
    let which = names.enter(&its.collect::<Vec<_>>());
    which
        .into_iter()
        .zip(sources)
        .map(|(w, s)| (w, s.many))
        .collect()
}

/// `slean_import_const_maps_checked (moduleData extraConstNames publicData firstParts : @& Array …)
/// (life : UInt8) : Except (Nat × Name) (Std.HashMap Name ModuleIdx × Std.HashMap Name
/// ConstantInfo × Std.HashMap Name ConstantInfo)`: [`build_maps`] for slean-lean's
/// `finalizeImport`: the maps, or the constant two
/// modules define differently with the index of the module that imports it second, the
/// arguments of Lean's `throwAlreadyImported`. `life`: 0 for [`Life::Own`], 1 for [`Life::Kept`] (as `leakEnv`), 2 for [`Life::Shared`] with others, 3 without.
///
/// # Safety
/// Called with arguments of those types (borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn slean_import_const_maps_checked(
    module_data: Obj,
    extra_const_names: Obj,
    public_data: Obj,
    first_parts: Obj,
    life: u8,
) -> Obj {
    // SAFETY: the arguments are the borrowed arrays the signature says; the maps are new objects
    // and the duplicate's name a shared reference taken (`lean_inc`) for the result.
    unsafe {
        let items = |a: Obj| -> Vec<Obj> {
            (0..lean_array_size(a))
                .map(|i| lean_array_get_core(a, i))
                .collect()
        };
        let data = items(module_data);
        let extra = items(extra_const_names);
        let public = items(public_data);
        let public = (!public.is_empty()).then_some(public.as_slice());
        let first_parts = items(first_parts);
        let life = match life {
            0 => Life::Own,
            1 => Life::Kept,
            life => Life::Shared {
                with_others: life == 2,
            },
        };
        match build_maps(&data, &extra, public, &first_parts, life) {
            Err(e) => {
                lean_inc(e.constant);
                let pair = lean_alloc_ctor(0, 2, 0);
                lean_ctor_set(pair, 0, lean_usize_to_nat(e.module_index));
                lean_ctor_set(pair, 1, e.constant);
                let error = lean_alloc_ctor(0, 1, 0);
                lean_ctor_set(error, 0, pair);
                error
            }
            Ok(m) => {
                note_taken(m.const2mod as usize, m.taken);
                let inner = lean_alloc_ctor(0, 2, 0);
                lean_ctor_set(inner, 0, m.private);
                lean_ctor_set(inner, 1, m.public);
                let outer = lean_alloc_ctor(0, 2, 0);
                lean_ctor_set(outer, 0, m.const2mod);
                lean_ctor_set(outer, 1, inner);
                let ok = lean_alloc_ctor(1, 1, 0);
                lean_ctor_set(ok, 0, outer);
                ok
            }
        }
    }
}
