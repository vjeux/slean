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
//! The maps are built as those Lean objects directly, with no other map on the way: threads each
//! scatter a run of the modules' entries by the thread owning their bucket (a contiguous range of
//! every map's buckets), then each thread conses its own entries in import order; a key two modules
//! both define is settled after, in import order. (Three open-addressed Rust maps copied into Lean's
//! took a third of a Mathlib import's page faults here.)
//!
//! The constants follow `finalizeImport`'s rule: the first copy of a name stays unless a later
//! one subsumes it (`subsumesInfo`); a copy neither subsumes is an import error, left to Lean's
//! own code (the caller falls back).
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

use lean_obj::obj::Ctor;
use lean_obj::{LArray, LString, Nat, Obj as Object, Value};
use slean_base::buckets::Buckets;
use slean_base::names::{ANONYMOUS_HASH, Name};
use slean_base::sync::{Arc, OnceLock, RwLock};
use slean_rt::alloc::{Pages, lean_inc_heartbeat};
use slean_rt::frame::{Borrowed, FromC as _};
use slean_rt::lean::*;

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

/// `Name.hash`, which a name has with it. What's no name gets that of `anonymous`: no name is the same as it
/// ([`lean_name_eq`]), so nobody finds it, whatever its hash.
fn name_hash(n: &Object) -> u64 {
    match n.ctor() {
        Some(c) if c.scalar_size() >= 8 => c.u64(0),
        _ => ANONYMOUS_HASH,
    }
}

lean_obj::import! {
    /// `Name.beq`: no name is the same as what's none.
    fn lean_name_eq(a: &Object, b: &Object) -> bool = "lean_name_eq";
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

/// One `Std.HashMap`'s buckets, built in place as Lean objects (its array of `AssocList`s): each
/// thread owns a contiguous range of them (the top bits of the bucket index) and conses onto its own
/// lists, in import order, the entries whose bucket it owns, so that every list is what Lean's
/// `insertIfNew`s in that order make (newest first), with no other map built on the way.
struct Table {
    /// The array, by its address so that the threads can share it.
    arr: usize,
    /// Its size.
    buckets: Buckets,
}

impl Table {
    /// `log2` of its size.
    fn bits(&self) -> u32 {
        self.buckets.count().trailing_zeros()
    }

    /// The buckets thread `t` of `2^tbits` owns (none for a thread past the number of buckets).
    fn owned(&self, t: usize, tbits: u32) -> std::ops::Range<usize> {
        let tbits = tbits.min(self.bits());
        if t >= 1 << tbits {
            return 0..0;
        }
        let per = 1usize << (self.bits() - tbits);
        t * per..(t + 1) * per
    }

    /// The cell of the key `k` (`Name.hash` `h`) in bucket `b`, if its list has it.
    ///
    /// # Safety
    /// `b` is set, and its keys and `k` are scalars or live objects.
    unsafe fn cell(&self, b: usize, k: Obj, h: u64) -> Option<Obj> {
        // SAFETY: the function's contract.
        unsafe {
            let mut l = *lean_array_cptr(self.arr as Obj).add(b);
            while !lean_is_scalar(l) {
                let k2 = lean_ctor_get(l, 0);
                if k2 == k || (name_hash(object(&k2)) == h && lean_name_eq(object(&k2), object(&k)))
                {
                    return Some(l);
                }
                l = lean_ctor_get(l, 2);
            }
            None
        }
    }
}

/// What a source's entries map their keys to: its values (`constants`), or its module's index
/// (`const2ModIdx`).
#[derive(Clone, Copy)]
enum Vals {
    Array(usize),
    Module(usize),
}

/// A run of a map's entries, in import order: a module's names (an `Array Name`), what they map to,
/// whether its objects are counted (FR8: the map takes a reference on those only), their
/// `Name.hash`es, and its place (its module's index, by which an entry's position begins).
struct Source<'a> {
    names: usize,
    vals: Vals,
    counted: bool,
    hashes: &'a [u64],
    module: usize,
    /// The names are the module's IR declarations' (`extraConstNames`), not its constants'.
    ir: bool,
}

impl Source<'_> {
    /// The key and value of entry `i`.
    ///
    /// # Safety
    /// The source's arrays are live and `i` is one of their indices.
    unsafe fn entry(&self, i: usize) -> (Obj, Obj) {
        // SAFETY: the function's contract.
        unsafe {
            let k = lean_array_get_core(self.names as Obj, i);
            let v = match self.vals {
                Vals::Array(a) => lean_array_get_core(a as Obj, i),
                Vals::Module(m) => lean_box(m),
            };
            (k, v)
        }
    }
}

/// Where a name of an import's is: its module, by its index, and its place among that module's of its kind. In the order of
/// the import.
type Pos = (usize, usize);

/// An entry whose key was already in the map when it came, for the private and public maps'
/// `subsumesInfo` rule ([`resolve`]) and the names two modules have ([`taken`]): its position, the
/// cell holding the key, and the entry.
struct Dup {
    pos: Pos,
    cell: usize,
    key: usize,
    val: usize,
    counted: bool,
    ir: bool,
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

impl Taken {
    /// The name object `name`, live, of the modules at these places.
    ///
    /// # Safety
    /// `*name` is a live object.
    unsafe fn new(module: usize, by: usize, name: usize) -> Taken {
        let number = |i: usize| u32::try_from(i).expect("below 2^32");
        Taken {
            module: number(module),
            by: number(by),
            // SAFETY: the function's contract.
            name: unsafe { Borrowed::from_c(name as Obj) }.name(),
        }
    }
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

/// The constants that two modules have in the maps an import made, by the address of its map of constants, as [`taken_in_maps`].
fn twice_in_maps() -> &'static RwLock<slean_base::hash::table::FxHashMap<usize, Arc<[Taken]>>> {
    static T: OnceLock<RwLock<slean_base::hash::table::FxHashMap<usize, Arc<[Taken]>>>> =
        OnceLock::new();
    T.get_or_init(Default::default)
}

/// Notes the constants `twice` in the map `constants` that an import made ([`twice_in`]).
pub fn note_twice(constants: usize, twice: Vec<Taken>) {
    if !twice.is_empty() {
        slean_base::logln!("env-loader", "{} theorems are two modules'", twice.len());
    }
    let mut all = twice_in_maps().write().unwrap();
    all.insert(constants, twice.into());
}

/// The map `constants` is one of which nobody said which constants two modules have in it.
pub fn forget_twice(constants: usize) {
    twice_in_maps().write().unwrap().remove(&constants);
}

/// spec 014 FR102: the constants that two modules have in the import whose map of constants is `constants`, and that it took for one,
/// theorems or axioms of the same words ([`subsumes`]): each module after the first that has one, with that one. `None` where no
/// import of this process made the map.
pub fn twice_in(constants: usize) -> Option<Arc<[Taken]>> {
    twice_in_maps().read().unwrap().get(&constants).cloned()
}

/// The names of `dups`, entries of `const2ModIdx` whose key an earlier module had, that are taken
/// ([`Taken`]). A constant two modules define alike is not: a theorem or an axiom ([`subsumes`]),
/// which has no code.
///
/// # Safety
/// The map's cells and the modules' constants (`names` and their `hashes`) are live.
unsafe fn taken(mut dups: Vec<Dup>, names: &[Items], hashes: &[Vec<u64>]) -> Vec<Taken> {
    dups.sort_unstable_by_key(|d| d.pos);
    dups.iter()
        .filter_map(|d| {
            // SAFETY: the function's contract.
            unsafe {
                let by = lean_unbox(lean_ctor_get(d.cell as Obj, 1));
                let is_taken = d.ir || !has_constant(d.key, names[by], &hashes[by]);
                is_taken.then(|| Taken::new(d.pos.0, by, d.key))
            }
        })
        .collect()
}

/// The constants of `dups`, entries of the map of constants whose key an earlier module had ([`twice_in`]). The map `modules` has the
/// first module of each name, `const2ModIdx`'s.
///
/// # Safety
/// The modules' constants (`names` and their `hashes`) are live, and so are the entries and the map.
unsafe fn twice(dups: &[Dup], modules: &Table, names: &[Items], hashes: &[Vec<u64>]) -> Vec<Taken> {
    let mut at: Vec<&Dup> = dups.iter().collect();
    at.sort_unstable_by_key(|d| d.pos);
    at.iter()
        .filter_map(|d| {
            // SAFETY: the function's contract.
            unsafe {
                let has = |m: &usize| has_constant(d.key, names[*m], &hashes[*m]);
                let key = d.key as Obj;
                let h = name_hash(object(&key));
                let first = modules.cell(modules.buckets.index(h), key, h);
                let first = first.map(|cell| lean_unbox(lean_ctor_get(cell, 1)));
                // (that can be one whose code has the name)
                let by = first.filter(has).or_else(|| (0..names.len()).find(has))?;
                Some(Taken::new(d.pos.0, by, d.key))
            }
        })
        .collect()
}

/// Whether a module whose constants have these `names`, with their `hashes`, has one named `n`, a name object.
///
/// # Safety
/// They are live.
unsafe fn has_constant(n: usize, names: Items, hashes: &[u64]) -> bool {
    // SAFETY: the function's contract.
    unsafe {
        let n = n as Obj;
        let n = object(&n);
        let h = name_hash(n);
        hashes.iter().enumerate().any(|(i, &g)| {
            let there = lean_array_get_core(names.at as Obj, i);
            g == h && lean_name_eq(object(&there), n)
        })
    }
}

/// The numbers of a map's entries in import order: each source's entries after the earlier
/// sources' (`base[s]`, then its index), `base` ending with the total.
fn bases(sources: &[Source<'_>]) -> Vec<usize> {
    let mut base = Vec::with_capacity(sources.len() + 1);
    let mut n = 0;
    base.push(0);
    for s in sources {
        n += s.hashes.len();
        base.push(n);
    }
    base
}

/// `n` contiguous runs of the sources with about as many entries each.
fn runs(base: &[usize], n: usize) -> Vec<std::ops::Range<usize>> {
    let (sources, total) = (base.len() - 1, base[base.len() - 1]);
    let mut out = Vec::with_capacity(n);
    let mut start = 0;
    for r in 1..=n {
        let want = total * r / n;
        let mut end = start;
        while end < sources && (r == n || base[end + 1] <= want) {
            end += 1;
        }
        out.push(start..end);
        start = end;
    }
    out
}

/// The entries of the sources `run` by the owner of their bucket (`2^tbits` owners, as
/// [`Table::owned`] shares the buckets): each owner's entry numbers, in import order.
fn scatter(
    b: &Table,
    sources: &[Source<'_>],
    base: &[usize],
    run: std::ops::Range<usize>,
    tbits: u32,
) -> Vec<Vec<u32>> {
    let shift = b.bits() - tbits.min(b.bits());
    let owners = 1usize << tbits.min(b.bits());
    let n = base[run.end] - base[run.start];
    let mut lists: Vec<Vec<u32>> = (0..1usize << tbits)
        .map(|o| {
            Vec::with_capacity(if o < owners {
                n / owners + n / (4 * owners) + 16
            } else {
                0
            })
        })
        .collect();
    for si in run {
        for (i, &h) in sources[si].hashes.iter().enumerate() {
            lists[b.buckets.index(h) >> shift].push((base[si] + i) as u32);
        }
    }
    lists
}

/// The bytes of a map's cell: a constructor of three fields.
const CELL: usize = 32;

/// Room for the cells that one thread adds to the maps of an environment that is never freed.
#[derive(Clone, Copy)]
struct Cells {
    at: usize,
    left: usize,
}

impl Cells {
    /// The next cell, persistent: its fields are the caller's to set.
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
            (*c).m_rc = 0;
        }
        // (as any small object's)
        lean_inc_heartbeat();
        c
    }
}

/// Conses entries of `sources` onto their buckets' lists, in import order, after setting
/// `owned`'s lists empty: every entry when `lists` is `None` (one thread owns every bucket), else
/// the entries of each run's list for this thread (`lists[run][t]`, [`scatter`]), whose buckets
/// are in `owned`. An entry whose key is there already goes to `dups` (to [`resolve`], or to
/// [`taken`]). Returns how many keys it added. The cells of an environment that is never freed go to `cells`, which has room for
/// one for each entry.
///
/// # Safety
/// The sources are live, as the objects they reach; no other thread touches `owned`'s buckets.
unsafe fn fill(
    b: &Table,
    owned: std::ops::Range<usize>,
    sources: &[Source<'_>],
    base: &[usize],
    lists: Option<(&[Vec<Vec<u32>>], usize)>,
    dups: &mut Vec<Dup>,
    mut cells: Option<&mut Cells>,
) -> usize {
    // SAFETY: the function's contract: the owned lists are this thread's alone.
    unsafe {
        let slots = lean_array_cptr(b.arr as Obj);
        for i in owned {
            *slots.add(i) = lean_box(0);
        }
        let mut added = 0;
        let mut add = |s: &Source<'_>, i: usize, h: u64| {
            let bi = b.buckets.index(h);
            let (k, v) = s.entry(i);
            match b.cell(bi, k, h) {
                // (a module's IR data can name its constants again)
                Some(cell) if matches!(s.vals, Vals::Module(m) if lean_unbox(lean_ctor_get(cell, 1)) == m) =>
                    {}
                Some(cell) => dups.push(Dup {
                    pos: (s.module, i),
                    cell: cell as usize,
                    key: k as usize,
                    val: v as usize,
                    counted: s.counted,
                    ir: s.ir,
                }),
                None => {
                    let c = match &mut cells {
                        Some(cells) => cells.next(),
                        None => lean_alloc_ctor(1, 3, 0),
                    };
                    if s.counted {
                        lean_inc(k);
                        lean_inc(v);
                        // A marking stops at a persistent cell: what it holds is marked here.
                        if cells.is_some() {
                            lean_mark_persistent(k);
                            lean_mark_persistent(v);
                        }
                    }
                    lean_ctor_set(c, 0, k);
                    lean_ctor_set(c, 1, v);
                    lean_ctor_set(c, 2, *slots.add(bi));
                    *slots.add(bi) = c;
                    added += 1;
                }
            }
        };
        match lists {
            None => {
                for s in sources {
                    for (i, &h) in s.hashes.iter().enumerate() {
                        add(s, i, h);
                    }
                }
            }
            Some((lists, t)) => {
                // The entry numbers rise run after run: the source is found by moving forward.
                let mut si = 0;
                for run in lists {
                    for &g in &run[t] {
                        let g = g as usize;
                        while base[si + 1] <= g {
                            si += 1;
                        }
                        let s = &sources[si];
                        let i = g - base[si];
                        add(s, i, s.hashes[i]);
                    }
                }
            }
        }
        added
    }
}

/// The position of the first entry of `sources` whose key is `n` (`Name.hash` `h`): where `n`
/// entered the map. Kept in `memo` (by hash) for the next lookups.
///
/// # Safety
/// The sources are live, and so is what `memo` has.
unsafe fn first_pos(
    sources: &[Source<'_>],
    memo: &mut slean_base::hash::table::FxHashMap<u64, Vec<(usize, Option<Pos>)>>,
    n: &Object,
    h: u64,
) -> Option<Pos> {
    // SAFETY: the function's contract.
    unsafe {
        if let Some(seen) = memo.get(&h) {
            for &(k, p) in seen {
                if lean_name_eq(object(&(k as Obj)), n) {
                    return p;
                }
            }
        }
        let p = sources.iter().find_map(|s| {
            (0..s.hashes.len())
                .find(|&i| s.hashes[i] == h && lean_name_eq(object(&s.entry(i).0), n))
                .map(|i| (s.module, i))
        });
        memo.entry(h).or_default().push((n.addr(), p));
        p
    }
}

/// Settles, in import order, the entries whose key was already in the map, as `finalizeImport`
/// does: the later copy replaces the first in place (`insert`: key and value) when it subsumes it
/// (`subsumesInfo`, whose `constMap[n]?` reads the map as it stood when the entry came); with
/// `errors` (the private map), a copy neither subsumes is the import's error: its module's index
/// and its name.
///
/// # Safety
/// The map's buckets are set, and `sources` are the live sources they were filled from.
unsafe fn resolve(
    b: &Table,
    sources: &[Source<'_>],
    mut dups: Vec<Dup>,
    errors: bool,
) -> Result<(), (usize, usize)> {
    // SAFETY: the function's contract; this thread alone holds the maps now.
    unsafe {
        dups.sort_unstable_by_key(|d| d.pos);
        let mut eqv = Eqv {
            seen: Default::default(),
        };
        let mut memo = Default::default();
        for d in dups {
            let cell = d.cell as Obj;
            let prev = lean_ctor_get(cell, 1);
            let mut get = |n: &Object| -> Option<Object> {
                let h = name_hash(n);
                let c = b.cell(b.buckets.index(h), n.addr() as Obj, h)?;
                let had = first_pos(sources, &mut memo, n, h)? < d.pos;
                had.then(|| object(&lean_ctor_get(c, 1)).clone())
            };
            let val = d.val as Obj;
            let (new, old) = (object(&val), object(&prev));
            if subsumes(&mut get, &mut eqv, new, old) {
                let (k0, v0) = (lean_ctor_get(cell, 0), prev);
                if d.counted {
                    lean_inc(d.key as Obj);
                    lean_inc(d.val as Obj);
                }
                lean_ctor_set(cell, 0, d.key as Obj);
                lean_ctor_set(cell, 1, d.val as Obj);
                // The references the map held on the copy it drops (none on persistent objects).
                lean_dec(k0);
                lean_dec(v0);
            } else if errors && !subsumes(&mut get, &mut eqv, old, new) {
                return Err((d.pos.0, d.key));
            }
        }
        Ok(())
    }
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
    if !lean_name_eq(v1.field(0), v2.field(0))
        || !eqv.eq(v1.field(2), v2.field(2))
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
    /// The constants that two modules have ([`twice_in`]).
    pub twice: Vec<Taken>,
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

/// An array of a module's data: its address, by which several threads read it, and how many objects it has.
#[derive(Clone, Copy)]
struct Items {
    at: usize,
    len: usize,
}

impl Items {
    /// No array, and none of its objects.
    const NONE: Items = Items { at: 0, len: 0 };

    /// The array `o`: the process ends where it's something else.
    fn of(o: &Object) -> Items {
        Items {
            at: o.addr(),
            len: LArray::<Object>::cast_ref(o).len(),
        }
    }
}

/// The constants of a module's data.
#[derive(Clone, Copy)]
struct Constants {
    /// `constNames`
    names: Items,
    /// `constants`
    values: Items,
    /// Whether its objects are counted (FR8).
    counted: bool,
}

impl Constants {
    /// Those of the `ModuleData` `data`.
    fn of(data: &Object) -> Constants {
        let fields = ctor(data, "ModuleData");
        Constants {
            names: Items::of(fields.field(1)),
            values: Items::of(fields.field(2)),
            counted: data.rc() != 0,
        }
    }

    /// Those of each module, in import order; `None` for one without such data.
    ///
    /// # Safety
    /// Each is null or a live object.
    unsafe fn of_each(data: &[Obj]) -> Vec<Option<Constants>> {
        // SAFETY: the function's contract.
        let of = |d: &Obj| (!d.is_null()).then(|| Constants::of(unsafe { object(d) }));
        data.iter().map(of).collect()
    }

    /// How many `of` has.
    fn number(of: &[Option<Constants>]) -> usize {
        of.iter().flatten().map(|c| c.values.len).sum()
    }

    /// Their names, as many as there are constants (`constNames` and `constants` agree), module by module.
    fn names(of: &[Option<Constants>]) -> Vec<Items> {
        let names = |c: Constants| Items {
            at: c.names.at,
            len: c.values.len.min(c.names.len),
        };
        of.iter().map(|c| c.map_or(Items::NONE, names)).collect()
    }

    /// The sources of a map from their names to them. (`hashes`: their names', module by module.)
    fn sources<'a>(of: &[Option<Constants>], hashes: &'a [Vec<u64>]) -> Vec<Source<'a>> {
        let each = of.iter().zip(hashes).enumerate();
        each.filter_map(|(module, (c, hashes))| {
            c.map(|c| Source {
                names: c.names.at,
                vals: Vals::Array(c.values.at),
                counted: c.counted,
                hashes,
                module,
                ir: false,
            })
        })
        .collect()
    }
}

/// Build the maps from the modules' data in import order: `module_data[i]` is module `i`'s
/// `ModuleData` (its `mainModule?`), `extra_const_names[i]` its IR data's `extraConstNames`
/// (`Array Name`, or null), and `public_data[i]`, for an importing `module`, the exported part of
/// an exported module (null otherwise); `persistent`: the maps are a leaked environment's, made
/// persistent.
///
/// Each map is built as Lean's objects directly: the names' hashes taken on threads; threads each
/// scatter a run of the modules' entries by the thread owning their bucket ([`scatter`]: one pass
/// over the hashes); each thread fills the buckets it owns of all three maps from its own entries,
/// in import order ([`fill`]); and the keys two modules both define are settled last, in import
/// order ([`resolve`]). Module data that is not
/// persistent (built in memory) is counted: the map's references are then taken on one thread.
///
/// # Safety
/// The objects are live, and stay so while the maps are used (whether they are what the parameters say is asked); Lean's
/// runtime is initialized.
pub unsafe fn build_maps(
    module_data: &[Obj],
    extra_const_names: &[Obj],
    public_data: Option<&[Obj]>,
    persistent: bool,
) -> Result<ConstMaps, AlreadyImported> {
    // SAFETY: the function's contract; the worker threads read the names, hashes and arrays and
    // write only the buckets each owns and the cells it allocates, and reference counts are taken
    // only when one thread builds the maps (counted module data).
    unsafe {
        let private_of = Constants::of_each(module_data);
        let public_of = Constants::of_each(public_data.unwrap_or_default());
        let of = |x: &Obj| (!x.is_null()).then(|| Items::of(object(x)));
        let extra_of: Vec<Option<Items>> = extra_const_names.iter().map(of).collect();
        let num_private = Constants::number(&private_of);
        let num_public = Constants::number(&public_of);
        let num_extra: usize = extra_of.iter().flatten().map(|x| x.len).sum();
        // spec 010 FR58: the process's thread budget (the work's own size bounds the split below).
        let threads = slean_base::concurrency::budget();
        // The hashes of an array of names, stored in each name (reading it touches the name: page
        // faults on mapped regions), for each array in parallel: a module's constants, or its extra names.
        // One item each (spec 010 FR58: the work says how much it has, the budget how many threads
        // take it; parts cut by the budget's threads had every lent helper start for an import of
        // a few hundred names).
        let all_hashes = |arrays: Vec<Items>| -> Vec<Vec<u64>> {
            slean_base::concurrency::par_map(arrays.len(), |a| {
                let names = arrays[a].at as Obj;
                (0..arrays[a].len)
                    .map(|i| name_hash(object(&lean_array_get_core(names, i))))
                    .collect()
            })
        };
        let private_hashes = all_hashes(Constants::names(&private_of));
        let extra_names = extra_of.iter().map(|x| x.unwrap_or(Items::NONE)).collect();
        let extra_hashes = all_hashes(extra_names);
        let public_hashes = all_hashes(Constants::names(&public_of));
        // The maps' sources in import order: the private map's constants, the module map's names
        // (each module's constants, then its IR's extra names), the public map's constants.
        let private_src = Constants::sources(&private_of, &private_hashes);
        let public_src = Constants::sources(&public_of, &public_hashes);
        let mut module_src = Vec::with_capacity(2 * private_src.len());
        for s in &private_src {
            let module = s.module;
            let vals = Vals::Module(module);
            module_src.push(Source { vals, ..*s });
            if let Some(&Some(names)) = extra_of.get(module) {
                module_src.push(Source {
                    names: names.at,
                    vals,
                    counted: object(&extra_const_names[module]).rc() != 0,
                    hashes: &extra_hashes[module],
                    module,
                    ir: true,
                });
            }
        }
        // Objects of a leaked environment are allocated persistent (reference count 0), as
        // `Runtime.markPersistent` would make them, so that it does not walk them again.
        let mark = |o: Obj| {
            if persistent {
                (*o).m_rc = 0;
            }
            o
        };
        // The buckets of a map of `capacity` keys (`Std.HashMap.emptyWithCapacity`), their lists
        // set by their owners ([`fill`]).
        // (closed with the rest once the maps are right: spec 003 FR33)
        let buckets = |capacity: usize| {
            let buckets = Buckets::for_capacity(capacity).expect("the constants fit in memory");
            let n = buckets.count();
            let array = || lean_alloc_array(n, n) as usize;
            let arr = match persistent {
                true => slean_rt::alloc::persistent(array),
                false => array(),
            };
            mark(arr as Obj);
            Table { arr, buckets }
        };
        let private = buckets(num_private);
        let module = buckets(num_private + num_extra);
        let public = buckets(num_public);
        // One thread for counted module data (the references it takes) or a small import, else a
        // power of two of them (one per 32,768 entries, at most the cores), each owning that share
        // of every map's buckets.
        let any_counted = [&private_src, &module_src, &public_src]
            .iter()
            .any(|ss| ss.iter().any(|s| s.counted));
        let tbits = if any_counted {
            0
        } else {
            threads.ilog2().min(
                ((num_private + num_extra) >> 15)
                    .checked_ilog2()
                    .unwrap_or(0),
            )
        };
        let (private_base, module_base, public_base) =
            (bases(&private_src), bases(&module_src), bases(&public_src));
        // Each map's entries by the owner of their bucket, from runs of its sources, each run
        // scattered by a thread of its own (one pass over the hashes, in place of each owner
        // scanning them all).
        let (private_lists, module_lists, public_lists) = if tbits == 0 {
            Default::default()
        } else {
            let n = 1usize << tbits;
            let (pr, mr, ur) = (
                runs(&private_base, n),
                runs(&module_base, n),
                runs(&public_base, n),
            );
            let (private, module, public) = (&private, &module, &public);
            let (private_src, module_src, public_src) = (&private_src, &module_src, &public_src);
            let (private_base, module_base, public_base) =
                (&private_base, &module_base, &public_base);
            let parts: Vec<_> = slean_base::concurrency::par_map(n, |r| {
                let (p, m, u) = (pr[r].clone(), mr[r].clone(), ur[r].clone());
                (
                    scatter(private, private_src, private_base, p, tbits),
                    scatter(module, module_src, module_base, m, tbits),
                    scatter(public, public_src, public_base, u, tbits),
                )
            });
            let mut lists: (Vec<_>, Vec<_>, Vec<_>) = Default::default();
            for (p, m, u) in parts {
                lists.0.push(p);
                lists.1.push(m);
                lists.2.push(u);
            }
            lists
        };
        // Each thread's room for its cells, in pages that are closed with the rest once the maps are right.
        let its = |t: usize| {
            let of = |lists: &[Vec<Vec<u32>>], base: &[usize]| match tbits {
                0 => base[base.len() - 1],
                _ => lists.iter().map(|run| run[t].len()).sum(),
            };
            of(&private_lists, &private_base)
                + of(&module_lists, &module_base)
                + of(&public_lists, &public_base)
        };
        let its: Vec<usize> = (0..1usize << tbits).map(its).collect();
        let mut pages = persistent.then(|| Pages::new(its.iter().sum::<usize>() * CELL));
        let cells = pages.as_mut().map(|pages| {
            let of = |&left: &usize| Cells {
                at: pages.take(left * CELL).addr(),
                left,
            };
            its.iter().map(of).collect::<Vec<_>>()
        });
        let build = |t: usize| {
            let (mut private_dups, mut module_dups, mut public_dups) = Default::default();
            let mut cells = cells.as_ref().map(|cells| cells[t]);
            let p = fill(
                &private,
                private.owned(t, tbits),
                &private_src,
                &private_base,
                (tbits > 0).then_some((private_lists.as_slice(), t)),
                &mut private_dups,
                cells.as_mut(),
            );
            let m = fill(
                &module,
                module.owned(t, tbits),
                &module_src,
                &module_base,
                (tbits > 0).then_some((module_lists.as_slice(), t)),
                &mut module_dups,
                cells.as_mut(),
            );
            let u = fill(
                &public,
                public.owned(t, tbits),
                &public_src,
                &public_base,
                (tbits > 0).then_some((public_lists.as_slice(), t)),
                &mut public_dups,
                cells.as_mut(),
            );
            (p, m, u, private_dups, module_dups, public_dups)
        };
        let parts = if tbits == 0 {
            vec![build(0)]
        } else {
            slean_base::concurrency::par_map(1usize << tbits, build)
        };
        let mut sizes = [0usize; 3];
        let (mut private_dups, mut module_dups, mut public_dups) =
            (Vec::new(), Vec::new(), Vec::new());
        for (p, m, u, pd, md, ud) in parts {
            sizes[0] += p;
            sizes[1] += m;
            sizes[2] += u;
            private_dups.extend(pd);
            module_dups.extend(md);
            public_dups.extend(ud);
        }
        let names = Constants::names(&private_of);
        // `Raw`: size, buckets.
        let raw = |b: &Table, n: usize| {
            let raw = || lean_alloc_ctor(0, 2, 0) as usize;
            let r = match persistent {
                true => slean_rt::alloc::persistent(raw),
                false => raw(),
            };
            let r = mark(r as Obj);
            lean_ctor_set(r, 0, lean_usize_to_nat(n));
            lean_ctor_set(r, 1, b.arr as Obj);
            r
        };
        let maps = ConstMaps {
            private: raw(&private, sizes[0]),
            const2mod: raw(&module, sizes[1]),
            public: raw(&public, sizes[2]),
            taken: taken(module_dups, &names, &private_hashes),
            twice: twice(&private_dups, &module, &names, &private_hashes),
        };
        if let Err((module_index, constant)) = resolve(&private, &private_src, private_dups, true) {
            // A leaked environment's maps are persistent: nothing releases them.
            if !persistent {
                lean_dec(maps.private);
                lean_dec(maps.const2mod);
                lean_dec(maps.public);
            }
            return Err(AlreadyImported {
                module_index,
                constant: constant as Obj,
            });
        }
        // No error from the public map: the private map, its superset, had none.
        let _ = resolve(&public, &public_src, public_dups, false);
        // spec 003 FR33: which constant a name has is what the kernel goes by.
        if let Some(pages) = pages {
            pages.close();
            slean_rt::alloc::close();
        }
        Ok(maps)
    }
}

/// `slean_import_const_maps (moduleData : @& Array ModuleData) (extraConstNames : @& Array
/// (Array Name)) (publicData : @& Array ModuleData) : Option (Std.HashMap Name ModuleIdx ×
/// Std.HashMap Name ConstantInfo × Std.HashMap Name ConstantInfo)`: the extern the
/// lean-patches/ `finalizeImport` calls first (Lean's own code runs when it returns `none`).
/// `extraConstNames[i]` is module `i`'s IR `extraConstNames`; `publicData` holds the exported
/// part of every exported module when the importer is a `module`, and is empty otherwise.
///
/// # Safety
/// Called by Lean with arguments of those types (borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn slean_import_const_maps(
    module_data: Obj,
    extra_const_names: Obj,
    public_data: Obj,
    leak_env: u8,
) -> Obj {
    // SAFETY: the function's contract.
    unsafe {
        // `Except.ok maps` is `Option.some maps` (constructor 1, one field); an error is `none`.
        let r =
            slean_import_const_maps_checked(module_data, extra_const_names, public_data, leak_env);
        if lean_ptr_tag(r) == 1 {
            r
        } else {
            lean_dec(r);
            lean_box(0)
        }
    }
}

/// `slean_import_const_maps_checked (moduleData extraConstNames publicData : @& Array …)
/// (leakEnv : UInt8) : Except (Nat × Name) (Std.HashMap Name ModuleIdx × Std.HashMap Name
/// ConstantInfo × Std.HashMap Name ConstantInfo)`: `slean_import_const_maps` for Rust callers
/// (slean-env's `finalizeImport`): the maps, or the constant two
/// modules define differently with the index of the module that imports it second, the
/// arguments of Lean's `throwAlreadyImported`.
///
/// # Safety
/// Called with arguments of those types (borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn slean_import_const_maps_checked(
    module_data: Obj,
    extra_const_names: Obj,
    public_data: Obj,
    leak_env: u8,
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
        match build_maps(&data, &extra, public, leak_env != 0) {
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
                note_twice(m.private as usize, m.twice);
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
