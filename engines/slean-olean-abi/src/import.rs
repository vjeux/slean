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

use slean_base::buckets::Buckets;
use slean_base::sync::{Arc, OnceLock, RwLock};
use slean_rt::lean::*;

/// `Name.hash anonymous`.
const ANONYMOUS_HASH: u64 = 1723;

type Obj = *mut lean_object;

/// `Name.hash` (stored in the name object).
///
/// # Safety
/// `n` is a `Name`.
pub unsafe fn name_hash(n: Obj) -> u64 {
    if lean_is_scalar(n) {
        return ANONYMOUS_HASH;
    }
    // SAFETY: `Name.str`/`Name.num` have two object fields, then the hash.
    unsafe { (lean_ctor_scalar_cptr(n) as *const u64).read_unaligned() }
}

unsafe fn string_bytes<'a>(s: Obj) -> &'a [u8] {
    // SAFETY: `s` is a string; its size counts the terminating NUL.
    unsafe { std::slice::from_raw_parts(lean_string_cstr(s), lean_string_size(s) - 1) }
}

/// `Name.beq` (`lean_name_eq`): pointers, then hashes, then components.
///
/// # Safety
/// `a` and `b` are `Name`s.
pub unsafe fn name_eq(mut a: Obj, mut b: Obj) -> bool {
    unsafe {
        if a == b {
            return true;
        }
        if name_hash(a) != name_hash(b) {
            return false;
        }
        loop {
            if a == b {
                return true;
            }
            if lean_is_scalar(a) || lean_is_scalar(b) {
                return false;
            }
            if lean_ptr_tag(a) != lean_ptr_tag(b) {
                return false;
            }
            let (x, y) = (lean_ctor_get(a, 1), lean_ctor_get(b, 1));
            let same = if lean_ptr_tag(a) == 1 {
                string_bytes(x) == string_bytes(y)
            } else {
                lean_nat_eq(x, y)
            };
            if !same {
                return false;
            }
            a = lean_ctor_get(a, 0);
            b = lean_ctor_get(b, 0);
        }
    }
}

/// Deep structural equality of two object graphs (same kinds, tags, scalar bytes, children):
/// `==` on plain data such as levels, literals and metadata maps.
///
/// # Safety
/// `a` and `b` are scalars or live objects of plain data (constructors, arrays, strings, big
/// numbers), borrowed.
unsafe fn obj_eq(a: Obj, b: Obj) -> bool {
    unsafe {
        if a == b {
            return true;
        }
        if lean_is_scalar(a) || lean_is_scalar(b) {
            return false;
        }
        let (ta, tb) = (lean_ptr_tag(a), lean_ptr_tag(b));
        if ta != tb {
            return false;
        }
        match ta {
            0..=243 => {
                let n = lean_ctor_num_objs(a);
                if n != lean_ctor_num_objs(b) || lean_ptr_other(a) != lean_ptr_other(b) {
                    return false;
                }
                let (sa, sb) = (object_byte_size(a), object_byte_size(b));
                if sa != sb {
                    return false;
                }
                let off = 8 + 8 * n as usize;
                let ba = std::slice::from_raw_parts(a as *const u8, sa);
                let bb = std::slice::from_raw_parts(b as *const u8, sb);
                if ba[off..] != bb[off..] {
                    return false;
                }
                (0..n).all(|i| obj_eq(lean_ctor_get(a, i), lean_ctor_get(b, i)))
            }
            246 => {
                let n = lean_array_size(a);
                n == lean_array_size(b)
                    && (0..n).all(|i| obj_eq(lean_array_get_core(a, i), lean_array_get_core(b, i)))
            }
            249 => string_bytes(a) == string_bytes(b),
            250 => lean_nat_eq(a, b),
            _ => false,
        }
    }
}

/// The byte size of a constructor object: its header's `m_cs_sz` (set for compacted objects
/// and by `lean_alloc_ctor_memory`).
unsafe fn object_byte_size(o: Obj) -> usize {
    // SAFETY: every object starts with the 8-byte header; `m_cs_sz` is at offset 4.
    unsafe { ((o as *const u8).add(4) as *const u16).read_unaligned() as usize }
}

/// `Expr.eqv` (`expr_eq_fn<false>`): structural equality ignoring binder names and binder infos.
struct Eqv {
    seen: slean_base::hash::table::FxHashSet<(usize, usize)>,
}

impl Eqv {
    /// # Safety
    /// `a` and `b` are live `Expr`s (borrowed), alive while `self` caches their addresses.
    unsafe fn eq(&mut self, a: Obj, b: Obj) -> bool {
        unsafe {
            if a == b {
                return true;
            }
            let (ta, tb) = (lean_ptr_tag(a), lean_ptr_tag(b));
            if ta != tb {
                return false;
            }
            // The low 32 bits of `Expr.data` are the hash, which ignores binder names and infos.
            let num_objs = lean_ctor_num_objs(a);
            let data = |e: Obj| (lean_ctor_scalar_cptr(e) as *const u64).read_unaligned();
            if (data(a) as u32) != (data(b) as u32) {
                return false;
            }
            if !self.seen.insert((a as usize, b as usize)) {
                return true;
            }
            let f = |e: Obj, i: u32| lean_ctor_get(e, i);
            let r = match ta {
                // bvar, fvar, mvar, sort, lit
                0 | 1 | 2 | 3 | 9 => obj_eq(f(a, 0), f(b, 0)),
                // const: name, levels
                4 => name_eq(f(a, 0), f(b, 0)) && obj_eq(f(a, 1), f(b, 1)),
                5 => self.eq(f(a, 0), f(b, 0)) && self.eq(f(a, 1), f(b, 1)),
                // lam, forallE: binder type, body (names and infos ignored)
                6 | 7 => self.eq(f(a, 1), f(b, 1)) && self.eq(f(a, 2), f(b, 2)),
                // letE: type, value, body, nondep
                8 => {
                    let nondep = |e: Obj| *lean_ctor_scalar_cptr(e).add(8);
                    self.eq(f(a, 1), f(b, 1))
                        && self.eq(f(a, 2), f(b, 2))
                        && self.eq(f(a, 3), f(b, 3))
                        && nondep(a) == nondep(b)
                }
                10 => obj_eq(f(a, 0), f(b, 0)) && self.eq(f(a, 1), f(b, 1)),
                11 => {
                    name_eq(f(a, 0), f(b, 0))
                        && lean_nat_eq(f(a, 1), f(b, 1))
                        && self.eq(f(a, 2), f(b, 2))
                }
                _ => false,
            };
            let _ = num_objs;
            if !r {
                self.seen.remove(&(a as usize, b as usize));
            }
            r
        }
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
    /// `b` is set and its keys are live `Name`s; `k` is a live `Name`.
    unsafe fn cell(&self, b: usize, k: Obj, h: u64) -> Option<Obj> {
        // SAFETY: the function's contract.
        unsafe {
            let mut l = *lean_array_cptr(self.arr as Obj).add(b);
            while !lean_is_scalar(l) {
                let k2 = lean_ctor_get(l, 0);
                if k2 == k || (name_hash(k2) == h && name_eq(k2, k)) {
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
    /// The name's components, the root first. (A copy: the modules' objects go with their regions.)
    pub name: Vec<Component>,
}

pub use slean_olean::summary::Component;

/// The components of the name `n`, the root first.
///
/// # Safety
/// `n` is a live `Name`.
pub unsafe fn components(mut n: Obj) -> Vec<Component> {
    let mut all = Vec::new();
    while !lean_is_scalar(n) {
        // SAFETY: `Name.str` (tag 1) and `Name.num` have the prefix, then the component.
        unsafe {
            let last = lean_ctor_get(n, 1);
            all.push(match lean_ptr_tag(n) {
                1 => Component::Str(String::from_utf8_lossy(string_bytes(last)).into_owned()),
                _ => {
                    let number: &lean_obj::Nat = lean_obj::ffi::borrow(&last);
                    match (number.to_u64(), number.limbs()) {
                        (None, Some(limbs)) => Component::BigNum(limbs.to_vec()),
                        (small, _) => Component::Num(small.unwrap_or_default()),
                    }
                }
            });
            n = lean_ctor_get(n, 0);
        }
    }
    all.reverse();
    all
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

/// The names of `dups`, entries of `const2ModIdx` whose key an earlier module had, that are taken
/// ([`Taken`]). A constant two modules define alike is not: a theorem or an axiom ([`subsumes`]),
/// which has no code.
///
/// # Safety
/// The map's cells and the modules' constants (`names` and their `hashes`) are live.
unsafe fn taken(mut dups: Vec<Dup>, names: &[usize], hashes: &[Vec<u64>]) -> Vec<Taken> {
    dups.sort_unstable_by_key(|d| d.pos);
    dups.iter()
        .filter_map(|d| {
            // SAFETY: the function's contract.
            unsafe {
                let by = lean_unbox(lean_ctor_get(d.cell as Obj, 1));
                let key = d.key as Obj;
                let constant_there = || {
                    let h = name_hash(key);
                    hashes[by].iter().enumerate().any(|(i, &g)| {
                        g == h && name_eq(lean_array_get_core(names[by] as Obj, i), key)
                    })
                };
                let number = |i: usize| u32::try_from(i).expect("below 2^32");
                (d.ir || !constant_there()).then(|| Taken {
                    module: number(d.pos.0),
                    by: number(by),
                    name: components(key),
                })
            }
        })
        .collect()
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

/// Conses entries of `sources` onto their buckets' lists, in import order, after setting
/// `owned`'s lists empty: every entry when `lists` is `None` (one thread owns every bucket), else
/// the entries of each run's list for this thread (`lists[run][t]`, [`scatter`]), whose buckets
/// are in `owned`. An entry whose key is there already goes to `dups` (to [`resolve`], or to
/// [`taken`]). Returns how many keys it added.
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
    persistent: bool,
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
                    let c = lean_alloc_ctor(1, 3, 0);
                    if persistent {
                        (*c).m_rc = 0;
                    }
                    if s.counted {
                        lean_inc(k);
                        lean_inc(v);
                        // A marking stops at a persistent cell: what it holds is marked here.
                        if persistent {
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
/// The sources are live; `n` is a live `Name`.
unsafe fn first_pos(
    sources: &[Source<'_>],
    memo: &mut slean_base::hash::table::FxHashMap<u64, Vec<(usize, Option<Pos>)>>,
    n: Obj,
    h: u64,
) -> Option<Pos> {
    // SAFETY: the function's contract.
    unsafe {
        if let Some(seen) = memo.get(&h) {
            for &(k, p) in seen {
                if name_eq(k as Obj, n) {
                    return p;
                }
            }
        }
        let p = sources.iter().find_map(|s| {
            (0..s.hashes.len())
                .find(|&i| s.hashes[i] == h && name_eq(s.entry(i).0, n))
                .map(|i| (s.module, i))
        });
        memo.entry(h).or_default().push((n as usize, p));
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
            let mut get = |n: Obj| -> Option<Obj> {
                let h = name_hash(n);
                let c = b.cell(b.buckets.index(h), n, h)?;
                (first_pos(sources, &mut memo, n, h)? < d.pos).then(|| lean_ctor_get(c, 1))
            };
            if subsumes(&mut get, &mut eqv, d.val as Obj, prev) {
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
            } else if errors && !subsumes(&mut get, &mut eqv, prev, d.val as Obj) {
                return Err((d.pos.0, d.key));
            }
        }
        Ok(())
    }
}

/// `ConstantInfo` accessors (constructors: axiomInfo 0, defnInfo 1, thmInfo 2, opaqueInfo 3,
/// quotInfo 4, inductInfo 5, ctorInfo 6, recInfo 7; each holds its `…Val` whose first field is
/// the `ConstantVal` {name, levelParams, type}).
///
/// # Safety
/// `ci` is a live `ConstantInfo`.
unsafe fn cinfo_val(ci: Obj) -> Obj {
    unsafe { lean_ctor_get(ci, 0) }
}

/// # Safety
/// `ci` is a live `ConstantInfo`.
unsafe fn cinfo_cval(ci: Obj) -> Obj {
    unsafe { lean_ctor_get(cinfo_val(ci), 0) }
}

/// # Safety
/// `ci` is a live `ConstantInfo`.
unsafe fn cinfo_type(ci: Obj) -> Obj {
    unsafe { lean_ctor_get(cinfo_cval(ci), 2) }
}

/// `subsumesInfo` (lean4 `src/Lean/Environment.lean`).
///
/// # Safety
/// `c1` and `c2` are live `ConstantInfo`s (borrowed), and `get` answers live entries (`constMap[n]?`).
unsafe fn subsumes(
    get: &mut dyn FnMut(Obj) -> Option<Obj>,
    eqv: &mut Eqv,
    c1: Obj,
    c2: Obj,
) -> bool {
    unsafe {
        let (v1, v2) = (cinfo_cval(c1), cinfo_cval(c2));
        if !name_eq(lean_ctor_get(v1, 0), lean_ctor_get(v2, 0))
            || !eqv.eq(lean_ctor_get(v1, 2), lean_ctor_get(v2, 2))
            || !obj_eq(lean_ctor_get(v1, 1), lean_ctor_get(v2, 1))
        {
            return false;
        }
        let (k1, k2) = (lean_ptr_tag(c1), lean_ptr_tag(c2));
        // `TheoremVal` {cval, value, all}; `AxiomVal` {cval} + isUnsafe.
        let axiom_unsafe = |c: Obj| *lean_ctor_scalar_cptr(cinfo_val(c)) != 0;
        match (k1, k2) {
            (2, 2) => obj_eq(
                lean_ctor_get(cinfo_val(c1), 2),
                lean_ctor_get(cinfo_val(c2), 2),
            ),
            (2, 0) => {
                // `all = [c2.name]`
                let all = lean_ctor_get(cinfo_val(c1), 2);
                !lean_is_scalar(all)
                    && lean_is_scalar(lean_ctor_get(all, 1))
                    && name_eq(lean_ctor_get(all, 0), lean_ctor_get(v2, 0))
                    && !axiom_unsafe(c2)
            }
            (0, 0) => axiom_unsafe(c1) == axiom_unsafe(c2) && is_prop_cheap(get, cinfo_type(c1)),
            _ => false,
        }
    }
}

/// `subsumesInfo.isPropCheap`: `∀ ..., p args` with `p`'s type `∀ (one binder per arg), Prop`.
///
/// # Safety
/// `ty` is a live `Expr` (borrowed), and `get` answers live entries (`constMap[n]?`).
unsafe fn is_prop_cheap(get: &mut dyn FnMut(Obj) -> Option<Obj>, ty: Obj) -> bool {
    unsafe {
        let mut ty = ty;
        while lean_ptr_tag(ty) == 7 {
            ty = lean_ctor_get(ty, 2);
        }
        let mut nargs = 0;
        let mut f = ty;
        while lean_ptr_tag(f) == 5 {
            f = lean_ctor_get(f, 0);
            nargs += 1;
        }
        if lean_ptr_tag(f) != 4 {
            return false;
        }
        let Some(decl) = get(lean_ctor_get(f, 0)) else {
            return false;
        };
        let mut p = cinfo_type(decl);
        for _ in 0..nargs {
            if lean_ptr_tag(p) != 7 {
                return false;
            }
            p = lean_ctor_get(p, 2);
        }
        // `Sort 0`: a `sort` whose level is `zero`, which is a boxed scalar (`Level.zero` has no
        // fields) or, when built with its data, constructor 0.
        if lean_ptr_tag(p) != 3 {
            return false;
        }
        let l = lean_ctor_get(p, 0);
        if lean_is_scalar(l) {
            lean_unbox(l) == 0
        } else {
            lean_ptr_tag(l) == 0
        }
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
/// The objects are what the parameters say, and stay alive while the maps are used; Lean's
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
        let names = |d: Obj| lean_ctor_get(d, 1);
        let consts = |d: Obj| lean_ctor_get(d, 2);
        // Objects travel to the worker threads as their addresses.
        let addrs = |v: &[Obj]| -> Vec<usize> { v.iter().map(|&o| o as usize).collect() };
        let data = addrs(module_data);
        let extra = addrs(extra_const_names);
        let public_addrs = public_data.map(addrs);
        let num_private: usize = data
            .iter()
            .map(|&d| lean_array_size(consts(d as Obj)))
            .sum();
        let num_extra: usize = extra
            .iter()
            .filter(|&&p| p != 0)
            .map(|&a| lean_array_size(a as Obj))
            .sum();
        let num_public: usize = public_addrs.as_ref().map_or(0, |ps| {
            ps.iter()
                .filter(|&&p| p != 0)
                .map(|&d| lean_array_size(consts(d as Obj)))
                .sum()
        });
        // spec 010 FR58: the process's thread budget (the work's own size bounds the split below).
        let threads = slean_base::concurrency::budget();
        // The hashes of an array of names, stored in each name (reading it touches the name: page
        // faults on mapped regions), for each array in parallel: a module's constants (the
        // constants' count: `constNames` and `constants` agree), or its extra names.
        // One item each (spec 010 FR58: the work says how much it has, the budget how many threads
        // take it; parts cut by the budget's threads had every lent helper start for an import of
        // a few hundred names).
        let all_hashes = |arrays: Vec<(usize, usize)>| -> Vec<Vec<u64>> {
            slean_base::concurrency::par_map(arrays.len(), |a| {
                let (ns, n) = arrays[a];
                (0..n)
                    .map(|i| name_hash(lean_array_get_core(ns as Obj, i)))
                    .collect()
            })
        };
        let module_names = |ds: &[usize]| -> Vec<(usize, usize)> {
            ds.iter()
                .map(|&d| {
                    if d == 0 {
                        return (0, 0);
                    }
                    let (ns, cs) = (names(d as Obj), consts(d as Obj));
                    (ns as usize, lean_array_size(cs).min(lean_array_size(ns)))
                })
                .collect()
        };
        let private_hashes = all_hashes(module_names(&data));
        let extra_hashes = all_hashes(
            extra
                .iter()
                .map(|&x| {
                    if x == 0 {
                        (0, 0)
                    } else {
                        (x, lean_array_size(x as Obj))
                    }
                })
                .collect(),
        );
        let public_hashes = public_addrs
            .as_deref()
            .map(|ps| all_hashes(module_names(ps)));
        let counted = |o: usize| o != 0 && !lean_is_persistent(o as Obj);
        // The maps' sources in import order: the private map's constants, the module map's names
        // (each module's constants, then its IR's extra names), the public map's constants.
        let private_src: Vec<Source<'_>> = data
            .iter()
            .zip(&private_hashes)
            .enumerate()
            .map(|(mi, (&d, hs))| Source {
                names: names(d as Obj) as usize,
                vals: Vals::Array(consts(d as Obj) as usize),
                counted: counted(d),
                hashes: hs,
                module: mi,
                ir: false,
            })
            .collect();
        let mut module_src = Vec::with_capacity(2 * data.len());
        for (mi, (&d, hs)) in data.iter().zip(&private_hashes).enumerate() {
            module_src.push(Source {
                names: names(d as Obj) as usize,
                vals: Vals::Module(mi),
                counted: counted(d),
                hashes: hs,
                module: mi,
                ir: false,
            });
            if let (Some(&x), Some(xs)) = (extra.get(mi), extra_hashes.get(mi))
                && x != 0
            {
                module_src.push(Source {
                    names: x,
                    vals: Vals::Module(mi),
                    counted: counted(x),
                    hashes: xs,
                    module: mi,
                    ir: true,
                });
            }
        }
        let public_src: Vec<Source<'_>> = match (&public_addrs, &public_hashes) {
            (Some(ps), Some(phs)) => ps
                .iter()
                .zip(phs)
                .enumerate()
                .filter(|(_, (d, _))| **d != 0)
                .map(|(j, (&d, hs))| Source {
                    names: names(d as Obj) as usize,
                    vals: Vals::Array(consts(d as Obj) as usize),
                    counted: counted(d),
                    hashes: hs,
                    module: j,
                    ir: false,
                })
                .collect(),
            _ => Vec::new(),
        };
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
        let buckets = |capacity: usize| {
            let buckets = Buckets::for_capacity(capacity).expect("the constants fit in memory");
            let n = buckets.count();
            Table {
                arr: mark(lean_alloc_array(n, n)) as usize,
                buckets,
            }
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
        let build = |t: usize| {
            let (mut private_dups, mut module_dups, mut public_dups) = Default::default();
            let p = fill(
                &private,
                private.owned(t, tbits),
                &private_src,
                &private_base,
                (tbits > 0).then_some((private_lists.as_slice(), t)),
                &mut private_dups,
                persistent,
            );
            let m = fill(
                &module,
                module.owned(t, tbits),
                &module_src,
                &module_base,
                (tbits > 0).then_some((module_lists.as_slice(), t)),
                &mut module_dups,
                persistent,
            );
            let u = fill(
                &public,
                public.owned(t, tbits),
                &public_src,
                &public_base,
                (tbits > 0).then_some((public_lists.as_slice(), t)),
                &mut public_dups,
                persistent,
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
        let constants: Vec<usize> = data.iter().map(|&d| names(d as Obj) as usize).collect();
        // `Raw`: size, buckets.
        let raw = |b: &Table, n: usize| {
            let r = mark(lean_alloc_ctor(0, 2, 0));
            lean_ctor_set(r, 0, lean_usize_to_nat(n));
            lean_ctor_set(r, 1, b.arr as Obj);
            r
        };
        let maps = ConstMaps {
            private: raw(&private, sizes[0]),
            const2mod: raw(&module, sizes[1]),
            public: raw(&public, sizes[2]),
            taken: taken(module_dups, &constants, &private_hashes),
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
