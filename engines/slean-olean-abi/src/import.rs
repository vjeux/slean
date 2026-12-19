//! `finalizeImport`'s constant maps in Rust (lean4 `src/Lean/Environment.lean`,
//! `finalizeImport`), built with the exact layout of Lean's `Std.HashMap` so that every fold and
//! lookup over them behaves as over the maps Lean builds:
//! - `Std.HashMap` is represented by its `Raw` (`size`, `buckets`): `DHashMap` and `HashMap` are
//!   structures with one relevant field;
//! - `emptyWithCapacity c` has `nextPowerOfTwo (c * 4 / 3)` buckets, and none of these maps grows
//!   past its capacity, so no resize happens;
//! - a key goes to bucket `scrambleHash (hash k) &&& (buckets.size - 1)`
//!   (`Std/Data/DHashMap/Internal/Index.lean`), and a new key is consed at the head of its
//!   bucket's `AssocList` (`nil` = `box 0`, `cons key value tail` = constructor 1);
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

use slean_rt::lean::*;

/// `Name.hash anonymous`.
const ANONYMOUS_HASH: u64 = 1723;

/// `Std.DHashMap.Internal.scrambleHash`.
fn scramble_hash(h: u64) -> u64 {
    let fold = h ^ (h >> 32);
    fold ^ (fold >> 16)
}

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
    seen: rustc_hash::FxHashSet<(usize, usize)>,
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
struct Buckets {
    /// The array, by its address so that the threads can share it.
    arr: usize,
    /// `log2` of its size (`nextPowerOfTwo (capacity * 4 / 3)`).
    bits: u32,
}

impl Buckets {
    /// Lean's bucket of a hash.
    fn bucket(&self, h: u64) -> usize {
        (scramble_hash(h) as usize) & ((1usize << self.bits) - 1)
    }

    /// The buckets thread `t` of `2^tbits` owns (none for a thread past the number of buckets).
    fn owned(&self, t: usize, tbits: u32) -> std::ops::Range<usize> {
        let tbits = tbits.min(self.bits);
        if t >= 1 << tbits {
            return 0..0;
        }
        let per = 1usize << (self.bits - tbits);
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
/// `Name.hash`es, and its place (its module's index, in the high half of an entry's position).
struct Source<'a> {
    names: usize,
    vals: Vals,
    counted: bool,
    hashes: &'a [u64],
    module: u64,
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

/// An entry whose key was already in the map when it came, for the private and public maps'
/// `subsumesInfo` rule ([`resolve`]): its position, the cell holding the key, and the entry.
struct Dup {
    pos: u64,
    cell: usize,
    key: usize,
    val: usize,
    counted: bool,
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
/// [`Buckets::owned`] shares the buckets): each owner's entry numbers, in import order.
fn scatter(
    b: &Buckets,
    sources: &[Source<'_>],
    base: &[usize],
    run: std::ops::Range<usize>,
    tbits: u32,
) -> Vec<Vec<u32>> {
    let shift = b.bits - tbits.min(b.bits);
    let owners = 1usize << tbits.min(b.bits);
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
            lists[b.bucket(h) >> shift].push((base[si] + i) as u32);
        }
    }
    lists
}

/// Conses entries of `sources` onto their buckets' lists, in import order, after setting
/// `owned`'s lists empty: every entry when `lists` is `None` (one thread owns every bucket), else
/// the entries of each run's list for this thread (`lists[run][t]`, [`scatter`]), whose buckets
/// are in `owned`. An entry whose key is there already goes to `dups` (to [`resolve`]), or is
/// skipped without them (`insertIfNew`). Returns how many keys it added.
///
/// # Safety
/// The sources are live, as the objects they reach; no other thread touches `owned`'s buckets.
unsafe fn fill(
    b: &Buckets,
    owned: std::ops::Range<usize>,
    sources: &[Source<'_>],
    base: &[usize],
    lists: Option<(&[Vec<Vec<u32>>], usize)>,
    mut dups: Option<&mut Vec<Dup>>,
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
            let bi = b.bucket(h);
            let (k, v) = s.entry(i);
            match b.cell(bi, k, h) {
                Some(cell) => {
                    if let Some(d) = dups.as_deref_mut() {
                        d.push(Dup {
                            pos: s.module << 32 | i as u64,
                            cell: cell as usize,
                            key: k as usize,
                            val: v as usize,
                            counted: s.counted,
                        });
                    }
                }
                None => {
                    let c = lean_alloc_ctor(1, 3, 0);
                    if persistent {
                        (*c).m_rc = 0;
                    }
                    if s.counted {
                        lean_inc(k);
                        lean_inc(v);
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
    memo: &mut rustc_hash::FxHashMap<u64, Vec<(usize, Option<u64>)>>,
    n: Obj,
    h: u64,
) -> Option<u64> {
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
                .map(|i| s.module << 32 | i as u64)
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
    b: &Buckets,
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
                let c = b.cell(b.bucket(h), n, h)?;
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
                return Err(((d.pos >> 32) as usize, d.key));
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

/// spec 044 FR28: the threads that build finalizeImport's maps, kept for the rest of the process
/// once [`keep_threads`] is called (a lake worker running modules as sessions: it imports many
/// times and never forks). Otherwise each import starts and ends threads of its own (up to 80:
/// hashing names, scattering and filling buckets), each paying a fresh allocator heap and its
/// sweep, and a stack whose unmapping interrupts every core the process runs on; a process that
/// forks keeps none (a fork server refuses to fork while another thread lives).
static KEPT: std::sync::OnceLock<rayon::ThreadPool> = std::sync::OnceLock::new();

/// Keeps the threads that build imports' maps for the rest of the process ([`KEPT`]), for a
/// process that never forks.
pub fn keep_threads() {
    KEPT.get_or_init(|| {
        rayon::ThreadPoolBuilder::new()
            .num_threads(import_threads())
            .thread_name(|i| format!("slean-import-{i}"))
            .build()
            .expect("the import threads")
    });
}

/// How many threads an import's maps are built on, at most.
fn import_threads() -> usize {
    std::thread::available_parallelism()
        .map_or(1, |n| n.get())
        .min(16)
}

/// `f(i)` for each `i` below `n`, each on a thread of its own: the kept ones ([`KEPT`]), else
/// threads started for this call.
fn on_threads<R: Send>(n: usize, f: impl Fn(usize) -> R + Sync) -> Vec<R> {
    if let Some(pool) = KEPT.get() {
        let mut out: Vec<Option<R>> = (0..n).map(|_| None).collect();
        pool.scope(|s| {
            for (i, o) in out.iter_mut().enumerate() {
                let f = &f;
                s.spawn(move |_| *o = Some(f(i)));
            }
        });
        return out
            .into_iter()
            .map(|o| o.expect("an import thread's part"))
            .collect();
    }
    std::thread::scope(|s| {
        let hs: Vec<_> = (0..n)
            .map(|i| {
                let f = &f;
                s.spawn(move || f(i))
            })
            .collect();
        hs.into_iter()
            .map(|h| h.join().expect("an import thread's part"))
            .collect()
    })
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
        let threads = import_threads();
        // The hashes of an array of names, stored in each name (reading it touches the name: page
        // faults on mapped regions), for each array in parallel: a module's constants (the
        // constants' count: `constNames` and `constants` agree), or its extra names.
        let all_hashes = |arrays: Vec<(usize, usize)>| -> Vec<Vec<u64>> {
            let chunk = arrays.len().div_ceil(threads).max(1);
            let chunks: Vec<&[(usize, usize)]> = arrays.chunks(chunk).collect();
            on_threads(chunks.len(), |c| {
                chunks[c]
                    .iter()
                    .map(|&(ns, n)| {
                        (0..n)
                            .map(|i| name_hash(lean_array_get_core(ns as Obj, i)))
                            .collect()
                    })
                    .collect::<Vec<Vec<u64>>>()
            })
            .into_iter()
            .flatten()
            .collect()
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
                module: mi as u64,
            })
            .collect();
        let mut module_src = Vec::with_capacity(2 * data.len());
        for (mi, (&d, hs)) in data.iter().zip(&private_hashes).enumerate() {
            module_src.push(Source {
                names: names(d as Obj) as usize,
                vals: Vals::Module(mi),
                counted: counted(d),
                hashes: hs,
                module: mi as u64,
            });
            if let (Some(&x), Some(xs)) = (extra.get(mi), extra_hashes.get(mi))
                && x != 0
            {
                module_src.push(Source {
                    names: x,
                    vals: Vals::Module(mi),
                    counted: counted(x),
                    hashes: xs,
                    module: mi as u64,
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
                    module: j as u64,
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
            let n = (capacity * 4 / 3).next_power_of_two();
            Buckets {
                arr: mark(lean_alloc_array(n, n)) as usize,
                bits: n.trailing_zeros(),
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
            let parts: Vec<_> = on_threads(n, |r| {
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
            let (mut private_dups, mut public_dups) = (Vec::new(), Vec::new());
            let p = fill(
                &private,
                private.owned(t, tbits),
                &private_src,
                &private_base,
                (tbits > 0).then_some((private_lists.as_slice(), t)),
                Some(&mut private_dups),
                persistent,
            );
            let m = fill(
                &module,
                module.owned(t, tbits),
                &module_src,
                &module_base,
                (tbits > 0).then_some((module_lists.as_slice(), t)),
                None,
                persistent,
            );
            let u = fill(
                &public,
                public.owned(t, tbits),
                &public_src,
                &public_base,
                (tbits > 0).then_some((public_lists.as_slice(), t)),
                Some(&mut public_dups),
                persistent,
            );
            (p, m, u, private_dups, public_dups)
        };
        let parts = if tbits == 0 {
            vec![build(0)]
        } else {
            on_threads(1usize << tbits, build)
        };
        let (mut sizes, mut private_dups, mut public_dups) = ([0usize; 3], Vec::new(), Vec::new());
        for (p, m, u, pd, ud) in parts {
            sizes[0] += p;
            sizes[1] += m;
            sizes[2] += u;
            private_dups.extend(pd);
            public_dups.extend(ud);
        }
        // `Raw`: size, buckets.
        let raw = |b: &Buckets, n: usize| {
            let r = mark(lean_alloc_ctor(0, 2, 0));
            lean_ctor_set(r, 0, lean_usize_to_nat(n));
            lean_ctor_set(r, 1, b.arr as Obj);
            r
        };
        let maps = ConstMaps {
            private: raw(&private, sizes[0]),
            const2mod: raw(&module, sizes[1]),
            public: raw(&public, sizes[2]),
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
