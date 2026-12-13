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

/// One `Std.HashMap` under construction: its entries in insertion order, found through an
/// open-addressed index, its buckets (Lean's) computed when it is made. Objects are kept as their
/// addresses, so that a map can be built on a thread of its own.
struct Map {
    /// The number of buckets of the Lean map (`nextPowerOfTwo (capacity * 4 / 3)`).
    buckets: usize,
    /// The index (a power of two, at most half full): per slot, the high half of an entry's hash
    /// and the entry + 1 in the low half, or 0; probed linearly from the slot of the hash.
    slots: Vec<u64>,
    keys: Vec<usize>,
    vals: Vec<usize>,
    hashes: Vec<u64>,
    /// Per entry: whether its key and value are counted objects, on which the Lean map takes a
    /// reference (false for persistent ones, whose headers are then never read: FR8).
    counted: Vec<bool>,
}

/// The high half of a hash, kept in an index slot.
const HIGH: u64 = !0xffff_ffff;

impl Map {
    fn with_capacity(capacity: usize) -> Map {
        Map {
            buckets: (capacity * 4 / 3).next_power_of_two(),
            slots: vec![0; (capacity * 2).next_power_of_two().max(2)],
            keys: Vec::with_capacity(capacity),
            vals: Vec::with_capacity(capacity),
            hashes: Vec::with_capacity(capacity),
            counted: Vec::with_capacity(capacity),
        }
    }

    /// Lean's bucket of a hash.
    fn bucket(&self, h: u64) -> usize {
        (scramble_hash(h) as usize) & (self.buckets - 1)
    }

    /// The first index slot of a hash (Fibonacci hashing: the top bits of a multiple).
    fn slot(&self, h: u64) -> usize {
        let bits = self.slots.len().trailing_zeros();
        (h.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (64 - bits)) as usize
    }

    /// The entry of key `k` (hash `h`), or the empty slot where it would go.
    ///
    /// # Safety
    /// `k` is a live `Name`, and the map's keys are live `Name`s.
    unsafe fn probe(&self, k: Obj, h: u64) -> Result<usize, usize> {
        let mask = self.slots.len() - 1;
        let mut s = self.slot(h);
        loop {
            let v = self.slots[s];
            if v == 0 {
                return Err(s);
            }
            let i = (v as u32 - 1) as usize;
            // SAFETY: keys are names.
            if v & HIGH == h & HIGH
                && self.hashes[i] == h
                && unsafe { name_eq(self.keys[i] as Obj, k) }
            {
                return Ok(i);
            }
            s = (s + 1) & mask;
        }
    }

    /// # Safety
    /// `k` is a live `Name`, and the map's keys are live `Name`s.
    unsafe fn get(&self, k: Obj) -> Option<Obj> {
        unsafe {
            self.probe(k, name_hash(k))
                .ok()
                .map(|i| self.vals[i] as Obj)
        }
    }

    /// `insertIfNew` of a key whose `Name.hash` is `h` (taken from the name, or from a database
    /// without reading it); returns the value already present, if any. `counted`: whether `k`
    /// and `v` are counted objects (see [`Map::counted`]).
    ///
    /// # Safety
    /// `k` is a live `Name` whose `Name.hash` is `h` and `v` a live object, both alive while the
    /// map holds them; `counted` says whether the map owns a reference to them.
    unsafe fn insert_if_new_hashed(
        &mut self,
        k: Obj,
        h: u64,
        v: Obj,
        counted: bool,
    ) -> Option<Obj> {
        // SAFETY: the function's contract.
        match unsafe { self.probe(k, h) } {
            Ok(i) => Some(self.vals[i] as Obj),
            Err(s) => {
                self.keys.push(k as usize);
                self.vals.push(v as usize);
                self.hashes.push(h);
                self.counted.push(counted);
                self.slots[s] = (h & HIGH) | self.keys.len() as u64;
                None
            }
        }
    }

    /// `insert` of a key already present (hash `h`): key and value replaced in place.
    ///
    /// # Safety
    /// `k` is a live `Name` whose `Name.hash` is `h`, already a key, and `v` a live object, both
    /// alive while the map holds them.
    unsafe fn replace(&mut self, k: Obj, h: u64, v: Obj, counted: bool) {
        let i = unsafe { self.probe(k, h) }.expect("replace of a present key");
        self.keys[i] = k as usize;
        self.vals[i] = v as usize;
        self.counted[i] = counted;
    }

    /// The map as a Lean object (`Raw`: size, buckets), with new references to keys and values.
    /// Entries are consed in insertion order onto their bucket's list, which gives each bucket
    /// its `AssocList` (newest first) in one sequential pass.
    ///
    /// # Safety
    /// The runtime's allocator is set up, and the map's keys and values are live; `persistent`: the
    /// new objects are made persistent (a leaked environment's).
    unsafe fn to_lean(&self, persistent: bool) -> Obj {
        unsafe {
            // Objects of a leaked environment are allocated persistent (reference count 0), as
            // `Runtime.markPersistent` would make them, so it does not walk them again.
            let mark = |o: Obj| {
                if persistent {
                    (*o).m_rc = 0;
                }
                o
            };
            let n = self.buckets;
            let arr = mark(lean_alloc_array(n, n));
            let lists = lean_array_cptr(arr);
            for b in 0..n {
                *lists.add(b) = lean_box(0);
            }
            for i in 0..self.keys.len() {
                let (k, v) = (self.keys[i] as Obj, self.vals[i] as Obj);
                let b = self.bucket(self.hashes[i]);
                let c = mark(lean_alloc_ctor(1, 3, 0));
                if self.counted[i] {
                    lean_inc(k);
                    lean_inc(v);
                }
                lean_ctor_set(c, 0, k);
                lean_ctor_set(c, 1, v);
                lean_ctor_set(c, 2, *lists.add(b));
                *lists.add(b) = c;
            }
            let raw = mark(lean_alloc_ctor(0, 2, 0));
            lean_ctor_set(raw, 0, lean_usize_to_nat(self.keys.len()));
            lean_ctor_set(raw, 1, arr);
            raw
        }
    }

    /// Every entry in `fold` order (buckets in order, each list from its head: newest first).
    pub fn fold_order(&self) -> Vec<(Obj, Obj)> {
        let mut start = vec![0usize; self.buckets + 1];
        for &h in &self.hashes {
            start[self.bucket(h) + 1] += 1;
        }
        for b in 0..self.buckets {
            start[b + 1] += start[b];
        }
        let mut out = vec![(std::ptr::null_mut(), std::ptr::null_mut()); self.keys.len()];
        for i in (0..self.keys.len()).rev() {
            let b = self.bucket(self.hashes[i]);
            out[start[b]] = (self.keys[i] as Obj, self.vals[i] as Obj);
            start[b] += 1;
        }
        out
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
/// `c1` and `c2` are live `ConstantInfo`s (borrowed), and `map` holds live entries.
unsafe fn subsumes(map: &Map, eqv: &mut Eqv, c1: Obj, c2: Obj) -> bool {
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
            (0, 0) => axiom_unsafe(c1) == axiom_unsafe(c2) && is_prop_cheap(map, cinfo_type(c1)),
            _ => false,
        }
    }
}

/// `subsumesInfo.isPropCheap`: `∀ ..., p args` with `p`'s type `∀ (one binder per arg), Prop`.
///
/// # Safety
/// `ty` is a live `Expr` (borrowed), and `map` holds live entries.
unsafe fn is_prop_cheap(map: &Map, ty: Obj) -> bool {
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
        let Some(decl) = map.get(lean_ctor_get(f, 0)) else {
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

/// The maps, before they become Lean objects.
pub struct Maps {
    const2mod: Map,
    private: Map,
    public: Map,
}

impl Maps {
    /// `env.constants.toList` order: the private map folded by consing.
    pub fn constants_to_list(&self) -> Vec<(Obj, Obj)> {
        let mut v = self.private.fold_order();
        v.reverse();
        v
    }

    /// The Lean objects.
    ///
    /// # Safety
    /// Lean's runtime is initialized; the keys and values are live.
    pub unsafe fn to_lean(&self, persistent: bool) -> ConstMaps {
        unsafe {
            ConstMaps {
                const2mod: self.const2mod.to_lean(persistent),
                private: self.private.to_lean(persistent),
                public: self.public.to_lean(persistent),
            }
        }
    }
}

/// Build the maps from the modules' data in import order: `module_data[i]` is module `i`'s
/// `ModuleData` (its `mainModule?`), `extra_const_names[i]` its IR data's `extraConstNames`
/// (`Array Name`, or null), and `public_data[i]`, for an importing `module`, the exported part of
/// an exported module (null otherwise).
///
/// # Safety
/// The objects are what the parameters say, and stay alive while the maps are used.
pub unsafe fn build_maps(
    module_data: &[Obj],
    extra_const_names: &[Obj],
    public_data: Option<&[Obj]>,
) -> Result<Maps, AlreadyImported> {
    // SAFETY: the function's contract; the objects are only read (names, hashes, constants), from
    // the worker threads too, and no reference count is touched until `to_lean`.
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
        // The hashes of a module's constants: recorded with a database's data, else stored in
        // each name (reading it touches the name: page faults on mapped regions), in parallel.
        let hashes_of = |d: usize| -> Vec<u64> {
            let (ns, cs) = (names(d as Obj), consts(d as Obj));
            let n = lean_array_size(cs).min(lean_array_size(ns));
            match slean_olean::recorded::root_hashes(d).filter(|h| h.len() == lean_array_size(ns)) {
                Some(hs) => hs[..n].to_vec(),
                None => (0..n)
                    .map(|i| name_hash(lean_array_get_core(ns, i)))
                    .collect(),
            }
        };
        let threads = std::thread::available_parallelism()
            .map_or(1, |n| n.get())
            .min(16);
        let all_hashes = |ds: &[usize]| -> Vec<Vec<u64>> {
            let chunk = ds.len().div_ceil(threads).max(1);
            std::thread::scope(|s| {
                let parts: Vec<_> = ds
                    .chunks(chunk)
                    .map(|c| {
                        s.spawn(move || {
                            c.iter()
                                .map(|&d| if d == 0 { Vec::new() } else { hashes_of(d) })
                                .collect::<Vec<_>>()
                        })
                    })
                    .collect();
                parts
                    .into_iter()
                    .flat_map(|p| p.join().expect("hashing names"))
                    .collect()
            })
        };
        let private_hashes = all_hashes(&data);
        let public_hashes = public_addrs.as_deref().map(all_hashes);
        // The three maps, each in import order on a thread of its own.
        let (private, const2mod, public) = std::thread::scope(|s| {
            let private = s.spawn(|| -> Result<Map, (usize, usize)> {
                let mut private = Map::with_capacity(num_private);
                let mut eqv = Eqv {
                    seen: Default::default(),
                };
                for (mi, &d) in data.iter().enumerate() {
                    let (ns, cs) = (names(d as Obj), consts(d as Obj));
                    let counted = !lean_is_persistent(d as Obj);
                    for (i, &h) in private_hashes[mi].iter().enumerate() {
                        let (cname, cinfo) =
                            (lean_array_get_core(ns, i), lean_array_get_core(cs, i));
                        if let Some(prev) = private.insert_if_new_hashed(cname, h, cinfo, counted) {
                            if subsumes(&private, &mut eqv, cinfo, prev) {
                                private.replace(cname, h, cinfo, counted);
                            } else if !subsumes(&private, &mut eqv, prev, cinfo) {
                                return Err((mi, cname as usize));
                            }
                        }
                    }
                }
                Ok(private)
            });
            let const2mod = s.spawn(|| {
                let mut const2mod = Map::with_capacity(num_private + num_extra);
                for (mi, &d) in data.iter().enumerate() {
                    let ns = names(d as Obj);
                    let counted = !lean_is_persistent(d as Obj);
                    for (i, &h) in private_hashes[mi].iter().enumerate() {
                        const2mod.insert_if_new_hashed(
                            lean_array_get_core(ns, i),
                            h,
                            lean_box(mi),
                            counted,
                        );
                    }
                    if let Some(&x) = extra.get(mi)
                        && x != 0
                    {
                        let extra = x as Obj;
                        let counted = !lean_is_persistent(extra);
                        for i in 0..lean_array_size(extra) {
                            let k = lean_array_get_core(extra, i);
                            const2mod.insert_if_new_hashed(k, name_hash(k), lean_box(mi), counted);
                        }
                    }
                }
                const2mod
            });
            let public = s.spawn(|| {
                let mut public = Map::with_capacity(num_public);
                let mut eqv = Eqv {
                    seen: Default::default(),
                };
                if let (Some(ps), Some(phs)) = (public_addrs.as_ref(), public_hashes.as_ref()) {
                    for (&d, hs) in ps.iter().zip(phs).filter(|(d, _)| **d != 0) {
                        let (ns, cs) = (names(d as Obj), consts(d as Obj));
                        let counted = !lean_is_persistent(d as Obj);
                        for (i, &h) in hs.iter().enumerate() {
                            let (cname, cinfo) =
                                (lean_array_get_core(ns, i), lean_array_get_core(cs, i));
                            if let Some(prev) =
                                public.insert_if_new_hashed(cname, h, cinfo, counted)
                                && subsumes(&public, &mut eqv, cinfo, prev)
                            {
                                public.replace(cname, h, cinfo, counted);
                            }
                        }
                    }
                }
                public
            });
            (
                private.join().expect("the private map"),
                const2mod.join().expect("the module map"),
                public.join().expect("the public map"),
            )
        });
        let private = private.map_err(|(module_index, constant)| AlreadyImported {
            module_index,
            constant: constant as Obj,
        })?;
        Ok(Maps {
            const2mod,
            private,
            public,
        })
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
/// (slean-env's `finalizeImport`), whatever `SLEAN_RUST` says: the maps, or the constant two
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
        match build_maps(&data, &extra, public) {
            Err(e) => {
                lean_inc(e.constant);
                let pair = lean_alloc_ctor(0, 2, 0);
                lean_ctor_set(pair, 0, lean_usize_to_nat(e.module_index));
                lean_ctor_set(pair, 1, e.constant);
                let error = lean_alloc_ctor(0, 1, 0);
                lean_ctor_set(error, 0, pair);
                error
            }
            Ok(maps) => {
                let m = maps.to_lean(leak_env != 0);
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
