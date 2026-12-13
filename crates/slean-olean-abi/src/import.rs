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

/// One `Std.HashMap` under construction, as chained flat arrays: each bucket's entries from
/// its head (the newest, as in its `AssocList`) through `next`.
struct Map {
    /// Per bucket: its newest entry + 1, or 0.
    heads: Vec<u32>,
    keys: Vec<Obj>,
    vals: Vec<Obj>,
    hashes: Vec<u64>,
    /// Per entry: the next (older) entry of its bucket + 1, or 0.
    next: Vec<u32>,
    /// Per entry: whether its key and value are counted objects, on which the Lean map takes a
    /// reference (false for persistent ones, whose headers are then never read: FR8).
    counted: Vec<bool>,
}

impl Map {
    fn with_capacity(capacity: usize) -> Map {
        let n = (capacity * 4 / 3).next_power_of_two();
        Map {
            heads: vec![0; n],
            keys: Vec::with_capacity(capacity),
            vals: Vec::with_capacity(capacity),
            hashes: Vec::with_capacity(capacity),
            next: Vec::with_capacity(capacity),
            counted: Vec::with_capacity(capacity),
        }
    }

    fn bucket(&self, h: u64) -> usize {
        (scramble_hash(h) as usize) & (self.heads.len() - 1)
    }

    /// The entry of key `k` (hash `h`).
    unsafe fn find(&self, k: Obj, h: u64) -> Option<usize> {
        let mut e = self.heads[self.bucket(h)];
        while e != 0 {
            let i = (e - 1) as usize;
            // SAFETY: keys are names.
            if self.hashes[i] == h && unsafe { name_eq(self.keys[i], k) } {
                return Some(i);
            }
            e = self.next[i];
        }
        None
    }

    /// # Safety
    /// `k` is a live `Name`, and the map's keys are live `Name`s.
    unsafe fn get(&self, k: Obj) -> Option<Obj> {
        unsafe { self.find(k, name_hash(k)).map(|i| self.vals[i]) }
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
        unsafe {
            if let Some(i) = self.find(k, h) {
                return Some(self.vals[i]);
            }
            let b = self.bucket(h);
            self.keys.push(k);
            self.vals.push(v);
            self.hashes.push(h);
            self.next.push(self.heads[b]);
            self.counted.push(counted);
            self.heads[b] = self.keys.len() as u32;
            None
        }
    }

    /// `insert` of a key already present (hash `h`): key and value replaced in place.
    ///
    /// # Safety
    /// `k` is a live `Name` whose `Name.hash` is `h`, already a key, and `v` a live object, both
    /// alive while the map holds them.
    unsafe fn replace(&mut self, k: Obj, h: u64, v: Obj, counted: bool) {
        unsafe {
            let i = self.find(k, h).expect("replace of a present key");
            self.keys[i] = k;
            self.vals[i] = v;
            self.counted[i] = counted;
        }
    }

    /// The entries of bucket `b`, from its head.
    fn chain(&self, b: usize, out: &mut Vec<usize>) {
        out.clear();
        let mut e = self.heads[b];
        while e != 0 {
            out.push((e - 1) as usize);
            e = self.next[(e - 1) as usize];
        }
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
            let n = self.heads.len();
            let arr = mark(lean_alloc_array(n, n));
            let lists = lean_array_cptr(arr);
            for b in 0..n {
                *lists.add(b) = lean_box(0);
            }
            for i in 0..self.keys.len() {
                let (k, v) = (self.keys[i], self.vals[i]);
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

    /// Every entry in `fold` order (buckets in order, each list from its head).
    pub fn fold_order(&self) -> Vec<(Obj, Obj)> {
        let mut out = Vec::with_capacity(self.keys.len());
        let mut chain = Vec::new();
        for b in 0..self.heads.len() {
            self.chain(b, &mut chain);
            out.extend(chain.iter().map(|&i| (self.keys[i], self.vals[i])));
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
    unsafe {
        // `ModuleData`: imports, constNames, constants, extraConstNames, entries; isModule.
        let names = |d: Obj| lean_ctor_get(d, 1);
        let consts = |d: Obj| lean_ctor_get(d, 2);
        let num_private: usize = module_data
            .iter()
            .map(|&d| lean_array_size(consts(d)))
            .sum();
        let num_extra: usize = extra_const_names
            .iter()
            .filter(|p| !p.is_null())
            .map(|&a| lean_array_size(a))
            .sum();
        let num_public: usize = public_data.map_or(0, |ps| {
            ps.iter()
                .filter(|p| !p.is_null())
                .map(|&d| lean_array_size(consts(d)))
                .sum()
        });
        let mut const2mod = Map::with_capacity(num_private + num_extra);
        let mut private = Map::with_capacity(num_private);
        let mut public = Map::with_capacity(num_public);
        let mut eqv = Eqv {
            seen: Default::default(),
        };
        for (mi, &d) in module_data.iter().enumerate() {
            let (ns, cs) = (names(d), consts(d));
            // A persistent module's names and constants are persistent too (FR8): reading the
            // module's own header, already read by the import, is the only check.
            let counted = !lean_is_persistent(d);
            let n = lean_array_size(cs).min(lean_array_size(ns));
            // The names' hashes from a `SLEAN_DB` database that served this module (spec 018
            // FR9), so that the names are not read either.
            let db_hashes = slean_olean::recorded::root_hashes(d as usize)
                .filter(|h| h.len() == lean_array_size(ns));
            for i in 0..n {
                let (cname, cinfo) = (lean_array_get_core(ns, i), lean_array_get_core(cs, i));
                let h = match db_hashes {
                    Some(hs) => hs[i],
                    None => name_hash(cname),
                };
                if let Some(prev) = private.insert_if_new_hashed(cname, h, cinfo, counted) {
                    if subsumes(&private, &mut eqv, cinfo, prev) {
                        private.replace(cname, h, cinfo, counted);
                    } else if !subsumes(&private, &mut eqv, prev, cinfo) {
                        return Err(AlreadyImported {
                            module_index: mi,
                            constant: cname,
                        });
                    }
                }
                const2mod.insert_if_new_hashed(cname, h, lean_box(mi), counted);
            }
            if let Some(&extra) = extra_const_names.get(mi)
                && !extra.is_null()
            {
                let counted = !lean_is_persistent(extra);
                for i in 0..lean_array_size(extra) {
                    let k = lean_array_get_core(extra, i);
                    const2mod.insert_if_new_hashed(k, name_hash(k), lean_box(mi), counted);
                }
            }
        }
        if let Some(ps) = public_data {
            for &d in ps.iter().filter(|p| !p.is_null()) {
                let (ns, cs) = (names(d), consts(d));
                let counted = !lean_is_persistent(d);
                let db_hashes = slean_olean::recorded::root_hashes(d as usize)
                    .filter(|h| h.len() == lean_array_size(ns));
                for i in 0..lean_array_size(cs).min(lean_array_size(ns)) {
                    let (cname, cinfo) = (lean_array_get_core(ns, i), lean_array_get_core(cs, i));
                    let h = match db_hashes {
                        Some(hs) => hs[i],
                        None => name_hash(cname),
                    };
                    if let Some(prev) = public.insert_if_new_hashed(cname, h, cinfo, counted)
                        && subsumes(&public, &mut eqv, cinfo, prev)
                    {
                        public.replace(cname, h, cinfo, counted);
                    }
                }
            }
        }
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
        if !port_enabled("Lean.Environment") {
            return lean_box(0);
        }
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

/// Whether the Rust port of `module` is in use: `SLEAN_RUST=<modules|all|none>`, `-M`
/// exclusions included (PORTING.md, "Switching"; default all), read by slean-leanobj's switch so
/// that every hook and entry point agrees (spec 002 FR21; this parser treated an `all` item as
/// every port while slean-leanobj's read `all,-M` as no port). A hook of a module that is
/// switched off returns to Lean's code.
pub fn port_enabled(module: &str) -> bool {
    slean_leanobj::port::enabled(module)
}
