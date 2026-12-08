//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Theorems.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): grind's theorem collections (`Theorems α`, a symbol map, sets
//! of origins inserted and erased, and an origin map) and their origins.
//!
//! Layouts: `Origin` is `decl n` (constructor 0), `fvar id` (1), `stx id ref` (2) or `local id`
//! (3), its key always field 0. `Theorems` is constructor 0 with fields `smap`, `origins`,
//! `erased`, `omap`. `HeadIndex.const n` is constructor 2.
//!
//! As in the compiled module, `Theorems.insert` and `retrieve?` use the library's generic
//! `PersistentHashMap` operations with the `BEq`/`Hashable` instances as closures, while
//! `contains`, `isErased`, `find`, `erase` and `getOrigins` use specializations (here
//! [`containers::phash_map`] with [`ORIGIN`] keys). The empty collections are `lean_obj_once`
//! closed terms with the compiled module's dependencies, so each allocates at the same first use.
//!
//! `Origin.pp`, the `Repr` instance and the `MetaM` functions (`getProofWithFreshMVarLevels`,
//! `eraseDecl`, `getProofForDecl`) still forward to the original.

use crate::entry::{boxed_obj, boxed_u8};
use crate::util::ID_MONAD;
use slean_leanobj::compiled::{O, build, take, take_some};
use slean_leanobj::containers::{KeyOps, name_hash, phash_map};
use slean_leanobj::statics::{ObjOnce, StaticClosure, StaticCtor, StaticString, SyncPtr};
use slean_rt::lean::*;
use std::ffi::c_void;

const MODULE: &str = "Lean.Meta.Tactic.Grind.Theorems";

unsafe extern "C" {
    // `Lean.Data.PersistentHashMap` (generic, with instance closures), `Init`, `Lean.Data.Name`.
    fn l_Lean_PersistentHashMap_insert___redArg(beq: O, hash: O, m: O, k: O, v: O) -> O;
    fn l_Lean_PersistentHashMap_erase___redArg(beq: O, hash: O, m: O, k: O) -> O;
    fn l_Lean_PersistentHashMap_find_x3f___redArg(beq: O, hash: O, m: O, k: O) -> O;
    fn l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg() -> O;
    fn l_Lean_PersistentHashMap_empty___redArg() -> O;
    fn l_List_reverse___redArg(l: O) -> O;
    fn l_List_isEmpty___redArg(l: O) -> u8;
    fn l_List_appendTR___redArg(a: O, b: O) -> O;
    fn l_instInhabitedOfMonad___redArg(m: O, d: O) -> O;
    fn l_mkPanicMessageWithDecl(m: O, d: O, line: O, col: O, msg: O) -> O;
    fn l_panic___redArg(inst: O, msg: O) -> O;
    fn l_WellFounded_opaqueFix_u2083___redArg(f: O, a: O, b: O, c: O) -> O;
    fn l_Lean_Name_beq___boxed(a: O, b: O) -> O;
    fn l_Lean_Name_hash___override___boxed(n: O) -> O;
}

unsafe fn origin_hash(o: O) -> u64 {
    unsafe { name_hash(lean_ctor_get(o, 0)) }
}

unsafe fn origin_eq(a: O, b: O) -> bool {
    unsafe { lean_name_eq(lean_ctor_get(a, 0), lean_ctor_get(b, 0)) != 0 }
}

/// `Origin` keys as the specializations inline them: `hash o = hash o.key`, `a == b` is
/// `a.key == b.key`.
pub const ORIGIN: KeyOps = KeyOps {
    hash: origin_hash,
    eq: origin_eq,
};

/// `instBEqOrigin`'s function: `a.key == b.key` (both borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_Grind_instBEqOrigin___lam__0(a: O, b: O) -> u8 {
    unsafe { u8::from(origin_eq(a, b)) }
}
boxed_u8!(l_Lean_Meta_Grind_instBEqOrigin___lam__0___boxed, l_Lean_Meta_Grind_instBEqOrigin___lam__0, (a, b), dec: [b, a]);

/// `instHashableOrigin`'s function: `hash a.key` (borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_Grind_instHashableOrigin___lam__0(a: O) -> u64 {
    unsafe { origin_hash(a) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_Grind_instHashableOrigin___lam__0___boxed(a: O) -> O {
    unsafe {
        let h = origin_hash(a);
        lean_dec_ref(a);
        lean_box_uint64(h)
    }
}

static BEQ_ORIGIN: StaticClosure = StaticClosure::new(
    l_Lean_Meta_Grind_instBEqOrigin___lam__0___boxed as *const c_void,
    2,
);
static HASHABLE_ORIGIN: StaticClosure = StaticClosure::new(
    l_Lean_Meta_Grind_instHashableOrigin___lam__0___boxed as *const c_void,
    1,
);
static NAME_BEQ: StaticClosure = StaticClosure::new(l_Lean_Name_beq___boxed as *const c_void, 2);
static NAME_HASH: StaticClosure =
    StaticClosure::new(l_Lean_Name_hash___override___boxed as *const c_void, 1);

#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_Grind_instBEqOrigin: SyncPtr = SyncPtr::of(&BEQ_ORIGIN);
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_Grind_instHashableOrigin: SyncPtr = SyncPtr::of(&HASHABLE_ORIGIN);

/// `instInhabitedOrigin`: `.decl default` (`.decl .anonymous`).
static DEFAULT_ORIGIN: StaticCtor<1, 0> = StaticCtor::new(0, [SyncPtr::boxed(0)], []);
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_Grind_instInhabitedOrigin_default: SyncPtr =
    SyncPtr::of(&DEFAULT_ORIGIN);
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_Grind_instInhabitedOrigin: SyncPtr = SyncPtr::of(&DEFAULT_ORIGIN);

// The empty collections, with the compiled module's closed terms and their dependencies.
static EMPTY_ENTRIES: ObjOnce = ObjOnce::new();
static EMPTY_MAP: ObjOnce = ObjOnce::new();
static EMPTY_MAP_SPEC: ObjOnce = ObjOnce::new();
static DEFAULT_SMAP: ObjOnce = ObjOnce::new();
static DEFAULT_THEOREMS: ObjOnce = ObjOnce::new();
static DEFAULT_THEOREMS_C: ObjOnce = ObjOnce::new();
static MK_EMPTY: ObjOnce = ObjOnce::new();
static INHABITED_ID: ObjOnce = ObjOnce::new();
static PANIC_MSG: ObjOnce = ObjOnce::new();
static GENERIC_EMPTY: ObjOnce = ObjOnce::new();
static NEW_THEOREMS: ObjOnce = ObjOnce::new();
static ERASE_INSERT_EMPTY: ObjOnce = ObjOnce::new();

unsafe extern "C-unwind" fn empty_entries() -> O {
    unsafe { l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg() }
}
/// `PersistentHashMap.empty` specialized: `{ root := .entries mkEmptyEntriesArray }`.
unsafe extern "C-unwind" fn empty_map() -> O {
    unsafe {
        let m = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(m, 0, EMPTY_ENTRIES.get(empty_entries));
        m
    }
}
/// The specialization's `PersistentHashMap.empty` (its `_redArg` value, no new object).
unsafe extern "C-unwind" fn empty_map_spec() -> O {
    EMPTY_MAP.get(empty_map)
}
/// `instInhabitedTheorems.default`'s `smap`/`omap`: a separate empty node on the same array.
unsafe extern "C-unwind" fn default_smap() -> O {
    unsafe {
        let m = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(m, 0, EMPTY_ENTRIES.get(empty_entries));
        m
    }
}
unsafe fn theorems_of(smap: O, sets: O) -> O {
    unsafe {
        let t = lean_alloc_ctor(0, 4, 0);
        lean_ctor_set(t, 0, smap);
        lean_ctor_set(t, 1, sets);
        lean_ctor_set(t, 2, sets);
        lean_ctor_set(t, 3, smap);
        t
    }
}
unsafe extern "C-unwind" fn default_theorems() -> O {
    unsafe {
        let sets = EMPTY_MAP_SPEC.get(empty_map_spec);
        let smap = DEFAULT_SMAP.get(default_smap);
        theorems_of(smap, sets)
    }
}
unsafe fn default_theorems_redarg() -> O {
    DEFAULT_THEOREMS.get(default_theorems)
}
unsafe extern "C-unwind" fn default_theorems_c() -> O {
    unsafe { default_theorems_redarg() }
}
unsafe extern "C-unwind" fn mk_empty() -> O {
    unsafe { default_theorems_redarg() }
}
unsafe extern "C-unwind" fn inhabited_id() -> O {
    unsafe {
        let d = DEFAULT_THEOREMS_C.get(default_theorems_c);
        l_instInhabitedOfMonad___redArg(ID_MONAD.get(), d)
    }
}

static PANIC_MODULE: StaticString<32> =
    slean_leanobj::static_string!("Lean.Meta.Tactic.Grind.Theorems");
static PANIC_DECL: StaticString<32> =
    slean_leanobj::static_string!("Lean.Meta.Grind.Theorems.insert");
static PANIC_TEXT: StaticString<34> =
    slean_leanobj::static_string!("unreachable code has been reached");

unsafe extern "C-unwind" fn panic_msg() -> O {
    unsafe {
        l_mkPanicMessageWithDecl(
            PANIC_MODULE.get(),
            PANIC_DECL.get(),
            lean_unsigned_to_nat(83),
            lean_unsigned_to_nat(6),
            PANIC_TEXT.get(),
        )
    }
}
unsafe extern "C-unwind" fn generic_empty() -> O {
    unsafe { l_Lean_PersistentHashMap_empty___redArg() }
}
unsafe extern "C-unwind" fn new_theorems() -> O {
    unsafe {
        let sets = GENERIC_EMPTY.get(generic_empty);
        let smap = DEFAULT_SMAP.get(default_smap);
        theorems_of(smap, sets)
    }
}

/// `Theorems.insert s thm` with the `TheoremLike` instance `inst`: all owned.
unsafe fn insert(inst: O, s: O, thm: O) -> O {
    unsafe {
        let get_symbols = lean_ctor_get(inst, 0);
        lean_inc_ref(get_symbols);
        let set_symbols = lean_ctor_get(inst, 1);
        lean_inc(set_symbols);
        let get_origin = lean_ctor_get(inst, 2);
        lean_inc_ref(get_origin);
        lean_dec_ref(inst);
        let inhabited = INHABITED_ID.get(inhabited_id);
        lean_inc(thm);
        let syms = lean_apply_1(get_symbols, thm);
        let unreachable = |syms: O| {
            lean_dec(syms);
            lean_dec_ref(get_origin);
            lean_dec(set_symbols);
            lean_dec(thm);
            lean_dec_ref(s);
            l_panic___redArg(inhabited, PANIC_MSG.get(panic_msg))
        };
        if lean_obj_tag(syms) != 1 {
            return unreachable(syms);
        }
        let head = lean_ctor_get(syms, 0);
        lean_inc(head);
        if lean_obj_tag(head) != 2 {
            lean_dec(head);
            return unreachable(syms);
        }
        let (cell, [_, tail]) = take_some(syms, [false, true]);
        let decl_name = lean_ctor_get(head, 0);
        lean_inc(decl_name);
        lean_dec_ref(head);
        let (s_cell, [smap, origins, erased, omap]) = take::<4>(s);
        let (beq, hash) = (BEQ_ORIGIN.get(), HASHABLE_ORIGIN.get());
        let (name_beq, name_hash) = (NAME_BEQ.get(), NAME_HASH.get());
        let thm = lean_apply_2(set_symbols, thm, tail);
        lean_inc(thm);
        let origin = lean_apply_1(get_origin, thm);
        lean_inc_ref_n(origin, 2);
        let origins =
            l_Lean_PersistentHashMap_insert___redArg(beq, hash, origins, origin, lean_box(0));
        let erased = l_Lean_PersistentHashMap_erase___redArg(beq, hash, erased, origin);
        lean_inc(decl_name);
        let found =
            l_Lean_PersistentHashMap_find_x3f___redArg(name_beq, name_hash, smap, decl_name);
        let thms = if lean_is_scalar(found) {
            lean_box(0)
        } else {
            let v = lean_ctor_get(found, 0);
            lean_inc(v);
            lean_dec_ref(found);
            v
        };
        lean_inc(thm);
        let cons = build(None, 1, &[thm, thms]);
        let smap =
            l_Lean_PersistentHashMap_insert___redArg(name_beq, name_hash, smap, decl_name, cons);
        lean_inc_ref(origin);
        let found = l_Lean_PersistentHashMap_find_x3f___redArg(beq, hash, omap, origin);
        let thms = if lean_is_scalar(found) {
            lean_box(0)
        } else {
            let v = lean_ctor_get(found, 0);
            lean_inc(v);
            lean_dec_ref(found);
            v
        };
        let cons = build(cell, 1, &[thm, thms]);
        let omap = l_Lean_PersistentHashMap_insert___redArg(beq, hash, omap, origin, cons);
        build(s_cell, 0, &[smap, origins, erased, omap])
    }
}

/// `Theorems.erase s origin`: `s`, `origin` owned.
unsafe fn erase(s: O, origin: O) -> O {
    unsafe {
        let (cell, [smap, origins, erased, omap]) = take::<4>(s);
        let origins = phash_map::erase(&ORIGIN, origins, origin);
        // This specialization allocates a new collision node when it appends (see `Shape`).
        let shape = phash_map::Shape {
            collision_append_reuses: false,
        };
        let erased = phash_map::insert(
            &ORIGIN,
            shape,
            &ERASE_INSERT_EMPTY,
            erased,
            origin,
            lean_box(0),
        );
        build(cell, 0, &[smap, origins, erased, omap])
    }
}

/// `Theorems.retrieve? s sym`: `s`, `sym` owned; the generic `find?`/`erase` with `Name`'s
/// instances.
unsafe fn retrieve(s: O, sym: O) -> O {
    unsafe {
        let (cell, [smap, origins, erased, omap]) = take::<4>(s);
        let (name_beq, name_hash) = (NAME_BEQ.get(), NAME_HASH.get());
        lean_inc(sym);
        let found = l_Lean_PersistentHashMap_find_x3f___redArg(name_beq, name_hash, smap, sym);
        if lean_is_scalar(found) {
            slean_leanobj::compiled::free(cell);
            lean_dec_ref(omap);
            lean_dec_ref(erased);
            lean_dec_ref(origins);
            lean_dec_ref(smap);
            lean_dec(sym);
            return lean_box(0);
        }
        let (fcell, [thms]) = take::<1>(found);
        let smap = l_Lean_PersistentHashMap_erase___redArg(name_beq, name_hash, smap, sym);
        let s = build(cell, 0, &[smap, origins, erased, omap]);
        let pair = build(None, 0, &[thms, s]);
        build(fcell, 1, &[pair])
    }
}

/// `Theorems.find s origin`: the theorems of `origin` (both borrowed).
unsafe fn find(s: O, origin: O) -> O {
    unsafe {
        let r = phash_map::find(&ORIGIN, lean_ctor_get(s, 3), origin);
        if lean_is_scalar(r) {
            return lean_box(0);
        }
        let v = lean_ctor_get(r, 0);
        lean_inc(v);
        lean_dec_ref(r);
        v
    }
}

/// `PersistentHashSet.toList` on the origins (borrowed): the pairs' first components, in
/// `PersistentHashMap.toList`'s order (`List.mapTR`'s loop, then its reverse).
unsafe fn get_origins(s: O) -> O {
    unsafe {
        let mut pairs = phash_map::to_list(lean_ctor_get(s, 1));
        let mut acc = lean_box(0);
        while !lean_is_scalar(pairs) {
            let (cell, [head, tail]) = take::<2>(pairs);
            let fst = lean_ctor_get(head, 0);
            lean_inc(fst);
            lean_dec(head);
            acc = build(cell, 1, &[fst, acc]);
            pairs = tail;
        }
        l_List_reverse___redArg(acc)
    }
}

/// `TheoremsArray.insert s thm`: into the first collection, or a new one-element array.
unsafe fn array_insert(inst: O, s: O, thm: O) -> O {
    unsafe {
        if lean_array_size(s) == 0 {
            lean_dec_ref(s);
            let thms = NEW_THEOREMS.get(new_theorems);
            let t = insert(inst, thms, thm);
            let a = lean_mk_empty_array_with_capacity(lean_unsigned_to_nat(1));
            return lean_array_push(a, t);
        }
        let zero = lean_box(0);
        let v = lean_array_fget(s, zero);
        let s = lean_array_fset(s, zero, lean_box(0));
        let t = insert(inst, v, thm);
        lean_array_fset(s, zero, t)
    }
}

/// `TheoremsArray.isErased s origin` (borrowed).
unsafe fn array_is_erased(s: O, origin: O) -> bool {
    unsafe {
        (0..lean_array_size(s)).any(|i| {
            phash_map::contains(&ORIGIN, lean_ctor_get(lean_array_get_core(s, i), 2), origin)
        })
    }
}

/// `TheoremsArray.find s origin` (borrowed): every collection's theorems for `origin`, appended.
unsafe fn array_find(s: O, origin: O) -> O {
    unsafe {
        let mut acc = lean_box(0);
        for i in 0..lean_array_size(s) {
            let thms = find(lean_array_get_core(s, i), origin);
            if l_List_isEmpty___redArg(thms) == 0 {
                acc = l_List_appendTR___redArg(acc, thms);
            } else {
                lean_dec(thms);
            }
        }
        acc
    }
}

/// `TheoremsArray.retrieve?`'s loop body, a closure over the array's size, `default` and `sym` that
/// `WellFounded.opaqueFix₃` calls with `next`, `acc` (the theorems so far and the array) and `G`, the
/// rest of the loop: `retrieve?` on the collection at `next`, appending its theorems.
unsafe extern "C" fn retrieve_step_boxed(
    size: O,
    default: O,
    sym: O,
    next: O,
    acc: O,
    _h: O,
    g: O,
) -> O {
    unsafe {
        let r = retrieve_step(size, default, sym, next, acc, g);
        lean_dec(next);
        lean_dec_ref(default);
        lean_dec(size);
        r
    }
}

/// `size`, `default`, `next` borrowed; `sym`, `acc`, `g` owned.
unsafe fn retrieve_step(size: O, default: O, sym: O, next: O, acc: O, g: O) -> O {
    unsafe {
        if lean_nat_dec_lt(next, size) == 0 {
            lean_dec_ref(g);
            lean_dec(sym);
            return acc;
        }
        let (acc_cell, [thms, arr]) = take::<2>(acc);
        let t = lean_array_get(default, arr, next);
        let (t_cell, [smap, origins, erased, omap]) = take::<4>(t);
        let (name_beq, name_hash) = (NAME_BEQ.get(), NAME_HASH.get());
        lean_inc(sym);
        let found = l_Lean_PersistentHashMap_find_x3f___redArg(name_beq, name_hash, smap, sym);
        let acc = if lean_is_scalar(found) {
            slean_leanobj::compiled::free(t_cell);
            lean_dec_ref(omap);
            lean_dec_ref(erased);
            lean_dec_ref(origins);
            lean_dec_ref(smap);
            lean_dec(sym);
            build(acc_cell, 0, &[thms, arr])
        } else {
            let v = lean_ctor_get(found, 0);
            lean_inc(v);
            lean_dec_ref(found);
            let smap = l_Lean_PersistentHashMap_erase___redArg(name_beq, name_hash, smap, sym);
            let t = build(t_cell, 0, &[smap, origins, erased, omap]);
            let thms = l_List_appendTR___redArg(thms, v);
            let arr = lean_array_set(arr, next, t);
            build(acc_cell, 0, &[thms, arr])
        };
        let next = lean_nat_add(next, lean_unsigned_to_nat(1));
        lean_apply_4(g, next, acc, lean_box(0), lean_box(0))
    }
}

/// `TheoremsArray.retrieve? s sym` (both owned): the theorems of `sym` in every collection, which
/// drop it, or `none` when there are none.
unsafe fn array_retrieve(s: O, sym: O) -> O {
    unsafe {
        let size = lean_array_get_size(s);
        let default = DEFAULT_THEOREMS_C.get(default_theorems_c);
        let f = lean_alloc_closure(retrieve_step_boxed as *mut c_void, 7, 3);
        lean_closure_set(f, 0, size);
        lean_closure_set(f, 1, default);
        lean_closure_set(f, 2, sym);
        let acc = build(None, 0, &[lean_box(0), s]);
        let r =
            l_WellFounded_opaqueFix_u2083___redArg(f, lean_unsigned_to_nat(0), acc, lean_box(0));
        let (cell, [thms, arr]) = take::<2>(r);
        if l_List_isEmpty___redArg(thms) == 0 {
            let pair = build(cell, 0, &[thms, arr]);
            return build(None, 1, &[pair]);
        }
        slean_leanobj::compiled::free(cell);
        lean_dec(arr);
        lean_dec(thms);
        lean_box(0)
    }
}

/// `Origin.ctorElim` with the erased arguments removed (`t`, `k` owned).
unsafe fn origin_elim(t: O, k: O) -> O {
    unsafe {
        if lean_obj_tag(t) == 2 {
            let id = lean_ctor_get(t, 0);
            lean_inc(id);
            let r = lean_ctor_get(t, 1);
            lean_inc(r);
            lean_dec_ref(t);
            return lean_apply_2(k, id, r);
        }
        let n = lean_ctor_get(t, 0);
        lean_inc(n);
        lean_dec_ref(t);
        lean_apply_1(k, n)
    }
}

slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Origin.key", fn l_Lean_Meta_Grind_Origin_key(o: O) -> O, owned [], {
    let n = lean_ctor_get(o, 0);
    lean_inc(n);
    n
});
boxed_obj!(l_Lean_Meta_Grind_Origin_key___boxed, l_Lean_Meta_Grind_Origin_key, (o), dec: [o]);
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Origin.ctorElim",
    fn l_Lean_Meta_Grind_Origin_ctorElim(motive: O, idx: O, t: O, h: O, k: O) -> O, owned [t, k], origin_elim(t, k));
boxed_obj!(l_Lean_Meta_Grind_Origin_ctorElim___boxed, l_Lean_Meta_Grind_Origin_ctorElim, (motive, idx, t, h, k), dec: [idx]);
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Origin.decl.elim",
    fn l_Lean_Meta_Grind_Origin_decl_elim(motive: O, t: O, h: O, k: O) -> O, owned [t, k], origin_elim(t, k));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Origin.fvar.elim",
    fn l_Lean_Meta_Grind_Origin_fvar_elim(motive: O, t: O, h: O, k: O) -> O, owned [t, k], origin_elim(t, k));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Origin.stx.elim",
    fn l_Lean_Meta_Grind_Origin_stx_elim(motive: O, t: O, h: O, k: O) -> O, owned [t, k], origin_elim(t, k));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Origin.local.elim",
    fn l_Lean_Meta_Grind_Origin_local_elim(motive: O, t: O, h: O, k: O) -> O, owned [t, k], origin_elim(t, k));

slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Theorems.insert",
    fn l_Lean_Meta_Grind_Theorems_insert(alpha: O, inst: O, s: O, thm: O) -> O, owned [inst, s, thm], insert(inst, s, thm));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Theorems.contains._redArg",
    fn l_Lean_Meta_Grind_Theorems_contains___redArg(s: O, origin: O) -> u8, owned [],
    u8::from(phash_map::contains(&ORIGIN, lean_ctor_get(s, 1), origin)));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Theorems.contains",
    fn l_Lean_Meta_Grind_Theorems_contains(alpha: O, s: O, origin: O) -> u8, owned [],
    u8::from(phash_map::contains(&ORIGIN, lean_ctor_get(s, 1), origin)));
boxed_u8!(l_Lean_Meta_Grind_Theorems_contains___boxed, l_Lean_Meta_Grind_Theorems_contains, (alpha, s, origin), dec: [origin, s]);
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Theorems.erase._redArg",
    fn l_Lean_Meta_Grind_Theorems_erase___redArg(s: O, origin: O) -> O, owned [s, origin], erase(s, origin));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Theorems.erase",
    fn l_Lean_Meta_Grind_Theorems_erase(alpha: O, s: O, origin: O) -> O, owned [s, origin], erase(s, origin));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Theorems.isErased",
    fn l_Lean_Meta_Grind_Theorems_isErased(alpha: O, s: O, origin: O) -> u8, owned [],
    u8::from(phash_map::contains(&ORIGIN, lean_ctor_get(s, 2), origin)));
boxed_u8!(l_Lean_Meta_Grind_Theorems_isErased___boxed, l_Lean_Meta_Grind_Theorems_isErased, (alpha, s, origin), dec: [origin, s]);
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Theorems.retrieve?",
    fn l_Lean_Meta_Grind_Theorems_retrieve_x3f(alpha: O, s: O, sym: O) -> O, owned [s, sym], retrieve(s, sym));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Theorems.find._redArg",
    fn l_Lean_Meta_Grind_Theorems_find___redArg(s: O, origin: O) -> O, owned [], find(s, origin));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Theorems.find",
    fn l_Lean_Meta_Grind_Theorems_find(alpha: O, s: O, origin: O) -> O, owned [], find(s, origin));
boxed_obj!(l_Lean_Meta_Grind_Theorems_find___boxed, l_Lean_Meta_Grind_Theorems_find, (alpha, s, origin), dec: [origin, s]);
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Theorems.getOrigins._redArg",
    fn l_Lean_Meta_Grind_Theorems_getOrigins___redArg(s: O) -> O, owned [], get_origins(s));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Theorems.getOrigins",
    fn l_Lean_Meta_Grind_Theorems_getOrigins(alpha: O, s: O) -> O, owned [], get_origins(s));
boxed_obj!(l_Lean_Meta_Grind_Theorems_getOrigins___boxed, l_Lean_Meta_Grind_Theorems_getOrigins, (alpha, s), dec: [s]);
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Theorems.mkEmpty._redArg",
    fn l_Lean_Meta_Grind_Theorems_mkEmpty___redArg() -> O, owned [], default_theorems_redarg());
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Theorems.mkEmpty",
    fn l_Lean_Meta_Grind_Theorems_mkEmpty(alpha: O) -> O, owned [], MK_EMPTY.get(mk_empty));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.instEmptyCollectionTheorems",
    fn l_Lean_Meta_Grind_instEmptyCollectionTheorems(alpha: O) -> O, owned [], MK_EMPTY.get(mk_empty));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.instInhabitedTheorems.default._redArg",
    fn l_Lean_Meta_Grind_instInhabitedTheorems_default___redArg() -> O, owned [], default_theorems_redarg());
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.instInhabitedTheorems.default",
    fn l_Lean_Meta_Grind_instInhabitedTheorems_default(alpha: O) -> O, owned [], DEFAULT_THEOREMS_C.get(default_theorems_c));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.instInhabitedTheorems",
    fn l_Lean_Meta_Grind_instInhabitedTheorems(alpha: O) -> O, owned [], DEFAULT_THEOREMS_C.get(default_theorems_c));

slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.TheoremsArray.insert",
    fn l_Lean_Meta_Grind_TheoremsArray_insert(alpha: O, inst: O, s: O, thm: O) -> O, owned [inst, s, thm],
    array_insert(inst, s, thm));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.TheoremsArray.retrieve?",
    fn l_Lean_Meta_Grind_TheoremsArray_retrieve_x3f(alpha: O, s: O, sym: O) -> O, owned [s, sym], array_retrieve(s, sym));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.TheoremsArray.retrieve?._redArg",
    fn l_Lean_Meta_Grind_TheoremsArray_retrieve_x3f___redArg(s: O, sym: O) -> O, owned [s, sym], array_retrieve(s, sym));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.TheoremsArray.isErased._redArg",
    fn l_Lean_Meta_Grind_TheoremsArray_isErased___redArg(s: O, origin: O) -> u8, owned [],
    u8::from(array_is_erased(s, origin)));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.TheoremsArray.isErased",
    fn l_Lean_Meta_Grind_TheoremsArray_isErased(alpha: O, s: O, origin: O) -> u8, owned [],
    u8::from(array_is_erased(s, origin)));
boxed_u8!(l_Lean_Meta_Grind_TheoremsArray_isErased___boxed, l_Lean_Meta_Grind_TheoremsArray_isErased, (alpha, s, origin), dec: [origin, s]);
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.TheoremsArray.find._redArg",
    fn l_Lean_Meta_Grind_TheoremsArray_find___redArg(s: O, origin: O) -> O, owned [], array_find(s, origin));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.TheoremsArray.find",
    fn l_Lean_Meta_Grind_TheoremsArray_find(alpha: O, s: O, origin: O) -> O, owned [], array_find(s, origin));
boxed_obj!(l_Lean_Meta_Grind_TheoremsArray_find___boxed, l_Lean_Meta_Grind_TheoremsArray_find, (alpha, s, origin), dec: [origin, s]);

/// The `_boxed` form of a function without arguments (its one argument is the unit dummy).
macro_rules! unit_boxed {
    ($boxed:ident, $name:ident) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $boxed(_dummy: O) -> O {
            unsafe { $name() }
        }
    };
}

// The `_redArg` and `_boxed` forms: other modules call the `_redArg` functions, and the interpreter
// calls a declaration's `_boxed` symbol first when it has one.
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Origin.ctorIdx",
    fn l_Lean_Meta_Grind_Origin_ctorIdx___impl(o: O) -> O, owned [], lean_box(lean_obj_tag(o) as usize));
boxed_obj!(l_Lean_Meta_Grind_Origin_ctorIdx___impl___boxed, l_Lean_Meta_Grind_Origin_ctorIdx___impl, (o), dec: [o]);
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Origin.ctorElim._redArg",
    fn l_Lean_Meta_Grind_Origin_ctorElim___redArg(t: O, k: O) -> O, owned [t, k], origin_elim(t, k));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Origin.decl.elim._redArg",
    fn l_Lean_Meta_Grind_Origin_decl_elim___redArg(t: O, k: O) -> O, owned [t, k], origin_elim(t, k));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Origin.fvar.elim._redArg",
    fn l_Lean_Meta_Grind_Origin_fvar_elim___redArg(t: O, k: O) -> O, owned [t, k], origin_elim(t, k));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Origin.stx.elim._redArg",
    fn l_Lean_Meta_Grind_Origin_stx_elim___redArg(t: O, k: O) -> O, owned [t, k], origin_elim(t, k));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Origin.local.elim._redArg",
    fn l_Lean_Meta_Grind_Origin_local_elim___redArg(t: O, k: O) -> O, owned [t, k], origin_elim(t, k));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Theorems.insert._redArg",
    fn l_Lean_Meta_Grind_Theorems_insert___redArg(inst: O, s: O, thm: O) -> O, owned [inst, s, thm], insert(inst, s, thm));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Theorems.retrieve?._redArg",
    fn l_Lean_Meta_Grind_Theorems_retrieve_x3f___redArg(s: O, sym: O) -> O, owned [s, sym], retrieve(s, sym));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Theorems.isErased._redArg",
    fn l_Lean_Meta_Grind_Theorems_isErased___redArg(s: O, origin: O) -> u8, owned [],
    u8::from(phash_map::contains(&ORIGIN, lean_ctor_get(s, 2), origin)));
boxed_u8!(l_Lean_Meta_Grind_Theorems_isErased___redArg___boxed, l_Lean_Meta_Grind_Theorems_isErased___redArg, (s, origin), dec: [origin, s]);
boxed_u8!(l_Lean_Meta_Grind_Theorems_contains___redArg___boxed, l_Lean_Meta_Grind_Theorems_contains___redArg, (s, origin), dec: [origin, s]);
boxed_obj!(l_Lean_Meta_Grind_Theorems_find___redArg___boxed, l_Lean_Meta_Grind_Theorems_find___redArg, (s, origin), dec: [origin, s]);
boxed_obj!(l_Lean_Meta_Grind_Theorems_getOrigins___redArg___boxed, l_Lean_Meta_Grind_Theorems_getOrigins___redArg, (s), dec: [s]);
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.instEmptyCollectionTheorems._redArg",
    fn l_Lean_Meta_Grind_instEmptyCollectionTheorems___redArg() -> O, owned [], MK_EMPTY.get(mk_empty));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.instInhabitedTheorems._redArg",
    fn l_Lean_Meta_Grind_instInhabitedTheorems___redArg() -> O, owned [], DEFAULT_THEOREMS_C.get(default_theorems_c));
unit_boxed!(
    l_Lean_Meta_Grind_Theorems_mkEmpty___redArg___boxed,
    l_Lean_Meta_Grind_Theorems_mkEmpty___redArg
);
unit_boxed!(
    l_Lean_Meta_Grind_instEmptyCollectionTheorems___redArg___boxed,
    l_Lean_Meta_Grind_instEmptyCollectionTheorems___redArg
);
unit_boxed!(
    l_Lean_Meta_Grind_instInhabitedTheorems___redArg___boxed,
    l_Lean_Meta_Grind_instInhabitedTheorems___redArg
);
unit_boxed!(
    l_Lean_Meta_Grind_instInhabitedTheorems_default___redArg___boxed,
    l_Lean_Meta_Grind_instInhabitedTheorems_default___redArg
);
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.TheoremsArray.insert._redArg",
    fn l_Lean_Meta_Grind_TheoremsArray_insert___redArg(inst: O, s: O, thm: O) -> O, owned [inst, s, thm],
    array_insert(inst, s, thm));
boxed_u8!(l_Lean_Meta_Grind_TheoremsArray_isErased___redArg___boxed, l_Lean_Meta_Grind_TheoremsArray_isErased___redArg, (s, origin), dec: [origin, s]);
boxed_obj!(l_Lean_Meta_Grind_TheoremsArray_find___redArg___boxed, l_Lean_Meta_Grind_TheoremsArray_find___redArg, (s, origin), dec: [origin, s]);

slean_leanobj::forward! {
    fn l_Lean_Meta_Grind_Origin_pp(a0: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Meta_Grind_instReprOrigin_repr(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Meta_Grind_instReprOrigin_repr___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Meta_Grind_Theorems_eraseDecl(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object, a6: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Meta_Grind_Theorems_eraseDecl___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object, a6: *mut lean_object, a7: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Meta_Grind_Theorems_eraseDecl___redArg(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Meta_Grind_getProofForDecl(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Meta_Grind_getProofForDecl___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Meta_Grind_getProofWithFreshMVarLevels(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object, a6: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Meta_Grind_getProofWithFreshMVarLevels___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object, a6: *mut lean_object, a7: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Meta_Grind_getProofWithFreshMVarLevels___redArg(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Meta_Grind_getProofWithFreshMVarLevels___redArg___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object, a6: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Meta_Grind_Theorems_eraseDecl___redArg___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object, a6: *mut lean_object) -> *mut lean_object;
}

/// `instReprOrigin` (the original's static closure, until `Repr` is ported).
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_Grind_instReprOrigin: SyncPtr = SyncPtr(std::ptr::null_mut());

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Tactic_Grind_Theorems, meta_initialize_Lean_Meta_Tactic_Grind_Theorems, initialize_Lean_Meta_Tactic_Grind_Theorems;
    imports: [
        Lean_HeadIndex: runtime_initialize_Lean_HeadIndex, initialize_Lean_HeadIndex,
        Lean_Meta_Basic: runtime_initialize_Lean_Meta_Basic, initialize_Lean_Meta_Basic,
        Init_Data_Range_Polymorphic_RangeIterator: runtime_initialize_Init_Data_Range_Polymorphic_RangeIterator, initialize_Init_Data_Range_Polymorphic_RangeIterator,
        Lean_Meta_Eqns: runtime_initialize_Lean_Meta_Eqns, initialize_Lean_Meta_Eqns,
        Init_Data_Range_Polymorphic_Iterators: runtime_initialize_Init_Data_Range_Polymorphic_Iterators, initialize_Init_Data_Range_Polymorphic_Iterators,
    ];
    globals: [];
    aliases: [
        l_Lean_Meta_Grind_instBEqOrigin,
        l_Lean_Meta_Grind_instHashableOrigin,
        l_Lean_Meta_Grind_instInhabitedOrigin_default,
        l_Lean_Meta_Grind_instInhabitedOrigin,
        l_Lean_Meta_Grind_instReprOrigin,
    ];
    once_aliases: [
        EMPTY_ENTRIES = "l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_instInhabitedTheorems_default_spec__0___redArg___closed__0",
        EMPTY_MAP = "l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_instInhabitedTheorems_default_spec__0___redArg___closed__1",
        EMPTY_MAP_SPEC = "l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_instInhabitedTheorems_default_spec__0___closed__0",
        DEFAULT_SMAP = "l_Lean_Meta_Grind_instInhabitedTheorems_default___redArg___closed__0",
        DEFAULT_THEOREMS = "l_Lean_Meta_Grind_instInhabitedTheorems_default___redArg___closed__1",
        DEFAULT_THEOREMS_C = "l_Lean_Meta_Grind_instInhabitedTheorems_default___closed__0",
        MK_EMPTY = "l_Lean_Meta_Grind_Theorems_mkEmpty___closed__0",
        INHABITED_ID = "l_Lean_Meta_Grind_Theorems_insert___redArg___closed__10",
        PANIC_MSG = "l_Lean_Meta_Grind_Theorems_insert___redArg___closed__14",
        GENERIC_EMPTY = "l_Lean_Meta_Grind_TheoremsArray_insert___redArg___closed__0",
        NEW_THEOREMS = "l_Lean_Meta_Grind_TheoremsArray_insert___redArg___closed__1",
        ERASE_INSERT_EMPTY = "l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Theorems_erase_spec__1_spec__2___redArg___closed__0",
    ];
    runtime: |_| None;
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = forwarders();
    v.extend([
        l_Lean_Meta_Grind_Origin_key as *const (),
        l_Lean_Meta_Grind_Origin_key___boxed as *const (),
        l_Lean_Meta_Grind_Origin_ctorElim as *const (),
        l_Lean_Meta_Grind_Origin_ctorElim___boxed as *const (),
        l_Lean_Meta_Grind_Origin_decl_elim as *const (),
        l_Lean_Meta_Grind_Origin_fvar_elim as *const (),
        l_Lean_Meta_Grind_Origin_stx_elim as *const (),
        l_Lean_Meta_Grind_Origin_local_elim as *const (),
        l_Lean_Meta_Grind_Theorems_insert as *const (),
        l_Lean_Meta_Grind_Theorems_contains___redArg as *const (),
        l_Lean_Meta_Grind_Theorems_contains as *const (),
        l_Lean_Meta_Grind_Theorems_contains___boxed as *const (),
        l_Lean_Meta_Grind_Theorems_erase___redArg as *const (),
        l_Lean_Meta_Grind_Theorems_erase as *const (),
        l_Lean_Meta_Grind_Theorems_isErased as *const (),
        l_Lean_Meta_Grind_Theorems_isErased___boxed as *const (),
        l_Lean_Meta_Grind_Theorems_retrieve_x3f as *const (),
        l_Lean_Meta_Grind_Theorems_find___redArg as *const (),
        l_Lean_Meta_Grind_Theorems_find as *const (),
        l_Lean_Meta_Grind_Theorems_find___boxed as *const (),
        l_Lean_Meta_Grind_Theorems_getOrigins___redArg as *const (),
        l_Lean_Meta_Grind_Theorems_getOrigins as *const (),
        l_Lean_Meta_Grind_Theorems_getOrigins___boxed as *const (),
        l_Lean_Meta_Grind_Theorems_mkEmpty___redArg as *const (),
        l_Lean_Meta_Grind_Theorems_mkEmpty as *const (),
        l_Lean_Meta_Grind_instEmptyCollectionTheorems as *const (),
        l_Lean_Meta_Grind_instInhabitedTheorems_default___redArg as *const (),
        l_Lean_Meta_Grind_instInhabitedTheorems_default as *const (),
        l_Lean_Meta_Grind_instInhabitedTheorems as *const (),
        l_Lean_Meta_Grind_TheoremsArray_insert as *const (),
        l_Lean_Meta_Grind_TheoremsArray_retrieve_x3f as *const (),
        l_Lean_Meta_Grind_TheoremsArray_retrieve_x3f___redArg as *const (),
        l_Lean_Meta_Grind_TheoremsArray_isErased___redArg as *const (),
        l_Lean_Meta_Grind_TheoremsArray_isErased as *const (),
        l_Lean_Meta_Grind_TheoremsArray_isErased___boxed as *const (),
        l_Lean_Meta_Grind_TheoremsArray_find___redArg as *const (),
        l_Lean_Meta_Grind_TheoremsArray_find as *const (),
        l_Lean_Meta_Grind_TheoremsArray_find___boxed as *const (),
        l_Lean_Meta_Grind_instBEqOrigin___lam__0 as *const (),
        l_Lean_Meta_Grind_instBEqOrigin___lam__0___boxed as *const (),
        l_Lean_Meta_Grind_instHashableOrigin___lam__0 as *const (),
        l_Lean_Meta_Grind_instHashableOrigin___lam__0___boxed as *const (),
        l_Lean_Meta_Grind_Origin_ctorIdx___impl as *const (),
        l_Lean_Meta_Grind_Origin_ctorIdx___impl___boxed as *const (),
        l_Lean_Meta_Grind_Origin_ctorElim___redArg as *const (),
        l_Lean_Meta_Grind_Origin_decl_elim___redArg as *const (),
        l_Lean_Meta_Grind_Origin_fvar_elim___redArg as *const (),
        l_Lean_Meta_Grind_Origin_stx_elim___redArg as *const (),
        l_Lean_Meta_Grind_Origin_local_elim___redArg as *const (),
        l_Lean_Meta_Grind_Theorems_insert___redArg as *const (),
        l_Lean_Meta_Grind_Theorems_retrieve_x3f___redArg as *const (),
        l_Lean_Meta_Grind_Theorems_isErased___redArg as *const (),
        l_Lean_Meta_Grind_Theorems_isErased___redArg___boxed as *const (),
        l_Lean_Meta_Grind_Theorems_contains___redArg___boxed as *const (),
        l_Lean_Meta_Grind_Theorems_find___redArg___boxed as *const (),
        l_Lean_Meta_Grind_Theorems_getOrigins___redArg___boxed as *const (),
        l_Lean_Meta_Grind_Theorems_mkEmpty___redArg___boxed as *const (),
        l_Lean_Meta_Grind_instEmptyCollectionTheorems___redArg as *const (),
        l_Lean_Meta_Grind_instEmptyCollectionTheorems___redArg___boxed as *const (),
        l_Lean_Meta_Grind_instInhabitedTheorems___redArg as *const (),
        l_Lean_Meta_Grind_instInhabitedTheorems___redArg___boxed as *const (),
        l_Lean_Meta_Grind_instInhabitedTheorems_default___redArg___boxed as *const (),
        l_Lean_Meta_Grind_TheoremsArray_insert___redArg as *const (),
        l_Lean_Meta_Grind_TheoremsArray_isErased___redArg___boxed as *const (),
        l_Lean_Meta_Grind_TheoremsArray_find___redArg___boxed as *const (),
        &raw const l_Lean_Meta_Grind_instBEqOrigin as *const (),
        &raw const l_Lean_Meta_Grind_instHashableOrigin as *const (),
        &raw const l_Lean_Meta_Grind_instInhabitedOrigin_default as *const (),
        &raw const l_Lean_Meta_Grind_instInhabitedOrigin as *const (),
        &raw const l_Lean_Meta_Grind_instReprOrigin as *const (),
        runtime_initialize_Lean_Meta_Tactic_Grind_Theorems as *const (),
        meta_initialize_Lean_Meta_Tactic_Grind_Theorems as *const (),
        initialize_Lean_Meta_Tactic_Grind_Theorems as *const (),
    ]);
    v
}

/// The symbols this port must define (`cargo xtask port-sigs --required`).
pub const REQUIRED: usize = 80;

/// Real Rust entry points over required ones, for `slean --slean-ported`: the forwarded functions
/// and the `Repr` instance (the original's static closure) are not Rust yet.
pub fn status() -> (&'static str, usize, usize) {
    (MODULE, REQUIRED - FORWARDED - 1, REQUIRED)
}
