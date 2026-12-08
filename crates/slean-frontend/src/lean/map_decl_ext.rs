//! The default `exportEntriesFn` of `mkMapDeclarationExtension` (Lean v4.36.0's
//! `src/Lean/EnvExtension.lean`, Copyright Lean FRO, Apache 2.0), which Lean's compiler inlines
//! into every module that creates a map declaration extension without its own: the entries of
//! the extension's `NameMap` whose declaration the environment contains, and among those the
//! ones the exporting view contains (`{ exported, server := exported, «private» := all }`).

use slean_leanobj::compiled::O;
use slean_rt::lean::*;

unsafe extern "C" {
    // `Lean.Environment` (not ported yet).
    fn l_Lean_Environment_setExporting(env: O, b: u8) -> O;
    fn l_Lean_Environment_contains(env: O, n: O, skip_realize: u8) -> u8;
}

/// How the inlined copy makes its empty arrays, which depends on how the compiler lifted them in
/// that module.
pub(crate) enum Empty {
    /// `mkEmptyArrayWithCapacity zero` each time (`zero` is the closure's fixed `0`).
    Fresh(O),
    /// The module's static `#[]` closed terms: one to collect the map's entries into, one for
    /// both filters.
    Static { entries: O, filtered: O },
}

/// The `(name, value)` pairs of a `NameMap` (borrowed), in order, pushed onto `acc` (owned)
/// (`Std.DTreeMap.Internal.Impl.foldl`; inner nodes are `inner size k v l r`, tag 0).
pub(crate) fn fold_entries(mut acc: O, mut t: O) -> O {
    unsafe {
        while lean_obj_tag(t) == 0 {
            let k = lean_ctor_get(t, 1);
            let v = lean_ctor_get(t, 2);
            let l = lean_ctor_get(t, 3);
            let r = lean_ctor_get(t, 4);
            acc = fold_entries(acc, l);
            lean_inc(v);
            lean_inc(k);
            let p = lean_alloc_ctor(0, 2, 0);
            lean_ctor_set(p, 0, k);
            lean_ctor_set(p, 1, v);
            acc = lean_array_push(acc, p);
            t = r;
        }
        acc
    }
}

/// The entries of `entries` (borrowed) whose name `env` contains, through the exporting view
/// when `exporting`, pushed onto `acc`; `env` and `acc` owned.
pub(crate) fn filter_contained(env: O, entries: O, mut acc: O, exporting: bool) -> O {
    unsafe {
        for i in 0..lean_array_size(entries) {
            let e = lean_array_get_core(entries, i);
            let name = lean_ctor_get(e, 0);
            lean_inc_ref(env);
            let view = if exporting {
                l_Lean_Environment_setExporting(env, 1)
            } else {
                env
            };
            lean_inc(name);
            if l_Lean_Environment_contains(view, name, 0) != 0 {
                lean_inc(e);
                acc = lean_array_push(acc, e);
            }
        }
        lean_dec_ref(env);
        acc
    }
}

/// The default `exportEntriesFn env s`: `env` owned, `s` borrowed.
pub(crate) fn default_export_entries(env: O, s: O, empty: Empty) -> O {
    unsafe {
        let mk = |which_entries: bool| match empty {
            Empty::Fresh(zero) => lean_mk_empty_array_with_capacity(zero),
            Empty::Static { entries, filtered } => {
                if which_entries {
                    entries
                } else {
                    filtered
                }
            }
        };
        let zero = lean_unsigned_to_nat(0);
        let all = fold_entries(mk(true), s);
        let n = lean_array_get_size(all);
        let empty1 = mk(false);
        let present = if lean_nat_dec_lt(zero, n) == 0 {
            lean_dec_ref(all);
            empty1
        } else {
            lean_inc_ref(env);
            let r = filter_contained(env, all, empty1, false);
            lean_dec_ref(all);
            r
        };
        let m = lean_array_get_size(present);
        let empty2 = mk(false);
        let exported = if lean_nat_dec_lt(zero, m) == 0 {
            lean_dec_ref(env);
            empty2
        } else {
            filter_contained(env, present, empty2, true)
        };
        lean_inc_ref(exported);
        let r = lean_alloc_ctor(0, 3, 0);
        lean_ctor_set(r, 0, exported);
        lean_ctor_set(r, 1, exported);
        lean_ctor_set(r, 2, present);
        r
    }
}
