//! Constant generations of `Lean.Environment` (Lean.Environment: `registerConstAdded`).

use super::MODULE;
use crate::lean::data::{Obj, phashmap_find, phashmap_insert};
use slean_rt::lean::*;

/// Field 11: `constAddedGens : PHashMap Name Nat`; field 12: `constGen : Nat`.
const CONST_ADDED_GENS: u32 = 11;
const CONST_GEN: u32 = 12;

entry!(diff "Lean.Environment.registerConstAdded", env; fn l_Lean_Environment_registerConstAdded(env: Obj, n: Obj) owned [env, n] {
    // `if env.constAddedGens.contains n then env else
    //   { env with constAddedGens := env.constAddedGens.insert n (env.constGen + 1),
    //              constGen := env.constGen + 1 }`
    if phashmap_find(lean_ctor_get(env, CONST_ADDED_GENS), n).is_some() {
        lean_dec(n);
        return env;
    }
    let next = lean_nat_add(lean_ctor_get(env, CONST_GEN), lean_unsigned_to_nat(1));
    if slean_record::recording_enabled() {
        // Incremental elaboration: the constants a command adds (build track, INCREMENTAL.md 11).
        slean_record::const_added(slean_leanobj::fingerprint::name_fp(n));
    }
    let env = if lean_is_exclusive(env) {
        env
    } else {
        let r = lean_alloc_ctor(0, 13, 2);
        for i in 0..13 {
            let x = lean_ctor_get(env, i);
            lean_inc(x);
            lean_ctor_set(r, i, x);
        }
        *lean_ctor_scalar_cptr(r) = *lean_ctor_scalar_cptr(env);
        *lean_ctor_scalar_cptr(r).add(1) = *lean_ctor_scalar_cptr(env).add(1);
        lean_dec(env);
        r
    };
    let gens = lean_ctor_get(env, CONST_ADDED_GENS);
    lean_ctor_set(env, CONST_ADDED_GENS, lean_box(0));
    lean_inc(next);
    lean_ctor_set(env, CONST_ADDED_GENS, phashmap_insert(gens, n, next));
    lean_dec(lean_ctor_get(env, CONST_GEN));
    lean_ctor_set(env, CONST_GEN, next);
    env
});

/// The entry points defined here, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![l_Lean_Environment_registerConstAdded as *const ()]
}
