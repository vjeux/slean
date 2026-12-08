//! The trace classes' generic combinators and the instances of `Lake.Build.Trace`
//! (`src/lake/Lake/Build/Trace.lean`), and the module's initializers; see `trace.rs`.
//!
//! Single-method classes are represented by their method (a closure), `Monad` by its structure
//! (`toApplicative` holds `toPure` as field 1, `toBind` is field 1 of the monad), and type
//! arguments by `box(0)`, as in Lean's compiled code.

use super::trace::*;
use slean_leanobj::statics::{StaticClosure, SyncPtr};
use slean_rt::lean::*;
use std::ffi::c_void;

unsafe extern "C" {
    fn l_List_foldl___redArg(f: Obj, init: Obj, l: Obj) -> Obj;
    fn l_List_foldlM___redArg(monad: Obj, f: Obj, init: Obj, l: Obj) -> Obj;
    fn l_Array_foldlMUnsafe___redArg(
        monad: Obj,
        f: Obj,
        init: Obj,
        a: Obj,
        start: Obj,
        stop: Obj,
    ) -> Obj;
    fn l_instMonadLiftT___redArg___lam__0___boxed(a: Obj, x: Obj) -> Obj;
}

/// `mixTraceList [MixTrace τ] [NilTrace τ] (traces : List τ) : τ`: `traces.foldl mixTrace nilTrace`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_mixTraceList___redArg(mix: Obj, nil: Obj, traces: Obj) -> Obj {
    unsafe { l_List_foldl___redArg(mix, nil, traces) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_mixTraceList(_t: Obj, mix: Obj, nil: Obj, traces: Obj) -> Obj {
    unsafe { l_List_foldl___redArg(mix, nil, traces) }
}

/// `mixTraceArray [MixTrace τ] [NilTrace τ] (traces : Array τ) : τ`, left to right.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_mixTraceArray___redArg(mix: Obj, nil: Obj, traces: Obj) -> Obj {
    unsafe {
        let mut acc = nil;
        for i in 0..lean_array_size(traces) {
            let t = lean_array_get_core(traces, i);
            lean_inc(t);
            lean_inc(mix);
            acc = lean_apply_2(mix, acc, t);
        }
        lean_dec(traces);
        lean_dec(mix);
        acc
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_mixTraceArray(_t: Obj, mix: Obj, nil: Obj, traces: Obj) -> Obj {
    unsafe { l_Lake_mixTraceArray___redArg(mix, nil, traces) }
}

/// `computeTrace [ComputeTrace α m τ] [MonadLiftT m n] (a : α) : n τ`:
/// `liftM (ComputeTrace.computeTrace a)`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_computeTrace___redArg(compute: Obj, lift: Obj, a: Obj) -> Obj {
    unsafe { lean_apply_2(lift, lean_box(0), lean_apply_1(compute, a)) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_computeTrace(
    _a: Obj,
    _m: Obj,
    _n: Obj,
    _t: Obj,
    compute: Obj,
    lift: Obj,
    a: Obj,
) -> Obj {
    unsafe { l_Lake_computeTrace___redArg(compute, lift, a) }
}

/// `computeHash [ComputeHash α m] [MonadLiftT m n] (a : α) : n Hash`: the same, for hashes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_computeHash___redArg(compute: Obj, lift: Obj, a: Obj) -> Obj {
    unsafe { lean_apply_2(lift, lean_box(0), lean_apply_1(compute, a)) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_computeHash(
    _a: Obj,
    _m: Obj,
    _n: Obj,
    compute: Obj,
    lift: Obj,
    a: Obj,
) -> Obj {
    unsafe { l_Lake_computeHash___redArg(compute, lift, a) }
}

/// `inhabitedOfNilTrace [NilTrace α] : Inhabited α := ⟨nilTrace⟩`: the nil trace itself.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_inhabitedOfNilTrace___redArg(nil: Obj) -> Obj {
    unsafe {
        lean_inc(nil);
        nil
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_inhabitedOfNilTrace(_a: Obj, nil: Obj) -> Obj {
    unsafe { l_Lake_inhabitedOfNilTrace___redArg(nil) }
}

/// # Safety
/// The boxed calling convention.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_inhabitedOfNilTrace___redArg___boxed(nil: Obj) -> Obj {
    unsafe {
        let r = l_Lake_inhabitedOfNilTrace___redArg(nil);
        lean_dec(nil);
        r
    }
}

/// # Safety
/// The boxed calling convention.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_inhabitedOfNilTrace___boxed(a: Obj, nil: Obj) -> Obj {
    unsafe {
        let r = l_Lake_inhabitedOfNilTrace(a, nil);
        lean_dec(nil);
        r
    }
}

/// `ComputeTrace α m Hash` from `ComputeHash α m`: the same method.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instComputeTraceHashOfComputeHash___redArg(inst: Obj) -> Obj {
    unsafe {
        lean_inc(inst);
        inst
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instComputeTraceHashOfComputeHash(
    _a: Obj,
    _m: Obj,
    inst: Obj,
) -> Obj {
    unsafe { l_Lake_instComputeTraceHashOfComputeHash___redArg(inst) }
}

/// # Safety
/// The boxed calling convention.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instComputeTraceHashOfComputeHash___redArg___boxed(
    inst: Obj,
) -> Obj {
    unsafe {
        let r = l_Lake_instComputeTraceHashOfComputeHash___redArg(inst);
        lean_dec(inst);
        r
    }
}

/// # Safety
/// The boxed calling convention.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instComputeTraceHashOfComputeHash___boxed(
    a: Obj,
    m: Obj,
    inst: Obj,
) -> Obj {
    unsafe {
        let r = l_Lake_instComputeTraceHashOfComputeHash(a, m, inst);
        lean_dec(inst);
        r
    }
}

unsafe fn closure(f: *const c_void, arity: u32, fixed: &[Obj]) -> Obj {
    unsafe {
        let c = lean_alloc_closure(f as *mut c_void, arity, fixed.len() as u32);
        for (i, &v) in fixed.iter().enumerate() {
            lean_closure_set(c, i as u32, v);
        }
        c
    }
}

/// `ComputeHash α Id` from `Hashable α`: `⟨Hash.ofHashable⟩`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instComputeHashIdOfHashable___redArg(inst: Obj) -> Obj {
    unsafe {
        closure(
            l_Lake_Hash_ofHashable___boxed as *const c_void,
            3,
            &[lean_box(0), inst],
        )
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instComputeHashIdOfHashable(_a: Obj, inst: Obj) -> Obj {
    unsafe { l_Lake_instComputeHashIdOfHashable___redArg(inst) }
}

/// The step of `computeListTrace`/`computeArrayTrace`:
/// `fun ts t => return mixTrace ts (← computeTrace t)`, with the instances fixed.
unsafe extern "C" fn trace_step(
    pure: Obj,
    bind: Obj,
    mix: Obj,
    compute: Obj,
    lift: Obj,
    ts: Obj,
    t: Obj,
) -> Obj {
    unsafe {
        let x = l_Lake_computeTrace___redArg(compute, lift, t);
        let k = closure(trace_mix_pure as *const c_void, 4, &[pure, mix, ts]);
        lean_apply_4(bind, lean_box(0), lean_box(0), x, k)
    }
}

/// `fun x => pure (mixTrace ts x)`.
unsafe extern "C" fn trace_mix_pure(pure: Obj, mix: Obj, ts: Obj, x: Obj) -> Obj {
    unsafe { lean_apply_2(pure, lean_box(0), lean_apply_2(mix, ts, x)) }
}

/// The step closure over the monad `monad` (borrowed) and the instances (owned).
unsafe fn step_closure(monad: Obj, mix: Obj, compute: Obj, lift: Obj) -> Obj {
    unsafe {
        let pure = lean_ctor_get(lean_ctor_get(monad, 0), 1);
        let bind = lean_ctor_get(monad, 1);
        lean_inc(pure);
        lean_inc(bind);
        closure(
            trace_step as *const c_void,
            7,
            &[pure, bind, mix, compute, lift],
        )
    }
}

/// `computeListTrace [MixTrace τ] [NilTrace τ] [ComputeTrace α m τ] [MonadLiftT m n] [Monad n]
/// (as : List α) : n τ`: `as.foldlM (fun ts t => return mixTrace ts (← computeTrace t)) nilTrace`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_computeListTrace___redArg(
    mix: Obj,
    nil: Obj,
    compute: Obj,
    lift: Obj,
    monad: Obj,
    xs: Obj,
) -> Obj {
    unsafe {
        let f = step_closure(monad, mix, compute, lift);
        l_List_foldlM___redArg(monad, f, nil, xs)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_computeListTrace(
    _t: Obj,
    _a: Obj,
    _m: Obj,
    mix: Obj,
    nil: Obj,
    compute: Obj,
    _n: Obj,
    lift: Obj,
    monad: Obj,
    xs: Obj,
) -> Obj {
    unsafe { l_Lake_computeListTrace___redArg(mix, nil, compute, lift, monad, xs) }
}

/// `computeArrayTrace`: the same over an `Array`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_computeArrayTrace___redArg(
    mix: Obj,
    nil: Obj,
    compute: Obj,
    lift: Obj,
    monad: Obj,
    xs: Obj,
) -> Obj {
    unsafe {
        let stop = lean_usize_to_nat(lean_array_size(xs));
        let f = step_closure(monad, mix, compute, lift);
        let r = l_Array_foldlMUnsafe___redArg(monad, f, nil, xs, lean_box(0), stop);
        lean_dec(stop);
        r
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_computeArrayTrace(
    _t: Obj,
    _a: Obj,
    _m: Obj,
    mix: Obj,
    nil: Obj,
    compute: Obj,
    _n: Obj,
    lift: Obj,
    monad: Obj,
    xs: Obj,
) -> Obj {
    unsafe { l_Lake_computeArrayTrace___redArg(mix, nil, compute, lift, monad, xs) }
}

/// `MonadLiftT m m`'s lift (`instMonadLiftT`'s refl case), as the compiled module uses it.
static LIFT_REFL: StaticClosure = StaticClosure::new(
    l_instMonadLiftT___redArg___lam__0___boxed as *const c_void,
    2,
);

/// `computeArrayHash [ComputeHash α m] [Monad m] (as : Array α) : m Hash := computeArrayTrace as`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_computeArrayHash___redArg(
    compute: Obj,
    monad: Obj,
    xs: Obj,
) -> Obj {
    unsafe {
        let mix = l_Lake_Hash_instMixTrace.0 as Obj;
        lean_inc(mix);
        lean_inc(monad);
        let r = l_Lake_computeArrayTrace___redArg(
            mix,
            lean_box_uint64(NIL),
            compute,
            LIFT_REFL.get(),
            monad,
            xs,
        );
        lean_dec(monad);
        r
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_computeArrayHash(
    _a: Obj,
    _m: Obj,
    compute: Obj,
    monad: Obj,
    xs: Obj,
) -> Obj {
    unsafe { l_Lake_computeArrayHash___redArg(compute, monad, xs) }
}

/// `ComputeTrace (List α) m τ`: `⟨computeListTrace⟩` (with `n := m`).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instComputeTraceListOfMonad___redArg(
    mix: Obj,
    nil: Obj,
    compute: Obj,
    monad: Obj,
) -> Obj {
    unsafe {
        let b = lean_box(0);
        let f = l_Lake_computeListTrace as *const c_void;
        closure(
            f,
            10,
            &[b, b, b, mix, nil, compute, b, LIFT_REFL.get(), monad],
        )
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instComputeTraceListOfMonad(
    _t: Obj,
    _a: Obj,
    _m: Obj,
    mix: Obj,
    nil: Obj,
    compute: Obj,
    monad: Obj,
) -> Obj {
    unsafe { l_Lake_instComputeTraceListOfMonad___redArg(mix, nil, compute, monad) }
}

/// `ComputeTrace (Array α) m τ`: `⟨computeArrayTrace⟩`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instComputeTraceArrayOfMonad___redArg(
    mix: Obj,
    nil: Obj,
    compute: Obj,
    monad: Obj,
) -> Obj {
    unsafe {
        let b = lean_box(0);
        let f = l_Lake_computeArrayTrace as *const c_void;
        closure(
            f,
            10,
            &[b, b, b, mix, nil, compute, b, LIFT_REFL.get(), monad],
        )
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instComputeTraceArrayOfMonad(
    _t: Obj,
    _a: Obj,
    _m: Obj,
    mix: Obj,
    nil: Obj,
    compute: Obj,
    monad: Obj,
) -> Obj {
    unsafe { l_Lake_instComputeTraceArrayOfMonad___redArg(mix, nil, compute, monad) }
}

/// `ComputeHash (Array α) m`: `⟨computeArrayHash⟩`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instComputeHashArrayOfMonad___redArg(
    compute: Obj,
    monad: Obj,
) -> Obj {
    unsafe {
        let b = lean_box(0);
        closure(
            l_Lake_computeArrayHash as *const c_void,
            5,
            &[b, b, compute, monad],
        )
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instComputeHashArrayOfMonad(
    _a: Obj,
    _m: Obj,
    compute: Obj,
    monad: Obj,
) -> Obj {
    unsafe { l_Lake_instComputeHashArrayOfMonad___redArg(compute, monad) }
}

// ---- Instances: static objects of the compiled module, shared with the original ---------------

macro_rules! aliases {
    ($($name:ident),* $(,)?) => {
        $(
            #[unsafe(no_mangle)]
            pub static mut $name: SyncPtr = SyncPtr::boxed(0);
        )*
        /// The aliases' addresses, for [`entry_points`].
        fn alias_addresses() -> Vec<*const ()> {
            vec![$(&raw const $name as *const ()),*]
        }
    };
}

aliases!(
    l_Lake_instCheckExistsFilePath,
    l_Lake_instReprHash,
    l_Lake_Hash_instHashable,
    l_Lake_Hash_instMixTrace,
    l_Lake_Hash_instToString,
    l_Lake_Hash_instToJson,
    l_Lake_Hash_instFromJson,
    l_Lake_instComputeHashFilePathIO,
    l_Lake_instCoeTextFilePathFilePath,
    l_Lake_instComputeHashTextFilePathIO,
    l_Lake_instToStringTextFilePath,
    l_Lake_computeArrayHash___redArg___boxed__const__1,
    l_Lake_MTime_instBEq,
    l_Lake_MTime_instRepr,
    l_Lake_MTime_instOrd,
    l_Lake_MTime_instMin,
    l_Lake_MTime_instMax,
    l_Lake_MTime_instMixTrace,
    l_Lake_instGetMTimeFilePath,
    l_Lake_instGetMTimeTextFilePath,
    l_Lake_instReprBuildTrace,
    l_Lake_BuildTrace_instCoeHash,
    l_Lake_BuildTrace_instCoeMTime,
    l_Lake_BuildTrace_instMixTrace,
);

/// The module's initializer-set globals.
#[unsafe(no_mangle)]
pub static mut l_Lake_MTime_instOfNat: Obj = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lake_MTime_instLT: Obj = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lake_MTime_instLE: Obj = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lake_MTime_instNilTrace: Obj = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lake_BuildTrace_instNilTrace: Obj = std::ptr::null_mut();

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lake_Build_Trace, meta_initialize_Lake_Build_Trace, initialize_Lake_Build_Trace;
    imports: [
        Lean_Data_Json: runtime_initialize_Lean_Data_Json, initialize_Lean_Data_Json,
        Init_Data_Nat_Fold: runtime_initialize_Init_Data_Nat_Fold, initialize_Init_Data_Nat_Fold,
        Lake_Util_String: runtime_initialize_Lake_Util_String, initialize_Lake_Util_String,
        Init_Data_String_Search: runtime_initialize_Init_Data_String_Search, initialize_Init_Data_String_Search,
        Init_Data_String_Extra: runtime_initialize_Init_Data_String_Extra, initialize_Init_Data_String_Extra,
        Init_Data_Option_Coe: runtime_initialize_Init_Data_Option_Coe, initialize_Init_Data_Option_Coe,
    ];
    globals: [
        l_Lake_MTime_instOfNat,
        l_Lake_MTime_instLT,
        l_Lake_MTime_instLE,
        l_Lake_MTime_instNilTrace,
        l_Lake_BuildTrace_instNilTrace,
    ];
    aliases: [
        l_Lake_instCheckExistsFilePath,
        l_Lake_instReprHash,
        l_Lake_Hash_instHashable,
        l_Lake_Hash_instMixTrace,
        l_Lake_Hash_instToString,
        l_Lake_Hash_instToJson,
        l_Lake_Hash_instFromJson,
        l_Lake_instComputeHashFilePathIO,
        l_Lake_instCoeTextFilePathFilePath,
        l_Lake_instComputeHashTextFilePathIO,
        l_Lake_instToStringTextFilePath,
        l_Lake_computeArrayHash___redArg___boxed__const__1,
        l_Lake_MTime_instBEq,
        l_Lake_MTime_instRepr,
        l_Lake_MTime_instOrd,
        l_Lake_MTime_instMin,
        l_Lake_MTime_instMax,
        l_Lake_MTime_instMixTrace,
        l_Lake_instGetMTimeFilePath,
        l_Lake_instGetMTimeTextFilePath,
        l_Lake_instReprBuildTrace,
        l_Lake_BuildTrace_instCoeHash,
        l_Lake_BuildTrace_instCoeMTime,
        l_Lake_BuildTrace_instMixTrace,
    ];
    runtime: |_| unsafe {
        slean_leanobj::port::without_heartbeat_budget(MODULE);
        // `0 : MTime` (`instOfNat`, `instNilTrace`), the LT/LE instances (proofs, erased) and
        // `BuildTrace.nil`.
        let zero = super::trace_build::mtime_zero();
        l_Lake_MTime_instOfNat = zero;
        l_Lake_MTime_instNilTrace = zero;
        l_Lake_MTime_instLT = lean_box(0);
        l_Lake_MTime_instLE = lean_box(0);
        let nil = super::trace_build::l_Lake_BuildTrace_nil(mk_str(b"<nil>"));
        lean_mark_persistent(nil);
        l_Lake_BuildTrace_instNilTrace = nil;
        None
    };
    meta: |_| None;
}

/// Every entry point of the port, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = alias_addresses();
    v.extend([
        &raw const l_Lake_MTime_instOfNat as *const (),
        &raw const l_Lake_MTime_instLT as *const (),
        &raw const l_Lake_MTime_instLE as *const (),
        &raw const l_Lake_MTime_instNilTrace as *const (),
        &raw const l_Lake_BuildTrace_instNilTrace as *const (),
        runtime_initialize_Lake_Build_Trace as *const (),
        meta_initialize_Lake_Build_Trace as *const (),
        initialize_Lake_Build_Trace as *const (),
        l_Lake_mixTraceList___redArg as *const (),
        l_Lake_mixTraceList as *const (),
        l_Lake_mixTraceArray___redArg as *const (),
        l_Lake_mixTraceArray as *const (),
        l_Lake_computeTrace___redArg as *const (),
        l_Lake_computeTrace as *const (),
        l_Lake_computeHash___redArg as *const (),
        l_Lake_computeHash as *const (),
        l_Lake_inhabitedOfNilTrace___redArg as *const (),
        l_Lake_inhabitedOfNilTrace as *const (),
        l_Lake_inhabitedOfNilTrace___redArg___boxed as *const (),
        l_Lake_inhabitedOfNilTrace___boxed as *const (),
        l_Lake_instComputeTraceHashOfComputeHash___redArg as *const (),
        l_Lake_instComputeTraceHashOfComputeHash as *const (),
        l_Lake_instComputeTraceHashOfComputeHash___redArg___boxed as *const (),
        l_Lake_instComputeTraceHashOfComputeHash___boxed as *const (),
        l_Lake_instComputeHashIdOfHashable___redArg as *const (),
        l_Lake_instComputeHashIdOfHashable as *const (),
        l_Lake_computeListTrace___redArg as *const (),
        l_Lake_computeListTrace as *const (),
        l_Lake_computeArrayTrace___redArg as *const (),
        l_Lake_computeArrayTrace as *const (),
        l_Lake_computeArrayHash___redArg as *const (),
        l_Lake_computeArrayHash as *const (),
        l_Lake_instComputeTraceListOfMonad___redArg as *const (),
        l_Lake_instComputeTraceListOfMonad as *const (),
        l_Lake_instComputeTraceArrayOfMonad___redArg as *const (),
        l_Lake_instComputeTraceArrayOfMonad as *const (),
        l_Lake_instComputeHashArrayOfMonad___redArg as *const (),
        l_Lake_instComputeHashArrayOfMonad as *const (),
    ]);
    v.extend(super::trace::entry_points());
    v.extend(super::trace_build::entry_points());
    v
}
