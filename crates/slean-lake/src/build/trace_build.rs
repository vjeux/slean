//! `BuildTrace`, the generic trace combinators, the instances and the initializers of
//! `Lake.Build.Trace` (`src/lake/Lake/Build/Trace.lean`); see `trace.rs`.

use super::trace::*;
use slean_leanobj::crosscheck::Shape;
use slean_leanobj::port;
use slean_leanobj::statics::ObjOnce;
use slean_rt::lean::*;
use std::ffi::c_void;

unsafe extern "C" {
    fn l_String_quote(s: Obj) -> Obj;
    fn l_Std_Format_bracket(l: Obj, f: Obj, r: Obj) -> Obj;
    fn l_Array_repr___redArg(inst: Obj, xs: Obj) -> Obj;
}

// ---- BuildTrace (fields: caption, inputs, mtime; scalar hash) --------------------------------

const HASH_OFFSET: u32 = 3 * std::mem::size_of::<*const u8>() as u32;

static EMPTY: ObjOnce = ObjOnce::new();
static MTIME_ZERO: ObjOnce = ObjOnce::new();

unsafe extern "C-unwind" fn mk_empty() -> Obj {
    unsafe { lean_mk_empty_array() }
}

/// `(0 : MTime)`: `⟨0, 0⟩`.
unsafe extern "C-unwind" fn mk_mtime_zero() -> Obj {
    unsafe {
        let t = lean_alloc_ctor(0, 1, 4);
        lean_ctor_set(t, 0, lean_box(0));
        lean_ctor_set_uint32(t, std::mem::size_of::<*const u8>() as u32, 0);
        t
    }
}

/// The persistent `#[]` and `0 : MTime` the constructors share.
unsafe fn empty() -> Obj {
    EMPTY.get(mk_empty)
}
pub(crate) unsafe fn mtime_zero() -> Obj {
    MTIME_ZERO.get(mk_mtime_zero)
}

unsafe fn trace(caption: Obj, inputs: Obj, hash: u64, mtime: Obj) -> Obj {
    unsafe {
        let t = lean_alloc_ctor(0, 3, 8);
        lean_ctor_set(t, 0, caption);
        lean_ctor_set(t, 1, inputs);
        lean_ctor_set(t, 2, mtime);
        lean_ctor_set_uint64(t, HASH_OFFSET, hash);
        t
    }
}

/// `self` with field `i` replaced (in place when `self` is exclusive); consumes `self` and `v`.
unsafe fn set_field(this: Obj, i: u32, v: Obj) -> Obj {
    unsafe {
        let t = if lean_is_exclusive(this) {
            this
        } else {
            let c = trace(
                lean_ctor_get(this, 0),
                lean_ctor_get(this, 1),
                lean_ctor_get_uint64(this, HASH_OFFSET),
                lean_ctor_get(this, 2),
            );
            for j in 0..3 {
                lean_inc(lean_ctor_get(this, j));
            }
            lean_dec(this);
            c
        };
        lean_dec(lean_ctor_get(t, i));
        lean_ctor_set(t, i, v);
        t
    }
}

type FObj2 = unsafe extern "C" fn(Obj, Obj) -> Obj;

macro_rules! trace_fn2 {
    ($sym:ident, $name:literal, |$a:ident, $b:ident| $body:expr) => {
        /// # Safety
        /// Called by Lean with owned arguments.
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $sym($a: Obj, $b: Obj) -> Obj {
            if !port::enabled(MODULE) {
                return unsafe { port::original::<FObj2>(stringify!($sym))($a, $b) };
            }
            port::object(
                MODULE,
                $name,
                Shape::Full,
                &[$a, $b],
                || unsafe { $body },
                || unsafe { port::original::<FObj2>(stringify!($sym))($a, $b) },
            )
        }
    };
}

// `{self with caption}`.
trace_fn2!(
    l_Lake_BuildTrace_withCaption,
    "Lake.BuildTrace.withCaption",
    |caption, this| set_field(this, 0, caption)
);
// `{caption, hash := Hash.nil, mtime}`.
trace_fn2!(
    l_Lake_BuildTrace_ofMTime,
    "Lake.BuildTrace.ofMTime",
    |mtime, caption| {
        let e = empty();
        trace(caption, e, NIL, mtime)
    }
);
// `mix t1 t2`: `t1`'s caption, `t1.inputs.push t2`, mixed hashes, the later time.
trace_fn2!(l_Lake_BuildTrace_mix, "Lake.BuildTrace.mix", |t1, t2| {
    let hash = mix(
        lean_ctor_get_uint64(t1, HASH_OFFSET),
        lean_ctor_get_uint64(t2, HASH_OFFSET),
    );
    let mtime = max_mtime(lean_ctor_get(t1, 2), lean_ctor_get(t2, 2));
    let (caption, inputs) = (lean_ctor_get(t1, 0), lean_ctor_get(t1, 1));
    lean_inc(mtime);
    lean_inc(caption);
    lean_inc(inputs);
    // Released first, so that an exclusive `t1` leaves `inputs` exclusive for the push.
    lean_dec(t1);
    trace(caption, lean_array_push(inputs, t2), hash, mtime)
});

/// `{self with inputs := #[]}`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_BuildTrace_withoutInputs(this: Obj) -> Obj {
    const SYM: &str = "l_Lake_BuildTrace_withoutInputs";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<F1>(SYM)(this) };
    }
    port::object(
        MODULE,
        "Lake.BuildTrace.withoutInputs",
        Shape::Full,
        &[this],
        || unsafe { set_field(this, 1, empty()) },
        || unsafe { port::original::<F1>(SYM)(this) },
    )
}

/// `BuildTrace.nil (caption := "<nil>")`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_BuildTrace_nil(caption: Obj) -> Obj {
    const SYM: &str = "l_Lake_BuildTrace_nil";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<F1>(SYM)(caption) };
    }
    port::object(
        MODULE,
        "Lake.BuildTrace.nil",
        Shape::Full,
        &[caption],
        || unsafe { trace(caption, empty(), NIL, mtime_zero()) },
        || unsafe { port::original::<F1>(SYM)(caption) },
    )
}

/// `BuildTrace.ofHash (hash : Hash) (caption := "<hash>")`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_BuildTrace_ofHash(hash: u64, caption: Obj) -> Obj {
    type F = unsafe extern "C" fn(u64, Obj) -> Obj;
    const SYM: &str = "l_Lake_BuildTrace_ofHash";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<F>(SYM)(hash, caption) };
    }
    port::object(
        MODULE,
        "Lake.BuildTrace.ofHash",
        Shape::Full,
        &[caption],
        || unsafe { trace(caption, empty(), hash, mtime_zero()) },
        || unsafe { port::original::<F>(SYM)(hash, caption) },
    )
}

/// # Safety
/// The boxed calling convention.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_BuildTrace_ofHash___boxed(hash: Obj, caption: Obj) -> Obj {
    unsafe {
        let h = lean_unbox_uint64(hash);
        lean_dec(hash);
        l_Lake_BuildTrace_ofHash(h, caption)
    }
}

/// The derived `Repr BuildTrace`: `{ caption := …, inputs := …, hash := …, mtime := … }`.
unsafe fn repr_trace(t: Obj) -> Obj {
    unsafe {
        let field = |acc: Obj, name: &str, nest: i64, v: Obj, first: bool| -> Obj {
            let acc = if first {
                acc
            } else {
                append(append(acc, text(",")), lean_box(1))
            };
            append(
                append(append(acc, text(name)), text(" := ")),
                nest_group(nest, v),
            )
        };
        let caption = lean_ctor_get(t, 0);
        lean_inc(caption);
        let caption = ctor1_text(l_String_quote(caption));
        let inputs = lean_ctor_get(t, 1);
        lean_inc(inputs);
        let repr_inst =
            lean_alloc_closure(l_Lake_instReprBuildTrace_repr___boxed as *mut c_void, 2, 0);
        let inputs = l_Array_repr___redArg(repr_inst, inputs);
        let hash = l_Lake_instReprHash_repr___redArg(lean_ctor_get_uint64(t, HASH_OFFSET));
        let mtime = l_Lake_MTime_instRepr___aux__1___redArg(lean_ctor_get(t, 2));
        let body = field(lean_box(0), "caption", 11, caption, true);
        let body = field(body, "inputs", 10, inputs, false);
        let body = field(body, "hash", 8, hash, false);
        let body = field(body, "mtime", 9, mtime, false);
        lean_dec(t);
        l_Std_Format_bracket(mk_str(b"{ "), body, mk_str(b" }"))
    }
}

unsafe fn ctor1_text(s: Obj) -> Obj {
    unsafe {
        let r = lean_alloc_ctor(3, 1, 0);
        lean_ctor_set(r, 0, s);
        r
    }
}

/// # Safety
/// Called by Lean with an owned trace.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instReprBuildTrace_repr___redArg(t: Obj) -> Obj {
    unsafe { repr_trace(t) }
}

/// # Safety
/// Called by Lean with an owned trace and a borrowed precedence.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instReprBuildTrace_repr(t: Obj, _prec: Obj) -> Obj {
    unsafe { repr_trace(t) }
}

/// # Safety
/// The boxed calling convention.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instReprBuildTrace_repr___boxed(t: Obj, prec: Obj) -> Obj {
    unsafe {
        let r = repr_trace(t);
        lean_dec(prec);
        r
    }
}

/// `BuildTrace.compute [ToString α] [ComputeHash α m] [MonadLiftT m IO] [GetMTime α] (info : α)
/// : IO BuildTrace`: the caption, the hash (lifted to `IO`) and the time of `info`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_BuildTrace_compute___redArg(
    to_string: Obj,
    compute_hash: Obj,
    lift: Obj,
    get_mtime: Obj,
    info: Obj,
) -> Obj {
    unsafe {
        lean_inc(info);
        let hash = lean_apply_3(
            lift,
            lean_box(0),
            lean_apply_1(compute_hash, info),
            lean_box(0),
        );
        if lean_obj_tag(hash) != 0 {
            lean_dec(to_string);
            lean_dec(get_mtime);
            lean_dec(info);
            return hash;
        }
        let h = lean_unbox_uint64(lean_ctor_get(hash, 0));
        lean_dec(hash);
        lean_inc(info);
        let mtime = lean_apply_2(get_mtime, info, lean_box(0));
        if lean_obj_tag(mtime) != 0 {
            lean_dec(to_string);
            lean_dec(info);
            return mtime;
        }
        let m = lean_ctor_get(mtime, 0);
        lean_inc(m);
        lean_dec(mtime);
        let caption = lean_apply_1(to_string, info);
        lean_io_result_mk_ok(trace(caption, empty(), h, m))
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_BuildTrace_compute(
    _a: Obj,
    _m: Obj,
    i1: Obj,
    i2: Obj,
    i3: Obj,
    i4: Obj,
    info: Obj,
) -> Obj {
    unsafe { l_Lake_BuildTrace_compute___redArg(i1, i2, i3, i4, info) }
}

/// # Safety
/// The boxed calling convention (the world is erased).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_BuildTrace_compute___redArg___boxed(
    i1: Obj,
    i2: Obj,
    i3: Obj,
    i4: Obj,
    info: Obj,
    _w: Obj,
) -> Obj {
    unsafe { l_Lake_BuildTrace_compute___redArg(i1, i2, i3, i4, info) }
}

/// # Safety
/// The boxed calling convention (the world is erased).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_BuildTrace_compute___boxed(
    a: Obj,
    m: Obj,
    i1: Obj,
    i2: Obj,
    i3: Obj,
    i4: Obj,
    info: Obj,
    _w: Obj,
) -> Obj {
    unsafe { l_Lake_BuildTrace_compute(a, m, i1, i2, i3, i4, info) }
}

/// The `ComputeTrace α IO BuildTrace` instance: `⟨compute⟩`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_BuildTrace_instComputeTraceIOOfToStringOfComputeHashOfMonadLiftTOfGetMTime___redArg(
    i1: Obj,
    i2: Obj,
    i3: Obj,
    i4: Obj,
) -> Obj {
    unsafe {
        let c = lean_alloc_closure(l_Lake_BuildTrace_compute___boxed as *mut c_void, 8, 6);
        for (k, v) in [lean_box(0), lean_box(0), i1, i2, i3, i4]
            .into_iter()
            .enumerate()
        {
            lean_closure_set(c, k as u32, v);
        }
        c
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_BuildTrace_instComputeTraceIOOfToStringOfComputeHashOfMonadLiftTOfGetMTime(
    _a: Obj,
    _m: Obj,
    i1: Obj,
    i2: Obj,
    i3: Obj,
    i4: Obj,
) -> Obj {
    unsafe {
        l_Lake_BuildTrace_instComputeTraceIOOfToStringOfComputeHashOfMonadLiftTOfGetMTime___redArg(
            i1, i2, i3, i4,
        )
    }
}

/// `checkAgainstHash [CheckExists i] (info : i) (hash : Hash) (self : BuildTrace) : BaseIO Bool`:
/// `pure (hash == self.hash) <&&> checkExists info`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_BuildTrace_checkAgainstHash___redArg(
    inst: Obj,
    info: Obj,
    hash: u64,
    this: Obj,
) -> u8 {
    unsafe {
        if hash != lean_ctor_get_uint64(this, HASH_OFFSET) {
            lean_dec(inst);
            lean_dec(info);
            return 0;
        }
        let r = lean_apply_2(inst, info, lean_box(0));
        let b = lean_unbox(r) as u8;
        lean_dec(r);
        b
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_BuildTrace_checkAgainstHash(
    _i: Obj,
    inst: Obj,
    info: Obj,
    hash: u64,
    this: Obj,
) -> u8 {
    unsafe { l_Lake_BuildTrace_checkAgainstHash___redArg(inst, info, hash, this) }
}

/// # Safety
/// The boxed calling convention (the world is erased).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_BuildTrace_checkAgainstHash___redArg___boxed(
    inst: Obj,
    info: Obj,
    hash: Obj,
    this: Obj,
    _w: Obj,
) -> Obj {
    unsafe {
        let h = lean_unbox_uint64(hash);
        lean_dec(hash);
        let r = l_Lake_BuildTrace_checkAgainstHash___redArg(inst, info, h, this);
        lean_dec(this);
        lean_box(r as usize)
    }
}

/// # Safety
/// The boxed calling convention (the world is erased).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_BuildTrace_checkAgainstHash___boxed(
    i: Obj,
    inst: Obj,
    info: Obj,
    hash: Obj,
    this: Obj,
    _w: Obj,
) -> Obj {
    unsafe {
        let h = lean_unbox_uint64(hash);
        lean_dec(hash);
        let r = l_Lake_BuildTrace_checkAgainstHash(i, inst, info, h, this);
        lean_dec(this);
        lean_box(r as usize)
    }
}

/// `checkAgainstTime [GetMTime i] (info : i) (self : BuildTrace)`: `self.mtime.checkUpToDate info`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_BuildTrace_checkAgainstTime___redArg(
    inst: Obj,
    info: Obj,
    this: Obj,
) -> u8 {
    unsafe { l_Lake_MTime_checkUpToDate___redArg(inst, info, lean_ctor_get(this, 2)) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_BuildTrace_checkAgainstTime(
    _i: Obj,
    inst: Obj,
    info: Obj,
    this: Obj,
) -> u8 {
    unsafe { l_Lake_BuildTrace_checkAgainstTime___redArg(inst, info, this) }
}

/// # Safety
/// The boxed calling convention (the world is erased).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_BuildTrace_checkAgainstTime___redArg___boxed(
    inst: Obj,
    info: Obj,
    this: Obj,
    _w: Obj,
) -> Obj {
    unsafe {
        let r = l_Lake_BuildTrace_checkAgainstTime___redArg(inst, info, this);
        lean_dec(this);
        lean_box(r as usize)
    }
}

/// # Safety
/// The boxed calling convention (the world is erased).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_BuildTrace_checkAgainstTime___boxed(
    i: Obj,
    inst: Obj,
    info: Obj,
    this: Obj,
    _w: Obj,
) -> Obj {
    unsafe {
        let r = l_Lake_BuildTrace_checkAgainstTime(i, inst, info, this);
        lean_dec(this);
        lean_box(r as usize)
    }
}

/// This file's entry points (see `trace_generic::entry_points`).
pub(crate) fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lake_BuildTrace_withCaption as *const (),
        l_Lake_BuildTrace_ofMTime as *const (),
        l_Lake_BuildTrace_mix as *const (),
        l_Lake_BuildTrace_withoutInputs as *const (),
        l_Lake_BuildTrace_nil as *const (),
        l_Lake_BuildTrace_ofHash as *const (),
        l_Lake_BuildTrace_ofHash___boxed as *const (),
        l_Lake_instReprBuildTrace_repr___redArg as *const (),
        l_Lake_instReprBuildTrace_repr as *const (),
        l_Lake_instReprBuildTrace_repr___boxed as *const (),
        l_Lake_BuildTrace_compute___redArg as *const (),
        l_Lake_BuildTrace_compute as *const (),
        l_Lake_BuildTrace_compute___redArg___boxed as *const (),
        l_Lake_BuildTrace_compute___boxed as *const (),
        l_Lake_BuildTrace_instComputeTraceIOOfToStringOfComputeHashOfMonadLiftTOfGetMTime___redArg
            as *const (),
        l_Lake_BuildTrace_instComputeTraceIOOfToStringOfComputeHashOfMonadLiftTOfGetMTime
            as *const (),
        l_Lake_BuildTrace_checkAgainstHash___redArg as *const (),
        l_Lake_BuildTrace_checkAgainstHash as *const (),
        l_Lake_BuildTrace_checkAgainstHash___redArg___boxed as *const (),
        l_Lake_BuildTrace_checkAgainstHash___boxed as *const (),
        l_Lake_BuildTrace_checkAgainstTime___redArg as *const (),
        l_Lake_BuildTrace_checkAgainstTime as *const (),
        l_Lake_BuildTrace_checkAgainstTime___redArg___boxed as *const (),
        l_Lake_BuildTrace_checkAgainstTime___boxed as *const (),
    ]
}
