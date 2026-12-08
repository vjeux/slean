//! Port of Lean v4.36.0's `src/Lean/InternalExceptionId.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): the registry of internal exception ids (`registerInternalExceptionId`), kept in
//! the `IO.Ref` `internalExceptionsRef` that the module's runtime initializer creates.

unsafe extern "C-unwind" {
    // `IO.userError`'s export (`src/Init/System/IOError.lean`): consumes the message.
    fn lean_mk_io_user_error(s: *mut lean_object) -> *mut lean_object;
}
use slean_leanobj::port;
use slean_leanobj::statics::{ObjOnce, StaticArray, StaticClosure, StaticString, SyncPtr};
use slean_rt::lean::*;
use std::ffi::c_void;

const MODULE: &str = "Lean.InternalExceptionId";

unsafe extern "C" {
    // `Init` (stays Lean).
    fn l_Nat_reprFast(n: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(
        n: *mut lean_object,
        escape: u8,
    ) -> *mut lean_object;
}

/// `instInhabitedInternalExceptionId.default` and `instInhabitedInternalExceptionId` (`⟨0⟩`).
#[unsafe(no_mangle)]
pub static mut l_Lean_instInhabitedInternalExceptionId_default: *mut lean_object =
    std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_instInhabitedInternalExceptionId: *mut lean_object = std::ptr::null_mut();

/// `instBEqInternalExceptionId.beq`: both borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_instBEqInternalExceptionId_beq(
    a: *mut lean_object,
    b: *mut lean_object,
) -> u8 {
    unsafe { lean_nat_dec_eq(a, b) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_instBEqInternalExceptionId_beq___boxed(
    a: *mut lean_object,
    b: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let r = l_Lean_instBEqInternalExceptionId_beq(a, b);
        lean_dec(b);
        lean_dec(a);
        lean_box(r as usize)
    }
}

static BEQ: StaticClosure = StaticClosure::new(
    l_Lean_instBEqInternalExceptionId_beq___boxed as *const c_void,
    2,
);

/// `instBEqInternalExceptionId`: the closure of `beq`'s boxed entry point.
#[unsafe(no_mangle)]
pub static mut l_Lean_instBEqInternalExceptionId: SyncPtr =
    SyncPtr(&BEQ as *const StaticClosure as *const lean_object);

static EMPTY: StaticArray<0> = StaticArray::new([]);

/// The `builtin_initialize internalExceptionsRef : IO.Ref (Array Name) ← IO.mkRef #[]` action.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_InternalExceptionId_0__Lean_initFn_00___x40_Lean_InternalExceptionId_3474817028____hygCtx___hyg_2_()
-> *mut lean_object {
    unsafe { io_ok(lean_st_mk_ref(EMPTY.get())) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_InternalExceptionId_0__Lean_initFn_00___x40_Lean_InternalExceptionId_3474817028____hygCtx___hyg_2____boxed(
    _world: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        l___private_Lean_InternalExceptionId_0__Lean_initFn_00___x40_Lean_InternalExceptionId_3474817028____hygCtx___hyg_2_()
    }
}

/// `internalExceptionsRef`.
#[unsafe(no_mangle)]
pub static mut l_Lean_internalExceptionsRef: *mut lean_object = std::ptr::null_mut();

/// `IO` results as the compiler builds them.
unsafe fn io_ok(v: *mut lean_object) -> *mut lean_object {
    unsafe {
        let r = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(r, 0, v);
        r
    }
}

unsafe fn io_error(e: *mut lean_object) -> *mut lean_object {
    unsafe {
        let r = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(r, 0, e);
        r
    }
}

/// `Array.contains` specialized to names: both borrowed.
unsafe fn contains(names: *mut lean_object, name: *mut lean_object) -> bool {
    unsafe {
        let n = lean_array_size(names);
        (0..n).any(|i| lean_name_eq(name, lean_array_get_core(names, i)) != 0)
    }
}

static ALREADY_USED_0: StaticString<33> =
    slean_leanobj::static_string!("invalid internal exception id, '");
static ALREADY_USED_1: StaticString<24> = slean_leanobj::static_string!("' has already been used");

/// `registerInternalExceptionId (name : Name) : IO InternalExceptionId`: `name` owned.
fn register(name: *mut lean_object) -> *mut lean_object {
    unsafe {
        let r = l_Lean_internalExceptionsRef;
        let names = lean_st_ref_get(r);
        if !contains(names, name) {
            let id = lean_array_get_size(names);
            lean_dec(names);
            let names = lean_st_ref_take(r);
            let names = lean_array_push(names, name);
            lean_st_ref_put(r, names);
            io_ok(id)
        } else {
            lean_dec(names);
            let s = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(name, 1);
            let msg = lean_string_append(ALREADY_USED_0.get(), s);
            lean_dec_ref(s);
            let msg = lean_string_append(msg, ALREADY_USED_1.get());
            io_error(lean_mk_io_user_error(msg))
        }
    }
}

type FnObj1 = unsafe extern "C" fn(*mut lean_object) -> *mut lean_object;

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_registerInternalExceptionId(
    name: *mut lean_object,
) -> *mut lean_object {
    const SYM: &str = "l_Lean_registerInternalExceptionId";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnObj1>(SYM)(name) };
    }
    // Not cross-checked: registering twice would find the name already registered.
    register(name)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_registerInternalExceptionId___boxed(
    name: *mut lean_object,
    _world: *mut lean_object,
) -> *mut lean_object {
    unsafe { l_Lean_registerInternalExceptionId(name) }
}

static TO_STRING_0: StaticString<21> = slean_leanobj::static_string!("internal exception #");

/// `InternalExceptionId.toString (id) : String`: `id` owned.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_InternalExceptionId_toString(
    id: *mut lean_object,
) -> *mut lean_object {
    const SYM: &str = "l_Lean_InternalExceptionId_toString";
    let rust = || unsafe {
        let s = l_Nat_reprFast(id);
        let r = lean_string_append(TO_STRING_0.get(), s);
        lean_dec_ref(s);
        r
    };
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnObj1>(SYM)(id) };
    }
    port::object(
        MODULE,
        "Lean.InternalExceptionId.toString",
        slean_leanobj::crosscheck::Shape::Full,
        &[id],
        rust,
        || unsafe { port::original::<FnObj1>(SYM)(id) },
    )
}

static INVALID_ID: StaticString<30> =
    slean_leanobj::static_string!("invalid internal exception id");
static INVALID_ID_ERROR: ObjOnce = ObjOnce::new();

unsafe extern "C-unwind" fn invalid_id_error() -> *mut lean_object {
    unsafe { lean_mk_io_user_error(INVALID_ID.get()) }
}

/// `InternalExceptionId.getName (id) : IO Name`: `id` borrowed.
fn get_name(id: *mut lean_object) -> *mut lean_object {
    unsafe {
        let names = lean_st_ref_get(l_Lean_internalExceptionsRef);
        let size = lean_array_get_size(names);
        if lean_nat_dec_lt(id, size) == 0 {
            lean_dec(names);
            io_error(INVALID_ID_ERROR.get(invalid_id_error))
        } else {
            let name = lean_array_fget(names, id);
            lean_dec(names);
            io_ok(name)
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_InternalExceptionId_getName(
    id: *mut lean_object,
) -> *mut lean_object {
    const SYM: &str = "l_Lean_InternalExceptionId_getName";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnObj1>(SYM)(id) };
    }
    port::object(
        MODULE,
        "Lean.InternalExceptionId.getName",
        slean_leanobj::crosscheck::Shape::Full,
        &[],
        || get_name(id),
        || unsafe { port::original::<FnObj1>(SYM)(id) },
    )
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_InternalExceptionId_getName___boxed(
    id: *mut lean_object,
    _world: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let r = l_Lean_InternalExceptionId_getName(id);
        lean_dec(id);
        r
    }
}

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_InternalExceptionId, meta_initialize_Lean_InternalExceptionId, initialize_Lean_InternalExceptionId;
    imports: [
        Init_System_IO: runtime_initialize_Init_System_IO, initialize_Init_System_IO,
        Init_Data_ToString_Name: runtime_initialize_Init_Data_ToString_Name, initialize_Init_Data_ToString_Name,
        Init_Data_ToString_Macro: runtime_initialize_Init_Data_ToString_Macro, initialize_Init_Data_ToString_Macro,
    ];
    globals: [l_Lean_instInhabitedInternalExceptionId_default, l_Lean_instInhabitedInternalExceptionId, l_Lean_internalExceptionsRef];
    aliases: [l_Lean_instBEqInternalExceptionId];
    runtime: |_| unsafe {
        l_Lean_instInhabitedInternalExceptionId_default = lean_unsigned_to_nat(0);
        lean_mark_persistent(l_Lean_instInhabitedInternalExceptionId_default);
        l_Lean_instInhabitedInternalExceptionId = lean_unsigned_to_nat(0);
        lean_mark_persistent(l_Lean_instInhabitedInternalExceptionId);
        let res = l___private_Lean_InternalExceptionId_0__Lean_initFn_00___x40_Lean_InternalExceptionId_3474817028____hygCtx___hyg_2_();
        if lean_io_result_is_error(res) {
            return Some(res);
        }
        l_Lean_internalExceptionsRef = lean_io_result_get_value(res);
        lean_mark_persistent(l_Lean_internalExceptionsRef);
        lean_dec_ref(res);
        None
    };
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> [*const (); 16] {
    [
        &raw const l_Lean_instInhabitedInternalExceptionId_default as *const (),
        &raw const l_Lean_instInhabitedInternalExceptionId as *const (),
        l_Lean_instBEqInternalExceptionId_beq as *const (),
        l_Lean_instBEqInternalExceptionId_beq___boxed as *const (),
        &raw const l_Lean_instBEqInternalExceptionId as *const (),
        l___private_Lean_InternalExceptionId_0__Lean_initFn_00___x40_Lean_InternalExceptionId_3474817028____hygCtx___hyg_2_ as *const (),
        l___private_Lean_InternalExceptionId_0__Lean_initFn_00___x40_Lean_InternalExceptionId_3474817028____hygCtx___hyg_2____boxed as *const (),
        &raw const l_Lean_internalExceptionsRef as *const (),
        l_Lean_registerInternalExceptionId as *const (),
        l_Lean_registerInternalExceptionId___boxed as *const (),
        l_Lean_InternalExceptionId_toString as *const (),
        l_Lean_InternalExceptionId_getName as *const (),
        l_Lean_InternalExceptionId_getName___boxed as *const (),
        runtime_initialize_Lean_InternalExceptionId as *const (),
        meta_initialize_Lean_InternalExceptionId as *const (),
        initialize_Lean_InternalExceptionId as *const (),
    ]
}
