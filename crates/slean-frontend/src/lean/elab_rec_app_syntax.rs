//! Port of Lean v4.36.0's `src/Lean/Elab/RecAppSyntax.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): the syntax of a recursive application, detached from the input string and stored
//! in an `MData` around it (`mkRecAppWithSyntax`, `getRecAppSyntax?`, `MData.isRecApp`,
//! `hasRecAppSyntax`).

use slean_leanobj::compiled::{O, build, free, take};
use slean_leanobj::port;
use slean_leanobj::statics::{StaticCtor, StaticString, SyncPtr};
use slean_rt::lean::*;

const MODULE: &str = "Lean.Elab.RecAppSyntax";

unsafe extern "C" {
    // `Lean.Data.KVMap`, `Lean.Syntax`, `Lean.Expr` (not ported yet).
    fn l_Lean_KVMap_contains(m: O, k: O) -> u8;
    fn l_Lean_KVMap_find(m: O, k: O) -> O;
    fn l_Lean_KVMap_insert(m: O, k: O, v: O) -> O;
    static l_Lean_KVMap_empty: O;
    fn l_Lean_Syntax_getPos_x3f(stx: O, canonical_only: u8) -> O;
    fn l_Lean_mkMData(m: O, e: O) -> O;
}

const B0: SyncPtr = SyncPtr::boxed(0);

static REC_APP_S: StaticString<8> = slean_leanobj::static_string!("_recApp");
static REC_APP: StaticCtor<2, 8> = StaticCtor::new(
    1,
    [B0, SyncPtr::of(&REC_APP_S)],
    [108, 14, 43, 140, 165, 123, 61, 74],
);
static REC_APP_POS_S: StaticString<11> = slean_leanobj::static_string!("_recAppPos");
static REC_APP_POS: StaticCtor<2, 8> = StaticCtor::new(
    1,
    [B0, SyncPtr::of(&REC_APP_POS_S)],
    [34, 195, 249, 168, 89, 177, 245, 31],
);

/// `recAppKey := `_recApp`.
#[unsafe(no_mangle)]
pub static mut l___private_Lean_Elab_RecAppSyntax_0__Lean_recAppKey: SyncPtr =
    SyncPtr::of(&REC_APP);
/// `recAppPosKey := `_recAppPos`.
#[unsafe(no_mangle)]
pub static mut l___private_Lean_Elab_RecAppSyntax_0__Lean_recAppPosKey: SyncPtr =
    SyncPtr::of(&REC_APP_POS);

fn rec_app_key() -> O {
    unsafe { (*(&raw const l___private_Lean_Elab_RecAppSyntax_0__Lean_recAppKey)).get() }
}

fn rec_app_pos_key() -> O {
    unsafe { (*(&raw const l___private_Lean_Elab_RecAppSyntax_0__Lean_recAppPosKey)).get() }
}

// `SourceInfo`: original (leading, pos, trailing, endPos) 0, synthetic (pos, endPos, canonical) 1,
// none 2. `Syntax`: missing 0, node (info, kind, args) 1, atom (info, val) 2, ident (info, rawVal,
// val, preresolved) 3.

/// `detachSourceInfo`: borrowed.
fn detach_source_info(info: O) -> O {
    unsafe {
        if lean_obj_tag(info) == 0 {
            let pos = lean_ctor_get(info, 1);
            let end_pos = lean_ctor_get(info, 3);
            lean_inc(end_pos);
            lean_inc(pos);
            let s = lean_alloc_ctor(1, 2, 1);
            lean_ctor_set(s, 0, pos);
            lean_ctor_set(s, 1, end_pos);
            lean_ctor_set_uint8(s, (size_of::<*const lean_object>() * 2) as u32, 1);
            s
        } else {
            lean_inc(info);
            info
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_Elab_RecAppSyntax_0__Lean_detachSourceInfo(info: O) -> O {
    detach_source_info(info)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_Elab_RecAppSyntax_0__Lean_detachSourceInfo___boxed(
    info: O,
) -> O {
    unsafe {
        let r = detach_source_info(info);
        lean_dec(info);
        r
    }
}

/// `detachSyntax`: owned.
fn detach_syntax(stx: O) -> O {
    unsafe {
        match lean_obj_tag(stx) {
            0 => stx,
            1 => {
                let (cell, [info, kind, args]) = take::<3>(stx);
                let info2 = detach_source_info(info);
                lean_dec(info);
                let args = map_detach(lean_array_size(args), 0, args);
                build(cell, 1, &[info2, kind, args])
            }
            2 => {
                let (cell, [info, val]) = take::<2>(stx);
                let info2 = detach_source_info(info);
                lean_dec(info);
                build(cell, 2, &[info2, val])
            }
            _ => {
                let (cell, [info, raw, val, pre]) = take::<4>(stx);
                let (raw_cell, [s, start, stop]) = take::<3>(raw);
                let info2 = detach_source_info(info);
                lean_dec(info);
                // `rawVal.toString.toRawSubstring`: a fresh copy of the identifier's text.
                let copy = lean_string_utf8_extract(s, start, stop);
                lean_dec(stop);
                lean_dec(start);
                lean_dec_ref(s);
                let size = lean_string_utf8_byte_size(copy);
                let raw2 = build(raw_cell, 0, &[copy, lean_unsigned_to_nat(0), size]);
                build(cell, 3, &[info2, raw2, val, pre])
            }
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_Elab_RecAppSyntax_0__Lean_detachSyntax(stx: O) -> O {
    detach_syntax(stx)
}

/// `args.map detachSyntax` (`Array.mapMUnsafe`): updates `bs` (owned) in place when exclusive.
fn map_detach(sz: usize, mut i: usize, mut bs: O) -> O {
    unsafe {
        while i < sz {
            let v = lean_array_uget(bs, i);
            let cleared = lean_array_uset(bs, i, lean_unsigned_to_nat(0));
            let r = detach_syntax(v);
            bs = lean_array_uset(cleared, i, r);
            i += 1;
        }
        bs
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_RecAppSyntax_0__Lean_detachSyntax_spec__0(
    sz: usize,
    i: usize,
    bs: O,
) -> O {
    map_detach(sz, i, bs)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_RecAppSyntax_0__Lean_detachSyntax_spec__0___boxed(
    sz: O,
    i: O,
    bs: O,
) -> O {
    unsafe {
        let sz_ = lean_unbox_usize(sz);
        lean_dec(sz);
        let i_ = lean_unbox_usize(i);
        lean_dec(i);
        map_detach(sz_, i_, bs)
    }
}

/// `mkRecAppWithSyntax e stx`: both owned.
fn mk_rec_app_with_syntax(e: O, stx: O) -> O {
    unsafe {
        let stx = detach_syntax(stx);
        lean_inc(stx);
        // `DataValue.ofSyntax stx` (tag 5).
        let m = l_Lean_KVMap_insert(l_Lean_KVMap_empty, rec_app_key(), build(None, 5, &[stx]));
        let pos = l_Lean_Syntax_getPos_x3f(stx, 0);
        lean_dec(stx);
        if lean_obj_tag(pos) == 0 {
            return l_Lean_mkMData(m, e);
        }
        // `DataValue.ofNat p.byteIdx` (tag 3), in the `some` cell when exclusive.
        let (cell, [p]) = take::<1>(pos);
        let m = l_Lean_KVMap_insert(m, rec_app_pos_key(), build(cell, 3, &[p]));
        l_Lean_mkMData(m, e)
    }
}

type FnObj1 = unsafe extern "C" fn(O) -> O;
type FnObj2 = unsafe extern "C" fn(O, O) -> O;
type FnU8 = unsafe extern "C" fn(O) -> u8;

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_mkRecAppWithSyntax(e: O, stx: O) -> O {
    const SYM: &str = "l_Lean_mkRecAppWithSyntax";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnObj2>(SYM)(e, stx) };
    }
    port::object(
        MODULE,
        "Lean.mkRecAppWithSyntax",
        slean_leanobj::crosscheck::Shape::Full,
        &[e, stx],
        || mk_rec_app_with_syntax(e, stx),
        || unsafe { port::original::<FnObj2>(SYM)(e, stx) },
    )
}

/// `getRecAppSyntax? e`: borrowed.
fn get_rec_app_syntax(e: O) -> O {
    unsafe {
        if lean_obj_tag(e) != 10 {
            return lean_box(0);
        }
        let found = l_Lean_KVMap_find(lean_ctor_get(e, 0), rec_app_key());
        if lean_obj_tag(found) != 1 {
            lean_dec(found);
            return lean_box(0);
        }
        let (cell, [val]) = take::<1>(found);
        if lean_obj_tag(val) == 5 {
            let stx = lean_ctor_get(val, 0);
            lean_inc(stx);
            lean_dec_ref(val);
            build(cell, 1, &[stx])
        } else {
            free(cell);
            lean_dec(val);
            lean_box(0)
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_getRecAppSyntax_x3f(e: O) -> O {
    const SYM: &str = "l_Lean_getRecAppSyntax_x3f";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnObj1>(SYM)(e) };
    }
    port::object(
        MODULE,
        "Lean.getRecAppSyntax?",
        slean_leanobj::crosscheck::Shape::Full,
        &[],
        || get_rec_app_syntax(e),
        || unsafe { port::original::<FnObj1>(SYM)(e) },
    )
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_getRecAppSyntax_x3f___boxed(e: O) -> O {
    unsafe {
        let r = l_Lean_getRecAppSyntax_x3f(e);
        lean_dec_ref(e);
        r
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_MData_isRecApp(d: O) -> u8 {
    const SYM: &str = "l_Lean_MData_isRecApp";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnU8>(SYM)(d) };
    }
    port::scalar(
        MODULE,
        "Lean.MData.isRecApp",
        &[],
        || unsafe { l_Lean_KVMap_contains(d, rec_app_key()) },
        || unsafe { port::original::<FnU8>(SYM)(d) },
    )
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_MData_isRecApp___boxed(d: O) -> O {
    unsafe {
        let r = l_Lean_MData_isRecApp(d);
        lean_dec(d);
        lean_box(r as usize)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_hasRecAppSyntax(e: O) -> u8 {
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnU8>("l_Lean_hasRecAppSyntax")(e) };
    }
    unsafe {
        if lean_obj_tag(e) == 10 {
            l_Lean_MData_isRecApp(lean_ctor_get(e, 0))
        } else {
            0
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_hasRecAppSyntax___boxed(e: O) -> O {
    unsafe {
        let r = l_Lean_hasRecAppSyntax(e);
        lean_dec_ref(e);
        lean_box(r as usize)
    }
}

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Elab_RecAppSyntax, meta_initialize_Lean_Elab_RecAppSyntax, initialize_Lean_Elab_RecAppSyntax;
    imports: [
        Init_Data_String_Substring: runtime_initialize_Init_Data_String_Substring, initialize_Init_Data_String_Substring,
        Lean_Expr: runtime_initialize_Lean_Expr, initialize_Lean_Expr,
    ];
    globals: [];
    aliases: [
        l___private_Lean_Elab_RecAppSyntax_0__Lean_recAppKey,
        l___private_Lean_Elab_RecAppSyntax_0__Lean_recAppPosKey,
    ];
    runtime: |_| None;
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        &raw const l___private_Lean_Elab_RecAppSyntax_0__Lean_recAppKey as *const (),
        &raw const l___private_Lean_Elab_RecAppSyntax_0__Lean_recAppPosKey as *const (),
        l___private_Lean_Elab_RecAppSyntax_0__Lean_detachSourceInfo as *const (),
        l___private_Lean_Elab_RecAppSyntax_0__Lean_detachSourceInfo___boxed as *const (),
        l___private_Lean_Elab_RecAppSyntax_0__Lean_detachSyntax as *const (),
        l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_RecAppSyntax_0__Lean_detachSyntax_spec__0 as *const (),
        l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_RecAppSyntax_0__Lean_detachSyntax_spec__0___boxed as *const (),
        l_Lean_mkRecAppWithSyntax as *const (),
        l_Lean_getRecAppSyntax_x3f as *const (),
        l_Lean_getRecAppSyntax_x3f___boxed as *const (),
        l_Lean_MData_isRecApp as *const (),
        l_Lean_MData_isRecApp___boxed as *const (),
        l_Lean_hasRecAppSyntax as *const (),
        l_Lean_hasRecAppSyntax___boxed as *const (),
        runtime_initialize_Lean_Elab_RecAppSyntax as *const (),
        meta_initialize_Lean_Elab_RecAppSyntax as *const (),
        initialize_Lean_Elab_RecAppSyntax as *const (),
    ]
}
